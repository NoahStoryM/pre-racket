# PreRacket Architecture & Language Tower

This document describes implementation organization. For v0.5 source-language
contracts, consult the [specification index](pkgs/pre-racket-doc/spec/README.md).
The contemplated #174 layering is not this implementation.

PreRacket is organized as a three-tier Racket-style **Language Tower** (`pre-racket/kernel` → `pre-racket/base` → `pre-racket/main`) backed by a single shared implementation in `private/`. Each tier exposes a strictly defined public surface language (`#lang pre-racket/kernel`, `#lang pre-racket/base`, `#lang pre-racket`) while sharing one compiler and verification pipeline with zero duplicated compiler logic.

```mermaid
flowchart TB
  subgraph Public["Public Language Tower"]
    direction TB
    Main["pre-racket/main (#lang pre-racket)<br/>Full language re-export + programmatic compiler API"]
    Base["pre-racket/base (#lang pre-racket/base)<br/>Macros (define-syntax, define-syntax-rule), define-type, Fin n,<br/>internal defines/match-define/define/match, tag/match/match+/match*/match/values,<br/>apply, named let, for/fold/for/foldr/for/vector, 10 ! ops, fast-path ops"]
    Kernel["pre-racket/kernel (#lang pre-racket/kernel)<br/>Irreducible linear core, List/. rest, named-let, set!,<br/>0+ field stack structs &amp; TR-aligned type aliases"]
    Main --> Base --> Kernel
  end

  subgraph Private["Shared Implementation (pre-racket/private/)"]
    direction LR
    Expand["expand.rkt"] --> Ast["ast.rkt"] --> Check["check.rkt + check/*.rkt<br/>(context, primitives, unify, match, bang, for, linearity)"]
    Check --> Lower["lower.rkt"] --> Opt["wasm-opt.rkt"] --> Wat["wat.rkt (Path C)"]
    Check --> Eval["eval.rkt (Path A)"]
  end

  Public --> Private
```

---

## Layer 1: `pre-racket/kernel` (`#lang pre-racket/kernel`)

The irreducible linear core. Every higher-level construct in PreRacket either desugars into `pre-racket/kernel` or is a fast-path lowering over the exact same linear memory and value semantics.

| Category | Public Forms / Operators | Role |
| :--- | :--- | :--- |
| **Kinds & Sorts** | `Type`, `Reg`, `Copy`, `∩`, bounded Index domains, `Prov` | Polymorphic quantifier bounds (`Reg` selects the internal word class: `i32`, `Boolean`, `(Refine ([x : i32]) P)`, `Box`/`EBox`, `(Slice P A f e)` / `(Vectorof A f e)`, or 1-field nominal `struct` whose single instantiated field is a `Word`, implying 1 Wasm `i32` slot and excluding `View` borrows; `Copy` = copyable `Word`; `Type` is qualification identity, independent of fixed layout and call transport; erased Index domains normalize to the internal exact-index classification; `Prov` = erased compile-time slice provenance sort with public constant `Root` and internal generative `(Left κ P)` / `(Right κ P)`) |
| **Types & Arrows** | `i32`, `Boolean`, `Refine`, `Box` / `Boxof`, `EBox` / `Empty-Boxof`, `Slice` / `Root`, `Vectorof` / `Empty-Vectorof`, `View`, `List`, `→` / `->`, `∀` / `All`, `0` / `Nothing`, `1` / `Void`, `⊗` / `Values`, `⊕` / `⊎` / `U` | 32-bit integers, built-in booleans (`#f`/`#t`), erased scalar refinements, linear box & fixed-capacity vector/slice handles (`Vectorof` ≡ `Slice Root`), static heterogeneous tuples `(List T0 ... Tn)` for dotted `. rest` bindings and `list`/`list->values`, reusable top-level function arrows (`⊸` is reserved for future one-shot linear closures), Word/Index/Prov polymorphism, additive zero/sums, unit/products |
| **Declarations** | `:`, `define` (with optional `. rest`), `struct` | Function signatures, first-order definitions (including dotted `. rest` parameters binding remaining declared logical inputs as a static `List`, and sequential internal `define`/`define-values` in bodies), 0+ field stack-passable nominal products |
| **Struct Ops** | `<ctor>`, `<ctor>->values` | Zero-allocation stack construction and unpacking of nominal `struct` values |
| **Core Terms** | `#f`, `#t`, `values`, `list`, `list->values`, `variant`, `let-values`, `match`, `if`, `ann`, `inst-at`, `view`, `named-let`, `set!` | Boolean literals, multi-value channels, static heterogeneous list construction/unpacking (`list`, `list->values`), explicit tagged sum injection/elimination (`[(variant k id) body ...]` with optional omission of uninhabited `0`/`Nothing` arms), `Boolean`-conditioned branching, type annotations, positional type instantiation, lexically scoped read-only `view` borrows, `Index`-polymorphic tail-recursive `named-let` loops, and SSA-versioned `set!` rebinding for `Copy` or consumed local bindings |
| **Primitives** | `i32+`, `i32-`, `i32*`, `i32and`, `i32or`, `i32xor`, `i32shl`, `i32rotl`, `i32rotr`, `i32clz`, `i32ctz`, `i32popcnt`, `i32=`, `i32!=`, `s32shr`, `s32<`, `s32<=`, `s32>`, `s32>=`, `u32shr`, `u32<`, `u32<=`, `u32>`, `u32>=`, `ebox`, `debox`, `put`, `take`, `box-ref`, `empty-vector`, `drop-empty-vector`, `vector-push`, `vector-pop`, `vector-swap`, `vector-ref`, `vector-split-at`, `vector-append` | Trap-free Wasm 32-bit arithmetic/bitwise/shift/comparison primitives (`i32` sign-agnostic, `s32` signed, `u32` unsigned; comparisons return `Boolean`), explicit linear heap allocation/release, box fill/empty, and headerless fixed-capacity vector & zero-copy slice operations |

---

## Layer 2: `pre-racket/base` (`#lang pre-racket/base`)

Re-exports all of `pre-racket/kernel` and adds hygienic macros, type aliases, internal definitions and pattern matching, `List`-splicing `apply`, named `let`, structured `for/*` iteration, compile-time typestate-rebinding `!` primitives, finite type literals, and derivable fast-path heap/struct operations.

| Category | Public Forms / Operators | Implementation Basis | Role |
| :--- | :--- | :--- | :--- |
| **Macros** | `define-syntax`, `define-syntax-rule`, `syntax-rules`, `(for-syntax ... _)` | Front-end expander (`private/expand.rkt`) | Top-level hygienic macro definitions and single-clause shorthand |
| **Internal Definitions & Patterns** | sequential internal `define`, `(: id T)` / `(define id : T expr)`, `define-values` / `(define-values formals : T expr)`, `match-define`, `define/match` | Front-end expander (`private/expand.rkt`) | `let*`-style sequential local definitions in any body (`define`, local `(: id T)` + `(define id expr)` and `(define id : T expr)` / `(define-values formals : T expr)` desugaring to `(ann expr T)`, `define-values` with `. rest`, exhaustive `match-define`), top-level `define/match` multi-clause definitions, and irrefutable parameter destructuring in `define` |
| **Prelude Macros** | `begin`, `let` (including `[id : T expr]` and named `let` with `#:forall`), `let*` (including `[id : T expr]`), `let*-values` (including `[formals : T expr]`), `cond` (`else`), `and`, `or`, `absurd`, `tag`, `match-let*`, `match-let*-values` | Derivable `syntax-rules` sugar (`private/language.rkt` → `pre-racket/kernel` `let-values`, `named-let`, `if`, `ann`, `variant`, `match`) | Sequencing, single/sequential bindings (with optional `: T` type annotations), Typed Racket–style named `(let name [#:forall (...)] : Ret ...)`, total multi-way branching (`cond`), short-circuiting boolean logic (`and`, `or`), `0`-elimination, finite-arm unit tags `(tag n)`, and sequential irrefutable pattern bindings |
| **Pattern Matching & `apply`** | `match`, `match+`, `match*`, `match/values`, `apply` | Pattern compilation & single-pass elaboration (`private/check/match.rkt`, `private/check.rkt`) | Full nested pattern matching (`_`, `id`, literals, `variant`, `tag`, `list` with `. rest`, struct `<ctor>`), inhabited-arm sequential sum matching skipping `0` arms (`match+`), multi-scrutinee matching (`match*`, `match/values`), and zero-overhead `List` unpacking calls (`apply`) |
| **Static `List` Operations** | `cons`, `split-at`, `append`, `append*`, `flatten`, `c[ad]{1,4}r` (30 accessors `car`..`cddddr`) | Type-directed front-end elaboration onto kernel `let-values` / `list->values` / `list` (`private/check/list.rkt`) | Zero-overhead stack tensor-product construction, constant-index splitting (owned & `View`), concatenation, parametric recursive flattening, and `Copy`/view-safe `c[ad]{1,4}r` accessors with no backend changes |
| **Structured Iteration** | `for/fold`, `for/foldr`, `for/vector`, `in-range`, `in-vector` | Type-directed elaboration onto `named-let` (`private/check/for.rkt`) | $O(1)$-stack folds and fixed-capacity vector builders with irrefutable `[pat init]` / `[pat seq]` patterns, refined `(in-range ...)` indices, read-only `(View (Slice ...))` / `(in-vector v [start stop])` traversal, and right-to-left owned linear draining in `for/foldr` |
| **In-Place `set!-values` & `!` Operations** | `set!-values`; 10 built-in `!` ops (`put!`, `take!`, `swap!`, `box-set!`, `debox!`, `drop-empty-vector!`, `vector-push!`, `vector-pop!`, `vector-swap!`, `vector-set!`); generated struct `!` ops (`<ctor>-put!`, `<ctor>-take!`, `<ctor>-swap-<field>!`, `set-<ctor>-<field>!`) | `set!-values` desugaring (`private/expand.rkt`) + compile-time SSA typestate rebinding (`private/check/bang.rkt`) | Acquires a local linear handle identifier, executes the underlying linear or direct field-offset operation, and rebinds the identifier to the updated SSA version/typestate (or consumes it for `debox!` / `drop-empty-vector!`) with zero handle-threading boilerplate |
| **Type System** | `define-type` | Derivable sugar (transparent alias expansion in `private/types.rkt`) | Nullary and parameterized type aliases |
| **Finite Types** | `2`, `3`, ... (`n ≤ 2^32`) | Derivable from `(⊕ 1 ... 1)` (fast-pathed in `O(1)` space) | Canonical `n`-way unit sums occupying 1 `i32` tag slot |
| **Base Functions** | `void`, `not` | Derivable from `(values)` and `(if b #f #t)` (fast-pathed in `private/lower.rkt` to 0 instructions / `i32.eqz`) | Zero-arg `Void` constructor and boolean negation |
| **Heap Fast Paths** | `swap`, `peek` | Derivable from `take` + `put` (fast-pathed in `private/lower.rkt`) | In-place box replacement and copyable box reads without intermediate `EBox` churn |
| **Struct Fast Paths** | `<ctor>-put`, `<ctor>-take`, `<ctor>-<field>`, `<ctor>-<field>-ref`, `<ctor>-set-<field>`, `<ctor>-swap-<field>` | Derivable from `put`/`take`/`box-ref` + `<ctor>`/`<ctor>->values` (fast-pathed in `private/lower.rkt`) | Direct field-offset loads/stores on `Box S` / `EBox S` and zero-store read-only `(View (Box S))` field projections without copying untouched fields |

**`!` naming & semantics rule**: Unmarked linear operations (`put`, `take`, `debox`, `drop-empty-vector`, `<ctor>-put`, `<ctor>-set-<field>`, etc.) are pure expression-level linear morphisms accepting arbitrary expressions without rebinding lexical variables (under exclusive linear ownership, even `debox` and `drop-empty-vector` have no observable aliasing side effects). `!`-suffixed forms perform compile-time **lexical typestate rebinding** and require their first argument to be a local lexical variable identifier (acquired before remaining arguments are evaluated). For structs, `set-<ctor>-<field>!` intentionally follows Racket's `#:mutable` struct mutator convention (e.g., `set-point-x!`), while PreRacket-specific linear heap operations append `!` to the pure form (`<ctor>-put!`, `<ctor>-take!`, `<ctor>-swap-<field>!`). `set!-values` is primarily intended for simultaneous multi-value local state updates and library/macro authors.

**Fused boxed-sum lowering (`private/lower.rkt`)**: Both `(let-values ([(eb v) (take expr)]) (match v ...))` on `Box (⊕ ...)` (or a 2-line user `define-syntax-rule` expanding to it) and `(match (box-ref expr) ...)` on `View (Box (⊕ ...))` automatically lower to tag-first `br_table` dispatch that evaluates the scrutinee once, loads only the tag at offset `0`, and loads only the active arm's payload slots before the arm body runs (so immediate `put eb ...` reuse or `debox eb` release is safe).

---

## Layer 3: `pre-racket/main` (`#lang pre-racket`)

Re-exports all of `pre-racket/base` together with the Racket host programmatic compiler API.

| Category | Public Forms / Operators | Implementation Basis | Role |
| :--- | :--- | :--- | :--- |
| **Programmatic API** | `compile-pre-racket`, `compile-pre-racket-wasm`, `compile-pre-racket-checked` (`main.rkt`); `pre-racket/wasm-ir`, `pre-racket/eval`, `pre-racket/wat` | Racket host entry points (re-exporting `private/` IR, evaluator, and WAT serializer) | Compile syntax forms to WAT text, structured `wasm-module` IR, or `checked-module` (accepts optional `#:tier 'kernel \| 'base \| 'main` and `#:opt?`), inspect IR, and run Path A |
| **CLI (`raco`)** | `raco pre-racket-examples` (`--check`) | `pkgs/pre-racket-test/info.rkt` → test package's `private/examples-wat.rkt` | Check installed source/WAT fixture pairs byte-for-byte. Regenerate optimized WAT only in an explicitly selected tree; see [package docs](docs/packaging.md). |

---

## Compilation & Verification Pipeline (`private/`)

All three tiers execute through the same parameterized pipeline in `private/language.rkt`:

1. **`private/expand.rkt`** — Hygienic `syntax-rules` expansion (`define-syntax` and `define-syntax-rule`), prelude macros (`begin`, `let` / named `let`, `let*`, `let*-values`, `cond`, `and`, `or`, `absurd`, `tag`, `match*`, `match/values`, `match-let*`, `match-let*-values`), `define/match` desugaring, sequential internal `define` / `define-values` / `match-define` expansion, `define` parameter destructuring, and lexical α-renaming.
2. **`private/types.rkt` & `private/structs.rkt`** — Type normalization (shallow SOP + Typed Racket–aligned built-in aliases + static `List` types), `define-type` alias validation, inline struct cycle checking, and nominal operation registration.
3. **`private/ast.rkt`** — Core AST construction (including `list`, `list->values`, `apply`, `match+`, `named-let`, `set!`, `!` ops, and `for/*` forms).
4. **`private/check.rkt`, `private/check/*.rkt`, & `private/refine.rkt`** — Modular bidirectional type/kind/index/provenance checker passing an explicit `check-ctx` state struct across focused submodules:
   - `private/check/context.rkt` — Shared checker structs (`check-ctx`, `check-result`, `loop-info`, `bstate-*`, `rpat-*`) and state/`Γ` helpers.
   - `private/check/primitives.rkt` — `primitive-types` fixed-arity schemes, `builtin-sequence-types` builtin-only dotted type-sequence schemes for `list` (`(All (A ...) (-> A ... A (List A ... A)))`) and `list->values` (`(All (A ...) (-> (List A ... A) (Values A ... A)))`), `builtin-type-descriptors` structured compiler-owned descriptors for `append`, `append*`, `flatten`, and `apply` (packs, grouped packs `TupleEach`/`Concat`, static `Tree(A)` shape matching, and static-callee return-channel forwarding), and payload/layout/capacity validation helpers (`cap * stride <= 65532` for `stride > 0`, `cap <= 2147483647` for ZST).
   - `private/check/unify.rkt` — Type / `Nat` / `Prov` unification, mixed-sort (`'s32` in `[S32-MIN, S32-MAX]` vs `'nat` in `[0, +∞)`) 3-valued `'proved`/`'refuted`/`'unknown` refinement proving & deferred obligations (interval + difference-constraint + equality-substitution solver in `private/refine.rkt`, signed branch narrowing, overflow-guarded `i32+`/`i32-`/`i32*`, local `f + e <= S32-MAX` slice bounds in `Γ`, single-call disjunctive `(or (= eL 0) (= fR 0))` join proofs), `join-scalar-types`, and branch state joining (`join-branch-states!`).
   - `private/check/match.rkt` — Nested pattern compilation (`compile-base-match`) and flat kernel sum checking (`infer-kernel-match`).
   - `private/check/bang.rkt` — SSA-versioned `set!` and compile-time typestate-rebinding `!` primitives (the 10 built-in Box/Vector ops plus generated struct `!` ops `<ctor>-put!`, `<ctor>-take!`, `<ctor>-swap-<field>!`, `set-<ctor>-<field>!`), including post-`view` and split-slice escape checks.
   - `private/check/for.rkt` — Type-directed elaboration of `for/fold`, `for/foldr`, `for/vector`, `in-range`, and `in-vector` directly onto `named-let` with static lockstep length equality and linear ownership transfer.
   - `private/check/list.rkt` — Type-directed elaboration of `cons`, `split-at`, `append`, `append*`, `flatten`, and `c[ad]{1,4}r` onto kernel `let-values` / `list->values` / `list` / `values`.
   - `private/check/linearity.rkt` — Standalone static linearity pass over the rewritten AST, tracking SSA versions and enforcing exact-once consumption across branches, `view`, and `named-let`.
   - `private/check.rkt` — Top-level `check-module`, `check-types`, main `infer` dispatch (including lexically scoped generative split identities `κ` with deep anti-escape checking, `apply` elaboration, and `named-let` entry/body/back-edge checking), and `apply-rewrites`.
5. **Path C (`private/lower.rkt` → `private/wasm-opt.rkt` → `private/wasm-ir.rkt` → `private/wat.rkt`)** — Single lowering pass to a structured `wasm-module` IR (fixed-page bucket allocator, zero-allocation `i32.const 1` + `drop` lowering for ZST boxes, `br_table` sum dispatch, single-inhabited-arm sum tag elision via `single-inhabited-sum-arm`, prefix-sum struct offsets, `named-let` lowering to Wasm `(block $exit (loop $loop ... (br $loop)))` for $O(1)$ stack space, and SSA version/branch-move lowering for `set!`/`!`), optional `wasm-opt.rkt` pass (`#:opt? #t`), and pure WAT serialization.

   The checked result records the entry's resolved Wasm export set, including the
   implicit scalar-export policy when there is no `provide`. Linked library
   functions remain internal. Lowering selects the recorded exports in declaration
   order and does not recompute visibility; public
   `(emit-wat (compile-pre-racket-checked forms))` uses the same export policy as
   `compile-pre-racket` and the `#lang pre-racket` CLI. This intentionally stops
   direct `emit-wat` from exposing helpers omitted by an explicit `provide`.
   Named Path A evaluation of a helper remains available.

   - **Single-inhabited-arm sum niche optimization**: When an unboxed sum `(⊕ T0 ...)` (`n ≥ 2`) has exactly one inhabited arm `k*` (every other arm satisfies `uninhabited-type?`, e.g., `(⊕ 0 i32)`, `(⊕ 0 (List))`, `(⊕ 0 Point 0)`, `(⊕ (⊗ 0 i32) (Box i32))`), `type-slots` elides the runtime tag slot (`slots((⊕ 0 A)) = slots(A)`), `variant` emits only the payload, and `match` emits no `br_table` or tag load—while preserving all source tags, kinds (`Word`/`Copy`), host-export rules, and Path A semantics unchanged. When `slots(A) = 0` (e.g., `(Box (⊕ 0 (List)))`), the box collapses to a zero-allocation ZST (`i32.const 1` + `drop`), relaxing the Path C fixed-page OOM boundary for such boxes.
   - **Kind, ABI, and arity invariants**: `Word` is defined by membership (`i32`, `Boolean`, `(Refine ([x : i32]) P)`, `Box`/`EBox`, `(Slice P A f e)` / `(Vectorof A f e)`, and 1-field nominal `struct`s whose field is a `Word`), not by slot width: it excludes both inhabited 1-slot sums (`2`, `(⊕ 0 i32)`) and statically `uninhabited-type?` 1-slot sums such as `(⊕ 0 0)`, where niche tag elision gives `(⊕ (⊕ 0 0) i32)` 1 slot while an erased polymorphic body `(: right (∀ ([a : Reg]) (→ i32 (⊕ a i32))))` lowers `(⊕ a i32)` to 2 slots (whereas `Box (⊕ 0 0)` satisfies `Word` because `uninhabited-type?` stops at a box handle). Among 0-slot types, `0`/`Nothing` and 0-field nominal `struct`s each occupy 1 logical channel position (differing in inhabitance: uninhabited vs. inhabited), while `1`/`Void` occupies 0 logical positions; `0`/`Nothing` (and any `zero-factor?` type such as `(⊗ 0 i32)`) is valid in function return types and `⊕` sum arms, and disallowed in user function parameter positions (alongside `Box`/`EBox`/`struct` fields). Among 1-slot types, `i32`, `Box i32`, and `View (Box i32)` differ across `Word`, `Copy`, `unrestricted-type?`, `contains-view?`, and host-export permissions.
6. **Path A (`private/eval.rkt`)** — Independent source-level evaluator over `checked-module` with an abstract generation-tracked linear heap, lexical `view` borrow-token (`ρ`) validation, SSA-versioned `set!`/`!` and `named-let` evaluation, and dynamic ownership/zero-leak oracle, sharing `scalar-export-scheme?` (`private/types.rkt`) with Path C at the host boundary and compared against WABT (`wat2wasm` / `wasm-validate` / `wasm-interp`) in the test package’s `tests/diff.rkt` and `tests/examples.rkt`.
   - **ZST observational boundary**: Source programs cannot compare or host-export handle addresses, every owner must consume its ZST handle independently, and 0-slot argument side effects still execute left to right; Path C's sentinel `1` is strictly a backend detail equivalent to Path A's distinct ZST identities on normal-return `i32` bit patterns (with Path A fuel exhaustion, Path C fixed-page OOM, and static rejection tracked separately).
