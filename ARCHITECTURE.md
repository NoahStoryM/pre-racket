# PreRacket Architecture & Language Tower

PreRacket is organized as a three-tier Racket-style **Language Tower** (`pre-racket/kernel` → `pre-racket/base` → `pre-racket/main`) backed by a single shared implementation in `private/`. Each tier exposes a strictly defined public surface language (`#lang pre-racket/kernel`, `#lang pre-racket/base`, `#lang pre-racket`) while sharing one compiler and verification pipeline with zero duplicated compiler logic.

```mermaid
flowchart TB
  subgraph Public["Public Language Tower"]
    direction TB
    Main["pre-racket/main (#lang pre-racket)<br/>Full language re-export + programmatic compiler API"]
    Base["pre-racket/base (#lang pre-racket/base)<br/>Macros (define-syntax, define-syntax-rule), define-type, Fin n,<br/>cond/and/or, match, match/values, fast-path ops"]
    Kernel["pre-racket/kernel (#lang pre-racket/kernel)<br/>Irreducible linear core, 0+ field stack structs &amp; TR-aligned type aliases"]
    Main --> Base --> Kernel
  end

  subgraph Private["Shared Implementation (pre-racket/private/)"]
    direction LR
    Expand["expand.rkt"] --> Ast["ast.rkt"] --> Check["check.rkt"]
    Check --> Lower["lower.rkt"] --> Wat["wat.rkt (Path C)"]
    Check --> Eval["eval.rkt (Path A)"]
  end

  Public --> Private
```

---

## Layer 1: `pre-racket/kernel` (`#lang pre-racket/kernel`)

The irreducible linear core. Every higher-level construct in PreRacket either desugars into `pre-racket/kernel` or is a fast-path lowering over the exact same linear memory and value semantics.

| Category | Public Forms / Operators | Role |
| :--- | :--- | :--- |
| **Kinds & Sorts** | `Word`, `Copy` (`Type` alias), `Nat`, `Prov` | Polymorphic quantifier bounds (`Word` = `i32`, `Boolean`, `(Refine [x : i32] P)`, `Box`/`EBox`, `(Slice P A f e)` / `(Vectorof A f e)`, or 1-field nominal `struct` whose single instantiated field is a `Word`, implying 1 Wasm `i32` slot and excluding `View` borrows; `Copy` = copyable `Word`; `Type` is a compatibility alias for `Word`; `Nat` = erased compile-time non-negative integer index sort; `Prov` = erased compile-time slice provenance sort with public constant `Root` and internal generative `(Left κ P)` / `(Right κ P)`) |
| **Types & Arrows** | `i32`, `Boolean`, `Refine`, `Box` / `Boxof`, `EBox` / `Empty-Boxof`, `Slice` / `Root`, `Vectorof` / `Empty-Vectorof`, `View`, `→` / `->`, `∀` / `All`, `0` / `Nothing`, `1` / `Void`, `⊗` / `Values`, `⊕` / `⊎` / `U` | 32-bit integers, built-in booleans (`#f`/`#t`), erased scalar refinements, linear box & fixed-capacity vector/slice handles (`Vectorof` ≡ `Slice Root`), reusable top-level function arrows (`⊸` is reserved for future one-shot linear closures), Word/Nat/Prov polymorphism, additive zero/sums, unit/products |
| **Declarations** | `:`, `define`, `struct` | Function signatures, first-order definitions, 0+ field stack-passable nominal products |
| **Struct Ops** | `<ctor>`, `<ctor>->values` | Zero-allocation stack construction and unpacking of nominal `struct` values |
| **Core Terms** | `#f`, `#t`, `values`, `values-at`, `let-values`, `match/values-at`, `if`, `ann`, `inst-at`, `view` | Boolean literals, multi-value channels, explicit tagged sum injection/elimination (with nested irrefutable struct patterns and optional omission of uninhabited `0`/`Nothing` arms), `Boolean`-conditioned branching, type annotations, positional type instantiation |
| **Primitives** | `i32+`, `i32-`, `i32*`, `i32and`, `i32or`, `i32xor`, `i32shl`, `i32=`, `i32!=`, `s32shr`, `s32<`, `s32<=`, `s32>`, `s32>=`, `u32shr`, `u32<`, `u32<=`, `u32>`, `u32>=`, `ebox`, `debox`, `put`, `take`, `box-ref`, `empty-vector`, `drop-empty-vector`, `vector-push`, `vector-pop`, `vector-swap`, `vector-ref`, `vector-split-at`, `vector-append` | Trap-free Wasm 32-bit arithmetic/bitwise/shift/comparison primitives (`i32` sign-agnostic, `s32` signed, `u32` unsigned; comparisons return `Boolean`), explicit linear heap allocation/release, box fill/empty, and headerless fixed-capacity vector & zero-copy slice operations |

---

## Layer 2: `pre-racket/base` (`#lang pre-racket/base`)

Re-exports all of `pre-racket/kernel` and adds hygienic macros, type aliases, sequential sum matching, finite type literals, and derivable fast-path heap/struct operations.

| Category | Public Forms / Operators | Implementation Basis | Role |
| :--- | :--- | :--- | :--- |
| **Macros** | `define-syntax`, `define-syntax-rule`, `syntax-rules`, `(for-syntax ... _)` | Front-end expander (`private/expand.rkt`) | Top-level hygienic macro definitions and single-clause shorthand |
| **Prelude Macros** | `begin`, `let`, `let*`, `let*-values`, `cond` (`else`), `and`, `or`, `absurd`, `match`, `match-let*`, `match-let*-values` | Derivable `syntax-rules` sugar (`pre-racket/kernel` `let-values`, `if`, `ann`, `match/values` / `match/values-at`) | Sequencing, single/sequential bindings, total multi-way branching (`cond`), short-circuiting boolean logic (`and`, `or`), `0`-elimination, single-value stack matching (`match`), and sequential irrefutable pattern binding (`match-let*`, `match-let*-values`) |
| **Sum Matching** | `match/values` | Type-directed tag resolution (`private/check.rkt`) | Multi-value untagged sequential matching that automatically skips uninhabited `0` arms when `K` inhabited arms are given (while still accepting all `N` arms) |
| **Type System** | `define-type` | Derivable sugar (transparent alias expansion) | Nullary and parameterized type aliases |
| **Finite Types** | `2`, `3`, ... (`n ≤ 2^32`) | Derivable from `(⊕ 1 ... 1)` (fast-pathed in `O(1)` space) | Canonical `n`-way unit sums occupying 1 `i32` tag slot |
| **Base Functions** | `void`, `not` | Derivable from `(values)` and `(if b #f #t)` (fast-pathed in `private/lower.rkt` to 0 instructions / `i32.eqz`) | Zero-arg `Void` constructor and boolean negation |
| **Heap Fast Paths** | `swap`, `peek` | Derivable from `take` + `put` (fast-pathed in `private/lower.rkt`) | In-place box replacement and copyable box reads without intermediate `EBox` churn |
| **Struct Fast Paths** | `<ctor>-put`, `<ctor>-take`, `<ctor>-<field>`, `<ctor>-set-<field>`, `<ctor>-swap-<field>` | Derivable from `put`/`take` + `<ctor>`/`<ctor>->values` (fast-pathed in `private/lower.rkt`) | Direct field-offset loads/stores on `Box S` / `EBox S` without copying untouched fields |

**Fused boxed-sum lowering (`private/lower.rkt`)**: Both `(let-values ([(eb v) (take expr)]) (match v ...))` on `Box (⊕ ...)` (or a 2-line user `define-syntax-rule` expanding to it) and `(match (box-ref expr) ...)` on `View (Box (⊕ ...))` automatically lower to tag-first `br_table` dispatch that evaluates the scrutinee once, loads only the tag at offset `0`, and loads only the active arm's payload slots before the arm body runs (so immediate `put eb ...` reuse or `debox eb` release is safe).

---

## Layer 3: `pre-racket/main` (`#lang pre-racket`)

Re-exports all of `pre-racket/base` together with the Racket host programmatic compiler API.

| Category | Public Forms / Operators | Implementation Basis | Role |
| :--- | :--- | :--- | :--- |
| **Programmatic API** | `compile-pre-racket`, `compile-pre-racket-wasm`, `compile-pre-racket-checked` (`main.rkt`); `pre-racket/wasm-ir`, `pre-racket/eval`, `pre-racket/wat` | Racket host entry points (re-exporting `private/` IR, evaluator, and WAT serializer) | Compile syntax forms to WAT text, structured `wasm-module` IR, or `checked-module` (accepts optional `#:tier 'kernel \| 'base \| 'main`), inspect IR, and run Path A |

---

## Compilation & Verification Pipeline (`private/`)

All three tiers execute through the same parameterized pipeline in `private/language.rkt`:

1. **`private/expand.rkt`** — Hygienic `syntax-rules` expansion (`define-syntax` and `define-syntax-rule`), prelude macros (`begin`, `let`, `let*`, `let*-values`, `cond`, `and`, `or`, `absurd`, `match`, `match-let*`, `match-let*-values`), and lexical α-renaming.
2. **`private/types.rkt` & `private/structs.rkt`** — Type normalization (shallow SOP + Typed Racket–aligned built-in aliases), `define-type` alias validation, inline struct cycle checking, and nominal operation registration.
3. **`private/ast.rkt`** — Core AST construction.
4. **`private/check.rkt` & `private/refine.rkt`** — Bidirectional type/kind/index/provenance inference, unification, dead-branch propagation, static linearity checking, mixed-sort (`'s32` in `[S32-MIN, S32-MAX]` vs `'nat` in `[0, +∞)`) 3-valued `'proved`/`'refuted`/`'unknown` refinement verification (interval + difference-constraint + equality-substitution solver, signed branch narrowing, overflow-guarded `i32+`/`i32-`/`i32*`, local `f + e <= S32-MAX` slice bounds in `Γ`, single-call disjunctive `(or (= eL 0) (= fR 0))` join proofs), lexically scoped generative split identities `κ` with deep anti-escape checking, and static `Vectorof` capacity validation (`cap * stride <= 65532` for `stride > 0`, `cap <= 2147483647` for ZST).
5. **Path C (`private/lower.rkt` → `private/wasm-ir.rkt` → `private/wat.rkt`)** — Single lowering pass to a structured `wasm-module` IR (fixed-page bucket allocator, zero-allocation `i32.const 1` + `drop` lowering for ZST boxes, `br_table` sum dispatch, single-inhabited-arm sum tag elision via `single-inhabited-sum-arm`, prefix-sum struct offsets) followed by pure WAT serialization.
   - **Single-inhabited-arm sum niche optimization**: When an unboxed sum `(⊕ T0 ...)` (`n ≥ 2`) has exactly one inhabited arm `k*` (every other arm satisfies `uninhabited-type?`, e.g., `(⊕ 0 i32)`, `(⊕ 0 1)`, `(⊕ 0 Point 0)`, `(⊕ (⊗ 0 i32) (Box i32))`), `type-slots` elides the runtime tag slot (`slots((⊕ 0 A)) = slots(A)`), `values-at` emits only the payload, and `match/values-at`/`match` emits no `br_table` or tag load—while preserving all source tags, kinds (`Word`/`Copy`), host-export rules, and Path A semantics unchanged. When `slots(A) = 0` (e.g., `(Box (⊕ 0 1))`), the box collapses to a zero-allocation ZST (`i32.const 1` + `drop`), relaxing the Path C fixed-page OOM boundary for such boxes.
   - **Kind, ABI, and arity invariants**: `Word` is defined by membership (`i32`, `Boolean`, `Box`/`EBox`, and 1-field nominal `struct`s whose field is a `Word`), not by slot width: it excludes both inhabited 1-slot sums (`2`, `(⊕ 0 i32)`) and statically `uninhabited-type?` 1-slot sums such as `(⊕ 0 0)`, where niche tag elision gives `(⊕ (⊕ 0 0) i32)` 1 slot while an erased polymorphic body `(: right (∀ ([a : Word]) (→ i32 (⊕ a i32))))` lowers `(⊕ a i32)` to 2 slots (whereas `Box (⊕ 0 0)` satisfies `Word` because `uninhabited-type?` stops at a box handle). Among 0-slot types, `0`/`Nothing` and 0-field nominal `struct`s each occupy 1 logical channel position (differing in inhabitance: uninhabited vs. inhabited), while `1`/`Void` occupies 0 logical positions; `0`/`Nothing` (and any `zero-factor?` type such as `(⊗ 0 i32)`) is valid in function return types and `⊕` sum arms, and disallowed in user function parameter positions (alongside `Box`/`EBox`/`struct` fields). Among 1-slot types, `i32`, `Box i32`, and `View (Box i32)` differ across `Word`, `Copy`, `unrestricted-type?`, `contains-view?`, and host-export permissions.
6. **Path A (`private/eval.rkt`)** — Independent source-level evaluator over `checked-module` with an abstract generation-tracked linear heap, lexical `view` borrow-token (`ρ`) validation, and dynamic ownership/zero-leak oracle, sharing `scalar-export-scheme?` (`private/types.rkt`) with Path C at the host boundary and compared against WABT (`wat2wasm` / `wasm-validate` / `wasm-interp`) in `tests/diff.rkt`.
   - **ZST observational boundary**: Source programs cannot compare or host-export handle addresses, every owner must consume its ZST handle independently, and 0-slot argument side effects still execute left to right; Path C's sentinel `1` is strictly a backend detail equivalent to Path A's distinct ZST identities on normal-return `i32` bit patterns (with Path A fuel exhaustion, Path C fixed-page OOM, and static rejection tracked separately).
