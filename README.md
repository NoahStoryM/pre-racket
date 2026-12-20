<img src="docs/assets/pre-racket-lambda.svg" alt="Pre-Racket logo" width="64" align="right">

# PreRacket

An experimental linear systems language built in Racket, targeting WebAssembly (WAT) linear memory.

`PreRacket` explores whether a small, strictly linear core—centered on initialized boxes (`Box T` / `Boxof T`), empty write-once boxes (`EBox T` / `Empty-Boxof T`), and resource exchange (`swap`)—can provide memory safety and zero-overhead lowering to WebAssembly without a garbage collector or a complex borrow checker.

See **[ARCHITECTURE.md](ARCHITECTURE.md)** for the complete three-tier Language Tower specification (`#lang pre-racket/kernel` → `#lang pre-racket/base` → `#lang pre-racket`) and per-layer operator tables.

## Context

This repository is the concrete implementation sandbox for the design discussion in `ideal-computing/genesis#20`.

- **`lang-c`** focuses on a minimal byte-addressed machine and C/Wasm backend.
- **`pre-racket`** focuses on linear ownership, destination-passing style (DPS), and static resource conservation above linear memory.

## Run the prototype

From a checkout, install the four sibling packages by their local paths. The
Racket package manager will resolve external dependencies through your catalog.

```sh
raco pkg install --auto --link ./pkgs/pre-racket-lib ./pkgs/pre-racket-doc ./pkgs/pre-racket ./pkgs/pre-racket-test
```

For a language/compiler-only installation use `./pkgs/pre-racket-lib` alone.
The umbrella `pre-racket` package brings the library and a Markdown guide for implementation and review, not
the test package. The [guide](pkgs/pre-racket-doc/README.markdown) is intentionally
not a release manual. See [package layout, checks, and migration](docs/packaging.md)
for copied installations, catalog source paths, and upgrading an old root link.

Racket and RackUnit run the language suite; the Path C tests use WABT
(`wat2wasm`, `wasm-validate`, and `wasm-interp`). Set
`PRE_RACKET_REQUIRE_WABT=1` to fail instead of skipping if any tool is missing.

```sh
raco test -p pre-racket-test
PRE_RACKET_REQUIRE_WABT=1 raco test -j 5 -p pre-racket-test
racket pkgs/pre-racket-test/examples/demo.rkt > /tmp/pre-racket-demo.wat
wat2wasm /tmp/pre-racket-demo.wat -o /tmp/pre-racket-demo.wasm
wasm-interp /tmp/pre-racket-demo.wasm --run-all-exports
```

The installed test package owns the canonical [examples and snapshots](pkgs/pre-racket-test/examples/).
The default check is read-only and works outside the checkout. Regeneration
requires an explicit writable examples tree.

```sh
raco pre-racket-examples --check
raco pre-racket-examples --examples-dir pkgs/pre-racket-test/examples
```

Requiring a `#lang pre-racket`, `#lang pre-racket/base`, or `#lang pre-racket/kernel` module from
Racket provides `wat` as a string. All three tiers share a single compiler
pipeline in `pkgs/pre-racket-lib/private/`: hygienic expansion (`private/expand.rkt`), core AST
parsing (`private/ast.rkt`), type/kind/linearity checking (`private/check.rkt`),
a single lowering pass (`private/lower.rkt`) producing a shared structured
`wasm-module` IR (`private/wasm-ir.rkt`), and pure WAT serialization
(`private/wat.rkt`). Programmatic callers can use `compile-pre-racket` for WAT text,
`compile-pre-racket-wasm` for the lowered `wasm-module`, or `compile-pre-racket-checked` for
the `checked-module` from `main.rkt` (each accepting an optional `#:tier` of
`'kernel`, `'base`, or `'main`), alongside public forwarding modules `pre-racket/wasm-ir`,
`pre-racket/eval`, and `pre-racket/wat`. An independent source-level evaluator
(`private/eval.rkt`, Path A)
interprets `checked-module` directly over an abstract linear heap with dynamic
ownership and zero-leak checks, using an explicit outcome algebra
(`eval-ok`, `eval-trap`, `eval-limit`). Because Path A shares front-end
expansion and type checking with lowering but avoids Wasm slot/layout lowering,
`pkgs/pre-racket-test/tests/diff.rkt` uses it both as a dynamic linearity oracle (unconditionally)
and for A ↔ C differential testing against WABT (excluding fixed-page OOM
exhaustion fixtures, which test bounded linear memory). The generated Wasm exports monomorphic functions whose inputs
and outputs are all `i32` scalars, including functions with zero inputs or
multiple scalar outputs. The example exports `lifecycle`, `abs-demo`, and
`nested-demo`.

Each file below can replace `pkgs/pre-racket-test/examples/demo.rkt` in the commands above.

| Example | What it demonstrates |
| :--- | :--- |
| [Boxes and ownership](pkgs/pre-racket-test/examples/demo.rkt) | The box lifecycle, polymorphic helpers, and nested ownership |
| [Struct fields](pkgs/pre-racket-test/examples/struct-fields.rkt) | Reading and overwriting a copyable field, swapping an owned box, and freeing both boxes |
| [Finite types](pkgs/pre-racket-test/examples/finite-types.rkt) | A three-way tag-only sum and matching with explicit tags or in tag order |
| [Kernel core](pkgs/pre-racket-test/examples/kernel-core.rkt) | Explicit core forms, positional instantiation, and signed and unsigned comparisons |
| [Views and borrowing](pkgs/pre-racket-test/examples/views-and-borrowing.rkt) | Read-only traversal, returned subviews, and nested borrowing |
| [In-place reuse](pkgs/pre-racket-test/examples/in-place-reuse-and-macros.rkt) | Allocation-free list reversal, writeback elision, and a hygienic macro |
| [Niche layouts and zero-size values](pkgs/pre-racket-test/examples/niche-and-zst.rkt) | Tag elision, zero-size boxes, and logical arity |
| [TLV decoder](pkgs/pre-racket-test/examples/tlv-decoder.rkt) | Consuming and read-only decoders for valid and truncated input |
| [Scalar refinements](pkgs/pre-racket-test/examples/refine-scalar.rkt) | Erased `Refine` aliases (`Byte`, `ASCII`, `NonZero`), branch narrowing, and overflow-guarded arithmetic |
| [Vectors and TLV](pkgs/pre-racket-test/examples/vectors-and-tlv.rkt) | Fixed-capacity `Vectorof`, `for/fold`/`for/vector`, `!` updates, and zero-bounds-check TLV decoding |
| [Vector slices](pkgs/pre-racket-test/examples/vector-slices.rkt) | Zero-copy `vector-split-at`/`vector-append`, `Prov` provenance, and sibling `view` borrowing |
| [Linear pipeline](pkgs/pre-racket-test/examples/linear-pipeline.rkt) | `for/vector #:length`, `view` + `for/fold`, `named-let` + `set!`/`!`, and `for/foldr` linear draining |
| [Patterns and defines](pkgs/pre-racket-test/examples/pattern-and-defines.rkt) | `define-type`, `struct`, `⊕` sums, `match`/`match+`/`match-define`, internal `define`, `cond`, and `. rest` + `apply` |
| [Slices and ranges](pkgs/pre-racket-test/examples/slices-and-ranges.rkt) | `vector-split-at`, `vector-swap!`, `(in-vector v start stop)`, `(in-range start end)`, and `[pat init]`/`[pat seq]` |
| [List operations](pkgs/pre-racket-test/examples/list-ops.rkt) | Static heterogeneous `List` `cons`, `split-at`, `append`/`append*`, parametric `flatten`, and `c[ad]{1,4}r` on owned and `View` lists |

## Read and run the examples

Start with the three-file quickstart, then follow the same module boundary with
a linear resource. Use the setup in [Run the prototype](#run-the-prototype)
and run these commands from the repository root:

```sh
out=$(mktemp -d)
run_wasm() {
  racket "$1" > "$out/app.wat" &&
  wat2wasm "$out/app.wat" -o "$out/app.wasm" &&
  wasm-validate "$out/app.wasm" &&
  wasm-interp "$out/app.wasm" --run-all-exports
}
```

### 1. See what runs at compile time

```sh
run_wasm pkgs/pre-racket-test/examples/module-quickstart/app.rkt
# main() => i32:42
```

Read [`app.rkt`](pkgs/pre-racket-test/examples/module-quickstart/app.rkt) first. Its `for-syntax`
import lets the macro use a [Racket helper](pkgs/pre-racket-test/examples/module-quickstart/helper.rkt)
to turn `"10101"` into `21`. Its ordinary `require` brings in the PreRacket
[library's `twice`](pkgs/pre-racket-test/examples/module-quickstart/lib.rkt), which runs in Wasm.
There is one Wasm module, exporting only `main` and with no Wasm imports.
Inspect `"$out/app.wat"` to see the constant and the internal function call.

### 2. Follow a box across the same boundary

In [`tests/box101-two-file.rkt`](tests/box101-two-file.rkt), read
`box-lib-source` and `box-app-source` before the test harness. The library
takes `41` out of the box and puts `42` back into the same storage. The
entry receives the box back, takes its value, and frees the empty box.
Then read `dup-app-source`: the macro-generated program tries to pass the
original box to the library twice. PreRacket rejects the second use and
points to the box argument at the macro call.

```sh
PRE_RACKET_REQUIRE_WABT=1 raco test -l pre-racket-test/tests/box101-two-file
# 3 tests passed
```

For an optional look at the same operations without surface macros,
open [`kernel-core.rkt`](pkgs/pre-racket-test/examples/kernel-core.rkt) and trace `put`, `view`,
`take`, and `debox` in `kernel-demo`.

### 3. Compare consuming and read-only code

```sh
run_wasm pkgs/pre-racket-test/examples/module-tlv/app.rkt
```

Read [`module-tlv/app.rkt`](pkgs/pre-racket-test/examples/module-tlv/app.rkt)'s `decode-records`
and `decode-records-view` side by side. One consumes and frees each list
node; the other borrows the list and leaves freeing to the owner. Both
call the same two scalar libraries. The five exported checks each return
`1` because all three fields match:

| Input | `(status, complete records, completed payload sum)` |
| --- | --- |
| Two complete records | `(0, 2, 357)` |
| The same records, followed by a truncated record | `(1, 2, 357)` |
| Empty input | `(0, 0, 0)` |
| A tag with no following length | `(1, 0, 0)` |
| Read-only pass over the two complete records | `(0, 2, 357)` |

Status `1` means truncated input. The partial record contributes neither
a record nor any bytes to the sum. See the [example README](pkgs/pre-racket-test/examples/module-tlv/README.md)
for the roles of the two libraries.

## Core Model (v0.1.0)

Each `Word` value occupies one Wasm `i32` slot. Scalars (`i32`), built-in
booleans (`Boolean`, with literals `#f` and `#t` lowered to `0` and `1`, distinct
from `i32` and `2`, and not auto-exported as bare host scalars), handles
(`Box A` / `Boxof A` and `EBox A` / `Empty-Boxof A`), and 1-field nominal `struct` wrappers whose single
instantiated field is itself a `Word` (such as `(struct ascii ([code : i32]) #:type-name ASCII)`
or `(struct owner ([ptr : (Box i32)]) #:type-name Owner)`) are Word types;
finite sums like `2` and `Bool = (⊕ False True)` remain non-`Word`. PreRacket also
supports 0+ field stack-passable nominal `struct`s, unboxed additive zero (`0` / `Nothing`,
also written `(⊕)`), and unboxed n-ary additive sums (`(⊕ T0 T1 ... Tn-1)`),
occupying `sum(slots(Fi))`, `0`, and `1 + max_i slots(Ti)` `i32` slots on the
Wasm stack, respectively.

Types support both compact mathematical notation (`→`, `⊗`, `1`, `⊕` / `⊎`, `0`, `∀`)
and Typed Racket–aligned ASCII spellings (`->`, `Values`, `Void`, `U`, `Nothing`,
`Boxof`, `Empty-Boxof`, `All`), normalizing to the same canonical internal
representation across all tiers (including `pre-racket/kernel`):

| Typed Racket–Aligned | Mathematical / Canonical | Meaning |
| :--- | :--- | :--- |
| `(-> Arg ... Ret)` | `(→ Arg ... Ret)` | Reusable top-level function arrow (`⊸` is reserved for future one-shot linear closures) |
| `(All ([t : Word] ...) T)` | `(∀ ([t : Word] ...) T)` | Word-polymorphic type scheme |
| `(Boxof T)` | `(Box T)` | Linear initialized heap box handle |
| `(Empty-Boxof T)` | `(EBox T)` | Linear empty write-once heap box handle |
| `(Values A B ...)` | `(⊗ A B ...)` | Multi-value channel (`(Values)` ≡ `1`, `(Values T)` ≡ `T`) |
| `(U A B ...)` | `(⊕ A B ...)` / `(⊎ A B ...)` | Tagged, ordered, non-flattening disjoint union (`(U)` ≡ `0`, `(U T)` ≡ `T`; unlike Typed Racket's untagged set union `∪`) |
| `Void` | `1` | **0 return values** `(Values)` (note: unlike Racket's 1-value `(void)`) |
| `Nothing` | `0` | Uninhabited bottom type / empty sum `(⊕)` |

Terms follow Racket multi-value conventions (`values`, `let-values`, and prelude
macros `let`, `let*`, `let*-values`, `begin`, `cond`, `and`, `or`, `absurd`). All v0.1 first-order
functions and primitives use `(→ Arg ... Ret)` / `(-> Arg ... Ret)`, where multiple
inputs omit the outer `⊗` and multiple outputs use `(⊗ ...)` / `(Values ...)`. For zero inputs,
use `(→ Ret)`, `(→ 1 Ret)`, `(→ Void Ret)`, or `(→ (⊗) Ret)`. For zero outputs, use `1`, `Void`, or
`(Values)` / `(⊗)` in the result position.

Internally, every function signature normalizes to a unified **Sum of Products (SOP)**
form `(→ (⊕ (⊗ ...) ...) (⊕ (⊗ ...) ...))`:

- `0` / `Nothing` normalizes to `(⊕)` (0 arms, 0 slots),
- `1` / `Void` normalizes to `(⊕ (⊗))` (1 tagless arm, 0 slots),
- a single-arm product `(⊗ T0 ... Tn-1)` / `(Values T0 ... Tn-1)` normalizes to `(⊕ (⊗ T0 ... Tn-1))`,
- a multi-arm sum `(⊕ Arm0 Arm1 ...)` (`n ≥ 2`) wraps each arm as `(⊗ ...)` without
  flattening nested sums or exponentially distributing independent parameters (for
  example, `(→ (⊕ i32 1) i32 (⊕ i32 1))` normalizes to
  `(→ (⊕ (⊗ (⊕ i32 1) i32)) (⊕ (⊗ i32) (⊗)))`).

When an input SOP has 1 arm `(⊕ (⊗ T ...))`, `(define (f x ...) ...)` binds one
parameter per `T` (0 parameters for `(⊕ (⊗))`). When an input SOP has `n ≥ 2`
arms, `(define (f x) ...)` binds 1 parameter of type `(⊕ ...)`. Function
parameters cannot have uninhabited `zero-factor?` types (`0` / `Nothing`,
`(⊗ 0 i32)`, etc.), while `0` / `Nothing` remains valid in function return types
(e.g., `(: diverge (→ Nothing))`) and `⊕` sum arms. Calls and returns follow the
same SOP convention.

The checker stores callable signatures as `∀` schemes with explicit kinds, for example
`(∀ ([t : Word]) (→ (⊕ (⊗)) (⊕ (⊗ (EBox t)))))` for `ebox`. Nested `∀`/`All` schemes such as
`(∀ ([a : Word]) (∀ ([b : Word]) (→ a b (⊗ b a))))` automatically flatten into a single binder list
`(∀ ([a : Word] [b : Word]) ...)`. A monomorphic entry uses an empty binder list, as in
`(∀ () (→ (⊕ (⊗ i32 i32)) (⊕ (⊗ i32))))` for `i32+`.

The two compiler-owned tuple builtins are described with builtin-only dotted type-sequence
signatures inspired by Typed Racket:

- `list` : `(All (A ...) (-> A ... A (List A ... A)))`
- `list->values` : `(All (A ...) (-> (List A ... A) (Values A ... A)))`

Here `A ...` binds a static sequence of admissible single-value types (empty, heterogeneous,
multi-slot, or linear) rather than an ordinary unkinded type variable. Dotted sequence binders
are reserved for these two builtins and remain rejected in user-written `All`/`∀`/`struct`
declarations. `(List A ... A)` is always a single bindable stack tuple (`(List)` is 1 empty
tuple occupying 0 Wasm slots), whereas `(Values A ... A)` remains a top-level return channel
(`(Values)` is 0 return values, never a value type); both lower with zero heap allocation.
The adjacent compiler-owned descriptor registry (`builtin-type-descriptors`) similarly describes
`append` (`TupleEach(P) → List(Concat(P))`), `append*` (`TupleEach(P), List(TupleEach(Q)) → List(Concat(P) ++ Concat(Q))`),
`flatten` (static `Tree(A)` shape match over visible normalized `List` branches → `List(A)`, with `Tree` never a value type),
and `apply` (statically resolved eligible callee `f` with prefix pack `A` and trailing `List(B)` feeding the ordinary call judgment on `A ++ B` and forwarding its exact return channel), without reserving `*` or introducing first-class functions.

| Kind | Allowed instances | Use inside a polymorphic body |
| :--- | :--- | :--- |
| `Word` | `i32`, `Boolean`, `(Refine [x : i32] P)`, `Box`/`EBox`, `(Vectorof A f e)` / `(Slice P A f e)`, and 1-field nominal `struct`s whose single instantiated field is a `Word` (implies `slots(T) = 1` and excludes `View` borrows) | Exactly once |
| `Copy` | Copyable **Word** types (`Word(T) ∧ copyable(T)`: `i32`, `Boolean`, `(Refine [x : i32] P)`, 1-field `Copy` structs, `[t : Copy]`) | May be used more than once or dropped |
| `Type` (alias for `Word`) | Compatibility alias for `Word`; does **not** quantify over all types (excludes `0`, `1`/`Void`, `2`, `⊗`, `⊕`, multi-slot/0-field structs, and `View`) | Exactly once |

Five predicates remain strictly distinct across the type system and host boundary—slot
width (`type-slots`), `Word` membership, concrete `copyable-type?`, in-scope
`unrestricted-type?` (`Copy` or `View`), and host scalar export (`scalar-type?`):

- `Word` is defined by membership above, so `Word(T) ⇒ slots(T) = 1` (and
  `¬contains-view?(T)`) is a **one-way implication**, not an equivalence:
  inhabited 1-slot types `2` and `(⊕ 0 i32)` are excluded, and `Word` cannot be
  relaxed to arbitrary 1-slot types. Because single-inhabited sums elide their
  runtime tag based on `uninhabited-type?`, `i32`, `(⊕ 0 i32)`, and `(⊕ 0 0)`
  all have `slots = 1`, yet `(⊕ 0 0)` satisfies `uninhabited-type?` so
  `slots((⊕ (⊕ 0 0) i32)) = 1` while `slots((⊕ i32 i32)) = 2` (by contrast,
  `Box (⊕ 0 0)` satisfies `Word` because `uninhabited-type?` stops at a box
  handle). Allowing `a = (⊕ 0 0)` to instantiate
  `(: right (∀ ([a : Word]) (→ i32 (⊕ a i32))))` would cause a 2-slot polymorphic
  body to disagree with a 1-slot concrete caller ABI.
- **Zero-slot logical arities**: `0` (`Nothing`), `1` (`Void`), and 0-field nominal
  `struct`s (such as `Unit`) all occupy `0` Wasm stack slots, yet differ in
  inhabitance and logical value arity: `0` is uninhabited with **1** logical
  channel value (and disallowed in user function parameters and `Box`/`EBox`/`struct` fields), `1` / `Void` is
  inhabited with **0** logical values (`(Values)`), and a 0-field nominal `struct`
  is inhabited with **1** logical value (passed explicitly as `(unit)` and matched
  as `(unit)`).
- **Owned vs. borrowed 1-slot permissions**: `i32`, `(Box i32)`, and
  `(View (Box i32))` all occupy `1` Wasm `i32` slot, yet only `i32` and `(Box i32)`
  satisfy `Word`, only `i32` satisfies `Copy` and host export, and `(View (Box i32))`
  is in-scope `unrestricted-type?` (duplicable/droppable inside `view`) while
  non-`Word`, non-`Copy`, and `contains-view?`.
- Concrete `copyable-type?` is distinct from the Word-sized `[t : Copy]` quantifier
  and from host scalar export: `Point(i32, i32)` (2 slots), finite type `2` (1 slot),
  and `(⊕ 0 i32)` (1 slot) are concrete `copyable-type?` yet rejected by
  `∀ ([t : Copy])`; `Boolean` satisfies `Word` and `[t : Copy]` but is not
  auto-exported as a bare host `i32`.

Every polymorphic binder in `∀`/`All` and parameterized `struct` declarations
requires an explicit kind annotation (such as `[t : Word]`, `[t : Copy]`,
`[n : Nat]`, or `[p : Prov]`); bare binders are rejected. `Type` remains a
compatibility alias for `Word`. `Copy` satisfies `Word` (and `Type`),
so a function can pass a `Copy` value to `box`, `unbox`, or `swap` where the
signature permits it. Each call infers its type arguments by equality and
then checks their kinds. Inside a polymorphic body, each type parameter is a
distinct abstract type and can appear in annotations such as
`(ann (ebox) (EBox t))`. All instances share one Wasm function, including
polymorphically recursive calls.

Primitive declarations use the same compact arrow syntax as user signatures.
When the primitive table is built, `(∀ ([t : Word]) (→ (EBox t)))` expands to the
`ebox` scheme above, and plain arrows are wrapped in an empty `∀`.

| Primitive | Type | Wasm Lowering |
| :--- | :--- | :--- |
| `ebox` | `(EBox T)` (statically known layout) | Reserve an empty block of `T`'s static size (`i32.const 1` sentinel with zero allocation for 0-slot ZSTs) |
| `debox` | `(→ (EBox T) Void)` | Return an empty block to its size class (`drop` with zero memory traffic for 0-slot ZSTs) |
| `put` | `(→ (EBox T) T ... (Box T))` | Store all canonical slots of stack-passable `T` at offsets `0, 4, ...` |
| `take` | `(→ (Box T) (Values (EBox T) T))` | Load all slots of stack-passable `T`, returning `(EBox T)` and unpacked `T` |
| `swap` | `(→ (Box T) T ... (Values (Box T) T))` | Load old slots, overwrite all canonical slots with new value, return `(ptr, old ...)` |
| `peek` | `(→ (Box T) (Values (Box T) T))` (copyable `T`) | Copy a concrete `copyable-type?` payload alongside the original box handle |

Trap-free Wasm 32-bit primitives operate on the single `i32` type with explicit
sign-agnostic (`i32`), signed (`s32`), and unsigned (`u32`) prefixes; all shift
counts wrap `mod 32` and all comparisons return `Boolean`:

| Category | Primitives | Type | Wasm Lowering |
| :--- | :--- | :--- | :--- |
| **Sign-agnostic arithmetic** | `i32+`, `i32-`, `i32*` | `(→ i32 i32 i32)` | `i32.add`, `i32.sub`, `i32.mul` (32-bit wrapping) |
| **Sign-agnostic bitwise & rotate** | `i32and`, `i32or`, `i32xor`, `i32shl`, `i32rotl`, `i32rotr` | `(→ i32 i32 i32)` | `i32.and`, `i32.or`, `i32.xor`, `i32.shl`, `i32.rotl`, `i32.rotr` (`mod 32`) |
| **Sign-agnostic bit counts** | `i32clz`, `i32ctz`, `i32popcnt` | `(→ i32 i32)` | `i32.clz`, `i32.ctz`, `i32.popcnt` |
| **Sign-agnostic equality** | `i32=`, `i32!=` | `(→ i32 i32 Boolean)` | `i32.eq`, `i32.ne` |
| **Signed shift & compare** | `s32shr`; `s32<`, `s32<=`, `s32>`, `s32>=` | `(→ i32 i32 i32)`; `(→ i32 i32 Boolean)` | `i32.shr_s` (sign-extending); `i32.lt_s`, `i32.le_s`, `i32.gt_s`, `i32.ge_s` |
| **Unsigned shift & compare** | `u32shr`; `u32<`, `u32<=`, `u32>`, `u32>=` | `(→ i32 i32 i32)`; `(→ i32 i32 Boolean)` | `i32.shr_u` (zero-filling); `i32.lt_u`, `i32.le_u`, `i32.gt_u`, `i32.ge_u` |
| **Boolean negation** (`base`) | `not` | `(→ Boolean Boolean)` | `i32.eqz` (derivable from `(if b #f #t)`) |
| **Zero-value unit** (`base`) | `void` | `(→ Void)` | Zero instructions (0 Wasm stack slots, derivable from `(values)`) |

Copy-payload mutation such as `set-box` is derivable directly from `swap` (see
the examples below).

### Core Forms vs. Prelude Macros

PreRacket keeps a small core AST and defines its surface binding and sequencing forms
as hygienic `syntax-rules` prelude macros.

**Core Forms**:
- Integer literals (`i32`), boolean literals (`#f`, `#t` of type `Boolean`), lexical variables, and first-order function/primitive calls.
- `(values e ...)` returns zero or more values left to right; `(values)` produces `1` / `Void`.
- `(let-values ([(id ...) rhs]) body)` binds zero or more results of one
  expression and evaluates a single body.
- `(if test then else)` requires a `Boolean` condition (`#t` takes `then`, `#f`
  takes `else`); both branches must agree on PreRacket result types and incoming linear
  consumption (dead branches merge vacuously with live branches).
- `(ann expr type)` constrains a single-value expression to `type` (e.g.,
  `(ann (ebox) (Empty-Boxof i32))` or `(ann (variant 0 7) (⊕ i32 Void))`).
- `(view (x ...+) body ...+)` lexically freezes one or more outer bindings
  `x ...` (owned boxes, linear stack structs/sums, or existing `View`s) by
  binding identity, binds them read-only as `(View T)` inside `body`, requires
  `body`'s result type to be recursively `View`-free, and restores only linear
  `x ...` on normal exit (preserving consumption of any unrelated linear
  bindings). Nested re-`view` is idempotent (`(View (View T)) ≡ (View T)`) and
  inherits the outer borrow token `ρ` in Path A, while same-list duplicates
  `(view (x x) ...)` remain rejected.
- `(box-ref e)` unpacks a read-only `(View (Box T))` into `(View T)` via
  read-only `i32.load`s (zero `i32.store`s), dropping the `View` handle while
  preserving `T`'s nominal struct identity and stopping projection at nested `Box`
  boundaries.
- `((inst-at callee k T) arg ...)` explicitly instantiates the `k`-th remaining
  uninstantiated type parameter (0-based) of `callee` in call-head position,
  and composes by nesting `((inst-at (inst-at f 0 i32) 0 (Box i32)) x y)`.
  Works on user `∀`/`All` functions, `ebox`/`debox` (any static-layout object type),
  `put`/`take`/`swap`/`peek` (any stack-passable type; copyable for `peek`),
  and polymorphic `struct` operations (e.g. `((inst-at pair 0 i32))`).
- `(variant k expr)` constructs arm `k` (a static non-negative integer literal)
  of an unboxed sum with a single `Value` payload `expr` against a known
  expected type (from return signature, call argument, `ann`, or sibling branch;
  unannotated `variant` is rejected rather than degrading to `values`).
- `(match expr [(variant k id) body ...+] ...)` in `pre-racket/kernel` eliminates
  an unboxed sum via Wasm `br_table` (`n ≥ 2`), a tagless 1-arm wrapper (`n = 1`),
  or additive zero `0`/`Nothing` with 0 branches (`unreachable`). Clauses targeting
  uninhabited `0` arms are rejected statically; omitted `0` arms route directly
  to `unreachable` in `br_table`, enabling sparse custom tag layouts such as
  `(⊕ Nothing 0 i32 0 0 (Box i32))` without dummy bindings.

**Prelude Forms & Macros** (`pre-racket/base` and `pre-racket`):
- `(tag n)` constructs finite-arm unit `(variant n (list))`, and `[(tag n) body ...]`
  matches `(variant n (list))` in `match`.
- `(match expr [pat body ...+] ...)` compiles single-value nested patterns (`_`, `id`,
  integer/boolean literals, `(variant k pat)`, `(tag k)`, `(list pat ... [. rest])`,
  and `(ctor pat ...)`) down to kernel eliminators (`let-values`, `list->values`,
  `<ctor>->values`, flat `match`, `if`).
- `(match+ expr [pat body ...+] ...)` matches `expr`'s inhabited (non-`0`) `⊕` arms
  in order (skipping `0` arms; 0 clauses on `0` = `absurd`), delegating to `match`.
- `(match* (e ...) [(pat ...) body ...+] ...)` and
  `(define/match (name arg ...) [(pat ...) body ...+] ...)` provide Racket-style
  multi-scrutinee and definition-head pattern matching (with `define/match` header
  parameters restricted to plain identifiers).
- `(match/values expr [(pat ...) body ...+] ...)` packs the return channel via
  `let-values` and forwards to `match` (supporting `. rest`).
- `(begin e ...+)` desugars via `(let-values ([_ e1]) (begin e2 ...))`, allowing any
  `Copy` value or channel to be discarded while rejecting dropped linear bindings.
- `(let-values ([(id ... [. rest]) rhs] ...) body ...+)` and `let*-values` pack
  trailing return-channel values into a static `(List Tk ... Tn)`.
- `(define (f p0 ... pk-1 . rest) ...)` binds its fixed prefix against the first
  `k` logical inputs of the declared `→` signature (`T0 ... Tn-1`, `k <= n`) and
  binds `rest` to one static `(List Tk ... Tn-1)` (including `(List)` when
  `k = n`). The declared `→` input channel is the sole source of call arity and
  types (`. rest` does not make arity variable, and a declared `(List ...)`
  input is always one value, never implicitly spliced). `(apply f arg ... xs)`
  explicitly splices its single trailing `xs : (List ...)` onto the declared
  input channel with zero runtime overhead. `define` in `base` also supports
  irrefutable parameter destructuring (such as `(define (f (point x y) (list a b) . rest) ...)`).
- **Static heterogeneous `List` operations** (`base`/`main` only; type-directed front-end elaboration onto kernel `let-values` / `list->values` / `list` with zero runtime overhead; see `pkgs/pre-racket-test/examples/list-ops.rkt`):
  - `(cons x xs)`: prepends `x : A` onto `xs : (List T1 ... Tn)` → `(List A T1 ... Tn)` (left-to-right, purely linear).
  - `(split-at xs k)`: splits `xs : (List T1 ... Tn)` or `(View (List T1 ... Tn))` at compile-time integer constant `0 <= k <= n` into `(Values (List T1 ... Tk) (List Tk+1 ... Tn))` (or the corresponding `(View ...)` pair).
  - `(append xs ...)` and `(append* xs ... xss)`: concatenate 0+ owned `List`s left-to-right (`append*` requires at least 1 argument and flattens one level of its trailing `List` of `List`s).
  - `(flatten x)`: recursively flattens nested `List`s left-to-right without recursing into `struct`, `Box`, `⊕`, `Slice`, or uninstantiated type variables `a` (preserving parametricity).
  - `c[ad]{1,4}r` (`car`, `cdr`, `caar`, `cadr`, ..., `cddddr`): all 30 standard 1-to-4-step accessors composing right-to-left. On owned `List`s, every discarded element at each step must be `Copy` (otherwise rejected with a linearity error suggesting `match` or `split-at`); on `(View (List ...))`, unconditionally allowed since every projected element is unrestricted.
- **Sequential internal definitions** (`define`, `define-values`, and `match-define` in
  `base`/`main`; `define` and `define-values` in `kernel`): any sequential expression
  body (`define`, `let`/`let*`/`let*-values`, `match`/`match+`/`match*`/`match/values`
  arms, `view`, `cond` clauses, `begin`) supports `let*`-style local definitions
  `(define id rhs)`, `(define id : T rhs)` / `(: id T) (define id rhs)` (`base`/`main`, desugaring to `(define id (ann rhs T))`), `(define-values formals [: T] rhs)` (including `. rest`; `: T` in `base`/`main` desugars to `(ann rhs T)`), and
  `(match-define pat rhs)` (exhaustive over `rhs`'s type). Each `rhs` evaluates in the
  prior scope, duplicate definition names within the same body block are statically
  rejected, bodies cannot end with a definition, and local function definitions
  `(define (f ...) ...)` are rejected.
- `(let ([id [: T] rhs]) body ...+)` is single-value sugar for `(let-values ([(id) rhs]) (begin body ...+))` (with optional `: T` desugaring to `(ann rhs T)`).
- **Local `Nat`-polymorphic tail loops** (`named-let` in `kernel`/`base`/`main`, and Typed Racket style named `let` in `base`/`main`):
  - `(named-let name ([n : Nat] ...) ([x : T init] ...) : ReturnType body ...+)`
  - `(let name : ReturnType ([x : T init] ...) body ...+)` and `(let name #:forall ([n : Nat] ...) : ReturnType ([x : T init] ...) body ...+)`
  - Evaluates `init ...` once left-to-right, enforces strict tail-position self-calls `(name arg ...)` (rejecting non-tail calls, cross-`view`/cross-loop calls, and implicit capture of outer owned linear bindings), and lowers directly to Wasm `(block $exit (loop $loop ... (br $loop)))` with $O(1)$ stack space under both `#:opt? #f` and `#:opt? #t`.
- **Structured iteration (`for/fold`, `for/foldr`, `for/vector`)** (`base`/`main` only; type-directed elaboration onto `named-let` for $O(1)$ stack space):
  - `(for/fold ([acc-pat init] ...) [#:length len] ([seq-pat seq] ...+) body ...+)` and `(for/foldr ...)`: support `[acc-id : T init]` type annotations (desugaring to `(ann init T)`), irrefutable `match` patterns in both accumulator and sequence clauses, parallel accumulator updates, sequential internal definitions, `set!`, and `!` inside `body ...+`.
  - `(for/vector [#:length cap] ([seq-pat seq] ...+) body ...+)`: requires a compile-time non-negative integer constant capacity (from `#:length` or a constant-length sequence) and builds a `(Vectorof ElemType cap 0)` (supporting linear elements such as `Box`).
  - Sequences (all outer expressions and `#:length` evaluated once left-to-right, with static lockstep length equality across parallel sequences):
    - `(in-range n)`, `(in-range start end)`, and `(in-range start end step)` (constant non-zero `step` with overflow-free bounds proof), refining loop indices in `Γ`.
    - Read-only `(View (Slice p A n e))` via `[pat vec]`, `(in-vector vec)`, or sub-range `(in-vector vec start stop)` (requiring provable `0 <= start <= stop <= n`).
    - Owned `(Slice p A n e)` in **`for/foldr` only**: pops elements right-to-left via `vector-pop`, transfers linear element ownership `A` to `pat`, and returns `(Values empty-v1 ... empty-vk acc ...)` with each `empty-vi : (Slice p_i A_i 0 (+ n e_i))` (rejected in `for/fold` and `for/vector`).
- **Unified `set!` & compile-time typestate-rebinding `!` primitives**:
  - `(set! id rhs)` (`kernel`/`base`/`main`): evaluates `rhs` once left-to-right, verifies in post-RHS state that local lexical variable `id` is `Copy` or already `consumed` (never overwriting a live linear handle), rebinds `id` to a fresh SSA value version with `rhs`'s type/refinement, and returns `Void`. Prior snapshots and relational/boolean facts remain tied to the previous version. Rejects top-level names, `named-let` loop names, `_`, frozen `view` owners, and outer bindings captured across a `named-let` boundary; prevents `View` or split-slice provenance escape via post-`Γ` exit scans; and joins mutated binder states across `if`/`match`/`match+` branches.
  - **10 `!` container primitives** (`base`/`main` only; first argument must be a local lexical variable identifier acquired before evaluating remaining arguments):
    - Box: `(put! eb val)` (`EBox A → Box A`, returns `Void`), `(take! b)` (`Box A → EBox A`, returns `A`), `(swap! b val)` (`Box A → Box A`, returns old `A`), `(box-set! b val)` (`Copy`-element specialization of `swap!`, returns `Void` with zero dead loads), `(debox! eb)` (consumes `EBox A`, returns `Void`).
    - Vector / Slice: `(vector-push! vec idx val)` (`Slice p A f (+ e 1) → Slice p A (+ f 1) e`, returns `Void`), `(vector-pop! vec len)` (`Slice p A (+ f 1) e → Slice p A f (+ e 1)`, returns `A`), `(vector-swap! vec idx val)` (`Slice p A f e → Slice p A f e`, returns old `A`), `(vector-set! vec idx val)` (`Copy`-element specialization of `vector-swap!`, returns `Void` with zero dead loads), `(drop-empty-vector! vec)` (consumes empty `Root` vector, returns `Void`).
    - Multi-value `set!-values` (`base`/`main` only): `(set!-values (id ...) expr)` evaluates `expr` once with exact arity checking, requires distinct local lexical targets that are `Copy` or already `consumed` in post-RHS state, rebinds each target to a fresh SSA version, and returns `Void` (primarily intended for simultaneous multi-value local state updates and library/macro authors).
    - Generated struct `!` ops (`base`/`main` only): for each `(struct ctor ([field : T] ...))`, `(<ctor>-put! eb f1 ...)` (`EBox S → Box S`, returns `Void`), `(<ctor>-take! b)` (`Box S → EBox S`, returns `(Values f1 ...)`, single `f1`, or `Void`), `(<ctor>-swap-<field>! b val)` (`Box S → Box S`, returns old field), and `(set-<ctor>-<field>! b val)` (`Copy` fields only, direct field-offset store with zero dead loads, returns `Void`).
    - **`!` naming & semantics rule**: Unmarked linear operations (`put`, `take`, `debox`, `drop-empty-vector`, `<ctor>-put`, `<ctor>-set-<field>`, etc.) are pure expression-level linear morphisms that accept arbitrary expressions without rebinding lexical variables—under exclusive linear ownership, even `debox` and `drop-empty-vector` have no observable aliasing side effects. `!`-suffixed forms perform compile-time **lexical typestate rebinding** and require their first argument to be a local lexical variable identifier (acquired before remaining arguments are evaluated). For structs, `set-<ctor>-<field>!` intentionally follows Racket's `#:mutable` struct mutator convention (e.g., `set-point-x!`), whereas PreRacket-specific linear heap operations append `!` to the pure form (`<ctor>-put!`, `<ctor>-take!`, `<ctor>-swap-<field>!`).
- `(let* ([id [: T] rhs] ...) body ...+)` and `(let*-values ([formals [: T] rhs] ...) body ...+)` are sequential binding sugar with an
  implicit `begin` body (allowing mixed annotated `[... : T rhs]` and unannotated `[... rhs]` clauses).
- `(cond [test body ...+] ... [else body ...+])` is total multi-way branching
  over `Boolean` tests with an implicit `begin` per clause and a mandatory final
  `else` clause.
- `(and e ...)` and `(or e ...)` provide short-circuiting conjunction and
  disjunction over `Boolean` (`(and)` → `#t`, `(or)` → `#f`, single-operand
  `(and e)` / `(or e)` checks `(ann e Boolean)` with zero runtime overhead;
  short-circuiting respects branch linearity).
- `(absurd e)` expands to `(match e)`, eliminating a value of type `0` / `Nothing`.
- **Fused boxed-sum matching**: `(let-values ([(eb v) (take expr)]) (match v ...))`
  (and `(match (box-ref expr) ...)` on `View (Box (⊕ ...))`) automatically lower in
  `private/lower.rkt` to fused tag-first `br_table` dispatch that loads only the tag at
  offset `0` and the active arm's payload slots before the arm body runs. Users who prefer
  shorthand can define a 2-line hygienic `define-syntax-rule` expanding to `let-values` +
  `take` + `match` and receive the exact same fused lowering.
- `(match-let* ([pat rhs] ...) body ...+)` and `(match-let*-values ([(pat ...) rhs] ...) body ...+)`
  sequentially bind irrefutable patterns via `match` / `match/values` with an implicit
  `begin` body—for example,
  `(match-let*-values ([(eb (point x y)) (take p)]) (debox eb) (i32+ x y))`.

Function arguments and `values` components evaluate left to right. Arithmetic
wraps at 32 bits, shift counts wrap `mod 32`, and signedness is explicit on
`s32*` vs `u32*` primitives. Multi-expression `define`, `match`,
`match/values`, and `match` bodies desugar like `begin`.

### Scalar Refinement Types (`Refine`)

PreRacket supports erased scalar refinement types `(Refine [x : i32] P)` in `pre-racket/kernel` (re-exported via `base` and `main`), where `x` is decoded as a **signed 32-bit integer** (`s32`, in `[-2147483648, 2147483647]`):

- **Predicate grammar**: exact integer literals, `x`, immutable in-scope `i32`/`Refine` local variables (in `ann`), `+`, `-`, constant-factor `*`, comparisons (`=`, `!=`, `<`, `<=`, `>`, `>=`), and boolean connectives (`and`, `or`, `not`, `#t`, `#f`).
- **Erased representation & ABI red line**: `(Refine [x : i32] P)` erases to a 1-Word `Copy` `i32` (`(View (Refine ...)) ≡ (Refine ...)`), with zero runtime overhead in Path C and Path A. `uninhabited-type?` and `zero-factor?` always return `#f` for `Refine` so an unsatisfiable predicate like `(Refine [x : i32] #f)` never alters Wasm layout or triggers niche tag elision in `(⊕ (Refine [x : i32] #f) i32)`. Like `Boolean`, `Refine` is not auto-exported at the host scalar boundary (`scalar-export-scheme? = #f`).
- **Sound 3-valued solver (`private/refine.rkt`)**: checks obligations using intervals, difference constraints (`x - y <= c`), and known-equality substitution, returning `'proved`, `'refuted`, or `'unknown`. Only `'proved` passes statically; both `'refuted` and `'unknown` are rejected with distinct diagnostics.
- **Subtyping, branch narrowing, & overflow-guarded arithmetic**: forgetting `Refine → i32` is free; strengthening discharges `Γ ⊢ P[x := v]` across arguments, returns, `ann`, `variant`, `put`/`swap`, and nominal `struct` constructors. `if` (and `cond`/`and`/`or`/`not`) narrows `Γ` from signed comparisons (`s32<`, `s32<=`, `s32>`, `s32>=`, `i32=`, `i32!=`, never `u32*`). Arithmetic (`i32+`, `i32-`, constant-factor `i32*`) records mathematical equality in `Γ` **only** when non-overflow within `[-2147483648, 2147483647]` is `'proved`.

```racket
(define-type ASCII (Refine [c : i32] (and (>= c 0) (< c 128))))

(: to-lower (-> ASCII ASCII))
(define (to-lower c)
  (if (and (s32>= c 65) (s32<= c 90))
      (i32+ c 32)
      c))
```

### Fixed-Capacity Headerless Vectors & Linear Slices (`Nat`, `Prov`, `Vectorof`, `Slice`)

PreRacket provides erased compile-time non-negative integer indices (`Nat`), erased provenance tokens (`Prov`), and fixed-capacity, headerless linear slices `(Slice P A filled empty)` in `pre-racket/kernel` (re-exported via `base` and `main`). `(Vectorof A filled empty)` is an alias for `(Slice Root A filled empty)`, and `(Empty-Vectorof A cap)` ≡ `(Vectorof A 0 cap)`:

- **`Nat` index sort**: `[n : Nat]` in `∀`/`All` and `define-type` is strictly distinct from `Word`/`Copy`/`Type` kinds and finite value types. `Nat` index expressions permit exact non-negative integers, `[n : Nat]` variables, and `+` (subtraction `-` and negative literals are rejected in `Nat` positions). In `private/refine.rkt`, `'nat` variables are bounded `[0, +∞)` (unbounded above), distinct from `'s32` variables (`[-2147483648, 2147483647]`). Every live `(Slice P A f e)` contributes `f + e <= 2147483647` locally to `Γ`.
- **`Prov` provenance sort**: `[p : Prov]` in `∀`/`All` and `define-type` (plus the public constant `Root`) tracks slice ancestry with zero runtime bits. Splitting a `(Slice P A f e)` inside a `let-values` (or `let*-values` / `match-let*-values`) binding opens a fresh, unforgeable rigid split identity `κ` yielding `(Left κ P)` and `(Right κ P)` child slices that cannot escape their lexical scope.
- **8 kernel primitives**:
  - `empty-vector` : `(→ (Empty-Vectorof A cap))` (contextually typed; `cap` must be a compile-time constant with `cap * stride(A) <= 65532` for `stride(A) > 0`, or `cap <= 2147483647` for ZST elements)
  - `drop-empty-vector` : `(→ (Empty-Vectorof A cap) Void)` (strictly requires `P = Root` and `f = 0`; child slices cannot be freed directly)
  - `vector-push` : `(∀ ([p : Prov] [f : Nat] [e : Nat]) (→ (Slice p A f (+ e 1)) (Refine [k : i32] (= k f)) A (Slice p A (+ f 1) e)))`
  - `vector-pop` : `(∀ ([p : Prov] [f : Nat] [e : Nat]) (→ (Slice p A (+ f 1) e) (Refine [k : i32] (= k (+ f 1))) (Values (Slice p A f (+ e 1)) A)))`
  - `vector-swap` : `(∀ ([p : Prov] [f : Nat] [e : Nat]) (→ (Slice p A f e) (Refine [i : i32] (and (>= i 0) (< i f))) A (Values (Slice p A f e) A)))`
  - `vector-ref` : `(∀ ([p : Prov] [f : Nat] [e : Nat]) (→ (View (Slice p A f e)) (Refine [i : i32] (and (>= i 0) (< i f))) (View A)))`
  - `vector-split-at` : splits a `(Slice P A f e)` at refined index `m` (`0 <= M <= f` prefix split or `f <= M <= f + e` suffix split) into disjoint `(Slice (Left κ P) ...)` and `(Slice (Right κ P) ...)` handles
  - `vector-append` : rejoins matching `(Slice (Left κ P) A fL eL)` and `(Slice (Right κ P) A fR eR)` back into `(Slice P A (+ fL fR) (+ eL eR))` when `Γ ⊢ (or (= eL 0) (= fR 0))`
- **Zero-header, zero-copy Wasm layout**: lowers to a contiguous `cap * stride(A)`-byte allocation with zero header words, zero runtime bounds checks, constant-folded offsets for literal indices, zero `i32.store` instructions on `vector-ref`, zero loads/stores/allocations for `vector-split-at` (`left = v`, `right = v + m * stride`) and `vector-append` (drops `right`, returns `left`), and zero allocator calls/memory traffic for ZST or `cap = 0` vectors. See `pkgs/pre-racket-test/examples/vectors-and-tlv.rkt` and `pkgs/pre-racket-test/examples/vector-slices.rkt`.

### Read-Only Borrowing (`View`, `view`, `box-ref`)

PreRacket provides second-class read-only views with 3 kernel names—`(View T)`,
`(view (x ...+) body ...+)`, and `(box-ref e)`—enabling zero-store recursive
traversals without lifetime annotations:

- **Modal projection**: `(View T) ≡ T` for concrete `Copy` types (`i32`,
  `Boolean`, `Void`, `0`, finite types, `a : Copy`, and copyable structs/sums/products);
  `(View (View T)) ≡ (View T)`; `(View (Box U))` stops at the `Box` boundary (1-Word
  `i32` slot); `(View (EBox U))` is an opaque ignorable view; `(View S)` preserves
  nominal struct identity and projects fields on `match` / `<ctor>->values`;
  `(View a)` for non-`Copy` `a : Word` stays opaque `(View a)`.
- **Discipline & escape prevention**: `View` values are freely duplicable and
  droppable within scope and may be passed to and returned from internal functions
  (e.g., `get-tail : (→ (View (Listof i32)) (View (Listof i32)))`), but cannot
  instantiate `Word`/`Copy` (or alias `Type`) quantifiers, cannot be written into owned
  `Box`/`EBox`/`struct` containers, cannot cross host exports, and cannot escape
  a `(view ...)` exit boundary.
- **Struct field projection (`<ctor>-<field>-ref`)**: in `pre-racket/base` and
  `pre-racket`, every field of `(struct ctor ([field : T] ...))` (both `Copy` and
  linear) automatically gets `<ctor>-<field>-ref : (∀ <binders> (→ (View (Box S)) (View T)))`,
  symmetric with `box-ref` and `vector-ref`. `Copy` fields normalize directly to `T`
  while linear fields return `(View T)` for zero-copy chained borrowing (e.g.
  `(view (p) (box-ref (pair-second-ref p)))`), emitting only targeted `i32.load`s
  for that field's slots (and zero loads for ZST fields).
- **Lowering & Path A**: `view` is zero-cost in Wasm and `box-ref` /
  `<ctor>-<field>-ref` emit only read-only `i32.load`s (zero `i32.store`s); Path A
  independently tracks a fresh per-`view` borrow token `ρ` and verifies cell state
  and generation without advancing generation.

```racket
(: sum-list (→ (View (Listof i32)) i32))
(define (sum-list xs)
  (match (box-ref xs)
    [(nil)      0]
    [(cons h t) (i32+ h (sum-list t))]))

;; Inside caller:
(define-values (s1 s2) (view (xs) (values (sum-list xs) (sum-list xs))))
(define s3 (free-list xs))
(values s1 s2 s3)
```

### Unboxed Disjoint Unions (`⊕` / `⊎` / `U`) and Additive Zero (`0` / `Nothing`)

- `0` (also written `Nothing` or `(⊕)`) is the uninhabited additive zero (0 Wasm slots, no
  constructor, distinct from `1` / `Void` / `(values)`). Eliminating `e : 0` via
  `(match e)` or `(absurd e)` evaluates `e` once and emits `unreachable`,
  marking the continuation `Dead` so remaining outer linear bindings are
  vacuously satisfied on that path. `0` / `Nothing` (and any `zero-factor?` type
  such as `(⊗ 0 i32)`) is valid in function return types and `⊕` sum arms, and
  disallowed in user function parameter positions (alongside `Box`/`EBox`/`struct` fields).
- `(⊕ T)` (also written `(⊎ T)` or `(U T)`) preserves its 1-arm sum wrapper rather than collapsing to `T` (mixing `(⊕ T)` and `T` is a type error; construct with `(variant 0 e)` and eliminate with `match`). The backend still applies the single-inhabited-arm optimization, so `(⊕ T)` occupies 0 tag slots (the same Wasm layout as `T`).
- Unlike Typed Racket's untagged set union `∪`, `(U A B ...)` is a **tagged disjoint union** (`⊕` / `⊎`): `(U i32 i32)` has two distinct arms (tags `0` and `1`), `(U A B)` is distinct from `(U B A)`, and `(U (List) (List))` normalizes to `2`.
- `(⊕ T0 T1 ... Tn-1)` (`n ≥ 1`) is **non-flattening** (nested sums like
  `(⊕ (⊕ A B) C)` preserve distinct outer and inner tags) and never drops or
  reorders `0` arms—so `0` / `Nothing` acts as uninhabited tag padding for sparse custom tag
  layouts (e.g., `(define-type Sparse (⊕ 0 0 i32 0 0 (Box i32)))` places `i32`
  at tag `2` and `Box i32` at tag `5`, while `match` and `match+`
  omit the `0` arms). Each arm `Ti` may be `1`, a `Word`, a `List`/`⊗` tuple, `0`, or a
  nested `⊕`. On Wasm, when at least two arms are inhabited it occupies `1 + max_i slots(Ti)` `i32` slots: tag
  followed by active payload slots and zero padding.
- **Finite type literals (`Fin n`)**: An exact nonnegative integer `n` in type
  position is the canonical form of the `n`-way sum of `(List)`s (`0 = (⊕)` is the empty sum,
  `1 = (⊕ (List))` is the 0-slot unit sum, and `(⊕ (List) ... (List))` with `n` arms normalizes to the integer `n`
  directly in $O(1)$ space rather than expanding). For `n ≥ 2`, it occupies 1
  `i32` tag slot and 0 payload slots. Usable in signatures, `define-type`, `ann`,
  `inst-at`, and `Box`/`EBox` payloads; construct with `(tag k)` (or `(variant k (list))`) and
  eliminate with `match`.

```racket
#lang pre-racket/base

;; Zero-field nominal structs + unboxed sum (distinct from built-in Boolean)
(struct off () #:type-name Off)
(struct on () #:type-name On)
(define-type Switch (U Off On))

(: switch->i32 (-> Switch i32))
(define (switch->i32 s)
  (match s
    [(off) 0]
    [(on)  1]))

(struct nil () #:type-name Nil)
(struct ([a : Word]) cons ([head : a] [tail : (Listof a)]) #:type-name Cons)
(define-type (Listof a) (Boxof (U Nil (Cons a))))

(: rev-onto (All ([a : Word]) (-> (Listof a) (Listof a) (Listof a))))
(define (rev-onto xs acc)
  (let-values ([(eb v) (take xs)])
    (match v
      [(nil)      (debox eb) acc]
      [(cons h t) (rev-onto t (put eb (variant 1 (cons h acc))))])))
```

### Parameterized Type Aliases (`define-type`)

Top-level `define-type` declarations introduce transparent nullary or
parameterized type aliases usable anywhere a type appears (`:`, `ann`,
`inst-at`, `Box`/`EBox`, `⊗`, `⊕`, and `struct` fields):

- Nullary: `(define-type Int i32)`
- Parameterized: `(struct false () #:type-name False)` with `(define-type (Option a) (U a False))`
- Aliases may reference each other in any order and mutually reference nominal
  `struct` types (e.g., `(define-type (Listof a) (Boxof (U Nil (Cons a))))`
  with `(struct ([a : Word]) cons ([head : a] [tail : (Listof a)]) #:type-name Cons)`), while direct or
  indirect alias-only cycles are rejected.

### Hygienic Macros (`define-syntax` / `define-syntax-rule` / `syntax-rules` / `syntax-parse`)

Modules in `#lang pre-racket/base` and `#lang pre-racket` can define top-level hygienic macros with
`(define-syntax name transformer-expr)`, `(define-syntax (name stx) body ...)`, or the shorthand
`(define-syntax-rule (name pat ...) template)`, reusing Racket's compile-time
phase-1 expander (`racket/base` and `syntax/parse`, including `syntax-rules`,
`...`, and `_`, are available at phase 1; `#lang pre-racket/kernel` rejects
macro definitions):

- Top-level macros may reference each other in any order (forward and mutual
  references are supported across `define-syntax` and `define-syntax-rule`).
- Macro-introduced binders are hygienically α-renamed so they never capture
  caller variables or collide across repeated invocations; free identifiers in a
  template cannot capture caller locals, and host Racket runtime bindings are
  rejected if leaked into PreRacket phase-0 code.
- Expansion skips type positions (`:`, `ann` and `inst-at` types, `define-type`,
  and `struct` declarations) and preserves source locations so syntax, type, and
  linearity errors point to the offending macro argument or the invoking macro
  call site (with straight-line linear double-consumption attaching the first
  use as related evidence).
- **Build-time trust boundary:** Procedural macro transformers execute real
  Racket code at compile time (just like Racket's own macro system) and are not
  sandboxed; compiled WebAssembly output has zero Racket runtime dependency.

```racket
#lang pre-racket

(define-syntax-rule (update-box b val-var expr)
  (let*-values ([(eb val-var) (take b)])
    (put eb expr)))

(: inc-twice (-> (Boxof i32) (Boxof i32)))
(define (inc-twice b)
  (define b1 (update-box b v (i32+ v 1)))
  (update-box b1 v (i32+ v 1)))
```

#### Compile-time Racket helpers (`require (for-syntax ...)`)

Top-level `syntax-parse` transformers in `#lang pre-racket/base` and `#lang pre-racket`
can import ordinary Racket helper modules at phase 1 with `(require (for-syntax ...))`.
See the standalone two-file example in [`pkgs/pre-racket-test/examples/for-syntax-helper/`](pkgs/pre-racket-test/examples/for-syntax-helper/)
(kept outside `pkgs/pre-racket-test/examples/*.rkt` so it does not affect the auto-generated `pkgs/pre-racket-test/examples/wat/*.wat`
snapshots):

- [`pkgs/pre-racket-test/examples/for-syntax-helper/helper.rkt`](pkgs/pre-racket-test/examples/for-syntax-helper/helper.rkt) (`#lang racket/base`)
  exports `pack-flags`, a host Racket function that folds bit indices into an integer mask at
  compile time (phase 1).
- [`pkgs/pre-racket-test/examples/for-syntax-helper/program.rkt`](pkgs/pre-racket-test/examples/for-syntax-helper/program.rkt) (`#lang pre-racket/base`)
  imports it with `(require (for-syntax "helper.rkt"))`, calls `pack-flags` inside a
  `syntax-parse` macro (`add-flags`), and splices the resulting integer literal into
  PreRacket `(i32+ x 37)` code.

Only the expanded PreRacket code compiles to Wasm: phase-0 imports such as
`(require "helper.rkt")` and runtime references to host Racket bindings like
`(pack-flags ...)` are rejected at compile time. As with inline procedural macros,
imported `for-syntax` helpers execute trusted host Racket code during compilation,
while the compiled Wasm module remains completely independent of Racket.

With the repository linked (see [Run the prototype](#run-the-prototype)), `cd`
into `pkgs/pre-racket-test/examples/for-syntax-helper` from the repository root (or skip `cd` if you
copied `helper.rkt` and `program.rkt` into a fresh directory) and run:

```sh
cd pkgs/pre-racket-test/examples/for-syntax-helper   # skip if already in a fresh directory containing both files
racket program.rkt > /tmp/for-syntax-helper.wat
wat2wasm /tmp/for-syntax-helper.wat -o /tmp/for-syntax-helper.wasm
wasm-validate /tmp/for-syntax-helper.wasm
wasm-interp /tmp/for-syntax-helper.wasm --run-all-exports
# Expected: demo() => i32:137
wasm-objdump -h /tmp/for-syntax-helper.wasm
# Expected sections: Type, Function, Export, Code (no Import section)
```

#### One PreRacket library and one Racket helper

The [three-file quickstart](pkgs/pre-racket-test/examples/module-quickstart/) shows one entry
file and one directly required PreRacket library, compiled into one Wasm
module. An entry can directly require several relative PreRacket libraries,
either in one `require` or in separate `require` forms. Each library keeps its
private definitions separate. If two libraries provide the same name,
the later import reports a conflict. Repeating a normalized library path
also reports an error. Libraries cannot in turn require other PreRacket
libraries at runtime; compile-time Racket helpers are still supported.

In [`app.rkt`](pkgs/pre-racket-test/examples/module-quickstart/app.rkt), the two imports do different jobs:

- **Compile time:** `(require (for-syntax "helper.rkt"))` lets the macro use
  [ordinary Racket](pkgs/pre-racket-test/examples/module-quickstart/helper.rkt) to parse `"10101"`
  as binary. The macro expands `(double-bits "10101")` to `(twice 21)`.
- **Runtime:** `(require "lib.rkt")` makes the PreRacket function
  [`twice`](pkgs/pre-racket-test/examples/module-quickstart/lib.rkt) available through the library’s
  `(provide twice)`. Wasm calls it internally. Only the entry file’s `main`
  is exported. No Racket runtime is needed.

The entry file can declare and use its own `struct` types. Those types stay
private: they cannot appear in cross-file signatures or Wasm exports. The
directly required PreRacket libraries still cannot declare nominal structs.

With this checkout linked (see [Run the prototype](#run-the-prototype)) and
WABT on `PATH`, run from the repository root:

```sh
out=$(mktemp -d)
racket pkgs/pre-racket-test/examples/module-quickstart/app.rkt > "$out/app.wat"
wat2wasm "$out/app.wat" -o "$out/app.wasm"
wasm-validate "$out/app.wasm"
wasm-interp "$out/app.wasm" --run-all-exports
# Expected: main() => i32:42
wasm-objdump -x "$out/app.wasm"
# Expected: Export[1] with only "main", no Import section
```

The [TLV decoder](pkgs/pre-racket-test/examples/module-tlv/) uses two direct libraries: one tracks
each payload byte, and the other adds completed payloads to the total. The
entry keeps the recursive structs and owns the byte list. All five checks
run in one Wasm module.

### Stack representation and heap layout

Top-level `struct` declarations define stack-passable nominal product types
with **0 or more fields**. The type name defaults to the constructor name and
can be overridden with `#:type-name`. Write a monomorphic type as `Point` (or
0-field `Nil`, `False`, `True`) and a polymorphic instance as `(Pair i32 (Box i32))`.
Structure parameters use the same kind binders as `∀`/`All`. Each field must be a
single-value inhabited stack-passable type (`Word`, nested nominal `struct`,
`⊕`, finite type `n ≥ 2`, or `Box`/`EBox` handle; wrap 0-slot or multi-slot
payloads in a nominal `struct` such as `Nil` or `Point` rather than using
bare `1` or `⊗` fields). Pure-inline cycles across `struct` fields, `define-type`
aliases, `⊗`, and `⊕` arms are rejected, while boxed recursion such as
`(define-type (Listof a) (Box (⊕ Nil (Cons a))))` is allowed.

A nominal `struct` is always 1 logical PreRacket value with inline stack width
`type-slots(S) = sum(type-slots(Fi))` (0 Wasm slots for 0-field `Nil`, `False`,
`True`), copyable iff every instantiated field is copyable, and distinct from
structural `1` or other nominal structs (so `(define-type Bool (⊕ False True))`
occupies 1 tag slot and does not fold to `2`). Heap allocation uses `4 * type-slots(S)` bytes with field byte offsets computed
by prefix sums of preceding field slot widths. Zero-slot structs (`Nil`, `False`,
`True`, or structs whose fields all have 0 slots) are **zero-allocation ZSTs**:
`ebox` emits `(i32.const 1)` and `debox` emits `(drop)` with zero heap traffic
and unlimited live handles.
A 1-field `struct` whose single instantiated field is `Word` inherits `Word`
(e.g., `ASCII(i32)` is `Word` + `Copy`, still requiring `ascii->values` for `i32+`
and not auto-exported as a scalar `i32`; `Owner(Box i32)` is `Word` + strictly
linear). Multi-field structs like `Point(i32, i32)` are stack-passable and
copyable, but non-`Word`.

Each constructor `s` generates these operations for its declared type `S`:

| Operation | Effect |
| :--- | :--- |
| `s` | Construct a stack value of type `S` from its fields (zero heap allocation) |
| `s->values` | Unpack a stack value of type `S` into `(Values F0 ... Fn-1)` (or `Void` for 0 fields) |
| `s-put` | Consume `EBox S` and the fields, then return `Box S` |
| `s-take` | Consume `Box S` and return `EBox S` followed by all fields |
| `s-field-ref` | Borrow `(View (Box S))` and project field as `(View T)` (`T` for `Copy` fields, `(View T)` for linear fields; zero-store targeted `i32.load`s) |
| `s-swap-field` | Consume the box and a replacement value, then return the box and the old field |
| `s-field` | Return the box and a copy of the field |
| `s-set-field` | Overwrite the field and return the box |

Read and overwrite operations are available for concrete copyable fields (such
as `i32`, `Boolean`, `Nil`, `Point`, `Bool`) and type parameter fields (requiring `Copy` on
that parameter). Concrete linear fields support swaps and whole-block moves.
Calls evaluate arguments left to right before writing, including 0-slot
side-effecting expressions.

`ebox` and `debox` accept any valid heap object with a statically known layout:
Word types, `1` / `Void`, `(⊗ ...)` / `(Values ...)` tuples, `(⊕ ...)` sums (`4 * type-slots(T)`
bytes: tag at offset `0` and canonical zero-padded payload slots at `4, 8, ...` when multiple
arms are inhabited, or tag-elided payload-only slots when exactly one arm is inhabited),
and nominal structures. Zero-slot payloads (`1` / `Void`, 0-slot nominal
`struct`s such as `Nil`/`False`/`True`, 0-slot products, and single-inhabited 0-slot sums
such as `(⊕ 0 (List))` or `(⊕ 0 Unit)`) have a zero-byte heap payload and require **zero heap
allocation and zero memory traffic**: in Path C, `ebox` emits the 1-Word
sentinel `(i32.const 1)`, `debox` emits `(drop)`, and `put`/`take`/`swap`/`peek` pass
the sentinel handle through with zero loads or stores—supporting unlimited live ZST
handles while remaining strictly linear 1-Word values compatible with `∀ ([t : Word])`.
**ZST observational boundary**: Path A tracks distinct generation-stamped ZST handle
identities while Path C shares the backend sentinel `1`; observational equivalence
holds because source programs cannot compare, inspect, or host-export handle
addresses, every ZST owner must still consume its handle independently, and 0-slot
argument expressions still execute their side effects left to right (the sentinel `1`
is strictly a Path C backend detail). Differential equivalence compares normal-return
`i32` bit patterns; Path A fuel exhaustion, Path C fixed-page OOM, and static
rejection are recorded separately. `Box 0` and `EBox 0` (and `⊗`
containing `0`) remain disallowed in v0.1, while inhabited sums like
`(Box (⊕ 0 i32))` are valid.
`put`, `take`, `swap`, and `peek` work on any stack-passable payload (`Word`,
`1`, `⊗`, `⊕`, and nominal `struct`), unpacking
`1` and `⊗` into 0 or multiple logical arguments and results while preserving a
nominal `struct` as 1 logical value (`(take b)` on `Box Point` returns
`(EBox Point, Point)`, whereas `(point-take b)` returns `(EBox Point, x, y)`).
Heap allocation is always explicit (`(put (ebox) (s ...))` or `(s-put (ebox) ...)`).
A `Box S` created via either path shares the exact same heap cell and layout
across generic `put`/`take`/`swap`/`peek` and `s-put`/`s-take`/field ops.
`peek` requires concrete
`copyable-type?`. User polymorphism `∀ ([t : Word])` remains single-Word.
The allocator shares one bump pointer in a
fixed Wasm page and emits a separate free list for each size used by the
module. A free block stores its next pointer in its first word. Live blocks
hold struct fields or tagged sum words (tag at offset `0`, payload slots at `4, 8, ...`).
Out-of-space allocation traps.

### Recursive Sums and Fused Box Dispatch

Recursive algebraic data types are built by combining 0+ field nominal `struct`s,
unboxed sums (`⊕` / `U`), and explicit `Box` / `EBox` handles. When matching a
multi-inhabited boxed sum via `(let-values ([(eb v) (take xs)]) (match v ...))`
(or via a 2-line user `define-syntax-rule` expanding to it), `private/lower.rkt`
fuses `take` and `match` into a single tag-first `br_table` dispatch: it loads only
the tag at offset `0`, dispatches, and loads only the active arm's payload slots
before the arm body can reuse (`put eb ...`) or release (`debox eb`) the shell.
The same tag-first fusion applies to read-only `(match (box-ref xs) ...)` over
`(View (Box (⊕ ...)))` with zero `i32.store` instructions. When a sum has only a
single inhabited arm (such as `(⊕ 0 A)`), both the runtime tag and `br_table`
are elided completely, loading payload slots directly from offset `0` (or
collapsing to a zero-allocation ZST when `A` has 0 slots, such as `(Box (⊕ 0 (List)))`).

```racket
#lang pre-racket

(struct nil () #:type-name Nil)
(struct ([a : Word]) cons ([head : a] [tail : (Listof a)]) #:type-name Cons)
(define-type (Listof a) (Boxof (U Nil (Cons a))))

(: rev-onto (All ([a : Word]) (-> (Listof a) (Listof a) (Listof a))))
(define (rev-onto xs acc)
  (let-values ([(eb v) (take xs)])
    (match v
      [(nil)      (debox eb) acc]
      [(cons h t) (rev-onto t (put eb (variant 1 (cons h acc))))])))

(: free-list (All ([a : Copy]) (-> (Listof a) Void)))
(define (free-list xs)
  (let-values ([(eb v) (take xs)])
    (match v
      [(nil)      (debox eb)]
      [(cons _ t) (debox eb) (free-list t)])))
```

`rev-onto` reverses a list in place by rewriting each `Cons` shell via `put eb`
and freeing the input's `Nil` shell.

## Example Functions

```racket
#lang pre-racket

(struct point ([x : i32] [y : i32]) #:type-name Point)
(struct ([a : Word] [b : Word]) pair ([fst : a] [snd : b]) #:type-name Pair)
(struct node ([val : i32] [next : (Empty-Boxof Node)]) #:type-name Node)

(: point-sum (-> (Boxof Point) i32))
(define (point-sum p)
  (match-define (point x y) (take! p))
  (debox! p)
  (i32+ x y))

(: point-demo (-> (Values i32 i32)))
(define (point-demo)
  (define p (point-put (ebox) 3 4))
  (define-values (p2 _old) (point-swap-x p 5))
  (define-values (p3 x) (point-x p2))
  (define p4 (point-set-x p3 6))
  (define-values (eb final-x _y) (point-take p4))
  (debox! eb)
  (values x final-x))

(: box (All ([t : Word]) (-> t (Boxof t))))
(define (box v) (put (ebox) v))

(: unbox (All ([t : Word]) (-> (Boxof t) t)))
(define (unbox b)
  (define v (take! b))
  (debox! b)
  v)

(: set-box (All ([t : Copy]) (-> (Boxof t) t (Boxof t))))
(define (set-box b v)
  (box-set! b v)
  b)

(: inc-box (-> (Boxof i32) (Boxof i32)))
(define (inc-box b)
  (define v (take! b))
  (put! b (i32+ v 1))
  b)

(: in-range? (-> i32 i32 i32 Boolean))
(define (in-range? x lo hi)
  (and (s32>= x lo) (s32<= x hi)))

(: classify-point (-> (Boxof Point) i32))
(define (classify-point bp)
  (match-define (point x y) (take! bp))
  (debox! bp)
  (cond
    [(or (s32< x 0) (s32< y 0)) -1]
    [(and (in-range? x 0 10) (not (i32= y 0))) (i32+ x y)]
    [else 0]))

(: put-abs (-> (Empty-Boxof i32) i32 (Boxof i32)))
(define (put-abs eb x)
  (if (s32< x 0)
      (put eb (i32- 0 x))
      (put eb x)))

(: replace-inner (-> (Boxof (Boxof i32)) (Boxof i32) (Boxof (Boxof i32))))
(define (replace-inner outer new-inner)
  (define old-inner (swap! outer new-inner))
  (take! old-inner)
  (debox! old-inner)
  outer)

(: nested-demo (-> i32))
(define (nested-demo)
  (unbox (unbox (replace-inner (box (box 11)) (box 23)))))
```

## First Milestones

1. **In-place update (`inc-box`)**: Transform a boxed value via `take` → compute → `put` without `Option` sentinels or reallocation, lowering to a single `load` + `store`.
2. **Branch-consistent environments (`put-abs`)**: Verify that both arms of `if` consume the exact same set of linear handles.
3. **Nested linear ownership (`replace-inner`)**: Swap a `Box i32` inside a `Box (Box i32)` and explicitly `take!` + `debox!` the displaced inner box, ensuring nested linear resources cannot be silently overwritten or leaked.
4. **Compile-time rejection suite**: Reject deboxing a full `Box`, reading an `EBox`, peeking a non-`Copy` (linear) `Box (Box i32)`, leaking a handle, aliasing the same `Box` in `swap`, and mismatched branch consumption.

## Explicit Non-Goals for v0.1

- Splitting an empty box into independently owned field empty boxes
- Full classical linear logic (`⅋` / general linear continuations $A^\perp$)
- One-shot linear closures (`⊸`), first-class closures, and LNL / GC hosting
- Region-indexed empty boxes (`EBox r T`) for TRMC list construction
- General borrow checking or shared read-only views

These will be evaluated after the v0.1 `Box`/`EBox` linear memory core.
