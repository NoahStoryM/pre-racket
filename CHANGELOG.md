# Changelog

## Unreleased (v0.4)

### Breaking Source Changes

- User polymorphic binders in `∀`/`All` (including nested `∀`/`All`) and
  parameterized `struct` declarations now require explicit kind annotations
  (`[a : Word]`, `[a : Copy]`, `[n : Nat]`, `[p : Prov]`). Bare binders such as
  `(All (a) ...)` or `(struct (a) ...)` are rejected with an actionable syntax
  error instead of silently defaulting to `Word`.
- Migrate formerly bare binders mechanically from `a` to `[a : Word]`. Existing
  `[a : Type]` annotations remain supported as a compatibility alias for `Word`.
  No ABI, representation, or kind-lattice semantics changed.
- Function headers with dotted `. rest` parameters
  (`(define (f p0 ... pk-1 . rest) ...)`) now bind from the function's declared
  `→`/`->` input channel (`T0 ... Tn-1`, logical value positions) rather than
  expecting a trailing `(List ...)` parameter in the signature. Fixed formals
  bind the first `k` logical inputs (`k <= n`), and `rest` binds one static
  `(List Tk ... Tn-1)` (including `(List)` when `k = n`). The declared `→`
  signature is the sole source of call arity and types: `. rest` does not make
  arity variable, and a declared `(List ...)` input is always a single value
  (never implicitly spliced).
- Migrate existing dotted-parameter signatures mechanically by flattening the
  former trailing `(List ...)` into the `→` input channel (for example,
  `(: combine-fees (→ i32 (List i32 i32 Boolean) i32))` becomes
  `(: combine-fees (→ i32 i32 i32 Boolean i32))`, keeping callers and bodies
  unchanged). `let-values`/`match` `. rest` and `apply` trailing-`List`
  splicing remain unchanged; no ABI or lowering representation changed.

### Builtin Signatures & Diagnostics

- Described the compiler-owned `list` and `list->values` builtins with
  builtin-only dotted type-sequence schemes
  `(All (A ...) (-> A ... A (List A ... A)))` and
  `(All (A ...) (-> (List A ... A) (Values A ... A)))` in
  `private/types.rkt` / `private/check/primitives.rkt`, instantiated directly
  during type checking with unchanged evaluation, linearity, and zero-heap
  lowering semantics.
- User-written dotted type-sequence binders such as `(All (A ...) ...)`,
  `(∀ (A ...) ...)`, and `(struct (A ...) ...)` remain rejected with an
  explicit diagnostic.
- Added structured compiler-owned builtin type descriptors
  (`builtin-type-descriptors` in `private/types.rkt` /
  `private/check/primitives.rkt`) for `append`, `append*`, `flatten`, and
  `apply`, instantiated directly by `private/check/list.rkt` and
  `private/check.rkt` without changing source acceptance, `*` identifiers,
  `Tree` non-value status, static-callee-only `apply`, evaluation, linearity,
  ABI, or lowering.
- `(apply append ...)` can call the statically named `append` form. This
  does not add first-class functions or user-defined dotted type packs.

### Macros and Modules

- Top-level procedural `define-syntax` in `#lang pre-racket/base` and
  `#lang pre-racket` can use Racket's `syntax-parse` and load ordinary Racket
  helpers through `(require (for-syntax ...))`. These helpers run as trusted
  build-time code; the resulting Wasm does not need a Racket runtime.
- An entry can directly require multiple relative PreRacket libraries. Each
  library has private bindings, and all files link into a single Wasm module.
  Library interfaces support monomorphic `i32` inputs/results and the exact
  `(-> (Box i32) (Box i32))` case. Entry-local structs are supported, but
  cannot cross file boundaries. Transitive runtime imports, re-exports, and
  host Racket runtime imports are not supported.

### Examples and Fixes

- [Read and run the examples](README.md#read-and-run-the-examples) follows
  compile-time helpers, linear boxes, and consuming vs. read-only decoding.
- Batch Path A evaluation now follows the entry's export selection and runs
  only its zero-argument scalar exports. Explicit named evaluation is unchanged.
- A non-List final argument to `append*` now reports a source-level error
  instead of an internal Racket exception.

## 0.3.0

PreRacket remains an experimental, first-order linear language targeting WebAssembly.
This release adds structured iteration and local typestate updates, separates
stack values from multi-value return channels, and makes generated WAT easier to audit.

### Upgrading from 0.2.0

- Use `(List T ...)` and `(list e ...)` for a heterogeneous stack tuple.
  `(Values T ...)` describes a function's outermost return channel, not a value
  that can be passed as an argument or stored inside a container. Use
  `list->values` to unpack a tuple into a channel.
- `(Values)` is a zero-result channel; `Void` is one nominal zero-slot value,
  constructed by `(void)`. `(List)` is a separate empty tuple. Match the
  logical arity, not the number of Wasm slots.
- One-arm sums `(⊕ T)` retain their source-level wrapper. Construct with
  `(variant 0 value)` and eliminate with `match`; equal Wasm layouts do not make
  the types interchangeable. Bare natural literals in type positions denote
  finite sum types.
- Local definitions are sequential. Use `set!` for supported local rebinding
  and `!` operations when a local container's typestate should be updated
  (for example, `put!` takes an empty box to a full box). An owned live linear
  value cannot be silently overwritten. Generated struct `!` operations
  require direct calls with a local target, not `apply` or `inst-at`.

### Highlights

- Local Nat-polymorphic tail loops and structured `for/fold`, `for/foldr`,
  and `for/vector`, including read-only View traversal and consuming
  right-to-left folds. Tail loops lower to Wasm structured branches without
  relying on optional optimization.
- Pattern matching over tuples, sums and boxed values, static heterogeneous
  List operations, local type annotations, multi-target `set!-values`, and
  targeted read-only field projection from struct Views.
- Source-derived Wasm function names, straight-line copy propagation, and
  omission of unused memory from stack-only modules. The
  `raco pre-racket-examples --check` command verifies the versioned WAT snapshots.
- The [post-merge audit fixes](https://github.com/NoahStoryM/pre-racket/pull/86)
  cover SSA rebinding, one-time evaluation through loop and match lowering,
  struct operation dispatch, and consistent WABT enforcement in the tests.

### Verification

From a checkout linked as the `pre-racket` package, with Racket/RackUnit and
WABT's `wat2wasm`, `wasm-validate`, and `wasm-interp` on PATH:

```sh
PRE_RACKET_REQUIRE_WABT=1 raco test -j 5 tests/
raco pre-racket-examples --check
```

The evaluator and external Wasm execution checks are kept separate; the
example snapshots are not a performance benchmark. See [issue #85](https://github.com/NoahStoryM/pre-racket/issues/85)
for the cross-language benchmark plan.
