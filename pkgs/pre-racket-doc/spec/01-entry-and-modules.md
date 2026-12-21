# Language entry and modules

[Specification index](README.md) · [Evidence](evidence.md#entry-and-modules)

## ENTRY-1 · Three readers, one language family

`#lang pre-racket/kernel` exposes the restricted core surface. Use explicit
`let-values`, `if`, `values`, `match` on variants, and the resource primitives
it admits. It accepts `->` and `All` as ASCII spellings. It does not admit
user `require`, syntax transformers, `define-type`, or the `Π` surface.
For example, a Kernel function can bind `(let-values ([(x) 42]) x)`; the
Base `let` spelling is not substituted automatically by the Kernel reader.

`#lang pre-racket/base` admits the Base surface, including aliases, the
dependent signature notation, common derived bindings/control forms, and
imperative resource conveniences. `#lang pre-racket` selects Main, the
full public tier. Where forms are shared, they do not gain different
ownership or arithmetic semantics by switching readers. The proposed #174
reorganization is not an available fourth reader or a new macro protocol.

## ENTRY-2 · Expansion and static/runtime separation

Base and Main support hygienic transformers (e.g. `define-syntax-rule`,
`syntax-rules`, and procedural `define-syntax`). Names introduced by a
transformer and names supplied at its use site obey lexical binding, not
string equality. Expanded PreRacket code must still satisfy the chosen
tier and checker. Host Racket code brought in with `(require (for-syntax
...))` can run in a transformer; a host runtime binding cannot be called
as if it were a PreRacket primitive.

## MOD-1 · Direct source-library boundary

Base/Main entry modules may use direct relative source imports such as
`(require "reading.rkt")`. Libraries are independently checked and the
entry sees only their explicit bare `provide` names. A directly imported
library cannot use another phase-0 source library. Distinct direct libraries
may use private helpers of the same name; conflicting public imports are
rejected. The compiled program is linked as one module, not a collection
of Wasm runtime imports.

A provided library function is either bare monomorphic `i32` in its
input and output positions, or exactly `(-> (Box i32) (Box i32))` (including
equivalent transparent spelling, with no dotted definition header for the
Box case). Refined/Boolean/nominal/View/generic
interfaces are not admitted by this boundary. The owned Box case transfers
ownership; it does not convert a pointer into a copyable scalar. A library
may use private scalar refinements internally; the caller cannot use such
a private type name or assume its stronger predicate. Direct libraries
cannot declare nominal structs. No macro re-export protocol or cross-module
opaque type feature is established here.

## MOD-2 · Host exports are not library provides

For a program entry, explicit `provide` selects entry-owned, eligible
host functions, and an ineligible or undefined selection is an error.
Without explicit `provide`, the entry's eligible host functions are
exported by default. Imported functions do not become host exports.
Host eligibility is the scalar rule in [ABI-3](06-numbers-and-representation.md#abi-3--host-boundary).

## Scope of this edition

There is no v0.5 facility named `make-predicate` or `for-logic`.
Typed Racket-style predicate signatures and occurrence typing are research
directions; existing branch facts do not imply either facility. PrePie is
a possible future static-logic component, not an evaluator required here.
The proposed pure Kernel/Base reorganization is a future architecture
direction, not a current reader or expansion contract.
