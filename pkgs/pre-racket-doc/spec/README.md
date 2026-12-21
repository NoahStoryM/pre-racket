# PreRacket v0.5 language specification

**Edition:** proposed authoritative v0.5 specification for review. This is
not a release announcement. The implementation baseline is [v0.5-dev at
`bbddb33d92805c6336fa968143d27da5b5cebded`][base]; no rule here is presented
as a guarantee of a previously released version.

| Chapter | Rule families | Read it to answer |
| --- | --- | --- |
| [Language entry and modules](01-entry-and-modules.md) | ENTRY, MOD | Which reader, macros, imports and exports can I use? |
| [Evaluation, binding and control](02-evaluation.md) | EVAL, FLOW | In what order does code run, and what happens to local state and owners? |
| [Types, polymorphism and channels](03-types-and-channels.md) | TYPE, QUAL, CHAN | What is a value, what is a result channel, and what may instantiate a parameter? |
| [Refinements and dependent signatures](04-refinements.md) | REF, SIG, PRED | What can a predicate observe, and what does a function establish? |
| [Linear resources](05-resources.md) | OWN, BORROW, VEC, SLICE | Who owns memory, what is initialized, and which slices can rejoin? |
| [Numbers, erasure and representation](06-numbers-and-representation.md) | NUM, ABI | Which arithmetic wraps, and what survives into Wasm? |
| [Informative evidence and adoption map](evidence.md) | — | What was checked, and where are the tests, rationale and open boundaries? |

**Reading convention.** A labelled rule states the language obligation.
“Implementation limit” describes what the pinned implementation intentionally
does not attempt; it does not grant new programs or change the meaning of
supported ones. A displayed fragment is not necessarily a complete module.
Runnable examples live only in the [example index][examples]. Use the public
`#lang` reader to exercise them. Negative cases in the evidence appendix
are regression witnesses, not tutorials.

The chapters are organized by rule, not PR chronology. The [architecture][arch]
explains how the compiler is organized; the [closeout roadmap][road] tracks
future work. Neither changes a language rule in this edition.

[base]: https://github.com/NoahStoryM/pre-racket/tree/bbddb33d92805c6336fa968143d27da5b5cebded
[examples]: ../../pre-racket-test/examples/README.md
[arch]: ../../../ARCHITECTURE.md
[road]: ../../../docs/roadmap/v0.5-closeout.md
