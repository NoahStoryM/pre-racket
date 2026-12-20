# PreRacket implementation and review guide

This is a working guide for coding assistants, implementers, and reviewers.
It is not a public language manual or a second language specification.
Use sources from the same checkout or package revision when reviewing behavior.

## Start here

1. **Design contract.** Read the [frozen v0.5 Phase 1 specification][spec]
   ([PR #151][pr151]) and the [implementation tracker][phase]. The specification
   says what the language should do. Planned examples in it do not prove a
   feature is implemented.
2. **Current baseline.** Read [Phase 1a PR #153][implemented] and the
   [compiler map](compiler-map.markdown). Phase 1a implements a bounded slice:
   fixed-arity dependent signatures, local scalar refinements, call-entry
   snapshots, and flat result channels. Later v0.5 integration and removal
   of legacy constructs are outside this package migration.
3. **Executable evidence.** Use the canonical runnable examples and regression files
   in `pre-racket-test`, not copied snippets in this guide. The [example
   sources][examples] and [regression sources][tests] are linked at the
   pre-split Phase 1a baseline for browsing. The Phase 1a regression file covers `advance`, `cancel-pair`,
   and rejection at the offending caller, including the emitted behavior.

## Reading a direct polymorphic signature

For the current fixed-register function scheme, `Reg` selects the same
register protocol as legacy `Word`. `(∩ Reg Copy)` also requires the value
to be duplicable and droppable. These bounds are static: they add no Wasm
parameters or conversions. `∀` and `All` normalize identically. For example,
`(: dup (∀ ([A : (∩ Reg Copy)]) (→ A (Values A A))))` permits the function
body `(values x x)`, but excludes an owning box and a two-word by-value
product for different reasons. The legacy `Copy` binder keeps its register
restriction; this slice does not support generic layouts or widen exports.

## Find the installed files

With `pre-racket-doc` or the `pre-racket` umbrella installed:

```sh
racket -e '(displayln (collection-file-path "README.markdown" "pre-racket-doc"))'
racket -e '(displayln (collection-file-path "compiler-map.markdown" "pre-racket-doc"))'
```

The relative compiler-map link works from the installed collection. The GitHub
links identify the frozen specification and the public implementation
baseline; they are not needed to open the installed files. Installing this
guide does not install the tests, run examples, or register a rendered manual. When the test package is installed
separately, locate its examples with
`racket -e '(displayln (build-path (collection-path "pre-racket-test") "examples"))'`.

[spec]: https://github.com/NoahStoryM/pre-racket/blob/47910ac4af0a52b5bc70f1fb55d9d356f35c15e4/docs/architecture/v0.5-phase-1-context-refinement.md
[pr151]: https://github.com/NoahStoryM/pre-racket/pull/151
[phase]: https://github.com/NoahStoryM/pre-racket/issues/152
[implemented]: https://github.com/NoahStoryM/pre-racket/pull/153
[examples]: https://github.com/NoahStoryM/pre-racket/tree/23466acaff0f3a891a0b8558405601b0a2fb3654/examples
[tests]: https://github.com/NoahStoryM/pre-racket/tree/23466acaff0f3a891a0b8558405601b0a2fb3654/tests
