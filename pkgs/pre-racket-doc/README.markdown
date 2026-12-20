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

In a direct polymorphic signature, `Type` in a qualification position adds
no predicate. `(∩)` equals `Type` and `(∩ Q)` equals `Q`. A nested intersection
is flattened, order is immaterial, `Type` is the identity, and duplicates
are redundant. Only `Type`, `Reg`, `Copy` and recursively well-formed
intersections are valid operands. `Nat` and `Prov` remain separate sorts;
`Word` remains a legacy standalone spelling, not an intersection operand.

`∀` and `All` still normalize identically. For example,
`(: dup (∀ ([A : (∩ Reg Copy)]) (→ A (Values A A))))` permits the body
`(values x x)`; `Type` and `Reg` alone do not. Direct polymorphic calls
keep their existing transport protocol independently of qualification:
a View is not admissible, a two-word product cannot use the register
protocol even if copyable, and an owning Box satisfies that protocol but
not Copy. No runtime Any, new generic layout, Wasm argument, conversion,
or export is introduced. See [the qualification amendment][phase1b].

## Mixed flat results in a direct contract

A joint result refinement keeps all its declared results in order. Only
`i32` results and refinements of `i32` can be named in the proof in this
slice. An owning result is still a runtime value, with the same transfer
and release obligations as in an ordinary `Values` signature.

```racket
(: try-replace
   (Π ([b : (Box i32)] [next : i32])
      (Refine ([owner : (Box i32)] [status : i32])
        (and (or (s32>= next 0) (i32= status 1))
             (or (s32< next 0) (i32= status 0))))))
(define (try-replace b next)
  (if (s32< next 0)
      (values b 1)
      (let-values ([(shell _old) (take b)])
        (values (put shell next) 0))))
```

Status 1 keeps the old owner and its payload; status 0 puts the new payload
into the original shell. Both paths return the owner. Neither the proof nor
the status reads, copies, or releases it. A caller may take and release the
returned box as usual. Returning just the status drops a logical result;
using an already consumed owner is a separate error.

A Boolean can be another runtime result, including `#f`, but this slice
does not add Boolean observation to a predicate. A compound result also
stays one logical result even if it uses several physical slots. A single
non-scalar result is not a multi-result refinement. This slice does not
change the ABI or add runtime validation.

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

[phase1b]: https://github.com/NoahStoryM/pre-racket/pull/158
