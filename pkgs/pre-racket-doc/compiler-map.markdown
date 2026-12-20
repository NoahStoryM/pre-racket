# Compiler map for implementation and review

[Back to the guide](README.markdown). Paths below are repository-relative;
GitHub links pin the equivalent **pre-split** Phase 1a implementation so
they are usable even when this package was installed without the repository.
In a split checkout, prefix those compiler paths with `pkgs/pre-racket-lib/`
and the test paths with `pkgs/pre-racket-test/`.

| Question | Where to verify |
| --- | --- |
| What is Base syntax, and where does expansion end? | Base and Kernel reader entry points feed the shared [compiler API][compiler]. Use the frozen spec for the Base-facing syntax, and [language/expansion source][expand] for what expansion actually accepts. |
| How are ordinary arrows, restricted Π, and local Refine represented? | [Normalized signatures][signature], [type representation][types], and the [Phase 1a proof path][proof]. Check lexical binding and substitution independently of a surface spelling. |
| Where are machine values and linear resources checked? | The [checker][checker] owns static results, including allowed exports. Check [linearity][linearity] with the checker rather than inferring ownership from layout alone. |
| What is the operational reference? | [Path A evaluator][eval] executes the checked program with a separate abstract heap. It is not an independent type checker. Use Path C under WABT when checking actual lowering and ABI behavior. |
| What crosses the backend boundary? | [Lowering][lower] consumes a checked program and produces [Wasm IR][ir]. Optimization and [WAT emission][wat] work on backend data, not user syntax. This is a navigation map, not a claim that every internal seam is already replaceable. |
| How do I check a diagnostic? | Read the [Phase 1a regression][advance] and the [public two-file tests][integration]. Compare accept/reject, blamed source location, and runtime outcome where applicable. Successful compilation alone does not establish proof erasure or resource behavior. |

## Boundaries to preserve

- Keep source-language rules, compile-time proof facts, and resource
  consumption distinct. Check generated output for evidence of erasure;
  do not add runtime checks, allocation, or ABI changes to paper over a
  static failure.
- Treat unsupported proof relationships separately from unsound acceptance.
  Record a minimal example and the failing layer or source location instead
  of generalizing from an isolated success or rejection.
- General dependency, general Σ, full QTT, and a new resource model are not
  Phase 1a guarantees. Check the tracker before describing an unfinished
  integration as supported. Add new executable examples only to the test
  package and link to them from here.

[compiler]: https://github.com/NoahStoryM/pre-racket/blob/23466acaff0f3a891a0b8558405601b0a2fb3654/main.rkt
[expand]: https://github.com/NoahStoryM/pre-racket/blob/23466acaff0f3a891a0b8558405601b0a2fb3654/private/expand.rkt
[signature]: https://github.com/NoahStoryM/pre-racket/blob/23466acaff0f3a891a0b8558405601b0a2fb3654/private/phase1-signature.rkt
[types]: https://github.com/NoahStoryM/pre-racket/blob/23466acaff0f3a891a0b8558405601b0a2fb3654/private/types.rkt
[proof]: https://github.com/NoahStoryM/pre-racket/blob/23466acaff0f3a891a0b8558405601b0a2fb3654/private/check/phase1-proof.rkt
[checker]: https://github.com/NoahStoryM/pre-racket/blob/23466acaff0f3a891a0b8558405601b0a2fb3654/private/check.rkt
[linearity]: https://github.com/NoahStoryM/pre-racket/blob/23466acaff0f3a891a0b8558405601b0a2fb3654/private/check/linearity.rkt
[eval]: https://github.com/NoahStoryM/pre-racket/blob/23466acaff0f3a891a0b8558405601b0a2fb3654/private/eval.rkt
[lower]: https://github.com/NoahStoryM/pre-racket/blob/23466acaff0f3a891a0b8558405601b0a2fb3654/private/lower.rkt
[ir]: https://github.com/NoahStoryM/pre-racket/blob/23466acaff0f3a891a0b8558405601b0a2fb3654/private/wasm-ir.rkt
[wat]: https://github.com/NoahStoryM/pre-racket/blob/23466acaff0f3a891a0b8558405601b0a2fb3654/private/wat.rkt
[advance]: https://github.com/NoahStoryM/pre-racket/blob/23466acaff0f3a891a0b8558405601b0a2fb3654/tests/phase1-advance.rkt
[integration]: https://github.com/NoahStoryM/pre-racket/blob/23466acaff0f3a891a0b8558405601b0a2fb3654/tests/public-two-file-modules.rkt
