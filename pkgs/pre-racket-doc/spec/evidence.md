# Informative evidence and adoption map

[Specification index](README.md). This appendix is **not normative**.
The implementation paths and test names below were located in the
specification baseline. The linked suites are executable evidence; the
appendix is not their test log. Executable sources stay in the
[test package](../../pre-racket-test/examples/README.md).

| Status in this edition | Scope |
| --- | --- |
| Adopted; covered by positive/negative baseline tests | Ordinary and relational Refine, qualifiers and fixed-arity polymorphism, Boolean/word predicates, zero-argument Π and result shadowing, bounded Index, restricted entry-dependent vector counts, existing Box/View/Vector/Slice and direct modules. |
| Retired; rejection covered | Old unwrapped Refine, standalone source qualifier Word, public Nat and u32->nat. Internal physical word classification remains. |
| Not supported; not a v0.5 acceptance obligation | General dependent types or Sigma, QTT, general static evaluation, predicate-generation and occurrence-typing proposals, new resource models, cross-file opaque/generic/nominal interfaces. |
| Research only | #174 scheme B, #183 ordered Π/erasure, #185 first-class static types, and possible external implementation tools, PrePie, Redex, Nanopass, syntax-spec; no dependency or new public entry is promised. |

| Deferred item | v0.5 status |
| --- | --- |
| `make-predicate`; Typed Racket-style predicate signatures/occurrence typing | Research, no v0.5 public facility. Existing checked branch facts do not imply these features. |
| `for-logic`; PrePie | Future static-language work, not a v0.5 syntax or compiler dependency. |
| #174 scheme B | Candidate architecture only; current reader restrictions and existing checked resource operations still apply. |

### Entry and modules

- [Reader/tier tests](../../pre-racket-test/tests/layers.rkt),
  [hygienic transformer tests](../../pre-racket-test/tests/procedural-macros.rkt),
  [direct library tests](../../pre-racket-test/tests/public-two-file-modules.rkt).
- [Module parsing](../../pre-racket-lib/private/language.rkt#L209),
  [link and export boundary](../../pre-racket-lib/private/link-core.rkt#L282), and
  [sensor example](../../pre-racket-test/examples/module-sensor/).
  Witnesses: entry `provide`, private helper collisions, exact Box
  signature, wrong refined payload, rejected transitive import.

### Evaluation

- [Local definitions](../../pre-racket-test/tests/internal-define.rkt),
  [rebind and join](../../pre-racket-test/tests/set-bang.rkt),
  [named loops](../../pre-racket-test/tests/named-let.rkt), and
  [iteration](../../pre-racket-test/tests/for-loops.rkt).
- [Checked control/body](../../pre-racket-lib/private/check.rkt),
  [checked updates](../../pre-racket-lib/private/check/bang.rkt), and
  [loop setup and checking](../../pre-racket-lib/private/check/for.rkt).
  Witnesses: single RHS evaluation, incompatible resource paths, lexical
  snapshots after assignment, non-tail or illegal loop capture.

### Types and channels

- [Core checks](../../pre-racket-test/tests/core.rkt),
  [qualifier checks](../../pre-racket-test/tests/explicit-kinds.rkt), and
  [three-way zero-slot/empty-channel test](../../pre-racket-test/tests/slice1a.rkt).
- [Channel normalization](../../pre-racket-lib/private/types.rkt#L1008),
  [qualification normalization](../../pre-racket-lib/private/types.rkt#L1326), and
  [nominal operations](../../pre-racket-lib/private/structs.rkt).
  Witnesses: nested/empty intersections erase; a Box fails Copy; a
  two-word product cannot pass the register protocol; `Void`, `(List)`
  and `(Values)` remain distinct.

### Refinements

- [Ordinary refinement checks](../../pre-racket-test/tests/value-refine.rkt),
  [scoped signature checks](../../pre-racket-test/tests/phase1-advance.rkt),
  [conditional predicate checks](../../pre-racket-test/tests/predicate-if.rkt),
  [owner/scalar result checks](../../pre-racket-test/tests/mixed-flat-refine.rkt).
- [Predicate grammar](../../pre-racket-lib/private/phase1-signature.rkt#L95),
  [signature classifier](../../pre-racket-lib/private/types.rkt#L1116),
  [positional proof adapter](../../pre-racket-lib/private/check/phase1-proof.rkt#L106).
  Witnesses: zero-argument Π and arrow agree; result shadowing is hygienic
  without fall-through; reassigning a parameter does not retarget its
  snapshot; wrong scalar refinements and ill-sorted predicate arms are rejected.
- [Entry-dependent resource checks](../../pre-racket-test/tests/runtime-index.rkt)
  and the [runnable example](../../pre-racket-test/examples/runtime-index.rkt).
  Witnesses: bounded entry observations, shared witnesses, rejection of
  wraparound, a later argument that rebinds an earlier argument's source,
  unobservable dead paths, no dynamic capacity, and no explicit instantiation
  of the hidden count.

### Resources

- [Borrow boundaries](../../pre-racket-test/tests/view.rkt),
  [vector/Slice checks](../../pre-racket-test/tests/vector.rkt), and
  [Slice flow and representation](../../pre-racket-test/tests/slice1-audit.rkt).
- [Resource primitives and capacity](../../pre-racket-lib/private/check/primitives.rkt#L333)
  and [linearity](../../pre-racket-lib/private/check/linearity.rkt).
  Witnesses: frozen alias rejection, other-owner transfer in a borrow,
  split siblings cannot escape/reverse/mismatch, inferred and explicit
  split cursors give the same checked examples and WAT.

### Numbers and representation

- [Bounded Index, retired bridge, and wrap cases](../../pre-racket-test/tests/nat-bridge.rkt),
  [Wasm and optimization comparisons](../../pre-racket-test/tests/wasm-opt.rkt),
  [checked export policy](../../pre-racket-test/tests/checked-export-policy.rkt),
  [canonical examples and snapshots](../../pre-racket-test/tests/examples.rkt).
- [Affine proof outcomes](../../pre-racket-lib/private/refine.rkt#L445),
  [lowering](../../pre-racket-lib/private/lower.rkt). Path A exercises the
  checked semantics; Path C with WABT exercises generated Wasm. Neither
  replaces negative static tests or proof-erasure/ABI comparisons.

### Open implementation boundaries

Ordered Π with explicit and inferred static slots, removal of `inst-at`,
static types as first-class values, and a new Kernel elaboration architecture
remain research outside this edition. `∀`/`All` and `inst-at` retain their
present meaning and are not retired by the experiments. See
[#183](https://github.com/NoahStoryM/pre-racket/issues/183),
[#185](https://github.com/NoahStoryM/pre-racket/issues/185), and
[#186](https://github.com/NoahStoryM/pre-racket/issues/186).

### Independent-reading boundary

The original edition had independent-reading passes on its older baseline.
Those results do not validate this revised profile. For the new pass, each
reviewer first sees the normative chapters, allowed examples and an
answer-free packet. Do not give either reader the evidence appendix,
implementation, older discussions or another reviewer's predictions
before collecting their own analysis. Compare predictions with the pinned
implementation only afterward.

This edition gives a basis for a bounded Kernel prototype, not an exhaustive
compatibility contract for replacing the existing compiler. Before requiring
an independent implementation to match every accept/reject decision and
layout, freeze the expanded Kernel form inventory and macro/phase interface,
the observable proof obligations and admissible proof profile, specialization
and transport, and aggregate alignment/padding and direct-module linking.
None of these needs to prescribe the current compiler's internal data
structures or solver algorithm. Keep source derivations separate from
implementation witnesses and compare the prototype on a common corpus.

### Design provenance

[#150](https://github.com/NoahStoryM/pre-racket/issues/150),
[#151](https://github.com/NoahStoryM/pre-racket/pull/151) and
[#152](https://github.com/NoahStoryM/pre-racket/issues/152) record the
design, freeze and implementation plan. [#171](https://github.com/NoahStoryM/pre-racket/pull/171)
records the bounded closeout scope; [#172–#177][range] are the corresponding
integration changes; [#181](https://github.com/NoahStoryM/pre-racket/pull/181),
[#182](https://github.com/NoahStoryM/pre-racket/pull/182) and
[#184](https://github.com/NoahStoryM/pre-racket/pull/184) provide the revised
signature, Index and entry-dependent vector baselines. [#169](https://github.com/NoahStoryM/pre-racket/issues/169)
defines the document roles; [#174](https://github.com/NoahStoryM/pre-racket/issues/174)
remains architecture research. Historical examples or proposals are not
current normative syntax.

[range]: https://github.com/NoahStoryM/pre-racket/compare/e505a285748872e915da5857166917612d434f8d...bbddb33d92805c6336fa968143d27da5b5cebded
