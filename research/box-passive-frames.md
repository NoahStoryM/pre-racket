# Passive frames, identity and observations

Paper addendum for [#187](https://github.com/NoahStoryM/pre-racket/issues/187).
Scope: the fixed-domain [terminal Trap ANF fragment](box-trap-anf.md). No
allocation, resumption, parallelism or production changes.

**World tensor.** A forest fragment carries typed nodes, their states, and
root occurrences. Its support is all descendants reached from those roots.
Composition is defined for disjoint supports and identity domains with no
cross-owning edges. Both associations of three pairwise disjoint forests
give the same maps and root occurrences up to reordering. The empty forest
is the unit. Reusable scalar observations and region-indexed Views do not
count as ownership; two Views of one frozen path do not duplicate its owner.

**Passive-frame lemma.** Extend a local run, stopping at a designated
boundary, by adjoining a well-formed parked forest F. Assume disjoint
support, no locally owned operand from F, fresh region identities up to
renaming, and unchanged snapshots for any outer View reads admitted by the
interface. Every step lifts and leaves F unchanged. Put/take change only
the operand supports. Tensor operations permute owning occurrences.
Borrow and return park and restore only local roots. Reads inspect the
same local frozen state or the same admitted snapshot. Trap retains F
in the combined terminal capsule and exposes the same error tag.
Induction on the run lifts finite traces up to the boundary. This does
not cover arbitrary extra active registers, whose return must exhaust
the linear context, outer code after the boundary, or debugging that
observes the retained forest.

**Nested View.** Parking freezes the entire descendant support. An inner
borrow parks a disjoint active root while outer Views remain readable.
Inner exit restores its own root only, restores the outer environment
and prevents revoked references from surviving in storable values or
continuations. A sub-View is a projection along a frozen path with the
same region. Distinct-lifetime reborrow still needs an authority rule.

**Not a cartesian product.** Copy and discard are admissible on reusable
observations. A diagonal on a live owner would duplicate its owning root
or require a new identity; discard would leave an unreached identity.
The fixed-domain invariant excludes both, including for zero-slot owners.

**Refine/Coarsen.** Refine an observation or constrain the same handle
with checked evidence, without changing its support; mutable-state
evidence must be versioned, re-established by transitions, or limited to
a freeze. A pure map on snapshots factors through a surjective quotient
exactly when it respects equality of classes. Effectful uses require a
resource-preserving simulation, not just equal scalar results.
Two distinct empty boxes can have equal snapshots. Merging their keys
would lose or duplicate ownership and invalidate independent updates.
Bijective renaming consistently across roots, edges and Views may be
semantic α-equivalence when raw names are unobservable; it is not a merge
of live identities. Matching trap tags do not identify retained forests.

**Status.** Partial composition and finite trace lifting are paper results
in the stated fragment, not mechanized, not a full borrow/progress
proof for a source language, and not a statement about PreRacket production.
Next: define a non-owning snapshot map and the simulation needed for
transport of facts across allowed transitions.
