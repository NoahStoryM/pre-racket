# Stationary resource maps and the tensor unit

Research continuation of [#187](https://github.com/NoahStoryM/pre-racket/issues/187)
and [passive frames](box-passive-frames.md). Fixed-domain terminal ANF only.

A stationary authority map acts identically on the world, typed owner
occurrences (including whether active or parked), regions and lifetimes.
It may forget non-owning static evidence or relabel a reusable snapshot.
For disjoint passive frames with admissible stable outer reads,
c(s ⊎ F)=c(s) ⊎ F: the unchanged authority components compose as
before and the observations are local or explicitly admitted. Such maps
compose, but resource preservation does not prove equality of observable
results along competing paths.

A refinement-forgetting map can pass the same owner only if its witness
owns nothing and no world typing or frozen View contract changes. Evidence
about mutable state needs a freeze, version, or transition that
re-establishes it. Even→Int does not lift through EBox: a widened empty
box would permit storing an odd integer under a world commitment to Even.
Exclusive retyping requires a distinct explicit rule that proves the lack
of conflicting borrow or world dependencies.

First take an explicit lexical read; then quotient the independently
copyable snapshot. A copied-out snapshot cannot contain a live owner or
region-bound capability. A stateful use on observation classes requires a
resource-preserving simulation (including results or terminal tags),
not equal output on one run. To erase a map in machine code also require
representation identity, no additional runtime check and no machine
effect. Textual omission grants none of these.

The linear unit represents empty ownership footprint. Its unitor
preserves the exact owner set. Two zero-slot live owners still have two
owning occurrences and can be updated independently; merging the keys or
coercing them to the unit destroys this invariant. No new production
rule, weakened ownership, or change to terminal Trap is implied.
