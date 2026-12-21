# Linear resources

[Specification index](README.md) · [Evidence](evidence.md#resources)

## OWN-1 · Transfer and consumption

An ownership-bearing value must be transferred or consumed exactly once
on a normal path. Reading or moving a non-Copy owner as an ordinary
argument consumes that ownership at the prior binding; recreating a name
does not recreate an owner. A product, variant, or separate result
position containing an owner does not make it copyable. A rejected static
proof cannot stand in for a transfer, release, or unreachable control edge.

## OWN-2 · Boxes

`EBox A` (also `Empty-Boxof A`) is an empty box of payload type `A`.
`Box A` (also `Boxof A`) is full. `ebox` creates an empty owner;
`put` fills it, `take` returns the empty owner and payload, and
`debox` releases an empty owner. Payload ownership moves along with the
payload. Swapping transfers out the old value; a write that discards
the old value requires Copy. Slot equality does not permit changing the
payload type of an owned Box by ascription.

Base/Main `!` operations rebind a lexical owner to the checked state
after the operation. For example `take!` returns the payload and changes
the binding's state to empty; `debox!` consumes the empty binding. These
are not grants to recover a consumed version or aliases that let another
name observe the same owned storage.

## BORROW-1 · Views

`(view (owner ...) body ...)` freezes each selected owner by lexical
identity for the extent of the body; the corresponding inner name is
a read-only View. `box-ref` requires the appropriate borrowed full box,
and projection of a Copy payload can produce a Copy value. The frozen
owner cannot be moved or changed inside the borrow. Other unborrowed
owners may still be used. A borrowed resource cannot escape, be stored,
or be ascribed back to ownership. A helper may accept/return a View only
within the existing lexical borrow discipline. An inner unrelated
same-spelled binding does not unfreeze the owner.

## VEC-1 · Initialized prefix and capacity

`(Vectorof A f e)` abbreviates `(Slice Root A f e)`: `f` initialized
elements followed by `e` empty positions. Root allocation requires a
statically known capacity fitting the target bound. Push at the initialized
frontier requires space; pop requires a nonempty prefix and the existing
cursor witness. Reading and swapping require a proved index `0 <= i < f`.
A read through a View borrows elements; popping an owned linear element
transfers it. A root vector can be released only when empty. These
conditions do not inspect memory at compile time.

## SLICE-1 · Sibling provenance

A split consumes a slice and produces two ordered disjoint child handles,
with fresh sibling provenance scoped to the split's binding region. The operation must be bound directly
by the supported multi-value binding forms. A split at the initialized end is legal with the proper witness. The
cursor and static index must correspond in the signed safe range; known
Nat projection facts can justify inference, but an unknown branch cannot
supply an index. Child handles do not outlive their scoped provenance.

Joining requires the matching left and right siblings in order and a
contiguous initialized prefix (`eL = 0` or `fR = 0`). Equal lengths do not
establish ancestry. Reversing siblings, joining across splits,
introducing an internal hole, or freeing a non-root child is rejected.
The [slice example][slices] demonstrates valid split, mutation and join.

[slices]: ../../pre-racket-test/examples/vector-slices.rkt
