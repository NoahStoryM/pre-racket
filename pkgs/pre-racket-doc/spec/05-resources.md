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

| Explicit Kernel operation | Normal result or scope effect |
| --- | --- |
| `(ebox)` | An `EBox A`; context or instantiation determines the payload type. |
| `(put e a)` | Consumes `EBox A` and transfers the payload; yields `Box A`. |
| `(take b)` | Consumes `Box A`; yields `(Values (EBox A) A)`. |
| `(debox e)` | Consumes `EBox A`; yields `Void`. |
| `(view (x ...) body ...)` | Freezes the selected outer owners; projected Copy values may leave, but borrowed resources may not. |
| `(box-ref v)` | Observes `(View (Box A))`; yields the View projection of `A`. |

Base/Main additionally admit explicit `swap` and `peek`: both return
the full owner and payload, swapping in a replacement in the former
case and requiring a Copy payload in the latter. The lexical forms
`put!`, `take!`, `swap!`, `box-set!` and `debox!` take a local binding
as their first operand. Take and swap return a payload; `box-set!`
requires Copy, returns `Void`, and leaves a full owner.

## VEC-1 · Initialized prefix and capacity

`(Vectorof A f e)` abbreviates `(Slice Root A f e)`: `f` initialized
elements followed by `e` empty positions. Root allocation requires a
statically known capacity fitting the target bound. Push at the initialized
frontier requires space; pop requires a nonempty prefix and the existing
cursor witness. Reading and swapping require a proved index `0 <= i < f`.
A read through a View borrows elements; popping an owned linear element
transfers it. A root vector can be released only when empty and when its capacity
passes the target allocation bounds. The current `drop-empty-vector`
and `drop-empty-vector!` require a compile-time nonnegative constant
capacity; a symbolic empty owner is not sufficient. These
conditions do not inspect memory at compile time.

| Operation on a slice of element type `A` | Cursor obligation and normal effect |
| --- | --- |
| Kernel `(empty-vector)`, `(drop-empty-vector v)` | Create a root owner with `f = 0`, or consume an empty root and return `Void`. |
| Kernel `(vector-ref v i)` | A borrowed slice and `0 <= i < f`; returns the View projection of `A`. |
| Kernel `(vector-push v i a)` | `i = f`, `e > 0`; consumes the old owner and returns the owner at `(f+1, e-1)`. |
| Kernel `(vector-pop v i)` | `i = f`, `f > 0`; returns the owner at `(f-1, e+1)` and its last initialized element. |
| Kernel `(vector-swap v i a)` | `0 <= i < f`; returns the owner with unchanged counts and the old element. |
| Base/Main `vector-push!`, `vector-pop!`, `vector-swap!`, `vector-set!`, `drop-empty-vector!` | First argument is a local owner binding; same range and state rules, updating or consuming that binding. Pop/swap return the old element. Set requires Copy, returns `Void`, and preserves both counts. |

Indices are actual word operands with static proofs about them. The
table describes logical results, not Wasm slot counts.

When a Slice enters the checking context and its static counts resolve,
the checker can use `f + e <= 2147483647` and the individual bounds
`f <= 2147483647`, `e <= 2147483647` as proof facts. This is a fact
about the slice representation; exact static arithmetic does not wrap.
An existing shape may be related to a runtime entry under [SIG-3](04-refinements.md#sig-3--a-named-entry-in-a-later-vector-count).

## VEC-2 · Borrowed iteration and owned draining

Base/Main `for/fold` visits the sequence in its forward order and
`for/foldr` in reverse. A borrowed vector/Slice can be traversed in
either direction without transferring the owner; the iteration
binding receives a View projection, which is a value for a Copy
element. The supported `in-vector` subrange on a View is half-open
and requires a proof of its bounds.

Only `for/foldr` can consume an owned vector/Slice. It traverses the
whole initialized prefix in reverse, transferring one element per
step to the body. A linear element must be transferred or consumed
there, not discarded by a wildcard. On normal exit it returns the
emptied owners in sequence-clause order, preserving each capacity and
provenance, then the final accumulators in accumulator order. Zero
accumulators do not suppress the empty-owner results.

Sequence clauses with a shared counter must have provably equal
lengths; they do not stop at the shortest. A whole vector uses its
initialized count, not its capacity. `#:length` supplies a
nonnegative `i32` loop length whose agreement with all sequences is
proved; it does not truncate the traversal or insert a runtime bounds
or agreement test. A symbolic whole-vector count needs `#:length`
unless the common length is otherwise obtainable from a supported
sequence. `for/vector` also needs a compile-time allocation capacity.
Supplying a runtime count for a drain does not make the returned
empty owner's capacity a compile-time constant ([VEC-1](#vec-1--initialized-prefix-and-capacity)).

## SLICE-1 · Sibling provenance

A split consumes a slice and produces two ordered disjoint child handles,
with fresh sibling provenance scoped to the split's binding region. Bind the
operation directly in a supported multi-value form. A split at the
initialized end is legal with the proper witness. The
cursor and static index must correspond in the signed safe range; a proved
bounded word/index equality can justify inference, but an unknown branch cannot
supply an index. Child handles do not outlive their scoped provenance.

For Kernel `(vector-split-at v m)`, let `M` be the proved static
position corresponding to runtime cursor `m`. The result counts
are `(M, 0)` and `(f-M, e)` when `0 <= M <= f`; they are
`(f, M-f)` and `(0, f+e-M)` when `f <= M <= f+e`. The cases
agree at `M = f`. Output order is left, then right.

Joining requires the matching left and right siblings in order and a
contiguous initialized prefix (`eL = 0` or `fR = 0`). Equal lengths do not
establish ancestry. Reversing siblings, joining across splits,
introducing an internal hole, or freeing a non-root child is rejected.

The Kernel `(vector-append l r)` consumes both children and returns the
owner with parent provenance and counts `(fL+fR, eL+eR)`.
The [slice example][slices] demonstrates valid split, mutation and join.

[slices]: ../../pre-racket-test/examples/vector-slices.rkt
