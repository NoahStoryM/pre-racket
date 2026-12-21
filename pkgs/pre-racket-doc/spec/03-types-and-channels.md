# Types, polymorphism and channels

[Specification index](README.md) · [Evidence](evidence.md#types-and-channels)

## TYPE-1 · Contexts are separate

A check has static parameters, local value types, logical facts, and current
ownership state. Knowing a fact about a copyable word does not keep a resource
alive, and a consumed owner is not restored by an equality. A type alias
(`define-type` in Base/Main) is transparent; aliases do not create new
nominal types. A `struct` declaration is nominal: equal field lists and
equal physical layouts do not identify two nominal types.

## QUAL-1 · Static parameters, qualifications and layout

`∀` and its ASCII spelling `All` bind a static prefix for a
fixed-arity function signature. The prefix can bind a type variable with
a qualification, a bounded index ([NUM-2](06-numbers-and-representation.md#num-2--bounded-index-and-static-arithmetic)),
or a `Prov` ancestry parameter. The latter two are not qualification
operands. A generic struct shares the value qualification syntax; it
does not thereby gain Index/Prov binders.

Static binders do not introduce runtime formals. When inference alone
does not determine a static argument, `((inst-at f k S) a ...)` sets
position `k`, counted from zero among the remaining static parameters,
and `a ...` are the ordinary call arguments. In nested `inst-at`, the
inner form fills its position first. The same call head can be used
with supported `apply`. Instantiation neither runs a partial call nor
produces a function value. A concrete type argument, exact bounded
index argument, or provenance argument must match the selected binder.
An erased index is usable in supported type/static positions, not as
an executable value. A `Π` input of that same bounded type, by contrast,
is an ordinary evaluated runtime input.

In qualifier position, `Type` adds no predicate and is the identity of
`∩`. Empty intersection is `Type`; a singleton is its element. Intersections
are associative, commutative and idempotent. Well-formedness applies to
each operand before normalization. `Reg` is the register class;
`Copy` permits duplication and discarding: bare machine words and
Booleans are copyable; an owned Box/Slice is not, even when its payload
is copyable. Copy alone is not a layout, storage or transport rule. The former source qualifier
`Word` is retired; `Reg` selects the same internal class. `Type` is not a
runtime top type, cannot grant ownership permissions, and does not override
the fixed-word transport/storage restrictions of current user polymorphism.

**Implementation limit.** Current generic storage and direct function
transport require the existing fixed-word admission. A copyable two-word
product does not fit that protocol; an owned Box can fit the protocol but
does not satisfy Copy. A borrow does not satisfy a direct type parameter
by being freely readable in its scope. Neither equal slot counts nor a
common ABI implies qualification membership.

## CHAN-1 · One value is not many results

A return type is either one value type or a flat `(Values T ...)` channel.
`(Values)` is zero logical results; `(Values T)` is one. `(List A B)`
and its `⊗` product spelling are **one** value, not two results.
A `struct` is one value regardless of field count. Use `values` to form a
result channel and the checked `list->values` or generated structure
unpacker to unpack a product. A nested `Values` is not a value type.

`Void` is a zero-slot **value**, and the empty product `(List)` is another
zero-slot value, distinct from `Void`. Numeric type `1` is a finite
type with one inhabitant (`(tag 0)` where the form is available), not
`Void`, `(List)` or the zero-result channel. Each of the three value types
counts as one logical result when returned as a value. To obtain zero
results from a Void value, use `void->values`. Do not infer source arity
from Wasm slots.

## CHAN-2 · Sums, variants and emptiness

`⊕`, `⊎` and `U` express tagged disjoint alternatives; order determines
tags, unlike an unordered set union. An empty sum (`0` / `Nothing`) has
no inhabitant; it is not the zero-result channel. A match can eliminate a
sum only with sufficient cases for its inhabited arms. An impossible
scalar refinement does not become structural `Nothing` or trigger niche
tag elision ([ABI-2](06-numbers-and-representation.md#abi-2--representation-and-erasure)).
