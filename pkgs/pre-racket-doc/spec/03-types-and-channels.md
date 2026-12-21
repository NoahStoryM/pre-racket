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

`∀` and `All` bind the same static parameters. Instantiation does not pass
runtime arguments. `Nat` and `Prov` are distinct static sorts, not
qualification operands. A generic struct shares the value qualification
syntax; it does not thereby gain Nat/Prov parameters. The names of type
binders bind within their scope, not in the value environment.

In qualifier position, `Type` adds no predicate and is the identity of
`∩`. Empty intersection is `Type`; a singleton is its element. Intersections
are associative, commutative and idempotent. Well-formedness applies to
each operand before normalization. `Reg` is the register class;
`Copy` grants duplication and discarding. The former source qualifier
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
