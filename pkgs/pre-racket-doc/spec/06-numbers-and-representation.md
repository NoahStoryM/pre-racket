# Numbers, erasure and representation

[Specification index](README.md) · [Evidence](evidence.md#numbers-and-representation)

## NUM-1 · Machine words and mathematical indices

`i32` carries 32 bits. Machine addition, subtraction and multiplication
wrap modulo 2^32; `i32=` compares bits. `s32<` and related comparisons use
the signed interpretation; `u32<` and related comparisons use the
unsigned interpretation of the same bits. Crossing the sign boundary
does not create a new word type. A runtime addition can be legal even
when a proposed mathematical no-wrap result or index is not provable.

## NUM-2 · Bounded Index and static arithmetic

A conventional Base definition is:

```racket
(define-type Index (Refine ([n : i32]) (s32>= n 0)))
```

Its values are words whose signed interpretation is in
`[0, 2147483647]`. The check recognizes the supported normalized
nonnegative `i32` refinement structurally: the inline form or an
recognized alias works; both `(s32>= n 0)` and `(s32<= 0 n)` are
supported normal forms. Naming another type `Index` does not qualify
it, and arbitrary logically equivalent predicates need not normalize
to this domain. Under `∀` or `All`, a binder of that domain is
erased. Under runtime `Π`, an input of that domain is an evaluated
word. Public `Nat` binders and `u32->nat` are not supported.

Exact static index expressions use mathematical integers in the
supported fragment, e.g. nonnegative literals, index variables and
addition. Exact `(+ n 1)` does not have machine wrapping semantics.
A static Index instantiation must still be proved in the bounded
domain; a large exact intermediate is not itself a legal Index
argument. Runtime operations such as `(i32+ x 1)` wrap and need a
range/no-wrap proof before they can establish an exact shape fact.
In particular, the runtime result of adding 1 to 2147483647
cannot serve as the next nonnegative index. Use ordinary `i32=`
and the signed comparisons where appropriate. Capacity, byte layout
and address bounds are independent checks. A Prov parameter denotes
ancestry, not an integer or a runtime handle.

## ABI-1 · Target bounds

Current Wasm target layouts use ordered 32-bit slots, not one slot per
logical result. Root vectors are headerless; nonzero-stride allocation
requires `capacity * stride <= 65532` bytes, and zero-sized element
vectors retain a signed cursor limit of 2147483647. Words are not
arbitrary Wasm `i32` slots: nominal layout, a tagged value, an owner and
a borrow can have the same width but different admission rules.

| Shape | Wasm slot measure on the current target |
| --- | --- |
| `i32`, Boolean, their refinements, and Box/Slice handles | One slot held by the normal value (not its payload). |
| `Void`, empty product, zero-field struct, finite type `1` | Zero slots, but each is one logical value. |
| `List` and nominal struct | Sum of the slots of their components/fields in source order. |
| Structural sum with at least two inhabited alternatives | A tag slot plus the maximum computed arm width; the source alternative order is retained. |
| Structural sum with one inhabited alternative | That payload's slots only; its tag is determined by the type. An impossible `Refine` still has the mother's representation. |
| Flat result channel | Concatenation of the slots of its logical results in order, without allocating a product. |

## ABI-2 · Representation and erasure

Ordinary refinements keep their mother's representation. Static
qualifiers, erased Index/Prov binders, predicates and entry proofs do not add
runtime values, guards, allocation, hidden ABI slots, or result
containers. The values they describe still exist when the program uses
them. Structural sums may use a niche representation, but a false
scalar predicate does not turn its mother into structural uninhabitance.
Zero slots need not mean zero results ([CHAN-1](03-types-and-channels.md#chan-1--one-value-is-not-many-results)).
Resource primitives retain their existing storage operations; the
compiler cannot replace a failed proof with a runtime test.

## ABI-3 · Host boundary

The bare host ABI admits entry signatures with no static binders or
scoped call clauses, zero or more bare `i32` inputs, and exactly one
of: zero results (`(Values)`), one bare `i32` result (including
`(Values i32)`), or two or more flat bare `i32` results. A `Π` signature with no
input or result predicate clauses normalizes to the ordinary arrow for
this check; naming inputs by itself does not prevent export. A refined
`i32`, Boolean, View, Box, Void or product
does not qualify merely because it uses one machine slot. The internal
library-only owned Box boundary is distinct
([MOD-1](01-entry-and-modules.md#mod-1--direct-source-library-boundary)).
Source-export policy and the final checked export set are distinct from
tool APIs capable of inspecting private functions for tests.
