# Numbers, erasure and representation

[Specification index](README.md) · [Evidence](evidence.md#numbers-and-representation)

## NUM-1 · Machine words and mathematical indices

`i32` carries 32 bits. Machine addition, subtraction and multiplication
wrap modulo 2^32; `i32=` compares bits. `s32<` and related comparisons use
the signed interpretation; `u32<` and related comparisons use the
unsigned interpretation of the same bits. Crossing the sign boundary
does not create a new word type. A runtime addition can be legal even
when a proposed mathematical no-wrap result or index is not provable.

`Nat` indices are mathematical nonnegative integers. Their supported
index expressions are literals, static variables and addition. Nat
expressions do not silently truncate, wrap or become machine operands.
Prov variables are ancestry evidence, not numbers or runtime handles.

## NUM-2 · The static Nat bridge

`(u32->nat w)` is a logical projection of an already-evaluated observable
`i32` word (or a word literal) to its unsigned Nat interpretation.
It is not a runtime primitive, arbitrary word term evaluator, or a
conversion from Nat to a runtime value. `-1` as an i32 projects to
4294967295; the runtime word from `(i32+ #xffffffff 1)` projects to
0. The latter illustrates projecting the **resulting value**, not legal
syntax for a machine addition inside the projection.

Equating a signed cursor to Nat `n` requires establishing signed
nonnegativity as well as the unsigned projection equality. Using a
mathematical arithmetic fact for a machine operation requires proof
that the relevant interpretation does not wrap. Static capacity,
byte layout and address bounds are independent checks, not consequences
of a word/Nat equality. There is no general runtime Nat materialization.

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
qualifiers, Nat/Prov indices, predicates and entry proofs do not add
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
