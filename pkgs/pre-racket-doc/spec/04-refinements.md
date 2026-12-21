# Refinements and dependent signatures

[Specification index](README.md) · [Evidence](evidence.md#refinements)

## REF-1 · Local subset formation

`(Refine ([x : A]) P)` describes the values of mother type `A` satisfying
`P`. The supported ultimate mothers are `i32` and `Boolean`. The local
name is bound only in `P`, not in its mother or any adjacent declaration.
Renaming a local binder without capture does not change the type. A
transparent alias or an inline type in `ann` denotes the same subset.

Nested ordinary refinements conjoin their predicates after aligning the
two local binders by capture-avoiding substitution. A Boolean subset is
not an `i32` subset. Forgetting a predicate preserves its mother; a
stronger same-mother requirement needs proof. For example,
`(ann #t (Refine ([b : Boolean]) b))` is allowed, while replacing
`#t` with `#f` fails the predicate and replacing it with `0` fails
the mother. The old unwrapped syntax is rejected.

An eligible value capture keeps the resolved outer binding and its current
observation version at the capture site. It does not look up a name again
after shadowing or `set!`. A macro-introduced binder cannot capture a
caller's reference by matching its spelling.

## SIG-1 · Ordinary and dependent signatures

`(-> A ... R)` and `(→ A ... R)` use the same ordinary fixed-arity
signature; they do not expose names for earlier inputs. In Base/Main
`(Π ([x : A] ...) R)` names at least one fixed input. A later input
may refer to an earlier admissible observation; an earlier input cannot
refer forward. The name bound *inside* an input's Refine is not an input
name of Π and does not escape to a later clause. `(-> R)` is zero-argument;
empty Π is not admitted. Π with no positional relation does not add a
distinct calling convention.

For a result `(Refine ([x : A] [y : B] ...) P)`, names describe a single
flat result channel; the binder names do not appear in one another's
mother types. An independent ordinary refinement on a component remains
in force. A single scalar result may have a predicate referring to Π
entry names. A jointly refined result with owners requires at least two
logical results; an owner may occupy a position but is not a proof
observation. An ordinary arrow can relate result positions without naming
inputs. Joint result refinements are not value-alias types or first-class
dependent products. A single non-scalar result cannot carry this contract:
for example, a result `(Refine ([b : (Box i32)]) (i32= input 0))`
is rejected even though it observes only the entry input, not the Box.
A mixed result requires at least two logical results even if the
predicate observes only one scalar.

**Implementation restriction.** The pinned parser rejects a duplicate
input binder, a duplicate result binder, or a result binder repeating a
Π input identifier. The check uses Racket binding identity
(`bound-identifier=?`) on the signature syntax, not text equality. Use a fresh result name
rather than relying on shadowing across those groups. This restriction
is separate from the local scope and α-renaming rule for ordinary Refine.

## SIG-2 · Entry snapshots

A Π input refers to the already-evaluated argument of this invocation,
not a name looked up again later. The checker proves a call's input
requirements before using its result relationship. Each normal return
must prove its output requirements using that invocation's entry
observations, plus appropriate local facts; two calls never share result
identities. A Box mutation or `set!` cannot retarget an entry observation.
The [Base contracts example][contracts] supplies working dependent and
multi-result cases.

**Implementation limit.** Positional clauses are for direct first-order
fixed-arity signatures; a dotted body binder only groups fixed inputs.
Direct positional contracts are ordinarily monomorphic. The explicit
Nat-bridge subset admits static Nat/Prov binders; this does not enable
general dependent polymorphism or shape-dependent ABI. A monomorphic
Π can use a well-sorted pure Nat comparison in an input predicate.
Under `∀` with a static Nat binder, a Π input predicate such as
`(= n 0)` can be rejected without an explicit projection, although the
corresponding ordinary-arrow input type is accepted. This is a limit
of the pinned implementation, not a difference in calling convention.

## PRED-1 · Sorted, pure and bounded

The logical vocabulary includes Boolean observations, `and`, `or`,
`not`, `boolean=?`, sorted `if`, explicit machine comparisons, and
static Nat comparisons. `if` has a Boolean guard and two Boolean or
two `i32` arms of the same sort; both arms must be well formed regardless
of reachability. A Boolean `#f`, an unobservable owner and a proof result
of unknown are three different things. `boolean=?` has a separate
executable Base operation with the same truth table; it is not
cross-type equality.

Ordinary value predicates admit plain word comparisons, pure Nat
comparisons, `(u32->nat w)` on their local `i32` binder or a word literal,
and eligible lexical captures. Scoped signature predicates additionally admit
the supported unsigned comparisons and restricted modular `i32+`/
`i32-` terms. No predicate executes user code, reads a resource as a
word, or treats an aggregate position as its contained scalar. A
predicate describes truth; truth does not itself imply that this checker
can establish it. The checker assumes declared input requirements when
checking the definition; separately, every call must prove them for its
actual arguments before using the result guarantee. An assertion such
as `ann` generates an obligation, not an assumption. The checker accepts
a static obligation only when it proves it; refuted,
unknown and exhausted-budget obligations do not succeed. They cannot
make owned code dead. See [NUM-2](06-numbers-and-representation.md#num-2--the-static-nat-bridge)
for explicit Nat observations.

[contracts]: ../../pre-racket-test/examples/function-contracts.rkt
