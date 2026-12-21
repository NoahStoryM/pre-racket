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

`(-> A ... R)` and `(→ A ... R)` describe ordinary fixed-arity calls with
anonymous inputs. In Base/Main, `(Π ([x : A] ...) R)` names the inputs
of the same signature mechanism. `(Π () R)` and `(→ R)` both describe
a call with no inputs, not a value of type `R`. Naming inputs does not
by itself change validation, arity, or the calling convention. A later
input may refer to an earlier admissible observation; an earlier input
cannot refer forward. Duplicate names within the input group are rejected by binding identity.
A binder local to one input's `Refine` is not a
`Π` input binder and does not escape into later clauses.

A result `(Refine ([x : A] [y : B] ...) P)` describes one flat result
channel. The result names are bound in `P`, not in the component
mother types. Each component's own ordinary refinement remains in
force. Result binders can shadow entry binders. Duplicate names within the result group are likewise rejected by
binding identity, not by comparing printed spellings.
Lookup stops at the nearest binding even if it is a resource with
no scalar observation: it cannot fall through to a shadowed entry.
Capture-avoiding renaming does not change the contract.

A single scalar result may refer to an admissible entry observation.
A jointly refined result with owners requires at least two logical
results; an owner may occupy a position but cannot itself be observed
as a scalar. An ordinary arrow can relate result positions without
naming inputs. Joint result refinements are neither value aliases nor
first-class dependent products. In particular, a one-position result
`(Refine ([b : (Box i32)]) (i32= input 0))` is rejected even though its
predicate observes only the input.

## SIG-2 · Entry snapshots

A `Π` observation is the immutable snapshot of an already-evaluated
argument of this invocation. Each runtime argument is evaluated once
in source order; a later argument's assignment cannot retarget an
earlier snapshot. A later assignment in the body cannot do so either.
Every reachable call must prove its input requirements before using
its result guarantee. Each normal return must establish the result
requirements using its own invocation's entry observations and
appropriate local facts; two calls never share result identities.
An ordinary caller learns result facts from the declared result types
and result contract, not from analyzing the callee body. For example,
a function declared to return bare `i32` does not establish result
equality to 11 at its call sites just because its body is the literal
11. Declare that result refinement to make it available. Primitive
word operations may provide the specific checked facts described in
[NUM-1](06-numbers-and-representation.md#num-1--machine-words-and-mathematical-indices).
See the [Base contracts example][contracts].

**Implementation limit.** These positional clauses belong to direct
first-order fixed-arity signatures; a dotted body binder only groups
fixed inputs. The checked positional-contract fragment allows an outer
static prefix of erased Index/Prov, but not a prefix quantifying ordinary
type variables. The resource-count fragment below is narrower.

## SIG-3 · A named entry in a later vector count

In a **monomorphic** `Π`, a bare identifier naming an earlier, bounded
Index input may appear directly as a count in a later `(Vectorof A f e)`
or `(Empty-Vectorof A cap)` input, optionally immediately inside one
`View`. The bound is the normalized nonnegative `i32` refinement, not
a reserved alias name. The earlier parameter's lexical identity must
match. For example, a direct borrowed input may have type
`(View (Vectorof i32 length 0))` when `length` is an earlier Index input.

The call must already have a resource whose static shape matches the
declared count. Conceptually introduce a fresh erased count for each
referenced entry position and determine it from the actual resource
shape. If the same entry is used more than once, all uses must agree.
Check actual arguments in their original order, associating immutable
observations with the earlier arguments when they are evaluated. On
a reachable call, once the argument shapes determine the erased
counts, prove that each count equals its earlier entry observation.
The callee may assume these equalities. If the call is never reached
because argument evaluation does not return, no reachable call needs
that equality. The hidden count is not an `inst-at` parameter.

**Implementation limit.** This does not accept a compound expression
using the runtime input, a dependency in a result type, an arbitrary
alias or type-head hiding the resource occurrence, or a general
dependent layout. Ordinary aliases for the earlier Index domain remain
valid. The named Index input retains its normal runtime slot; proof of
agreement adds no argument, slot, runtime check, or allocation.
Resource ownership, capacity and allocation conditions still apply.
See the [runtime-dependent vector example][runtime-index].

## PRED-1 · Sorted, pure and bounded

The logical vocabulary includes Boolean observations, `and`, `or`,
`not`, `boolean=?`, sorted `if`, explicit machine comparisons, and
exact static index comparisons. `if` has a Boolean guard and two Boolean or
two `i32` arms of the same sort; both arms must be well formed regardless
of reachability. A Boolean `#f`, an unobservable owner and a proof result
of unknown are three different things. `boolean=?` has a separate
executable Base operation with the same truth table; it is not
cross-type equality.

Ordinary predicates admit supported word and exact index comparisons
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
make owned code dead. See [NUM-2](06-numbers-and-representation.md#num-2--bounded-index-and-static-arithmetic)
for the distinction between exact index arithmetic and machine arithmetic.

[contracts]: ../../pre-racket-test/examples/function-contracts.rkt
[runtime-index]: ../../pre-racket-test/examples/runtime-index.rkt
