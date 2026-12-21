# Evaluation, binding and control

[Specification index](README.md) · [Evidence](evidence.md#evaluation)

## EVAL-1 · Sequencing and ordinary calls

A direct call evaluates its real arguments once, left to right. It enters
the function only after that evaluation and does not curry or partially
apply. The declared arity determines the input channel. A dotted definition
header binds the unused fixed inputs into one local `List`; it does not
change the public arity. One multi-value producer is evaluated once before
its result names are bound.

`let-values` binds the values of its right-hand side in a fresh lexical
scope; the new names are not in scope in that right-hand side. Sequential
body definitions and Base `let*`/`let*-values` see earlier bindings.
A local definition is not a recursive function definition, and a body
requires a final expression. `ann` asks the checker for a type; it does
not evaluate the expression twice or perform a runtime cast.

`if` requires a Boolean, evaluates the condition once, and executes one
branch. Base `and` and `or` short-circuit; `cond` evaluates conditions
in order. `match` selects a checked exhaustive case over the scrutinee;
the Base pattern conveniences do not change the single evaluation or
ownership transfer of that scrutinee.

## FLOW-1 · Rebinding is not mutation of an earlier observation

`set!` assigns a fresh version to a local lexical binding after evaluating
the RHS. The target must be Copy or already consumed at that point. A frozen
owner, an out-of-scope name, or a live non-Copy owner cannot be overwritten.
Base/Main `set!-values` checks arity and distinct targets and performs
simultaneous rebinding after one evaluation. Container `!` forms additionally
perform their resource transitions ([OWN-2](05-resources.md#own-2--boxes)).

At a normal control-flow join, each returning path must have compatible
results and resource state. A path cannot silently dispose of an owner to
match another path. Scalar facts at the join must be justified by all
normal predecessors. An unproved predicate is not evidence that a path is
dead. Entry observations ([SIG-2](04-refinements.md#sig-2--entry-snapshots))
and earlier observation identities are not retargeted by a rebind.

## FLOW-2 · Loops and non-returning expressions

A `named-let` evaluates its initial expressions left to right, once.
A self-call of that loop is a tail call with the declared loop state;
ownership carried to another iteration must be explicit. A loop cannot
implicitly capture an outer owned resource. Base/Main add the named
`let` and supported structured `for` variants; parallel iteration does not
use Racket's implicit shortest-input rule where the language requires
equal lengths. An explicit nonreturning expression has no normal result
channel; this is not interchangeable with `(values)` or with a failed
static proof.
