# PreRacket implementation and review guide

This is a working guide for coding assistants, implementers, and reviewers.
It is not a public language manual or a second language specification.
Use sources from the same checkout or package revision when reviewing behavior.

## Start here

1. **Language rules.** Start from the [v0.5 specification index](spec/README.md).
   The [frozen Phase 1 design][spec] ([PR #151][pr151]) and the
   [implementation tracker][phase] are historical design and delivery records.
   The guide below is supplementary; it does not define a second contract.
2. **Current baseline.** Start from [the examples index][example-index] and its
   supported/blocked cases. Phase 1a ([#153][implemented]) provides bounded
   monomorphic dependent signatures; later slices implement qualifications,
   mixed result channels, ordinary/nested scalar refinements and sorted
   conditionals. The compiler architecture is described in
   [the compiler map](compiler-map.markdown).
3. **Executable evidence.** Use the canonical [example sources][examples] and
   [regression sources][tests] from the same revision of `pre-racket-test`.
   The index is shipped as `examples/README.md` in that package, not a second
   executable source collection. Reader, Path A, WABT and snapshot evidence
   serve different purposes; a path documented as blocked is not a user API.

## Reading a qualification binder

Generic structs and direct polymorphic signatures use the same qualification
binder. `Type` in this position adds no predicate. `(∩)` equals `Type` and
`(∩ Q)` equals `Q`. A nested intersection
is flattened, order is immaterial, `Type` is the identity, and duplicates
are redundant. Only `Type`, `Reg`, `Copy` and recursively well-formed
intersections are valid operands. Erased Index domains and `Prov` are separate from qualifications
and are not new struct parameters. The retired source qualifier `Word`
was never an intersection operand; use `Reg` in both binding contexts.

`∀` and `All` still normalize identically. For example,
`(: dup (∀ ([A : (∩ Reg Copy)]) (→ A (Values A A))))` permits the body
`(values x x)`; `Type` and `Reg` alone do not. Direct polymorphic calls
keep their existing transport protocol independently of qualification:
a View is not admissible, a two-word product cannot use the register
protocol even if copyable, and an owning Box satisfies that protocol but
not Copy. No runtime Any, new generic layout, Wasm argument, conversion,
or export is introduced.

For instance, [struct-fields.rkt][struct-fields] uses `[a : Reg]` and
`[b : Reg]` in a struct whose second field may own a Box. A field parameter
bound by `(∩ Reg Copy)` would reject that Box. Struct type arguments still
have to satisfy the existing one-word storage and View restrictions; field
offsets and generated operations are unchanged. A copyable two-word struct
does not fit this representation either. `Reg` selects the same internal
word class previously selected by the legacy source qualifier. The physical
word predicate and call transport have not changed. `Type` is the predicate
identity, not a grant of Copy or permission to use arbitrary layout.
See [the qualification amendment][phase1b].

[struct-fields]: ../pre-racket-test/examples/struct-fields.rkt

## Mixed flat results in a direct contract

A joint result refinement keeps all its declared results in order.
Its observable scalar channels are `i32` and Boolean (including their
ordinary refinements). An owning result is still a runtime value, with the same transfer
and release obligations as in an ordinary `Values` signature.

```racket
(: try-replace
   (Π ([b : (Box i32)] [next : i32])
      (Refine ([owner : (Box i32)] [status : i32])
        (and (or (s32>= next 0) (i32= status 1))
             (or (s32< next 0) (i32= status 0))))))
(define (try-replace b next)
  (if (s32< next 0)
      (values b 1)
      (let-values ([(shell _old) (take b)])
        (values (put shell next) 0))))
```

Status 1 keeps the old owner and its payload; status 0 puts the new payload
into the original shell. Both paths return the owner. Neither the proof nor
the status reads, copies, or releases it. A caller may take and release the
returned box as usual. Returning just the status drops a logical result;
using an already consumed owner is a separate error.

A Boolean result can be `#f`; that is not a missing observation.
A compound result
stays one logical result even if it uses several physical slots. A single
non-scalar result is not a multi-result refinement. This slice does not
change the ABI or add runtime validation.

## Value refinements and scoped result clauses

`(Refine ([x : A]) P)` describes the values of scalar mother `A` that
satisfy `P`. A local refinement in a direct signature, a type alias of
that refinement, and a value annotation use the same subtype rule. The
ultimate mother is either `i32` or `Boolean`. A mother may itself be
an ordinary value refinement, written inline or through an alias.

```racket
(define-type Nonnegative (Refine ([x : i32]) (s32>= x 0)))
(define-type Positive (Refine ([x : Nonnegative]) (s32> x 0)))
(define-type True (Refine ([x : Boolean]) x))
(define-type False (Refine ([x : Boolean]) (not x)))

(: keep-true (→ True True))
(define (keep-true b) b)

(: flip (Π ([flag : True]) False))
(define (flip flag) (not flag))
```

`(ann #t True)` is valid; `(ann #f True)` does not prove the predicate, and
`(ann 0 False)` is a mother-type mismatch, not a conversion. Forgetting a
predicate preserves the mother exactly. Proof information is erased; it
does not add runtime checks, storage, arguments, or an export convention.

Nested refinements conjoin both predicates after aligning their local
binders. In `Positive`, both the inherited nonnegative condition and the
new positive condition are checked. For example,
`(define-type Impossible (Refine ([x : True]) (not x)))` denotes an
empty subset of `Boolean`, not `False`: neither Boolean can inhabit it.
A binder scopes only its own predicate, not its mother or any neighboring
type. In a direct signature, a **scoped clause** with positional references
keeps the component's ordinary requirements and the separate relation.
Multi-result clauses retain declared order and ownership; use a `Π`
parameter to name an entry observation. An arrow and a `Π` signature check
argument types the same way; a plain arrow does not give the positions
names. Both `(→ R)` and `(Π () R)` take no arguments.
A result binder can shadow a same-named input inside the result predicate;
repeating a binder within either group is an error. An unobservable
result still shadows the input and cannot be used as a scalar observation.

The common predicate grammar does not make the contexts interchangeable:
a plain `→` cannot name an input, and a local refinement binder is not
visible to the next argument or a result. An ordinary annotation can use
lexically scoped facts according to the value rules, while a signature
relation observes the evaluated scalar positions it is allowed to name.
Neither context reads an owning Box as a proof value. When a signature
uses just the ordinary local scalar fragment, it produces the same
subset type as an alias or annotation rather than a separate contract.

A static predicate can use `(boolean=? P Q)` for two Boolean expressions.
`(if P A B)` requires a Boolean condition and two branches of the same
observation sort, either both Boolean or both `i32`. All three expressions
are checked, even if the guard is known. In addition to Boolean logic and
plain word observations in ordinary value refinements, scoped signatures
retain their checked machine arithmetic dialect. Example:

```racket
(: flag-and-code
   (Π ([flag : Boolean])
      (Refine ([out : Boolean] [code : i32])
        (and (boolean=? out flag)
             (i32= code (if flag 1 9))))))
(define (flag-and-code flag)
  (if flag (values flag 1) (values flag 9)))
```

Conditionals use branch-local facts. Solver resource limits can yield an
unproved obligation; predicate syntax never executes user code or introduces
checks at runtime. Base also provides the executable signature
`(→ Boolean Boolean Boolean)` for `boolean=?`; it is not polymorphic equality.

Word and Boolean observations remain separate. The bounded Boolean logic in
scoped clauses is still pure and only describes already evaluated values:
it cannot invoke user functions or read or consume resources. The old
`(Refine [x : i32] P)` spelling is rejected. Public linked libraries
still accept only monomorphic i32 interfaces or their exact unary
`(Box i32) → (Box i32)` witness.

### Bounded Index and exact static arithmetic

```racket
(define-type Index (Refine ([x : i32]) (s32>= x 0)))
(: witness
   (∀ ([n : Index])
      (→ (Refine ([len : Index]) (i32= len n)) i32)))
(define (witness len) len)
```

The alias is not built in; a renamed or inline nonnegative i32 refinement
works as well. `∀` binds an erased value in 0..2147483647; it may be
used in annotations or predicates, never as a runtime operand. A normal
parameter of that type is an existing single i32 slot. An observation in
a scoped `Π` clause is a snapshot, not a re-read of a reassigned variable.
In a monomorphic direct `Π` signature, a later input may use a bare earlier
Index parameter in a `Vectorof` filled or empty count, or an
`Empty-Vectorof` capacity, with or without one `View` wrapper.
In [runtime-index.rkt](../pre-racket-test/examples/runtime-index.rkt),
the resource's existing shape determines an erased witness. The checker
proves it equals the signed word captured when evaluating the earlier
argument, after checking arguments in their original order. Rebinding the
callee's local variable does not change the resource shape. The witness
is not an `inst-at` argument and adds no slot, check, or allocation.

The example borrows an existing vector. An owning input remains linear;
`drop-empty-vector!` still needs a compile-time constant capacity. This
feature does not extend to computed runtime indices in types, resource
type-alias applications such as `(Buffer n)`, arbitrary type constructors,
or dependent result shapes. An alias for the ordinary nonnegative i32
domain itself is fine. Use explicit erased Index and Prov parameters for
the broader existing static cases without layout polymorphism.

For bounded static variables and machine literals/observations, prefer
`i32=` and signed comparisons such as `s32<`. Proof-only `= < <= > >=`
compare exact affine integer terms: an already evaluated i32 observation
is read as its signed representative; exact `+` does not wrap. By contrast
`i32+` always wraps, and the proof engine cannot replace it by exact
addition unless that equivalence is proved. In particular, signed
`2147483647 + 1` as a machine operation is negative and cannot certify an
Index. Unknown obligations reject and no runtime checks are emitted.

Neither source `Nat` binders nor `u32->nat` are supported. Non-resource
contracts using unsigned projections above the signed maximum are
intentionally retired; existing i32 words and unsigned machine operators
are unchanged. Allocation capacity must still be compile-time known and
pass independent exact byte/address checks. A zero-sized object does not
remove the signed cursor limit. Type alias applications accept a bounded
literal or an erased Index variable for an Index parameter; use exact
arithmetic directly in resource type positions for expressions whose range
depends on a live resource.

## Resource checks and direct module boundaries

Box ownership and the empty/full transition, a View's lexical freeze,
Vector capacity and initialized prefix, and Slice sibling provenance are
distinct checks. An `i32` refinement or result relation does not transfer an
owner, extend a borrow, initialize an element, or prove matching provenance.
Output relations count logical result positions, including unobservable
owners; they do not change layout or make resources copyable.

In [vector-slices.rkt], the static witness for `(vector-split-at v (i32+ ki 1))`
can now be inferred from the established signed equality on `ki` and the
existing bound on the source slice. Its previous explicit spelling,
`((inst-at vector-split-at 0 (+ i 1)) v (i32+ ki 1))`, is still valid.
Both supply the same signed cursor to the same checked operation. Inference
does not choose a branch of an unknown conditional, reinterpret a high-half
word as a valid cursor, or relax slice range, layout or provenance checks.
Static Index inference emits no runtime conversion, guard, or allocation.

Public direct library signatures remain bare monomorphic `i32` inputs
and results, or exactly `(→ (Box i32) (Box i32))`. A library can check a
private scalar refinement internally, as in [module-sensor], without
exporting that stronger guarantee. A refined Box payload is not the
exact Box boundary even when its machine layout matches. The entry module
only sees explicitly provided functions; linked libraries do not create
additional Wasm exports. Library struct/nominal declarations, transitive
runtime imports, and opaque/generic exports remain outside this boundary.

[vector-slices.rkt]: ../pre-racket-test/examples/vector-slices.rkt
[module-sensor]: ../pre-racket-test/examples/module-sensor/

## Find the installed files

With `pre-racket-doc` or the `pre-racket` umbrella installed:

```sh
racket -e '(displayln (collection-file-path "README.markdown" "pre-racket-doc"))'
racket -e '(displayln (collection-file-path "compiler-map.markdown" "pre-racket-doc"))'
```

The relative compiler-map link works from the installed collection. The GitHub
links identify the frozen specification and the public implementation
baseline; they are not needed to open the installed files. Installing this
guide does not install the tests, run examples, or register a rendered manual. When the test package is installed
separately, locate its examples with
`racket -e '(displayln (build-path (collection-path "pre-racket-test") "examples"))'`.

[spec]: https://github.com/NoahStoryM/pre-racket/blob/47910ac4af0a52b5bc70f1fb55d9d356f35c15e4/docs/architecture/v0.5-phase-1-context-refinement.md
[pr151]: https://github.com/NoahStoryM/pre-racket/pull/151
[phase]: https://github.com/NoahStoryM/pre-racket/issues/152
[implemented]: https://github.com/NoahStoryM/pre-racket/pull/153
[example-index]: https://github.com/NoahStoryM/pre-racket/blob/v0.5-dev/pkgs/pre-racket-test/examples/README.md
[examples]: https://github.com/NoahStoryM/pre-racket/tree/v0.5-dev/pkgs/pre-racket-test/examples
[tests]: https://github.com/NoahStoryM/pre-racket/tree/v0.5-dev/pkgs/pre-racket-test/tests

[phase1b]: https://github.com/NoahStoryM/pre-racket/pull/158
