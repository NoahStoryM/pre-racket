#lang racket/base

(require rackunit
         "../private/types.rkt"
         "../private/structs.rkt"
         "../private/wasm-ir.rkt"
         "support.rkt")

(module+ test
  (define (reject label message forms)
    (test-case label
      (check-exn (λ (exn)
                   (and (exn:fail:syntax? exn)
                        (regexp-match? message (exn-message exn))))
                 (λ () (compile-datums forms)))))

  ;; --- Issue #22 Stage 1: 0+ field stack-passable nominal structs ---

  (test-case "0-field structs have 0 stack slots, 0B ZST heap layout, and Bool=(⊕ False True) does not fold to 2"
    (define-values (nominals _ops)
      (parse-nominals
       (list #' (struct false () #:type-name False)
             #' (struct true () #:type-name True)
             #' (struct nil () #:type-name Nil)
             #' (struct ascii ([code : i32]) #:type-name ASCII)
             #' (struct owner ([ptr : (Box i32)]) #:type-name Owner)
             #' (struct point ([x : i32] [y : i32]) #:type-name Point)
             #' (struct segment ([tag : Nil] [start : Point] [end : Point]) #:type-name Segment))))
    (define False (list (hash-ref nominals 'False)))
    (define True (list (hash-ref nominals 'True)))
    (define Nil (list (hash-ref nominals 'Nil)))
    (define ASCII (list (hash-ref nominals 'ASCII)))
    (define Owner (list (hash-ref nominals 'Owner)))
    (define Point (list (hash-ref nominals 'Point)))
    (define Segment (list (hash-ref nominals 'Segment)))
    (define Bool `(⊕ ,False ,True))

    ;; 0-field structs: 0 stack slots, 0-byte ZST heap layout, Copy, non-Word.
    (check-equal? (type-slots Nil) 0)
    (check-equal? (layout-size (type-layout Nil)) 0)
    (check-true (zero-slot-object? Nil))
    (check-true (copyable-type? Nil))
    (check-false (word-type? Nil))
    (check-true (stack-type? Nil))

    ;; Bool = (⊕ False True): 1 tag slot, Copy, non-Word, distinct from 2.
    (check-equal? (type-slots Bool) 1)
    (check-true (copyable-type? Bool))
    (check-false (word-type? Bool))
    (check-not-equal? Bool 2)

    ;; Conservative single-Word inheritance.
    (check-true (word-type? ASCII))
    (check-true (copyable-type? ASCII))
    (check-equal? (type-slots ASCII) 1)
    (check-false (scalar-type? ASCII))

    (check-true (word-type? Owner))
    (check-false (copyable-type? Owner))
    (check-equal? (type-slots Owner) 1)

    ;; Multi-field copyable struct: 2 slots, Copy, non-Word.
    (check-false (word-type? Point))
    (check-true (copyable-type? Point))
    (check-equal? (type-slots Point) 2)

    ;; Nested struct with 0-slot and 2-slot fields uses prefix-sum byte offsets.
    (check-equal? (type-slots Segment) 4)
    (check-equal? (layout-size (type-layout Segment)) 16)
    (check-equal? (struct-field-slot-offsets (list Nil Point Point))
                  '(() (0 4) (8 12))))

  (test-case "0-field structs and Bool=(⊕ False True) compile cleanly and stay distinct from 1 and 2"
    (define wat
      (compile-datums
       '((struct false () #:type-name False)
         (struct true () #:type-name True)
         (struct nil () #:type-name Nil)
         (define-type Bool (⊕ False True))
         (: bool->i32 (→ Bool i32))
         (define (bool->i32 b)
           (match/values-at b
             [(0 _f) 0]
             [(1 _t) 1]))
         (: box-nil-probe (→ i32))
         (define (box-nil-probe)
           (let*-values ([(b1) (nil-put (ebox))]
                         [(eb1 n1) (take b1)]
                         [(b2) (put eb1 n1)]
                         [(eb2) (nil-take b2)])
             (debox eb2)
             (bool->i32 (values-at 1 (true))))))))
    (check-regexp-match #rx"[(]i32[.]const 1[)]" wat)
    (check-regexp-match #rx"[(]drop[)]" wat)
    (check-false (regexp-match? #rx"[$]alloc-|[$]free-|[$]free-head-" wat)))

  (reject "0-field structs are nominally distinct from each other"
          #rx"bad return: expected True, got False"
          '((struct false () #:type-name False)
            (struct true () #:type-name True)
            (: bad (→ True))
            (define (bad) (false))))

  (reject "0-field struct Nil is distinct from unit 1"
          #rx"bad return: expected [(]Vector[)], got Nil"
          '((struct nil () #:type-name Nil)
            (: bad (→ 1))
            (define (bad) (nil))))

  (reject "Bool=(⊕ False True) does not normalize to finite type 2"
          #rx"bad return: expected 2, got [(]⊕ False True[)]"
          '((struct false () #:type-name False)
            (struct true () #:type-name True)
            (define-type Bool (⊕ False True))
            (: bad (→ Bool 2))
            (define (bad b) b)))

  (reject "Finite type 2 cannot stand for Bool=(⊕ False True)"
          #rx"bad return: expected [(]⊕ False True[)], got 2"
          '((struct false () #:type-name False)
            (struct true () #:type-name True)
            (define-type Bool (⊕ False True))
            (: bad (→ 2 Bool))
            (define (bad x) x)))

  (test-case "Conservative single-Word inheritance: ASCII satisfies Copy/Word but is not exported as scalar i32"
    (define mod
      (compile-datums-wasm
       '((struct ascii ([code : i32]) #:type-name ASCII)
         (struct owner ([ptr : (Box i32)]) #:type-name Owner)
         (: keep-copy (∀ ([t : Copy]) (→ t (Values t t))))
         (define (keep-copy x) (values x x))
         (: keep-word (∀ (t) (→ t t)))
         (define (keep-word x) x)
         (: ascii-id (→ ASCII ASCII))
         (define (ascii-id a)
           (let-values ([(a1 a2) (keep-copy a)])
             (keep-word a1)))
         (: owner-id (→ Owner Owner))
         (define (owner-id o) (keep-word o))
         (: probe (→ i32))
         (define (probe)
           (let*-values ([(a) (ascii-id (ascii 65))]
                         [(code) (ascii->values a)]
                         [(o) (owner-id (owner (put (ebox) 7)))]
                         [(b) (owner->values o)]
                         [(eb v) (take b)])
             (debox eb)
             (i32+ code v))))))
    ;; Only probe (i32) is auto-exported; ascii-id and owner-id are not scalar i32 signatures.
    (check-equal? (map wasm-export-name (wasm-module-exports mod)) '("probe")))

  (reject "ASCII requires explicit ascii-unpack before scalar +"
          #rx"expected i32, got ASCII"
          '((struct ascii ([code : i32]) #:type-name ASCII)
            (: bad (→ ASCII i32))
            (define (bad a) (i32+ a 1))))

  (reject "Owner(Box i32) is strictly linear and rejected by Copy polymorphism"
          #rx"keep-copy: type parameter requires a Copy type, got Owner"
          '((struct owner ([ptr : (Box i32)]) #:type-name Owner)
            (: keep-copy (∀ ([t : Copy]) (→ t t)))
            (define (keep-copy x) x)
            (: bad (→ Owner Owner))
            (define (bad o) (keep-copy o))))

  (reject "Owner(Box i32) cannot be dropped"
          #rx"unused linear binding: o"
          '((struct owner ([ptr : (Box i32)]) #:type-name Owner)
            (: bad (→ Owner i32))
            (define (bad o) 0)))

  (reject "Owner(Box i32) cannot be duplicated"
          #rx"linear binding already consumed: o"
          '((struct owner ([ptr : (Box i32)]) #:type-name Owner)
            (: bad (→ Owner (Values Owner Owner)))
            (define (bad o) (values o o))))

  (reject "Finite type 2 remains non-Word (not equated with type-slots = 1)"
          #rx"keep-word: type parameter requires a Word, got 2"
          '((: keep-word (∀ (t) (→ t t)))
            (define (keep-word x) x)
            (: bad (→ 2 2))
            (define (bad x) (keep-word x))))

  (reject "0-field struct Nil remains non-Word"
          #rx"keep-word: type parameter requires a Word, got Nil"
          '((struct nil () #:type-name Nil)
            (: keep-word (∀ (t) (→ t t)))
            (define (keep-word x) x)
            (: bad (→ Nil Nil))
            (define (bad n) (keep-word n))))

  (reject "Direct inline struct self-cycle is rejected"
          #rx"cyclic inline struct layout: Loop"
          '((struct loop ([next : Loop]) #:type-name Loop)))

  (reject "Mutual inline struct cycle is rejected"
          #rx"cyclic inline struct layout"
          '((struct a ([b : B]) #:type-name A)
            (struct b ([a : A]) #:type-name B)))

  (reject "Inline struct cycle through a define-type alias is rejected"
          #rx"cyclic inline struct layout: Bad"
          '((define-type BadAlias Bad)
            (struct bad ([next : BadAlias]) #:type-name Bad)))

  (reject "Inline struct cycle through an unboxed sum arm is rejected"
          #rx"cyclic inline struct layout: Tree"
          '((struct tree ([child : (⊕ 1 Tree)]) #:type-name Tree)))

  (reject "Parameterized declaration-level inline recursion F(a) -> F(Box a) is rejected"
          #rx"cyclic inline struct layout: Nest"
          '((struct (a) nest ([next : (Nest (Box a))]) #:type-name Nest)))

  (reject "Struct field cannot have uninhabited type 0"
          #rx"struct field cannot have uninhabited type 0"
          '((struct dead ([x : 0]) #:type-name Dead)))

  (test-case "Boxed recursive list (define-type (Listof a) (Box (⊕ Nil (Cons a)))) typechecks cleanly"
    (check-not-exn
     (λ ()
       (compile-datums
        '((struct nil () #:type-name Nil)
          (struct (a) cons ([head : a] [tail : (Listof a)]) #:type-name Cons)
          (define-type (Listof a) (Box (⊕ Nil (Cons a))))
          (: mk-nil (∀ (a) (→ (Listof a))))
          (define (mk-nil)
            (put (ebox) (values-at 0 (nil))))
          (: mk-cons (∀ (a) (→ a (Listof a) (Listof a))))
          (define (mk-cons x xs)
            (put (ebox) (values-at 1 (cons x xs)))))))))

  ;; --- Sol review regressions for Issue #22 Stage 1 ---

  (reject "Later struct referencing an invalid inline cycle reports cycle without hanging"
          #rx"cyclic inline struct layout: Loop"
          '((struct loop ([x : Loop]) #:type-name Loop)
            (struct consumer ([x : Loop]) #:type-name Consumer)))

  (reject "Later struct referencing (Box Loop) of an invalid inline cycle reports cycle without hanging"
          #rx"cyclic inline struct layout: Loop"
          '((struct loop ([x : Loop]) #:type-name Loop)
            (struct consumer ([x : (Box Loop)]) #:type-name Consumer)))

  (test-case "Nominal kind checks are independent of declaration order and propagate binder kinds into wrappers"
    (check-not-exn
     (λ ()
       (compile-datums
        '((struct (t) envelope ([v : t]) #:type-name Envelope)
          (struct use ([v : (Envelope ASCII)]) #:type-name Use)
          (struct ascii ([n : i32]) #:type-name ASCII)
          (struct (a) wrap ([v : a]) #:type-name Wrap)
          (struct (a) double-wrap ([v : (Wrap (Wrap a))]) #:type-name DoubleWrap)
          (struct ([a : Copy]) cwrap ([v : a]) #:type-name CWrap)
          (struct ([a : Copy]) double-cwrap ([v : (CWrap (CWrap a))]) #:type-name DoubleCWrap)
          (: unwrap-use (→ Use i32))
          (define (unwrap-use u)
            (ascii->values (envelope->values (use->values u))))
          (: unwrap-dw (∀ (a) (→ (DoubleWrap a) a)))
          (define (unwrap-dw d)
            (wrap->values (wrap->values (double-wrap->values d))))
          (: copy-dcw (∀ ([a : Copy]) (→ (Box (DoubleCWrap a)) (Values (Box (DoubleCWrap a)) (CWrap (CWrap a))))))
          (define (copy-dcw b) (double-cwrap-v b))
          (: probe (→ i32))
          (define (probe)
            (i32+ (unwrap-use (use (envelope (ascii 20))))
               (unwrap-dw (double-wrap (wrap (wrap 22)))))))))))

  (reject "Nested wrapper over non-Copy binder still fails Copy kind bound"
          #rx"CWrap requires a Copy type argument, got [(]Wrap a[)]"
          '((struct (a) wrap ([v : a]) #:type-name Wrap)
            (struct ([a : Copy]) cwrap ([v : a]) #:type-name CWrap)
            (struct (a) bad-wrap ([v : (CWrap (Wrap a))]) #:type-name BadWrap)))

  (reject "Values channel field in struct is rejected"
          #rx"Values is only allowed in top-level return-channel positions"
          '((struct bundle ([components : (Values i32 i32)]) #:type-name Bundle)))

  (test-case "First-class Vector (⊗) and unit 1 fields are valid single-value struct fields"
    (check-not-exn
     (λ ()
       (compile-datums
        '((struct bundle ([components : (⊗ i32 i32)] [u : 1]) #:type-name Bundle)
          (: probe (→ i32))
          (define (probe)
            (let*-values ([(p _u) (bundle->values (bundle (vector 19 23) (vector)))]
                          [(a b) (vector->values p)])
              (i32+ a b))))))))

  (test-case "Unboxed sum fields containing 1 and ⊗ arms remain valid single-value struct fields"
    (check-not-exn
     (λ ()
       (compile-datums
        '((struct holder ([s : (⊕ 1 (⊗ i32 i32))]) #:type-name Holder)
          (: probe (→ i32))
          (define (probe)
            (match/values-at (holder->values (holder (values-at 1 (vector 19 23))))
              [(0 _) 0]
              [(1 p) (let-values ([(a b) (vector->values p)]) (i32+ a b))])))))))

  (reject "Struct field validates Box inhabitedness even inside an unused alias argument"
          #rx"Box and EBox cannot contain uninhabited type 0"
          '((define-type (Ignore t) i32)
            (struct sample ([x : (Ignore (Box 0))]))))

  (reject "Struct field validates nominal Copy kind bounds even inside an unused alias argument"
          #rx"CopyWrap requires a Copy type argument, got [(]Box i32[)]"
          '((define-type (Ignore t) i32)
            (struct ([a : Copy]) copy-wrap ([v : a]) #:type-name CopyWrap)
            (struct sample ([x : (Ignore (CopyWrap (Box i32)))]))))

  ;; --- Bare stack constructors, <ctor>->values, and nested irrefutable struct patterns ---

  (reject "Legacy <ctor>-pack name has been removed"
          #rx"unknown function: point-pack"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ Point))
            (define (bad) (point-pack 1 2))))

  (reject "Legacy <ctor>-unpack name has been removed"
          #rx"unknown function: point-unpack"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ Point (⊗ i32 i32)))
            (define (bad p) (point-unpack p))))

  (test-case "Nested irrefutable struct patterns work in multi-arm sums, 1-arm match/values-at, and hygienic macros"
    (check-not-exn
     (λ ()
       (compile-datums
        '((struct nil () #:type-name Nil)
          (struct point ([x : i32] [y : i32]) #:type-name Point)
          (struct segment ([tag : Nil] [start : Point] [end : Point]) #:type-name Segment)
          (struct owner ([ptr : (Box i32)]) #:type-name Owner)
          (define-syntax match-seg
            (syntax-rules ()
              [(_ seg-expr out-x body)
               (match/values-at seg-expr
                 [(0 (segment (nil) (point out-x y) (point z w)))
                  (i32+ body (i32+ y (i32+ z w)))])]))
          (: sum-seg (→ Segment i32))
          (define (sum-seg s)
            (let ([y 1000])
              (i32+ y (match-seg s x x))))
          (: unwrap-owner-sum (→ (⊕ Owner Nil) i32))
          (define (unwrap-owner-sum u)
            (match/values-at u
              [(0 (owner b))
               (let*-values ([(eb v) (take b)])
                 (debox eb)
                 v)]
              [(1 (nil)) 0])))))))

  (reject "Nested struct pattern rejects unknown constructor"
          #rx"match/values-at pattern bogus is not a declared struct constructor"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ Point i32))
            (define (bad p) (match/values-at p [(0 (bogus x y)) (i32+ x y)]))))

(reject "Nested struct pattern rejects mismatched struct constructor"
          #rx"match/values-at pattern true: expected True, got False"
          '((struct false () #:type-name False)
            (struct true () #:type-name True)
            (define-type Bool (⊕ False True))
            (: bad (→ Bool i32))
            (define (bad b)
              (match/values-at b
                [(0 (true)) 0]
                [(1 (true)) 1]))))

  (reject "Nested struct pattern rejects non-struct scrutinee type"
          #rx"match/values-at pattern point: expected Point, got i32"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ i32 i32))
            (define (bad n) (match/values-at n [(0 (point x y)) (i32+ x y)]))))

  (reject "Nested struct pattern checks field arity"
          #rx"struct pattern point requires 2 field[(]s[)], got 1"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ Point i32))
            (define (bad p) (match/values-at p [(0 (point x)) x]))))

  (reject "Nested struct pattern rejects duplicate leaf binders across sub-patterns"
          #rx"duplicate binding: x"
          '((struct nil () #:type-name Nil)
            (struct point ([x : i32] [y : i32]) #:type-name Point)
            (struct segment ([tag : Nil] [start : Point] [end : Point]) #:type-name Segment)
            (: bad (→ Segment i32))
            (define (bad s)
              (match/values-at s [(0 (segment (nil) (point x y) (point x z))) x]))))

  (reject "Nested struct pattern rejects non-identifier leaf"
          #rx"expected a pattern identifier or [(]ctor pattern ...[)]"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ Point i32))
            (define (bad p) (match/values-at p [(0 (point 1 y)) y]))))

  (reject "Nested struct pattern enforces linear consumption of leaf binders"
          #rx"unused linear binding: b"
          '((struct owner ([ptr : (Box i32)]) #:type-name Owner)
            (: bad (→ Owner i32))
            (define (bad o) (match/values-at o [(0 (owner b)) 0]))))

  (reject "Nested struct pattern forbids duplicating a linear leaf binder"
          #rx"linear binding already consumed: b"
          '((struct owner ([ptr : (Box i32)]) #:type-name Owner)
            (: bad (→ Owner (Values (Box i32) (Box i32))))
            (define (bad o) (match/values-at o [(0 (owner b)) (values b b)]))))
  (test-case "Struct patterns contribute type constraints via unification regardless of arm order"
    (check-not-exn
     (λ ()
       (compile-datums
        '((struct cell ([n : i32]) #:type-name Cell)
          (struct (a) mark ([serial : i32]) #:type-name Mark)
          (struct (a) wrap ([val : a]) #:type-name Wrap)
          (: select (∀ (a) (→ (Mark a) (⊕ (Mark a) a))))
          (define (select m) (values-at 0 m))
          (: order-0-1 (→ i32))
          (define (order-0-1)
            (match/values-at (select (mark 42))
              [(0 m) (mark->values (ann m (Mark Cell)))]
              [(1 (cell n)) n]))
          (: order-1-0 (→ i32))
          (define (order-1-0)
            (match/values-at (select (mark 42))
              [(1 (cell n)) n]
              [(0 m) (mark->values (ann m (Mark Cell)))]))
          (: inferred-from-pattern (→ i32))
          (define (inferred-from-pattern)
            (match/values-at (select (mark 42))
              [(1 (cell n)) n]
              [(0 m) (mark->values m)]))
          (: nested-poly-pattern (→ i32))
          (define (nested-poly-pattern)
            (match/values-at (select (mark 7))
              [(1 (wrap (cell n))) n]
              [(0 m) (mark->values m)])))))))

  (reject "Struct pattern still rejects rigid type parameter"
          #rx"match/values-at pattern cell: expected Cell, got a"
          '((struct cell ([n : i32]) #:type-name Cell)
            (: bad (∀ (a) (→ a i32)))
            (define (bad x) (match/values-at x [(0 (cell n)) n]))))

  (reject "Polymorphic struct pattern checks constructor kind bounds on inferred arguments"
          #rx"cwrap: type parameter requires a Copy type, got [(]Box i32[)]"
          '((struct ([a : Copy]) cwrap ([v : a]) #:type-name CWrap)
            (struct (a) mark ([serial : i32]) #:type-name Mark)
            (: select (∀ (a) (→ (Mark a) (⊕ (Mark a) a))))
            (define (select m) (values-at 0 m))
            (: bad (→ i32))
            (define (bad)
              (match/values-at (select (mark 1))
                [(1 (cwrap b))
                 (let*-values ([(eb n) (take b)])
                   (debox eb)
                   n)]
                [(0 m) (mark->values m)]))))

  ;; --- Sequential match/values desugaring to match/values-at ---

  (test-case "match/values supports 0 arms, 1 arm with nested struct patterns, and multi-arm Bool/Listof"
    (check-not-exn
     (λ ()
       (compile-datums
        '((struct false () #:type-name False)
          (struct true () #:type-name True)
          (define-type Bool (⊕ False True))
          (struct nil () #:type-name Nil)
          (struct point ([x : i32] [y : i32]) #:type-name Point)
          (struct segment ([tag : Nil] [start : Point] [end : Point]) #:type-name Segment)
          (struct (a) cons ([head : a] [tail : (Listof a)]) #:type-name Cons)
          (define-type (Listof a) (Box (⊕ Nil (Cons a))))
          (: zero-elim (→ (⊕ 0 i32) i32))
          (define (zero-elim s)
            (match/values s
              [(z) (match/values z)]
              [(n) n]))
          (: bool->i32 (→ Bool i32))
          (define (bool->i32 b)
            (match/values b
              [((false)) 0]
              [((true)) 1]))
          (: seg-sum (→ Segment i32))
          (define (seg-sum seg)
            (match/values seg
              [((segment (nil) (point x y) (point z w)))
               (i32+ (i32+ x y) (i32+ z w))]))
          (: rev-onto (∀ (a) (→ (Listof a) (Listof a) (Listof a))))
          (define (rev-onto xs acc)
            (let-values ([(eb node) (take xs)])
              (match/values node
                [((nil)) (debox eb) acc]
                [((cons h t))
                 (rev-onto t (put eb (values-at 1 (cons h acc))))]))))))))

  (reject "match/values rejects explicit integer tags in arm patterns"
          #rx"expected a pattern identifier or [(]ctor pattern ...[)]"
          '((: bad (→ (⊕ i32 1) i32))
            (define (bad s)
              (match/values s
                [(0 x) x]
                [(1) 0]))))

  (reject "match/values-at still rejects untagged arms"
          #rx"match/values-at tag must be a non-negative integer literal"
          '((struct false () #:type-name False)
            (struct true () #:type-name True)
            (define-type Bool (⊕ False True))
            (: bad (→ Bool i32))
            (define (bad b)
              (match/values-at b
                [((false)) 0]
                [((true)) 1]))))

  (reject "match/values rejects non-exhaustive arms"
          #rx"non-exhaustive match/values: 2-arm sum [(]⊕ False True[)] requires 2 branch[(]es[)], got 1"
          '((struct false () #:type-name False)
            (struct true () #:type-name True)
            (define-type Bool (⊕ False True))
            (: bad (→ Bool i32))
            (define (bad b)
              (match/values b
                [((false)) 0]))))

  (reject "match/values rejects duplicate leaf binders across nested patterns"
          #rx"duplicate binding: x"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (struct seg2 ([a : Point] [b : Point]) #:type-name Seg2)
            (: bad (→ Seg2 i32))
            (define (bad s)
              (match/values s
                [((seg2 (point x y) (point x z))) x]))))

  (reject "match/values requires at least one body expression per branch"
          #rx"match/values branch requires at least one body expression"
          '((: bad (→ i32 i32))
            (define (bad n)
              (match/values n [(x)]))))

  ;; --- Single-value match (sugar over match/values) ---

  (test-case "match eliminates 0, 1-arm structs/scalars, n-arm sums, and unary-call scrutinees"
    (check-not-exn
     (λ ()
       (compile-datums
     '((struct false () #:type-name False)
       (struct true () #:type-name True)
       (define-type Bool (⊕ False True))
       (struct point ([x : i32] [y : i32]) #:type-name Point)
       (struct nil () #:type-name Nil)
       (struct (a) cons ([head : a] [tail : (Box (⊕ Nil (Cons a)))]) #:type-name Cons)
       (define-type (Listof a) (Box (⊕ Nil (Cons a))))

       (: from-zero (→ (⊕ 0 i32) i32))
       (define (from-zero s)
         (match/values-at s
           [(0 z) (match z)]
           [(1 n) n]))

       (: inc-scalar (→ i32 i32))
       (define (inc-scalar n)
         (match n [x (i32+ x 1)]))

       (: sum-point (→ Point i32))
       (define (sum-point p)
         (match p
           [(point x y) (i32+ x y)]))

       (: make-bool (→ i32 Bool))
       (define (make-bool n)
         (if (i32!= n 0) (values-at 1 (true)) (values-at 0 (false))))

       (: bool->i32 (→ i32 i32))
       (define (bool->i32 n)
         (match (make-bool n)
           [(false) 0]
           [(true) 1]))

       (: rev-onto (∀ (a) (→ (Listof a) (Listof a) (Listof a))))
       (define (rev-onto xs acc)
         (let*-values ([(eb node) (take xs)])
           (match node
             [(nil) (debox eb) acc]
             [(cons h t)
              (rev-onto t (put eb (values-at 1 (cons h acc))))]))))))))

(reject "match rejects multi-value scrutinees"
          #rx"match/values-at tag 0 requires 2 field binding[(]s[)], got 1"
          '((: bad (→ i32))
            (define (bad)
              (match (values 1 2) [x x]))))

  (reject "match rejects empty () pattern"
          #rx"expected a pattern identifier or [(]ctor pattern ...[)]"
          '((: bad (→ 2 i32))
            (define (bad b)
              (match b [() 0] [() 1]))))

  (reject "match rejects duplicate leaf binders across nested struct patterns"
          #rx"duplicate binding: x"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (struct seg2 ([a : Point] [b : Point]) #:type-name Seg2)
            (: bad (→ Seg2 i32))
            (define (bad s)
              (match s
                [(seg2 (point x y) (point x z)) x]))))

  (reject "match requires at least one body expression per branch"
          #rx"bad syntax"
          '((: bad (→ i32 i32))
            (define (bad n)
              (match n [x]))))

;; --- match-let* and match-let*-values prelude macros ---

  (test-case "match-let* handles empty, sequential, nested struct, linear field, and multi-expression bodies"
    (check-not-exn
     (λ ()
       (compile-datums
        '((struct nil () #:type-name Nil)
          (struct point ([x : i32] [y : i32]) #:type-name Point)
          (struct segment ([tag : Nil] [start : Point] [end : Point]) #:type-name Segment)
          (struct owner ([ptr : (Box i32)]) #:type-name Owner)

          (: empty-clauses (→ i32))
          (define (empty-clauses)
            (match-let* ()
              (void)
              42))

          (: nested-and-sequential (→ Segment Owner i32))
          (define (nested-and-sequential seg own)
            (match-let* ([(segment (nil) (point x y) end) seg]
                         [(point ex ey) end]
                         [(owner b) own])
              (void)
              (let*-values ([(eb v) (take b)])
                (debox eb)
                (i32+ (i32+ x y) (i32+ (i32+ ex ey) v))))))))))

  (test-case "match-let*-values destructures multi-value take, 0-value clauses, and sequential dependencies"
    (check-not-exn
     (λ ()
       (compile-datums
        '((struct point ([x : i32] [y : i32]) #:type-name Point)
          (: box-point-sum (→ (Box Point) i32))
          (define (box-point-sum p)
            (match-let*-values ([(eb (point x y)) (take p)]
                                [(_) (debox eb)]
                                [(sum diff) (values (i32+ x y) (i32- y x))])
              (i32+ sum diff))))))))

  (reject "match-let* rejects refutable multi-arm ⊕ as non-exhaustive"
          #rx"non-exhaustive match/values: 2-arm sum [(]⊕ False True[)] requires 2 branch[(]es[)], got 1"
          '((struct false () #:type-name False)
            (struct true () #:type-name True)
            (define-type Bool (⊕ False True))
            (: bad (→ Bool i32))
            (define (bad b)
              (match-let* ([(false) b]) 0))))

  (reject "match-let*-values rejects refutable multi-arm ⊕ as non-exhaustive"
          #rx"non-exhaustive match/values: 2-arm sum [(]⊕ False True[)] requires 2 branch[(]es[)], got 1"
          '((struct false () #:type-name False)
            (struct true () #:type-name True)
            (define-type Bool (⊕ False True))
            (: bad (→ Bool i32))
            (define (bad b)
              (match-let*-values ([((false)) b]) 0))))

  (reject "match-let* rejects wrong struct constructor"
          #rx"match/values-at pattern other: expected Other, got Point"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (struct other ([a : i32] [b : i32]) #:type-name Other)
            (: bad (→ Point i32))
            (define (bad p)
              (match-let* ([(other a b) p]) (i32+ a b)))))

  (reject "match-let* rejects duplicate leaf binders within a pattern"
          #rx"duplicate binding: x"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ Point i32))
            (define (bad p)
              (match-let* ([(point x x) p]) x))))

  (reject "match-let*-values rejects duplicate leaf binders across pattern elements"
          #rx"duplicate binding: x"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ (Box Point) i32))
            (define (bad p)
              (match-let*-values ([(x (point x y)) (take p)])
                (debox x)
                y))))

  (reject "match-let* rejects missing body expression"
          #rx"bad syntax"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ Point i32))
            (define (bad p)
              (match-let* ([(point x y) p])))))

  (reject "match-let*-values rejects missing body expression"
          #rx"bad syntax"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ (Box Point) i32))
            (define (bad p)
              (match-let*-values ([(eb (point x y)) (take p)])))))

  (for ([kw (in-list '(match-let* match-let*-values))])
    (reject (format "~a is reserved as a function name" kw)
            #rx"reserved function name"
            `((: ,kw (→ i32)) (define (,kw) 0))))

  ;; --- Uninhabited arm omission & type-directed match/values ---

  (test-case "uninhabited-type? identifies 0, zero-factor products, and all-0 sums"
    (check-true (uninhabited-type? '0))
    (check-true (uninhabited-type? '(Vector 0 i32)))
    (check-true (uninhabited-type? '(⊕ 0 0)))
    (check-true (uninhabited-type? '(⊕ 0 (Vector 0 i32))))
    (check-false (uninhabited-type? '(Vector)))
    (check-false (uninhabited-type? 2))
    (check-false (uninhabited-type? 'i32))
    (check-false (uninhabited-type? '(⊕ 0 i32)))
    (check-false (uninhabited-type? (unknown)))
    (check-false (uninhabited-type? (rigid 'a 'Type))))

  (test-case "Sparse tag sums route omitted uninhabited arms directly to trap in br_table"
    (define wat
      (compile-datums
       '((define-type Sparse (⊕ 0 0 i32 0 0 (Box i32)))
         (: eval-at (→ Sparse i32))
         (define (eval-at s)
           (match/values-at s
             [(2 n) n]
             [(5 b)
              (match-let*-values ([(eb v) (take b)])
                (debox eb)
                v)]))
         (: eval-match (→ Sparse i32))
         (define (eval-match s)
           (match s
             [n n]
             [b
              (match-let*-values ([(eb v) (take b)])
                (debox eb)
                v)])))))
    ;; br_table should have 6 tag entries + default trap, routing tags 0, 1, 3, 4 straight to trap.
    (check-regexp-match #rx"br_table [$]trap[0-9]+ [$]trap[0-9]+ [$]arm[0-9]+ [$]trap[0-9]+ [$]trap[0-9]+ [$]arm[0-9]+ [$]trap[0-9]+" wat))

  (test-case "Result ok 0, zero-factor arms, and all-uninhabited sums work with match/values-at, match, and match-let*"
    (define wat
      (compile-datums
       '((define-type (Result ok err) (⊕ err ok))
         (: unwrap-at (→ (Result i32 0) i32))
         (define (unwrap-at r)
           (match/values-at r [(1 v) v]))
         (: unwrap-match (→ (Result i32 0) i32))
         (define (unwrap-match r)
           (match r [v v]))
         (: unwrap-match-let (→ (Result i32 0) i32))
         (define (unwrap-match-let r)
           (match-let* ([v r]) (i32+ v 1)))
         (: unwrap-generic-2arm (→ (Result i32 0) i32))
         (define (unwrap-generic-2arm r)
           (match r
             [e (absurd e)]
             [v v]))
         (: omit-zero-factor-at (→ (⊕ (⊗ 0 i32) i32) i32))
         (define (omit-zero-factor-at s)
           (match/values-at s [(1 n) n]))
         (: omit-zero-factor-match (→ (⊕ (⊗ 0 i32) i32) i32))
         (define (omit-zero-factor-match s)
           (match s [n n]))
         (: all-dead-at (→ (⊕ 0 0) (Box i32) i32))
         (define (all-dead-at s b)
           (match/values-at s))
         (: all-dead-match (→ (⊕ 0 0) (Box i32) i32))
         (define (all-dead-match s b)
           (match s)))))
    (check-regexp-match #rx"unreachable" wat))

  (reject "Omitting an inhabited arm in match/values-at still fails non-exhaustive check"
          #rx"non-exhaustive match/values-at; missing tag[(]s[)]: 5"
          '((define-type Sparse (⊕ 0 0 i32 0 0 (Box i32)))
            (: bad (→ Sparse i32))
            (define (bad s)
              (match/values-at s [(2 n) n]))))

  (reject "Wrong arm count in match/values on sparse sum (neither K nor N) is rejected clearly"
          #rx"match/values on 6-arm sum [(]⊕ 0 0 i32 0 0 [(]Box i32[)][)] requires 2 inhabited branch[(]es[)] [(]or all 6[)], got 3"
          '((define-type Sparse (⊕ 0 0 i32 0 0 (Box i32)))
            (: bad (→ Sparse i32))
            (define (bad s)
              (match s
                [a 0]
                [b 1]
                [c 2]))))

  ;; --- Zero-allocation ZST boxes ---

  (test-case "zero-slot-object? distinguishes ZSTs from non-ZSTs and multi-variant sums"
    (define-values (nominals _ops)
      (parse-nominals
       (list #'(struct nil () #:type-name Nil)
             #'(struct pair-nil ([a : Nil] [b : Nil]) #:type-name PairNil)
             #'(struct point ([x : i32] [y : i32]) #:type-name Point))))
    (define Nil (list (hash-ref nominals 'Nil)))
    (define PairNil (list (hash-ref nominals 'PairNil)))
    (define Point (list (hash-ref nominals 'Point)))
    (check-true (zero-slot-object? '(Vector)))
    (check-true (zero-slot-object? void-type))
    (check-true (zero-slot-object? Nil))
    (check-true (zero-slot-object? PairNil))
    (check-true (zero-slot-object? `(Vector ,Nil ,Nil)))
    (check-false (zero-slot-object? 'i32))
    (check-false (zero-slot-object? 2))
    (check-false (zero-slot-object? Point))
    (check-false (zero-slot-object? '0))
    (check-false (zero-slot-object? `(⊕ ,Nil ,Nil))))

  (test-case "ZST boxes pass through ∀(t) as 1-Word linear handles with zero allocator buckets"
    (define wat
      (compile-datums
       '((struct nil () #:type-name Nil)
         (struct pair-nil ([a : Nil] [b : Nil]) #:type-name PairNil)
         (struct unit () #:type-name Unit)
         (: id (∀ (t) (→ t t)))
         (define (id x) x)
         (: zst-poly-probe (→ i32))
         (define (zst-poly-probe)
           (let*-values ([(b1) (id (put (ann (ebox) (EBox 1)) (vector)))]
                         [(eb1 _u) (take b1)]
                         [(_) (debox (id eb1))]
                         [(bn) (id (put (ebox) (nil)))]
                         [(ebn _n) (take bn)]
                         [(_) (debox ebn)]
                         [(bp) (id (pair-nil-put (ebox) (nil) (nil)))]
                         [(bp _a) (pair-nil-a bp)]
                         [(bp) (pair-nil-set-b bp (nil))]
                         [(ebp _a2 _b2) (pair-nil-take bp)]
                         [(_) (debox ebp)]
                         [(bu) (id (put (ebox) (unit)))])
             (let-values ([(ebu uv) (take bu)])
               (match uv
                 [(unit) (debox ebu) 42])))))))
    (check-false (regexp-match? #rx"[$]alloc-|[$]free-|[$]free-head-" wat))
    (check-regexp-match #rx"[(]i32[.]const 1[)]" wat)
    (check-regexp-match #rx"[(]drop[)]" wat)
    (check-regexp-match #rx"export \"zst-poly-probe\"" wat))

  ;; --- Built-in Boolean, tightened if, cond, and 19 trap-free Wasm 32-bit primitives ---

  (test-case "Boolean is a 1-slot Word + Copy non-scalar type distinct from i32 and finite type 2"
    (check-equal? (normalize-stack-type #'Boolean) 'Boolean)
    (check-equal? (type-slots 'Boolean) 1)
    (check-true (word-type? 'Boolean))
    (check-true (copyable-type? 'Boolean))
    (check-true (stack-type? 'Boolean))
    (check-false (scalar-type? 'Boolean))
    (check-false (zero-slot-object? 'Boolean))
    (check-not-equal? 'Boolean 'i32)
    (check-not-equal? 'Boolean 2)

    (define mod
      (compile-datums-wasm
       '((struct flag ([active : Boolean] [code : i32]) #:type-name Flag)
         (: keep-word (∀ (t) (→ t t)))
         (define (keep-word x) x)
         (: dup-copy (∀ ([t : Copy]) (→ t (Values t t))))
         (define (dup-copy x) (values x x))
         (: bool-id (→ Boolean Boolean))
         (define (bool-id b)
           (let-values ([(b1 b2) (dup-copy b)])
             (if b1 (keep-word b2) #f)))
         (: bool-probe (→ i32))
         (define (bool-probe)
           (let*-values ([(bb) (put (ebox) (bool-id #t))]
                         [(bb p) (peek bb)]
                         [(eb v) (take bb)]
                         [(_) (debox eb)]
                         [(f) (flag p 40)]
                         [(act c) (flag->values f)])
             (cond
               [(if act v #f) (i32+ c 2)]
               [else 0]))))))
    ;; Only bool-probe (i32) is auto-exported; bool-id (Boolean -> Boolean) is not scalar-exported.
    (check-equal? (map wasm-export-name (wasm-module-exports mod)) '("bool-probe")))

  (test-case "All 19 trap-free Wasm 32-bit primitives typecheck and lower to expected Wasm instructions"
    (define wat
      (compile-datums
       '((: bool->i32 (→ Boolean i32))
         (define (bool->i32 b) (if b 1 0))
         (: prims-probe (→ i32 i32 i32))
         (define (prims-probe a b)
           (let* ([arith (i32+ (i32- (i32* a b) (i32and a b))
                               (i32xor (i32or a b) (i32shl a b)))]
                  [shifts (i32+ (s32shr a b) (u32shr a b))]
                  [cmps (i32+ (bool->i32 (i32= a b))
                              (i32+ (bool->i32 (i32!= a b))
                                    (i32+ (bool->i32 (s32< a b))
                                          (i32+ (bool->i32 (s32<= a b))
                                                (i32+ (bool->i32 (s32> a b))
                                                      (i32+ (bool->i32 (s32>= a b))
                                                            (i32+ (bool->i32 (u32< a b))
                                                                  (i32+ (bool->i32 (u32<= a b))
                                                                        (i32+ (bool->i32 (u32> a b))
                                                                              (bool->i32 (u32>= a b)))))))))))])
             (i32+ arith (i32+ shifts cmps)))))))
    (for ([op (in-list '("i32.add" "i32.sub" "i32.mul"
                         "i32.and" "i32.or" "i32.xor" "i32.shl"
                         "i32.shr_s" "i32.shr_u"
                         "i32.eq" "i32.ne"
                         "i32.lt_s" "i32.le_s" "i32.gt_s" "i32.ge_s"
                         "i32.lt_u" "i32.le_u" "i32.gt_u" "i32.ge_u"))])
      (check-regexp-match (regexp (regexp-quote op)) wat)))

  (reject "if rejects raw i32 condition"
          #rx"if condition: expected Boolean, got i32"
          '((: bad (→ i32 i32))
            (define (bad x) (if x 1 0))))

  (reject "cond rejects raw i32 test"
          #rx"if condition: expected Boolean, got i32"
          '((: bad (→ i32 i32))
            (define (bad x)
              (cond
                [x 1]
                [else 0]))))

  (reject "cond requires a final else clause"
          #rx"bad syntax"
          '((: bad (→ Boolean i32))
            (define (bad b)
              (cond
                [b 1]))))

  (reject "Boolean is distinct from i32 in arithmetic"
          #rx"expected i32, got Boolean"
          '((: bad (→ Boolean i32))
            (define (bad b) (i32+ b 1))))

  (reject "Boolean is distinct from finite type 2"
          #rx"bad return: expected 2, got Boolean"
          '((: bad (→ Boolean 2))
            (define (bad b) b)))

  (reject "Finite type 2 is distinct from Boolean"
          #rx"bad return: expected Boolean, got 2"
          '((: bad (→ 2 Boolean))
            (define (bad x) x)))

  (reject "Boolean is reserved as a type alias name"
          #rx"reserved type name: Boolean"
          '((define-type Boolean i32)))

  (reject "cond is reserved as a function name"
          #rx"reserved function name"
          '((: cond (→ i32))
            (define (cond) 0)))

  (reject "Legacy + primitive has been removed"
          #rx"unknown function: [+]"
          '((: bad (→ i32))
            (define (bad) (+ 1 2))))

  (reject "Legacy - primitive has been removed"
          #rx"unknown function: -"
          '((: bad (→ i32))
            (define (bad) (- 3 1))))

  (reject "Legacy < primitive has been removed"
          #rx"unknown function: <"
          '((: bad (→ Boolean))
            (define (bad) (< 1 2))))

  ;; --- Typed Racket–aligned arrows (→ / ->), built-in type aliases, and not/and/or ---

  (test-case "Typed Racket–aligned aliases normalize to canonical internal types and interoperate seamlessly"
    (check-equal? (normalize-stack-type #'Void) void-type)
    (check-equal? (normalize-stack-type #'Nothing) '0)
    (check-equal? (normalize-stack-type #'1) '(Vector))
    (check-equal? (normalize-signature #'(→ (Values))) '(→ () (Values)))
    (check-equal? (normalize-signature #'(→ (Values i32))) '(→ () i32))
    (check-equal? (normalize-signature #'(→ (Values i32 Boolean))) '(→ () (Values i32 Boolean)))
    (check-equal? (normalize-stack-type #'(⊗ i32 Boolean)) '(Vector i32 Boolean))
    (check-equal? (normalize-stack-type #'(U)) '0)
    (check-equal? (normalize-stack-type #'(⊎)) '0)
    (check-equal? (normalize-stack-type #'(U i32)) 'i32)
    (check-equal? (normalize-stack-type #'(⊎ i32)) 'i32)
    (check-equal? (normalize-stack-type #'(U 1 1)) 2)
    (check-equal? (normalize-stack-type #'(⊎ 1 1)) 2)
    (check-equal? (normalize-stack-type #'(U i32 i32)) '(⊕ i32 i32))
    (check-equal? (normalize-stack-type #'(⊎ i32 Boolean)) '(⊕ i32 Boolean))
    (check-equal? (normalize-stack-type #'(U (U i32 1) i32)) '(⊕ (⊕ i32 (Vector)) i32))
    (check-equal? (normalize-stack-type #'(Boxof i32)) '(Box i32))
    (check-equal? (normalize-stack-type #'(Empty-Boxof i32)) '(EBox i32))
    (check-equal? (normalize-scheme #'(All (t) (-> t (Boxof t))))
                  (normalize-scheme #'(∀ (t) (→ t (Box t)))))
    (check-equal? (normalize-signature #'(-> (Empty-Boxof Void) Void))
                  (normalize-signature #'(→ (EBox Void) Void)))
    (check-equal? (normalize-signature #'(-> (U Nothing i32) (Values i32 i32)))
                  (normalize-signature #'(→ (⊕ 0 i32) (Values i32 i32))))
    (check-equal? (normalize-signature #'(-> (⊎ Nothing i32) (Values i32 i32)))
                  (normalize-signature #'(→ (⊕ 0 i32) (Values i32 i32))))

    (define wat
      (compile-datums
       '((: mk-box (All (t) (-> t (Boxof t))))
         (define (mk-box x) (put (ebox) x))
         (: free-empty (All (t) (-> (Empty-Boxof t) Void)))
         (define (free-empty eb) (debox eb))
         (: unwrap (All (t) (-> (Box t) t)))
         (define (unwrap b)
           (match-let*-values ([(eb v) (take b)])
             (free-empty eb)
             v))
         (: unwrap-live (-> (U Nothing i32) i32))
         (define (unwrap-live s)
           (match s [n n]))
         (: tr-probe (-> (Values i32 i32)))
         (define (tr-probe)
           (let ([b (mk-box 42)])
             (values (unwrap b)
                     (unwrap-live (values-at 1 7))))))))
    (check-regexp-match #rx"export \"tr-probe\"" wat))

  (reject "Linear arrow ⊸ is reserved and rejected in v0.1 top-level signatures"
          #rx"expected [(]→ Arg ... Ret[)] or [(]-> Arg ... Ret[)]"
          '((: bad (⊸ i32 i32))
            (define (bad x) x)))

  (for ([bad-type-name (in-list '(Boxof Empty-Boxof Values U ⊎ Void Nothing All → -> ⊸))])
    (reject (format "~a is reserved as a type alias name" bad-type-name)
            #rx"reserved type name"
            `((define-type ,bad-type-name i32))))

  (for ([kw (in-list '(define-syntax-rule and or))])
    (reject (format "~a is reserved as a function name" kw)
            #rx"reserved function name"
            `((: ,kw (→ i32)) (define (,kw) 0))))

  (reject "not cannot be redefined as a user function"
          #rx"cannot redefine a primitive"
          '((: not (→ Boolean Boolean))
            (define (not b) b)))

  (test-case "not lowers to i32.eqz and singleton and/or lower via ann with no redundant if"
    (define wat
      (compile-datums
       '((: neg (→ Boolean Boolean))
         (define (neg b) (not b))
         (: id-and (→ Boolean Boolean))
         (define (id-and b) (and b))
         (: id-or (→ Boolean Boolean))
         (define (id-or b) (or b)))))
    (check-regexp-match #rx"[(]i32[.]eqz[)]" wat)
    (check-false (regexp-match? #rx"[(]if " wat)))

  (reject "not rejects non-Boolean argument"
          #rx"not argument 1: expected Boolean, got i32"
          '((: bad (→ i32 Boolean))
            (define (bad x) (not x))))

  (reject "and rejects non-Boolean operand"
          #rx"ann: expected Boolean, got i32"
          '((: bad (→ Boolean i32 Boolean))
            (define (bad b x) (and b x))))

  (reject "singleton and rejects non-Boolean scalar"
          #rx"ann: expected Boolean, got i32"
          '((: bad (→ i32))
            (define (bad) (and 42))))

  (reject "singleton or rejects non-Boolean scalar"
          #rx"ann: expected Boolean, got i32"
          '((: bad (→ i32))
            (define (bad) (or 43))))

  (reject "singleton and rejects multi-value operand"
          #rx"ann: expected 1 value[(]s[)], got 2"
          '((: bad (→ (Values i32 i32)))
            (define (bad) (and (values 7 9)))))

  (reject "singleton or rejects multi-value operand"
          #rx"ann: expected 1 value[(]s[)], got 2"
          '((: bad (→ (Values i32 i32)))
            (define (bad) (or (values 7 9)))))

  (reject "singleton and rejects linear handle"
          #rx"ann: expected Boolean, got [(]Box i32[)]"
          '((: bad (→ (Boxof i32)))
            (define (bad) (and (put (ebox) 19)))))

  (reject "singleton or rejects linear handle"
          #rx"ann: expected Boolean, got [(]Box i32[)]"
          '((: bad (→ (Boxof i32)))
            (define (bad) (or (put (ebox) 19)))))

  (reject "and rejects an outer linear handle consumed only in the short-circuited rhs"
          #rx"if branches consume different linear bindings"
          '((: consume-eb (→ (EBox i32) Boolean))
            (define (consume-eb eb) (debox eb) #t)
            (: bad (→ Boolean (EBox i32) Boolean))
            (define (bad flag eb) (and flag (consume-eb eb)))))

  (reject "or rejects an outer linear handle consumed only in the short-circuited rhs"
          #rx"if branches consume different linear bindings"
          '((: consume-eb (→ (EBox i32) Boolean))
            (define (consume-eb eb) (debox eb) #t)
            (: bad (→ Boolean (EBox i32) Boolean))
            (define (bad flag eb) (or flag (consume-eb eb)))))

)
