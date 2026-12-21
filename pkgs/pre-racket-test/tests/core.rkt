#lang racket/base

(require racket/match
         rackunit
         pre-racket/private/ast
         pre-racket/private/types
         pre-racket/private/structs
         pre-racket/private/wasm-ir
         "support.rkt")

(module+ test
  (define aggregate 'Aggregate)
  (define aggregate-declaration
    '(struct aggregate ([value : i32] [handle : (Box i32)]) #:type-name Aggregate))

  (test-case "Let, let*, let*-values, and begin lower to the same WAT as explicit let-values"
    (define (compile-body body)
      (compile-datums `((: example (→ i32)) (define (example) ,body))))
    (define examples
      '(((begin 1) 1)
        ((let* () 1) 1)
        ((let*-values () 1) 1)
        ((begin (void) (void) 1)
         (let-values ([() (void->values (void))]) (let-values ([() (void->values (void))]) 1)))
        ((let* () (void) 1) (let-values ([() (void->values (void))]) 1))
        ((let ([x 1]) x) (let-values ([(x) 1]) x))
        ((let* ([x 1]) x) (let-values ([(x) 1]) x))
        ((let* ([x 1]) (void) x) (let-values ([(x) 1]) (let-values ([() (void->values (void))]) x)))
        ((let* ([x 1] [y (i32+ x 2)] [x (i32+ x y)]) (void) (i32+ x y))
         (let-values ([(x) 1])
           (let-values ([(y) (i32+ x 2)])
             (let-values ([(x) (i32+ x y)])
               (let-values ([() (void->values (void))]) (i32+ x y))))))
        ((let*-values ([(x y) (values 1 2)] [() (values)] [(z) (i32+ x y)]) (void) z)
         (let-values ([(x y) (values 1 2)])
           (let-values ([() (values)])
             (let-values ([(z) (i32+ x y)])
               (let-values ([() (void->values (void))]) z)))))))
    (for ([example (in-list examples)])
      (match-define (list surface core) example)
      (check-equal? (compile-body surface) (compile-body core))))

  (test-case "Invalid binding, sequencing, and value forms are rejected"
    (for ([example (in-list
                    (list (list '(let ([x 1] [y 2]) (i32+ x y)) #rx"bad syntax")
                          (list '(let () 1) #rx"bad syntax")
                          (list '(let ([x 1])) #rx"bad syntax")
                          (list '(let ([(⊗ a b) (values 1 2)]) a) #rx"expected binding identifiers")
                          (list '(let* ([(⊗ a b) (values 1 2)]) a) #rx"expected binding identifiers")
                          (list '(let-values ([(x) 1] [(y) 2]) (i32+ x y)) #rx"let-values requires exactly one")
                          (list '(let-values () 1) #rx"let-values requires exactly one")
                          (list '(let-values ([(x) 1]) (values) x) #rx"let-values requires exactly one")
                          (list '(let-values ([(x) 1])) #rx"let-values requires exactly one")
                                                    (list '(let*-values ([(x) 1])) #rx"bad syntax")
                          (list '(begin) #rx"bad syntax")
                          (list '(let* ([x 1])) #rx"bad syntax")
                          (list '(⊗) #rx"invalid expression")
                          (list '(⊗ 1 2) #rx"invalid expression")))])
      (match-define (list body message) example)
      (check-exn (λ (exn) (and (exn:fail:syntax? exn) (regexp-match? message (exn-message exn))))
                 (λ () (compile-datums `((: bad (→ i32)) (define (bad) ,body)))))))

  (test-case "Binding, sequencing, and value keywords are reserved function names"
    (for ([name (in-list '(let* let-values let*-values values begin))])
      (check-exn #rx"reserved function name"
                 (λ () (parse-module (list #`(: #,name (→ i32)) #`(define (#,name) 1)))))))

  (test-case "Surface signatures normalize to two-layer Value/Channel arrows"
    (define forms
      '((: start (→ i32))
        (define (start) 1)
        (: pair (→ i32 i32 (Values i32 i32)))
        (define (pair x y) (values x y))
        (: vec-pair (→ i32 i32 (⊗ i32 i32)))
        (define (vec-pair x y) (list x y))
        (: done (→ (Values)))
        (define (done) (values))
        (: unit-val (→ (List)))
        (define (unit-val) (list))))
    (check-equal? (map definition-scheme
                       (program-definitions (parse-module (map (λ (form) (datum->syntax #f form)) forms))))
                  '((∀ () (→ () i32))
                    (∀ () (→ (i32 i32) (Values i32 i32)))
                    (∀ () (→ (i32 i32) (List i32 i32)))
                    (∀ () (→ () (Values)))
                    (∀ () (→ () (List))))))

  (test-case "Scheme normalization expands shorthand and preserves canonical schemes"
    ;; The source qualifier Reg selects the unchanged internal Word class.
    (define expected '(∀ ([t : Word] [u : Type]) (→ ((EBox t) u) (Values (Box t) u))))
    (check-equal? (normalize-scheme #'(∀ ([t : Reg] [u : Type]) (→ (EBox t) u (Values (Box t) u))))
                  expected)
    (check-equal? (normalize-scheme #'(∀ ([t : Reg] [u : Type]) (→ (EBox t) u (⊗ (Box t) u))))
                  '(∀ ([t : Word] [u : Type]) (→ ((EBox t) u) (List (Box t) u))))
    (check-equal? (normalize-scheme #'(→ i32 i32 i32))
                  '(∀ () (→ (i32 i32) i32))))

  (test-case "Scheme normalization rejects invalid declarations before instantiation"
    (for ([malformed (in-list (list #'(∀ ([t : Reg] [t : Type]) (→ (EBox t)))
                                    #'(∀ ([t : Unrestricted]) (→ (EBox t)))
                                    #'(∀ ([t : Reg]) (→ (EBox u)))
                                    #'(∀ ([t : Reg]) (→ (EBox t t)))))])
      (check-exn exn:fail:syntax? (λ () (normalize-scheme malformed)))))

  (test-case "Schemes preserve explicit kinds and reject bare parameters"
    (define scheme (normalize-scheme #'(∀ ([a : Reg] [b : Type] [c : Copy])
                                         (→ a b c (⊗ a b c)))))
    (define-values (bindings arrow) (scheme-parts scheme))
    (check-equal? bindings '([a : Word] [b : Type] [c : Copy]))
    (check-equal? arrow '(→ (a b c) (List a b c)))
    (check-equal? (instantiate-signature scheme values)
                  '(→ (Word Type Copy) (List Word Type Copy)))
    (check-exn #rx"missing kind annotation on type parameter a"
               (λ () (normalize-scheme #'(∀ (a) (→ a a))))))

  (test-case "Zero-input signatures are distinct from 1 / (List) single-parameter signatures"
    (check-equal? (normalize-signature #'(→ (EBox i32))) '(→ () (EBox i32)))
    (check-equal? (normalize-signature #'(→ 1 (EBox i32))) '(→ (1) (EBox i32)))
    (for ([source (in-list (list #'(→ (⊗) (EBox i32))
                                 #'(→ (List) (EBox i32))))])
      (check-equal? (normalize-signature source) '(→ ((List)) (EBox i32)))))

  (test-case "Word representation and copyability are independent of pointee layout"
    (define-values (nominals _ops) (parse-nominals (list (datum->syntax #f aggregate-declaration))))
    (define object (list (hash-ref nominals aggregate)))
    (check-true (copyable-type? 'i32))
    (for ([type (in-list (list `(Box ,object)
                               `(EBox ,object)
                               (rigid 't 'Type) (rigid 't 'Word) (unknown)))])
      (check-true (word-type? type))
      (check-false (copyable-type? type))
      (check-equal? (type-layout type) (layout 4 4 '())))
    (define copy (rigid 't 'Copy))
    (check-true (copyable-type? copy))
    (check-true (word-type? copy))
    (check-equal? (type-layout copy) (layout 4 4 '()))
    (check-false (copyable-type? `(Box ,copy)))
    (check-true (word-type? 't '(t)))
    (check-equal? (type-layout 't '(t)) (layout 4 4 '()))
    (check-false (word-type? object))
    (check-false (copyable-type? object)))

  (test-case "Nominal layout computes field offsets and leaves unknown objects unsized"
    (define-values (nominals _ops)
      (parse-nominals
       (list (datum->syntax #f aggregate-declaration)
             #'(struct ([a : Reg] [b : Reg]) pair ([fst : a] [snd : b]) #:type-name Pair)
             #'(struct triple ([x : i32] [y : (Box Aggregate)] [z : i32])))))
    (define object (list (hash-ref nominals aggregate)))
    (check-equal? (type-layout object) (layout 8 4 '(0 4)))
    (check-equal? (type-layout (list (hash-ref nominals 'triple))) (layout 12 4 '(0 4 8)))
    (check-equal? (type-layout (cadr (normalize-type #'(Box (Pair i32 (Box i32))) '() nominals)))
                  (layout 8 4 '(0 4)))
    (check-false (type-layout 'opaque-object))
    (check-false (fixed-slot-layout? 'opaque-object))
    (check-false (fixed-slot-layout? object))
    (check-true (fixed-slot-layout? `(Box ,object))))

  (test-case "Structure operations lower to field offsets and size-specific calls"
    (define wat (compile-datums structure-program))
    (check-regexp-match #rx"[(]i32.load offset=4[)]" wat)
    (check-regexp-match #rx"[(]i32.store offset=4[)]" wat)
    (for ([size (in-list '(4 8))])
      (check-regexp-match (regexp (format "[$]free-head-~a" size)) wat)
      (check-regexp-match (regexp (format "[(]call [$]alloc-~a[)]" size)) wat)
      (check-regexp-match (regexp (format "[(]call [$]free-~a[)]" size)) wat))
    (check-false (regexp-match? #rx"[$]free-head-12" wat)))

  (test-case "Type headers support forward and mutually recursive references through handles"
    (check-not-exn
     (λ () (compile-datums
            '((: relay (→ (Box Left) (Box Left)))
              (define (relay x) x)
              (struct left ([next : (EBox Right)]) #:type-name Left)
              (struct right ([next : (Box Left)]) #:type-name Right))))))

  (test-case "Explicit structure kinds are preserved and sizes stay independent of type arguments"
    (define-values (types ops)
      (parse-nominals (list #'(struct ([a : Copy] [b : Reg]) tagged
                                  ([etag : a] [val : b] [salt : i32]) #:type-name Tagged))))
    (define-values (read-binders _) (scheme-parts (nominal-operation-scheme (hash-ref ops 'tagged-val))))
    (define-values (ctor-binders _arrow) (scheme-parts (nominal-operation-scheme (hash-ref ops 'tagged))))
    (check-equal? read-binders '([a : Copy] [b : Copy]))
    (check-equal? ctor-binders '([a : Copy] [b : Word]))
    (check-equal? (type-layout (cadr (normalize-type #'(Box (Tagged i32 (Box i32))) '() types)))
                  (layout 12 4 '(0 4 8))))

  (test-case "All type keywords are reserved as quantifier names"
    (for ([name (in-list '(i32 Boolean Box Boxof EBox Empty-Boxof Struct Values U ⊎ Void Nothing struct match values let-values let*-values ⊗ → -> ⊸ ∀ All Type Word Copy))])
      (check-exn #rx"reserved type name"
                 (λ () (normalize-scheme #`(∀ ([#,name : Reg]) (→ i32)))))))

  (test-case "Direct signature instantiation checks the arrow and variable scope"
    (check-exn exn:fail:contract?
               (λ () (instantiate-signature '(∀ () (oops i32)) gensym)))
    (check-exn #rx"substitute-type: unbound type variable"
               (λ () (instantiate-signature '(∀ () (→ () (Box t))) gensym))))

  (test-case "Climb lowers to a single self-recursive Wasm function"
    (match-define `(module ,fields ...) (read (open-input-string (compile-datums climb-program))))
    (define functions (filter (λ (field) (eq? (car field) 'func)) fields))
    (check-equal? (map cadr functions) '($alloc-4 $free-4 $box $unbox $climb $probe))
    (check-regexp-match #rx"[(]call [$]climb[)]" (format "~s" (list-ref functions 4))))

  (test-case "Aggregate handles pass through Word polymorphism and fit in a fixed slot"
    (define wat
      (compile-datums
       `(,aggregate-declaration
         (: identity (∀ ([t : Reg]) (→ t t)))
         (define (identity x) x)
         (: relay (→ (Box Aggregate) (EBox Aggregate)
                     (Values (Box Aggregate) (EBox Aggregate))))
         (define (relay b eb)
           (let*-values ([(slot handle) (take (put (ebox) (identity eb)))])
             (debox slot)
             (values (identity b) handle))))))
    (check-regexp-match #rx"[(]result i32 i32[)]" wat)
    (check-false (regexp-match? #rx"export" wat)))

  (test-case "Different instantiations share one Wasm function per definition"
    (match-define `(module ,fields ...) (read (open-input-string (compile-datums polymorphic-program))))
    (define user-functions
      (for/list ([field (in-list fields)]
                 #:when (match field
                          [`(func ,id ,_ ...)
                           (not (regexp-match? #rx"^[$](?:alloc|free)-[0-9]+$" (symbol->string id)))]
                          [_ #f]))
        (cadr field)))
    (check-equal? user-functions '($box $unbox $flip $new-slot $polymorphic-demo))
    (check-equal? (filter (λ (field) (eq? (car field) 'export)) fields)
                  '((export "polymorphic-demo" (func $polymorphic-demo)))))

  (test-case "Copy bindings can be duplicated, discarded, peeked, and passed to Word and Type"
    (define wat (compile-datums copy-kind-program))
    (match-define `(module ,fields ...) (read (open-input-string wat)))
    (check-equal? (filter (λ (field) (eq? (car field) 'export)) fields)
                  '((export "copy-probe" (func $copy-probe)))))

  (test-case "Quantified signatures share each parameter within one fresh instance"
    (define scheme '(∀ ([a : Type] [b : Type]) (→ ((Box (EBox a)) b) (Values b (Box a)))))
    (match-define `(→ ((Box (EBox ,a)) ,b) (Values ,result-b (Box ,result-a)))
      (instantiate-signature scheme gensym))
    (check-eq? a result-a)
    (check-eq? b result-b)
    (check-not-eq? a b)
    (match-define `(→ ((Box (EBox ,next-a)) ,next-b) ,_)
      (instantiate-signature scheme gensym))
    (check-not-eq? a next-a)
    (check-not-eq? b next-b))

  (test-case "The empty scheme instantiates its monomorphic arrow without fresh variables"
    (define arrow '(→ ((Box i32)) (Values (EBox i32) i32)))
    (check-equal? (instantiate-signature `(∀ () ,arrow)
                                         (λ (_) (fail-check "expected no fresh variables")))
                  arrow))

  (test-case "Instantiation requires explicit binders in a signature scheme"
    (for ([noncanonical (in-list '((∀ (t) (→ () (EBox t)))
                                    (→ (i32) i32)))])
      (check-exn exn:fail:contract? (λ () (instantiate-signature noncanonical gensym)))))

  (test-case "Demo checks and emits scalar-only exports"
    (define wat (demo-wat))
    (check-regexp-match #rx"lifecycle" wat)
    (check-regexp-match #rx"[(]result i32 i32 i32[)]" wat)
    (check-regexp-match #rx"i32.lt_s" wat)
    (check-false (regexp-match? #rx"Box|EBox" wat))
    (check-false (regexp-match? #rx"export \"(?:inc-box|put-abs|replace-inner)\"" wat)))

  (test-case "inc-box emits a single load and store, with no allocator call"
    (define wat
      (compile-datums
       '((: inc-box (→ (Box i32) (Box i32)))
         (define (inc-box b)
           (let-values ([(eb v) (take b)]) (put eb (i32+ v 1)))))))
    (define function (cadr (regexp-split #rx"[$]inc-box" wat)))
    (check-equal? (length (regexp-match* #rx"i32.load" function)) 1)
    (check-equal? (length (regexp-match* #rx"i32.store" function)) 1)
    (check-false (regexp-match? #rx"call" function)))

  (test-case "Allocate an explicitly annotated empty slot and free it"
    (define wat
      (compile-datums
       '((: demo (→ Void))
         (define (demo) (debox (ann (ebox) (EBox (Box i32))))))))
    (check-regexp-match #rx"[$]alloc" wat)
    (check-regexp-match #rx"[$]free" wat))

  (test-case "Infer element types through sequential bindings and a later user call"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: create (→ (Box i32)))
          (define (create) (let* ([eb (ebox)] [x 42]) (put eb x)))
          (: release (→ (EBox i32) Void))
          (define (release eb) (debox eb))
          (: main (→ i32))
          (define (main)
            (let*-values ([(eb) (ebox)]
                          [() (void->values (release eb))]
                          [(eb n) (take (create))])
              (debox eb)
              (i32+ n n))))))))

  (test-case "Branch ownership is compared after the condition"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: condition (→ (EBox i32) Boolean))
          (define (condition scratch) (let-values ([() (void->values (debox scratch))]) #t))
          (: main (→ (EBox i32) (EBox i32) (Values i32 i32)))
          (define (main scratch eb)
            (if (condition scratch)
                (begin (debox eb) (values 1 2))
                (begin (debox eb) (values 3 4)))))))))

  (test-case "The two arms may consume the same bindings in different orders"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: dispose (→ Boolean (EBox i32) (EBox i32) Void))
          (define (dispose flag a b)
            (if flag
                (let-values ([() (void->values (debox a))]) (debox b))
                (let-values ([() (void->values (debox b))]) (debox a)))))))))

  (define (reject label message forms)
    (test-case label
      (check-exn (λ (exn)
                   (and (exn:fail:syntax? exn)
                        (regexp-match? message (exn-message exn))))
                 (λ () (compile-datums forms)))))

(reject "Begin rejects a linear intermediate in (begin (ebox) 1)"
          #rx"unused linear binding: _"
          '((: bad (→ i32)) (define (bad) (begin (ann (ebox) (EBox i32)) 1))))
  (test-case "Begin allows Copy value and (Values) intermediates in Slice 1b"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: ok (→ i32))
          (define (ok) (begin 42 (values 1 2) 3)))))))
  (reject "Let* rejects a linear value in a non-final body position"
          #rx"unused linear binding: _"
          '((: box (∀ ([t : Reg]) (→ t (Box t))))
            (define (box v) (put (ebox) v))
            (: bad (→ i32))
            (define (bad) (let* ([b (box 1)]) b 42))))

  (define (reject-aggregate label message forms)
    (reject label message (cons aggregate-declaration forms)))
  (reject "Equal field layouts do not equate nominal types" #rx"expected [(]Box Two[)], got [(]Box One[)]"
          '((struct one ([x : i32]) #:type-name One)
            (struct two ([x : i32]) #:type-name Two)
            (: bad (→ (Box One) (Box Two)))
            (define (bad b) b)))
  (reject-aggregate "A zero-argument nominal type is written without parentheses" #rx"without parentheses"
                    '((: bad (→ (Box (Aggregate)) i32)) (define (bad b) 0)))
  (reject "A polymorphic nominal type requires the declared arity" #rx"Pair expects 2 type argument"
          '((struct ([a : Reg] [b : Reg]) pair ([fst : a] [snd : b]) #:type-name Pair)
            (: bad (→ (Box Pair) (Box Pair))) (define (bad b) b)))
  (reject "Nominal type application checks kind bounds" #rx"Tagged requires a Copy type argument"
          '((struct ([a : Copy] [b : Reg]) tagged ([etag : a] [val : b]) #:type-name Tagged)
            (: bad (→ (Box (Tagged (Box i32) i32)) i32)) (define (bad b) 0)))
  (reject "Only the selected polymorphic field must be Copy for a read" #rx"pair-snd: type parameter requires a Copy type"
          '((struct ([a : Reg] [b : Reg]) pair ([fst : a] [snd : b]) #:type-name Pair)
            (: bad (→ (Box (Pair i32 (Box i32))) (Values (Box (Pair i32 (Box i32))) (Box i32))))
            (define (bad p) (pair-snd p))))
  (reject "Copy field overwrites cannot discard a linear payload" #rx"pair-set-snd: type parameter requires a Copy type"
          '((struct ([a : Reg] [b : Reg]) pair ([fst : a] [snd : b]) #:type-name Pair)
            (: bad (→ (Box (Pair i32 (Box i32))) (Box i32) (Box (Pair i32 (Box i32)))))
            (define (bad p b) (pair-set-snd p b))))
  (for ([name (in-list '(aggregate-handle aggregate-set-handle))])
    (reject-aggregate (format "Concrete linear fields have no ~a operation" name)
                      (regexp (format "unknown function: ~a" name))
                      `((: bad (→ (Box Aggregate) (Box Aggregate))) (define (bad b) (,name b)))))
  (reject-aggregate "An aggregate annotation checks the annotated value's type" #rx"ann: expected Aggregate, got i32"
                    '((: bad (→ Aggregate)) (define (bad) (ann 1 Aggregate))))
  (reject "Structure names are nominal and unique" #rx"duplicate nominal type: T"
          '((struct p ([x : i32]) #:type-name T) (struct q ([x : i32]) #:type-name T)))
  (reject "Field names are unique" #rx"duplicate structure field: x"
          '((struct p ([x : i32] [x : i32]))))
  (reject "Type parameter names are unique" #rx"duplicate type variable: t"
          '((struct ([t : Reg] [t : Reg]) p ([x : t]))))
  (for ([declaration (in-list '((struct ebox ([x : i32]))
                                (struct p ([x : i32]) #:type-name Box)
                                (struct p ([x : i32]) #:type-name EBox)
                                (struct p ([struct : i32]))))])
    (reject (format "Reject reserved structure identifier in ~s" declaration)
            #rx"reserved structure identifier" (list declaration)))
  (reject "Generated operations cannot collide with one another" #rx"conflicting nominal operation name: p-set-x"
          '((struct p ([x : i32] [set-x : i32]))))
  (reject "A user definition cannot replace a generated operation" #rx"function name conflicts with a nominal operation"
          '((: p-take (→ i32)) (define (p-take) 1) (struct p ([x : i32]))))
  (reject "A multi-field copyable structure still cannot occupy a Copy Word parameter"
          #rx"keep: type parameter requires a Word.*missing Reg transport"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: keep (∀ ([t : Copy]) (→ t t)))
            (define (keep x) x)
            (: bad (→ Point Point))
            (define (bad p) (keep p))))
  (reject "The anonymous structure spelling has been removed" #rx"declared structure type"
          '((: bad (→ (Box (Struct i32 i32)) i32)) (define (bad x) 0)))
  (reject-aggregate "An aggregate box handle cannot be duplicated" #rx"linear binding already consumed: b"
          `((: bad (→ (Box ,aggregate) (Values (Box ,aggregate) (Box ,aggregate))))
            (define (bad b) (values b b))))
  (reject-aggregate "An aggregate empty-box handle cannot be dropped" #rx"unused linear binding: eb"
          `((: bad (→ (EBox ,aggregate) (Values))) (define (bad eb) (values))))
  (reject-aggregate "A Word parameter cannot stand for an aggregate under a handle" #rx"keep: type parameter requires a Word"
          `((: keep (∀ ([t : Reg]) (→ (Box t) (Box t))))
            (define (keep b) b)
            (: bad (→ (Box ,aggregate) (Box ,aggregate)))
            (define (bad b) (keep b))))
  (reject-aggregate "Deferred instantiation errors follow source order" #rx"keep-first: type parameter requires a Word"
          `((: keep-first (∀ ([t : Reg]) (→ (Box t) (Box t))))
            (define (keep-first b) b)
            (: keep-second (∀ ([t : Reg]) (→ (Box t) (Box t))))
            (define (keep-second b) b)
            (: bad (→ (Box ,aggregate) (Box ,aggregate) (Values (Box ,aggregate) (Box ,aggregate))))
            (define (bad a b) (values (keep-first a) (keep-second b)))))
  (test-case "Annotated and inferred aggregate allocation use the size-eight bucket"
    (define wat (compile-datums
                 `(,aggregate-declaration
                   (: reserve (→ (EBox Aggregate)))
                   (define (reserve) (ebox))
                   (: release (→ Void))
                   (define (release) (begin (debox (reserve)) (debox (ann (ebox) (EBox Aggregate))))))))
    (check-equal? (length (regexp-match* #rx"[(]call [$]alloc-8[)]" wat)) 2)
    (check-equal? (length (regexp-match* #rx"[(]call [$]free-8[)]" wat)) 2)
    (check-false (regexp-match? #rx"[$]free-head-4" wat)))
  (reject-aggregate "Put on a struct empty box checks the struct payload type" #rx"put argument 2: expected Aggregate, got i32"
          `((: bad (→ (EBox ,aggregate) (Box ,aggregate))) (define (bad eb) (put eb 0))))
  (reject-aggregate "Take on a linear struct box enforces linear consumption of the unpacked struct" #rx"unused linear binding: payload"
          `((: bad (→ (Box ,aggregate) (EBox ,aggregate)))
            (define (bad b) (let-values ([(eb payload) (take b)]) eb))))
  (reject-aggregate "Swap on a struct box checks the replacement struct type" #rx"swap argument 2: expected Aggregate, got i32"
          `((: bad (→ (Box ,aggregate) (Box ,aggregate)))
            (define (bad b) (let-values ([(next payload) (swap b 0)]) next))))

  (reject "A polymorphic parameter must be consumed" #rx"unused linear binding: x"
          '((: bad (∀ ([t : Reg]) (→ t (Values))))
            (define (bad x) (values))))
  (reject "A polymorphic parameter cannot be duplicated" #rx"linear binding already consumed: x"
          '((: bad (∀ ([t : Reg]) (→ t (Values t t))))
            (define (bad x) (values x x))))
  (reject "An abstract type cannot be used in scalar arithmetic" #rx"expected i32, got t"
          '((: bad (∀ ([t : Reg]) (→ t i32)))
            (define (bad x) (i32+ x 1))))
  (reject "An abstract type cannot serve as a condition" #rx"if condition: expected Boolean, got t"
          '((: bad (∀ ([t : Reg]) (→ t i32)))
            (define (bad x) (if x 1 0))))
  (reject "An abstract payload cannot be copied out of a box" #rx"peek: type parameter requires a Copy type, got t"
          '((: bad (∀ ([t : Reg]) (→ (Box t) (Values (Box t) t))))
            (define (bad b) (peek b))))
  (reject "An abstract type cannot be treated as an empty box" #rx"debox argument 1: expected [(]EBox [?][)], got t"
          '((: bad (∀ ([t : Reg]) (→ t Void)))
            (define (bad x) (debox x))))
  (reject "Distinct quantified parameters cannot be unified" #rx"bad return: expected b, got a"
          '((: bad (∀ ([a : Reg] [b : Reg]) (→ a b)))
            (define (bad x) x)))
  (reject "Type parameter scope ends with its function" #rx"bound type variable"
          '((: identity (∀ ([t : Reg]) (→ t t)))
            (define (identity x) x)
            (: bad (→ (EBox i32)))
            (define (bad) (ann (ebox) (EBox t)))))
  (reject "An allocation with a cyclic constraint has an infinite type" #rx"put argument 2: infinite type [(]occurs check failed"
          '((: bad (→ (Box i32)))
            (define (bad) (let ([eb (ebox)]) (put eb eb)))))

  (reject "A Box cannot be deboxed" #rx"debox argument 1: expected [(]EBox"
          '((: bad (→ (Box i32) Void))
            (define (bad b) (debox b))))
  (reject "An EBox cannot be taken" #rx"take argument 1: expected [(]Box"
          '((: bad (→ (EBox i32) (Values (EBox i32) i32)))
            (define (bad eb) (take eb))))
  (reject "An EBox cannot be peeked" #rx"peek argument 1: expected [(]Box"
          '((: bad (→ (EBox i32) (Values (Box i32) i32)))
            (define (bad eb) (peek eb))))
  (reject "A nested box cannot be peeked" #rx"peek: type parameter requires a Copy type, got [(]Box i32[)]"
          '((: bad (→ (Box (Box i32)) (Values (Box i32) i32)))
            (define (bad b) (peek b))))
  (reject-aggregate "An aggregate payload cannot be peeked" #rx"peek: type parameter requires a Copy type, got Aggregate"
          `((: bad (→ (Box ,aggregate) (Box ,aggregate)))
            (define (bad b) (let-values ([(b payload) (peek b)]) b))))
  (reject "A Word binding cannot be duplicated" #rx"linear binding already consumed: x"
          '((: bad (∀ ([t : Reg]) (→ t (Values t t))))
            (define (bad x) (values x x))))
  (reject "A Word binding cannot be dropped" #rx"unused linear binding: x"
          '((: bad (∀ ([t : Reg]) (→ t (Values))))
            (define (bad x) (values))))
  (reject "A box stays linear even with a Copy payload" #rx"linear binding already consumed: b"
          '((: bad (∀ ([t : Copy]) (→ (Box t) (Values (Box t) (Box t)))))
            (define (bad b) (values b b))))
  (reject "A Copy bound does not equate a rigid parameter with i32" #rx"bad return: expected i32, got t"
          '((: bad (∀ ([t : Copy]) (→ t i32)))
            (define (bad x) x)))

  (for ([payload (in-list (list '(Box i32) '(EBox i32) `(Box ,aggregate) 't 't))]
        [binders (in-list '(() () () ([t : Type]) ([t : Reg])))])
    (for ([case (in-list
                 `((dup (→ ,payload (Values ,payload ,payload)) (x) (dup x))
                   (drop (→ ,payload Void) (x) (drop x))
                   (set-box (→ (Box ,payload) ,payload (Box ,payload)) (b x) (set-box b x))
                   (peek (→ (Box ,payload) (Values (Box ,payload) ,payload)) (b) (peek b))))])
      (match-define `(,callee ,arrow ,params ,body) case)
      (reject (format "~a rejects ~s with binders ~s" callee payload binders)
              (regexp (format "~a: type parameter requires a Copy type, got ~a"
                              callee (regexp-quote (format "~s" payload))))
              (cons aggregate-declaration (append copy-operations `((: bad (∀ ,binders ,arrow)) (define (bad ,@params) ,body)))))))
  (reject "A Box parameter cannot leak" #rx"unused linear binding: b"
          '((: bad (→ (Box i32) i32))
            (define (bad b) 0)))
  (reject "An EBox binding cannot leak" #rx"unused linear binding: eb"
          '((: bad (→ (Box i32) i32))
            (define (bad b) (let-values ([(eb v) (take b)]) v))))
  (reject "The inner box returned by swap cannot leak" #rx"unused linear binding: old-inner"
          '((: bad (→ (Box (Box i32)) (Box i32) (Box (Box i32))))
            (define (bad outer new)
              (let-values ([(outer2 old-inner) (swap outer new)]) outer2))))
  (reject "A swap argument cannot alias a value consumed by an earlier argument"
          #rx"linear binding already consumed: b"
          '((: bad (→ (Box i32) (Values (Box (Box i32)) (Box i32))))
            (define (bad b) (swap (put (ebox) b) b))))
  (reject "A linear value cannot be returned twice" #rx"linear binding already consumed: b"
          '((: bad (→ (Box i32) (Values (Box i32) (Box i32))))
            (define (bad b) (values b b))))
  (reject "Branches must consume the same bindings" #rx"then only: a; else only: b"
          '((: bad (→ Boolean (Box i32) (Box i32) (Box i32)))
            (define (bad flag a b) (if flag a b))))
  (reject "A shadowed binding has its own identity" #rx"else only: eb"
          '((: bad (→ Boolean (EBox i32) Void))
            (define (bad flag eb)
              (if flag (let ([eb (ann (ebox) (EBox i32))]) (debox eb)) (debox eb)))))
  (reject "Branch results must have the same PreRacket types even after identical erasure"
          #rx"if branch result: expected [(]Box"
          '((: bad (→ Boolean (Box i32) (Box i32)))
            (define (bad flag b)
              (if flag b (let-values ([(eb v) (take b)]) eb)))))
  (reject "A branch condition must produce Boolean" #rx"if condition: expected Boolean"
          '((: bad (→ (Box i32) i32))
            (define (bad b) (if b 1 0))))
  (reject "A binding pattern must match the producer arity" #rx"let-values pattern: expected 1 value"
          '((: bad (→ (Box i32) i32))
            (define (bad b) (let ([v (take b)]) 0))))
  (reject "An ebox with unknown element layout needs ann" #rx"ebox: cannot infer the element type and its static layout; use [(]ann [(]ebox[)] [(]EBox T[)][)]"
          '((: bad (→ Void))
            (define (bad) (let ([eb (ebox)]) (debox eb)))))
  (reject "Conflicting ebox constraints are rejected" #rx"put argument 2: expected [(]Box"
          '((: bad (→ (Box (Box i32))))
            (define (bad)
              (let* ([eb (ebox)] [eb (ann eb (EBox (Box i32)))])
                (put eb 3)))))
  ;; --- Unboxed n-ary sums (⊕), additive zero (0), variant, match/values-at, absurd ---

  (test-case "Sum and zero normalization, non-flattening, and slot widths"
    (check-equal? (normalize-stack-type #'0) '0)
    (check-equal? (normalize-stack-type #'(⊕)) '0)
    (check-equal? (normalize-stack-type #'(⊕ i32)) '(⊕ i32))
    (check-equal? (normalize-stack-type #'(⊕ (⊕ i32 (List)) i32)) '(⊕ (⊕ i32 (List)) i32))
    (check-equal? (normalize-stack-type #'(⊕ 0 i32)) '(⊕ 0 i32))
    (check-equal? (type-slots '0) 0)
    (check-equal? (type-slots '(List)) 0)
    (check-equal? (type-slots 'i32) 1)
    (check-equal? (type-slots '(⊕ (List) (List))) 1)
    (check-equal? (type-slots '(⊕ i32 i32)) 2)
    (check-equal? (type-slots '(⊕ (List) (List i32 i32))) 3)
    (check-equal? (type-slots '(⊕ (⊕ i32 (List)) i32)) 3)
    (check-equal? (type-slots '(⊕ 0 i32)) 1)
    (check-equal? (type-slots '(⊕ 0 (List))) 0)
    (check-equal? (type-slots '(⊕ 0 (List i32 i32) 0)) 2))

  (test-case "Concrete copyability is distinct from Word-sized [t : Copy]"
    (check-true (copyable-type? '0))
    (check-true (copyable-type? '(⊕ (List) (List))))
    (check-true (copyable-type? '(⊕ i32 i32)))
    (check-false (copyable-type? '(⊕ (Box i32) i32)))
    (for ([type (in-list '(0 (⊕ (List) (List)) (⊕ i32 i32)))])
      (check-false (word-type? type))
      (check-false (kind-allows? 'Copy type))
      (check-false (kind-allows? 'Word type))))

  (test-case "Copyable unboxed sums can be copied and dropped in concrete code, but not auto-exported"
    (define wat
      (compile-datums
       '((: use-twice (→ (⊕ i32 i32) (Values i32 i32)))
         (define (use-twice s)
           (let ([drop-copy s])
             (values
              (match s [(variant 0 x) x] [(variant 1 y) y])
              (match s [(variant 0 x) (i32+ x 1)] [(variant 1 y) (i32+ y 1)]))))
         (: drop-zero (→ (⊕ 0 i32) i32))
         (define (drop-zero s)
           (match s
             [(variant 1 n) n]))
         (: run (→ (Values i32 i32)))
         (define (run) (use-twice (variant 0 10))))))
    (check-regexp-match #rx"br_table" wat)
    (check-regexp-match #rx"export \"run\"" wat)
    (check-false (regexp-match? #rx"export \"use-twice\"" wat))
    (check-false (regexp-match? #rx"export \"drop-zero\"" wat)))

  (for ([bad-sum (in-list '((⊕ (List) (List)) (⊕ i32 i32)))])
    (reject (format "Multi-slot copyable type ~s cannot instantiate ∀[t : Copy]" bad-sum)
            #rx"dup: type parameter requires a Word.*missing Reg transport"
            (append copy-operations
                    `((: bad (→ ,bad-sum (Values ,bad-sum ,bad-sum)))
                      (define (bad x) (dup x))))))
  (reject "Zero copyable type 0 cannot instantiate ∀[t : Copy]"
          #rx"dup: type parameter requires a Word.*missing Reg transport"
          (append copy-operations
                  '((: diverge (→ Nothing))
                    (define (diverge) (diverge))
                    (: bad (→ i32))
                    (define (bad)
                      (let-values ([(a b) (dup (ann (absurd (diverge)) 0))])
                        0)))))

  (test-case "Unboxed sums support bidirectional inference, nested tags, linear payloads, and 1-ary match/values-at"
    (define wat
      (compile-datums
       '((: box (∀ ([t : Reg]) (→ t (Box t))))
         (define (box v) (put (ebox) v))
         (: unbox (∀ ([t : Reg]) (→ (Box t) t)))
         (define (unbox b) (let*-values ([(eb v) (take b)]) (debox eb) v))
         (: make-nested (→ Boolean (⊕ (⊕ i32 (List)) i32)))
         (define (make-nested flag)
           (if flag
               (variant 0 (variant 0 7))
               (variant 0 (variant 1 (list)))))
         (: read-nested (→ (⊕ (⊕ i32 (List)) i32) i32))
         (define (read-nested s)
           (match s
             [(variant 0 inner)
              (match inner
                [(variant 0 x) x]
                [(variant 1 _u) 99])]
             [(variant 1 y) y]))
         (: move-linear (→ (⊕ (Box i32) i32) i32))
         (define (move-linear s)
           (let ([forwarded s])
             (match forwarded
               [(variant 0 b) (unbox b)]
               [(variant 1 n) n])))
         (: one-ary (→ i32))
         (define (one-ary)
           (match (ann (variant 0 41) (⊕ i32))
             [(variant 0 n) (i32+ n 1)])))))
    (check-regexp-match #rx"br_table" wat)
    (check-regexp-match #rx"export \"one-ary\"" wat))

  (test-case "Live/Dead branch merging supports one Dead arm + one Live arm (including multi-value) and all Dead arms"
    (define wat
      (compile-datums
       '((: one-dead (→ i32 (Box i32) (⊕ 0 i32) (Values i32 i32)))
         (define (one-dead flag b s)
           (match s
                          [(variant 1 x)
              (let*-values ([(eb v) (take b)])
                (debox eb)
                (values x (i32+ v flag)))]))
         (: diverge (→ Nothing))
         (define (diverge) (diverge))
         (: all-dead (→ Boolean (Box i32) (Values i32 i32)))
         (define (all-dead flag b)
           (if flag (absurd (diverge)) (match (diverge))))
         (: side-effect-before-dead (→ (EBox i32) i32))
         (define (side-effect-before-dead eb)
           (begin (debox eb) (absurd (diverge)))))))
    (check-regexp-match #rx"unreachable" wat)
    (check-regexp-match #rx"call [$]free-4" wat))

  (reject "0 is not (Values): (match (values)) is rejected"
          #rx"match requires a single-value scrutinee, got 0 value[(]s[)]"
          '((: bad (→ i32))
            (define (bad) (match (values)))))
  (reject "absurd rejects (values)"
          #rx"match requires a single-value scrutinee, got 0 value[(]s[)]"
          '((: bad (→ i32))
            (define (bad) (absurd (values)))))
  (reject "0 has no constructor"
          #rx"cannot construct a value of uninhabited type 0"
          '((: bad (→ 0))
            (define (bad) (variant 0 (list)))))
  (reject "Cannot inject 0 args into arm 0 of (⊕ 0 i32)"
          #rx"expected [(]variant k expr[)]"
          '((: bad (→ (⊕ 0 i32)))
            (define (bad) (variant 0))))
  (reject "Unannotated (variant 0 7) does not degrade to (values 7)"
          #rx"variant 0: cannot infer sum type"
          '((: bad (→ i32))
            (define (bad) (let ([x (variant 0 7)]) 0))))
  (reject "Duplicate linear consumption before Dead is still rejected"
          #rx"linear binding already consumed: eb"
          '((: diverge (→ Nothing))
            (define (diverge) (diverge))
            (: bad (→ (EBox i32) i32))
            (define (bad eb) (begin (debox eb) (debox eb) (absurd (diverge))))))
  (reject "Linear unboxed sum cannot be leaked"
          #rx"unused linear binding: s"
          '((: bad (→ (⊕ (Box i32) i32) i32))
            (define (bad s) 0)))
  (reject "Linear unboxed sum cannot be duplicated"
          #rx"linear binding already consumed: s"
          '((: bad (→ (⊕ (Box i32) i32) (Values (⊕ (Box i32) i32) (⊕ (Box i32) i32))))
            (define (bad s) (values s s))))
  (reject "match/values-at rejects missing tags"
          #rx"non-exhaustive match; missing tag 1"
          '((: bad (→ (⊕ i32 (List)) i32))
            (define (bad s) (match s [(variant 0 x) x]))))
  (reject "match/values-at rejects duplicate tags"
          #rx"non-exhaustive match; missing tag 1"
          '((: bad (→ (⊕ i32 (List)) i32))
            (define (bad s) (match s [(variant 0 x) x]))))
  (reject "match/values-at on 0 rejects non-empty branches"
          #rx"match on uninhabited type 0 requires 0 branches"
          '((: diverge (→ Nothing))
            (define (diverge) (diverge))
            (: bad (→ i32))
            (define (bad) (match (diverge) [(variant 0 _) 0]))))
  (for ([kw (in-list '(⊕ variant match+ match* define/match tag apply match/values absurd inst-at define-type))])
    (reject (format "~a is reserved as a function name" kw)
            #rx"reserved function name"
            `((: ,kw (→ i32)) (define (,kw) 0))))

  ;; --- Sol review regressions for Issue #14 Slice 1 ---

  (test-case "Dead operands propagate through strict parents and stop lowering trailing operands"
    (define wat
      (compile-datums
       '((: diverge (→ Nothing))
         (define (diverge) (diverge))
         (: dead-values (→ Boolean i32))
         (define (dead-values flag)
           (if flag (values (absurd (diverge)) 1 2) 42))
         (: dead-call (→ Boolean (Values i32 i32)))
         (define (dead-call flag)
           (if flag (i32+ (absurd (diverge)) 1) (values 20 22)))
         (: dead-ann (→ Boolean (Values i32 i32)))
         (define (dead-ann flag)
           (if flag (ann (absurd (diverge)) i32) (values 20 22)))
         (: dead-variant (→ Boolean (Values i32 i32)))
         (define (dead-variant flag)
           (if flag (ann (variant 0 (list (absurd (diverge)) 99)) (⊕ (⊗ i32 i32) 1)) (values 20 22)))
         (: dead-if-test (→ Boolean (Values i32 i32)))
         (define (dead-if-test flag)
           (if flag (if (absurd (diverge)) 1 2) (values 20 22))))))
    (check-regexp-match #rx"unreachable" wat)
    (check-false (regexp-match? #rx"i32[.]const 99" wat)))

  (test-case "Unary sums (⊕ T) preserve 1-arm wrapper and variant 0 injects (⊕ T)"
    (check-equal? (normalize-signature #'(→ (⊕ (List)))) '(→ () 1))
    (check-equal? (normalize-signature #'(→ (⊕ (⊗ i32 i32)))) '(→ () (⊕ (List i32 i32))))
    (check-equal? (normalize-signature #'(→ (⊕ (List)) i32)) '(→ (1) i32))
    (check-equal? (normalize-signature #'(→ (⊕ (⊗ i32 i32)) i32)) '(→ ((⊕ (List i32 i32))) i32))
    (check-not-exn
     (λ ()
       (compile-datums
        '((: unit-sig (→ (⊕ (List))))
          (define (unit-sig) (variant 0 (list)))
          (: pair-sig (→ (⊕ (⊗ i32 i32))))
          (define (pair-sig) (variant 0 (list 20 22)))
          (: in-unit (→ (⊕ (List)) i32))
          (define (in-unit _u) 7)
          (: in-pair (→ (⊕ (⊗ i32 i32)) i32))
          (define (in-pair p) (match p [(variant 0 (list a b)) (i32+ a b)]))
          (: inject-unit (→ 1))
          (define (inject-unit) (variant 0 (list)))
          (: inject-scalar (→ (⊕ i32)))
          (define (inject-scalar) (variant 0 42))
          (: inject-pair (→ (⊕ (⊗ i32 i32))))
          (define (inject-pair) (variant 0 (list 20 22))))))))

  (test-case "Contextual expected type is retained across sibling branches and polymorphic calls"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: nothing (∀ ([t : Reg]) (→ (⊕ t (List)))))
          (define (nothing) (variant 1 (list)))
          (: id (∀ ([t : Reg]) (→ t t)))
          (define (id x) x)
          (: choose-if (→ Boolean (⊕ i32 (List))))
          (define (choose-if flag)
            (if flag (nothing) (variant 0 42)))
          (: choose-match-variant (→ (⊕ (List) (List)) (⊕ i32 (List))))
          (define (choose-match-variant s)
            (match s
              [(variant 0 _u) (nothing)]
              [(variant 1 _u) (variant 0 42)]))
          (: poly-call (→ i32))
          (define (poly-call) (match (ann (variant 0 42) (⊕ i32)) [(variant 0 n) (id n)])))))))

  (test-case "Explicit type evidence from dead arguments and unreachable let-values bindings work"
    (define wat
      (compile-datums
       '((: copy-id (∀ ([t : Copy]) (→ t t)))
         (define (copy-id x) x)
         (: unwrap-sum (→ (⊕ 0 i32) i32))
         (define (unwrap-sum s)
           (match s
             [(variant 1 n) n]))
         (: diverge (→ Nothing))
         (define (diverge) (diverge))
         (: dead-let (→ i32))
         (define (dead-let)
           (let ([x (absurd (diverge))]) x))
         (: pair (→ i32 (Values i32 i32)))
         (define (pair x) (values x x))
         (: pick (→ (⊕ 0 i32) i32))
         (define (pick s)
           (match s
             [(variant 1 x) x]))
         (: unannotated-dead-copy (→ (⊕ 0 i32) i32))
         (define (unannotated-dead-copy s)
           (match s
             [(variant 1 n) n]))
         (: probe (→ i32))
         (define (probe) (unwrap-sum (variant 1 42))))))
    (check-regexp-match #rx"unreachable" wat)
    (check-false (regexp-match? #rx"call [$]f0" wat)))

  (reject "Explicit non-Copy annotation on dead argument still fails Copy kind check"
          #rx"copy-id: type parameter requires a Copy type, got [(]Box i32[)]"
          '((: copy-id (∀ ([t : Copy]) (→ t t)))
            (define (copy-id x) x)
            (: diverge (→ 0))
            (define (diverge) (diverge))
            (: bad (→ i32))
            (define (bad) (let-values ([(b) (copy-id (ann (absurd (diverge)) (Box i32)))]) 0))))

  (test-case "Sum and zero type-layout and zero-slot-object?"
    (check-equal? (type-layout '(⊕ 0 i32)) (layout 4 4 '(0)))
    (check-equal? (type-layout '(⊕ 0 (List))) (layout 0 4 '()))
    (check-true (zero-slot-object? '(⊕ 0 (List))))
    (check-equal? (type-layout '(⊕ (List) (List i32 i32) i32)) (layout 12 4 '(0 4 8)))
    (check-equal? (type-layout '(⊕ (⊕ i32 (List)) i32)) (layout 12 4 '(0 4 8)))
    (check-false (type-layout '0))
    (check-false (type-layout '(List 0 i32))))

  (test-case "Box 1 / EBox 1 lowers as zero-allocation ZST (i32.const 1 + drop) with no allocator bucket"
    (define wat
      (compile-datums
       '((: unit-cycle (→ Void))
         (define (unit-cycle)
           (let*-values ([(eb) (ann (ebox) (EBox (List)))]
                         [(b) (put eb (list))]
                         [(b _u1) (peek b)]
                         [(b _u2) (swap b (list))]
                         [(eb _u3) (take b)])
             (debox eb))))))
    (check-regexp-match #rx"[(]i32[.]const 1[)]" wat)
    (check-regexp-match #rx"[(]drop[)]" wat)
    (check-false (regexp-match? #rx"[$]alloc-|[$]free-|[$]free-head-" wat)))

  (test-case "Box (⊗ ...) and Box (⊕ ...) support bidirectional put/swap, fixed-arity take, and copyable peek"
    (define wat
      (compile-datums
       '((: pair-ops (→ (Values i32 i32)))
         (define (pair-ops)
           (let*-values ([(eb) (ann (ebox) (EBox (⊗ i32 i32)))]
                         [(b) (put eb (list 10 20))]
                         [(b p) (peek b)]
                         [(p1 p2) (list->values p)]
                         [(b o) (swap b (list 30 40))]
                         [(o1 o2) (list->values o)]
                         [(eb n) (take b)]
                         [(n1 n2) (list->values n)])
             (debox eb)
             (values (i32+ p1 o1) (i32+ n1 n2))))
         (: sum-ops (→ i32))
         (define (sum-ops)
           (let*-values ([(eb) (ann (ebox) (EBox (⊕ (List) (⊗ i32 i32) i32)))]
                         [(b) (put eb (variant 1 (list 3 4)))]
                         [(b s1) (peek b)]
                         [(b s2) (swap b (variant 0 (list)))]
                         [(eb s3) (take b)])
             (debox eb)
             (i32+ (match s1 [(variant 0 _u) 0] [(variant 1 p) (let-values ([(a b) (list->values p)]) (i32+ a b))] [(variant 2 x) x])
                (i32+ (match s2 [(variant 0 _u) 0] [(variant 1 p) (let-values ([(a b) (list->values p)]) (i32+ a b))] [(variant 2 x) x])
                   (match s3 [(variant 0 _u) 100] [(variant 1 _p) 0] [(variant 2 x) x])))))
         (: inferred-box-sum (→ (Box (⊕ i32 (List)))))
         (define (inferred-box-sum)
           (put (ebox) (variant 0 42)))
         (: inhabited-zero-arm (→ (Box (⊕ 0 i32)) i32))
         (define (inhabited-zero-arm b)
           (let*-values ([(eb s) (take b)])
             (debox eb)
             (match s
                              [(variant 1 n) n]))))))
    (check-regexp-match #rx"[(]call [$]alloc-8[)]" wat)
    (check-regexp-match #rx"[(]call [$]alloc-12[)]" wat)
    (check-regexp-match #rx"i32[.]store offset=8" wat))

  (reject "Box 0 is rejected" #rx"Box and EBox cannot contain uninhabited type 0"
          '((: bad (→ (Box 0) i32)) (define (bad b) 0)))
  (reject "EBox 0 is rejected" #rx"Box and EBox cannot contain uninhabited type 0"
          '((: bad (→ (EBox 0) 1)) (define (bad eb) (debox eb))))
  (reject "Box (⊕) is rejected" #rx"Box and EBox cannot contain uninhabited type 0"
          '((: bad (→ (Box (⊕)) i32)) (define (bad b) 0)))
  (reject "Box (⊗ 0 i32) is rejected" #rx"Box and EBox cannot contain uninhabited type"
          '((: bad (→ (Box (⊗ 0 i32)) i32)) (define (bad b) 0)))

  (reject "peek rejects Box (⊗ (Box i32) i32)"
          #rx"peek: type parameter requires a Copy type, got [(]List [(]Box i32[)] i32[)]"
          '((: bad (→ (Box (⊗ (Box i32) i32)) (Box (⊗ (Box i32) i32))))
            (define (bad b) (let-values ([(b2 p) (peek b)]) b2))))
  (reject "peek rejects Box (⊕ (Box i32) i32)"
          #rx"peek: type parameter requires a Copy type, got [(]⊕ [(]Box i32[)] i32[)]"
          '((: bad (→ (Box (⊕ (Box i32) i32)) (Box (⊕ (Box i32) i32))))
            (define (bad b) (let-values ([(b2 s) (peek b)]) b2))))

  (reject "Polymorphic box : ∀(t) still rejects non-Word (⊕ i32 (List))"
          #rx"box: type parameter requires a Word"
          '((: box (∀ ([t : Reg]) (→ t (Box t))))
            (define (box v) (put (ebox) v))
            (: bad (→ (⊕ i32 (List)) (Box (⊕ i32 (List)))))
            (define (bad x) (box x))))
  (for ([non-word (in-list '(1 (⊗ i32 i32) (⊕ i32 (List))))])
    (reject (format "Polymorphic keep : ∀(t) rejects non-Word ~s under Box" non-word)
            #rx"keep: type parameter requires a Word"
            `((: keep (∀ ([t : Reg]) (→ (Box t) (Box t))))
              (define (keep b) b)
              (: bad (→ (Box ,non-word) (Box ,non-word)))
              (define (bad b) (keep b)))))

  (test-case "Deferred peek copyability on partially inferred aggregate elements"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: none-box (∀ ([t : Reg]) (→ (Box (⊕ t (List))))))
          (define (none-box) (put (ebox) (variant 1 (list))))
          (: inspect (→ (Values (Box (⊕ i32 (List))) (⊕ i32 (List)))))
          (define (inspect) (peek (none-box)))
          (: inspect-later (→ i32))
          (define (inspect-later)
            (let*-values ([(b s) (peek (none-box))]
                          [(eb _) (take b)])
              (debox eb)
              (match s
                [(variant 0 n) (i32+ n 1)]
                [(variant 1 _u) 42]))))))))

  (reject "Deferred peek copyability still rejects aggregate element resolved to linear handle"
          #rx"peek: type parameter requires a Copy type"
          '((: none-box (∀ ([t : Reg]) (→ (Box (⊕ t (List))))))
            (define (none-box) (put (ebox) (variant 1 (list))))
            (: bad (→ (Values (Box (⊕ (Box i32) (List))) (⊕ (Box i32) (List)))))
            (define (bad) (peek (none-box)))))

  (test-case "Contextual return layout refines partial put destination and dead put allocation"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: empty (∀ ([t : Reg]) (→ (EBox (⊕ t (List))))))
          (define (empty) (ebox))
          (: wrap (→ (Box (⊕ i32 (List)))))
          (define (wrap) (put (empty) (variant 0 42)))))))
    (define dead-wat
      (compile-datums
       '((: diverge (→ Nothing))
         (define (diverge) (diverge))
         (: dead-put (→ (Box (⊗ i32 i32))))
         (define (dead-put) (put (ebox) (list (absurd (diverge)) 17))))))
    (check-regexp-match #rx"\\(func \\$dead-put \\(result i32\\) \\(call \\$alloc-8\\) \\(call \\$diverge\\) \\(unreachable\\)\\)" dead-wat))

  (test-case "Sum with zero-factor product arm has consistent normalization and layout"
    (check-equal? (type-layout '(⊕ (List 0 i32) i32)) (layout 4 4 '(0)))
    (define wat
      (compile-datums
       '((: drop-sum (→ (EBox (⊕ (⊗ 0 i32) i32)) Void))
         (define (drop-sum eb) (debox eb))
         (: roundtrip (→ i32))
         (define (roundtrip)
           (let*-values ([(b) (put (ann (ebox) (EBox (⊕ (⊗ 0 i32) i32))) (variant 1 99))]
                         [(eb s) (take b)])
             (debox eb)
             (match s
               [(variant 1 n) n]))))))
    (check-regexp-match #rx"call \\$alloc-4" wat)
    (check-regexp-match #rx"call \\$free-4" wat))

  (test-case "Dead put layout fallback defers to live constraints regardless of branch order"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: dead-first (→ (⊕ 0 i32) (Box (⊕ i32 (List)))))
          (define (dead-first s)
            (let ([eb (ebox)])
              (match s
                [(variant 1 n)
                 (let*-values ([(b) (put eb n)]
                               [(d n2) (take b)])
                   (debox d)
                   (put (ebox) (variant 0 n2)))])))
          (: live-first (→ (⊕ 0 i32) (Box (⊕ i32 (List)))))
          (define (live-first s)
            (let ([eb (ebox)])
              (match s
                [(variant 1 n)
                 (let*-values ([(b) (put eb n)]
                               [(d n2) (take b)])
                   (debox d)
                   (put (ebox) (variant 0 n2)))]
                ))))))))

  (reject "Conflicting dead-put layout fallbacks (i32 before sum) require an explicit annotation"
          #rx"ebox: cannot infer the element type and its static layout"
          '((: diverge (→ 0))
            (define (diverge) (diverge))
            (: f (→ Boolean (Box i32)))
            (define (f b)
              (let ([eb (ebox)])
                (if b
                    (ann (put eb (absurd (diverge))) (Box (⊕ (List) i32)))
                    (ann (put eb (absurd (diverge))) (Box i32)))))))

  (reject "Conflicting dead-put layout fallbacks (sum before i32) require an explicit annotation"
          #rx"ebox: cannot infer the element type and its static layout"
          '((: diverge (→ 0))
            (define (diverge) (diverge))
            (: f (→ Boolean (Box i32)))
            (define (f b)
              (let ([eb (ebox)])
                (if b
                    (ann (put eb (absurd (diverge))) (Box i32))
                    (ann (put eb (absurd (diverge))) (Box (⊕ (List) i32))))))))

  (test-case "Explicit ebox annotation resolves conflicting dead-put hints in both arm orders"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: diverge (→ 0))
          (define (diverge) (diverge))
          (: f1 (→ Boolean (Box i32)))
          (define (f1 b)
            (let ([eb (ann (ebox) (EBox i32))])
              (if b
                  (ann (put eb (absurd (diverge))) (Box (⊕ (List) i32)))
                  (put eb 1))))
          (: f2 (→ Boolean (Box i32)))
          (define (f2 b)
            (let ([eb (ann (ebox) (EBox i32))])
              (if b
                  (put eb 1)
                  (ann (put eb (absurd (diverge))) (Box (⊕ (List) i32)))))))))))

  ;; --- variant/match/values-at, nested ∀ flattening, SOP signatures, inst-at, define-type ---

  (test-case "Nested ∀ schemes flatten into a single binder list and reject duplicate binders"
    (check-equal? (normalize-scheme #'(∀ ([a : Reg]) (∀ ([b : Reg]) (→ a b (Values a b)))))
                  '(∀ ([a : Word] [b : Word]) (→ (a b) (Values a b))))
    (check-equal? (normalize-scheme #'(∀ () (∀ ([a : Copy]) (∀ () (→ a a)))))
                  '(∀ ([a : Copy]) (→ (a) a)))
    (check-exn #rx"duplicate type variable: a"
               (λ () (normalize-scheme #'(∀ ([a : Reg]) (∀ ([a : Copy]) (→ a a))))))
    (check-not-exn
     (λ ()
       (compile-datums
        '((: swap-pair (∀ ([a : Reg]) (∀ ([b : Reg]) (→ a b (Values b a)))))
          (define (swap-pair x y) (values y x))
          (: probe (→ (Values i32 i32)))
          (define (probe) (swap-pair 1 2)))))))

  (test-case "Two-layer function signatures normalize 0, 1, Vector, ⊕, and outermost Values"
    (check-exn #rx"function parameter cannot have uninhabited type 0"
               (λ () (normalize-signature #'(→ 0 i32))))
    (check-equal? (normalize-signature #'(→ i32 0))
                  '(→ (i32) 0))
    (check-equal? (normalize-signature #'(→ (List) 1))
                  '(→ ((List)) 1))
    (check-equal? (normalize-signature #'(→ (⊕ i32 (List)) (⊕ 0 (⊗ i32 i32) (⊕ i32 (List)))))
                  '(→ ((⊕ i32 (List))) (⊕ 0 (List i32 i32) (⊕ i32 (List)))))
    (check-equal? (normalize-signature #'(→ (⊕ i32 (List)) i32 (Values (⊕ i32 (List)) i32)))
                  '(→ ((⊕ i32 (List)) i32) (Values (⊕ i32 (List)) i32)))
    (check-equal? (normalize-signature #'(→ (Values)))
                  '(→ () (Values))))

  (test-case "Positional inst-at works on user ∀, chained inst-at, heap primitives, and polymorphic sums"
    (define wat
      (compile-datums
       `(,aggregate-declaration
         (struct nil () #:type-name Nil)
         (struct ([a : Reg]) lcons ([head : a] [tail : (Listof a)]) #:type-name Cons)
         (define-type (Listof a) (Box (⊕ Nil (Cons a))))
         (: mk-nil (∀ ([a : Reg]) (→ (Listof a))))
         (define (mk-nil) (put (ebox) (variant 0 (nil))))
         (: id (∀ ([t : Reg]) (→ t t)))
         (define (id x) x)
         (: pair-flip (∀ ([a : Reg]) (∀ ([b : Reg]) (→ a b (Values b a)))))
         (define (pair-flip x y) (values y x))
         (: free-list (→ (Listof i32) Void))
         (define (free-list xs)
           (let-values ([(eb v) (take xs)])
             (match+ v
               [(nil) (debox eb)]
               [(lcons _h t) (debox eb) (free-list t)])))
         (: probe (→ i32))
         (define (probe)
           (let*-values ([(x) ((inst-at id 0 i32) 10)]
                         [(eb-agg) ((inst-at ebox 0 Aggregate))]
                         [() (void->values (debox eb-agg))]
                         [(eb-unit) ((inst-at ebox 0 1))]
                         [() (void->values (debox eb-unit))]
                         [(b-sum) ((inst-at put 0 (⊕ i32 (List))) ((inst-at ebox 0 (⊕ i32 (List)))) (variant 0 20))]
                         [(b-sum s1) ((inst-at peek 0 (⊕ i32 (List))) b-sum)]
                         [(eb-sum s2) ((inst-at take 0 (⊕ i32 (List))) b-sum)]
                         [() (void->values (debox eb-sum))]
                         [(b1 n1) ((inst-at pair-flip 0 i32) x (put (ebox) 30))]
                         [(n2 b2) ((inst-at (inst-at pair-flip 0 (Box i32)) 0 i32) b1 n1)]
                         [(eb2 v2) (take b2)]
                         [() (void->values (debox eb2))]
                         [(xs) ((inst-at mk-nil 0 i32))])
             (let-values ([(eb v) (take xs)])
               (match+ v
                 [(nil) (debox eb)
                        (i32+ (i32+ n2 v2)
                           (i32+ (match s1 [(variant 0 k) k] [(variant 1 _u) 0])
                              (match s2 [(variant 0 k) k] [(variant 1 _u) 0])))]
                 [(lcons h t) (debox eb) (free-list t) h])))))))
    (check-regexp-match #rx"call \\$alloc-8" wat)
    (check-regexp-match #rx"call \\$alloc-12" wat))

  (reject "inst-at outside call-head position is rejected"
          #rx"inst-at is only allowed in call-head position"
          '((: id (∀ ([t : Reg]) (→ t t)))
            (define (id x) x)
            (: bad (→ i32))
            (define (bad) (let ([g (inst-at id 0 i32)]) 0))))
  (reject "inst-at rejects out-of-range index"
          #rx"inst-at: type parameter index 1 out of range for id"
          '((: id (∀ ([t : Reg]) (→ t t)))
            (define (id x) x)
            (: bad (→ i32))
            (define (bad) ((inst-at id 1 i32) 42))))
  (reject "inst-at rejects monomorphic function"
          #rx"inst-at: i32[+] has no remaining type parameters"
          '((: bad (→ i32))
            (define (bad) ((inst-at i32+ 0 i32) 1 2))))
  (reject "inst-at rejects over-instantiation"
          #rx"inst-at: id has no remaining type parameters"
          '((: id (∀ ([t : Reg]) (→ t t)))
            (define (id x) x)
            (: bad (→ i32))
            (define (bad) ((inst-at (inst-at id 0 i32) 0 i32) 42))))
  (reject "inst-at enforces Copy kind on user polymorphic functions"
          #rx"dup: type parameter requires a Copy type"
          (append copy-operations
                  '((: bad (→ (Box i32) (Values (Box i32) (Box i32))))
                    (define (bad b) ((inst-at dup 0 (Box i32)) b)))))
  (reject "inst-at enforces Word on user ∀ functions"
          #rx"id: type parameter requires a Word"
          '((: id (∀ ([t : Reg]) (→ t t)))
            (define (id x) x)
            (: bad (→ (⊕ i32 (List)) (⊕ i32 (List))))
            (define (bad x) ((inst-at id 0 (⊕ i32 (List))) x))))
  (reject "inst-at on peek enforces concrete copyability"
          #rx"peek: type parameter requires a Copy type"
          '((: bad (→ (Box (Box i32)) (Values (Box (Box i32)) (Box i32))))
            (define (bad b) ((inst-at peek 0 (Box i32)) b))))
  (reject "inst-at on ebox rejects uninhabited 0"
          #rx"ebox: expected an object with a static layout, got 0"
          '((: bad (→ Void))
            (define (bad) (debox ((inst-at ebox 0 0))))))

  (test-case "Parameterized define-type aliases work across :, ann, inst-at, and mutual struct references"
    (define wat
      (compile-datums
       '((define-type Int i32)
         (define-type Unit 1)
         (define-type (Option a) (⊕ a Unit))
         (define-type (Opt2 a) (Option (Option a)))
         (struct nil () #:type-name Nil)
         (struct ([a : Reg]) lcons ([head : a] [tail : (Listof a)]) #:type-name Cons)
         (define-type (Listof a) (Box (⊕ Nil (Cons a))))

         (: mk-nil (∀ ([a : Reg]) (→ (Listof a))))
         (define (mk-nil) (put (ebox) (variant 0 (nil))))

         (: mk-cons (∀ ([a : Reg]) (→ a (Listof a) (Listof a))))
         (define (mk-cons x xs) (put (ebox) (variant 1 (lcons x xs))))

         (: unwrap-opt (→ (Option Int) Int))
         (define (unwrap-opt o)
           (match o [(variant 0 x) x] [(variant 1 _u) 0]))

         (: unwrap-opt2 (→ (Opt2 Int) Int))
         (define (unwrap-opt2 o)
           (match o
             [(variant 0 inner) (unwrap-opt inner)]
             [(variant 1 _u) -1]))

         (: rev-onto (∀ ([a : Reg]) (→ (Listof a) (Listof a) (Listof a))))
         (define (rev-onto xs acc)
           (let-values ([(eb v) (take xs)])
             (match+ v
               [(nil) (debox eb) acc]
               [(lcons h t) (rev-onto t (put eb (variant 1 (lcons h acc))))])))

         (: sum-list (→ (Listof Int) Int))
         (define (sum-list xs)
           (let-values ([(eb v) (take xs)])
             (match+ v
               [(nil) (debox eb) 0]
               [(lcons h t) (debox eb) (i32+ h (sum-list t))])))

         (: probe (→ Int))
         (define (probe)
           (let* ([o (ann (variant 0 (variant 0 10)) (Opt2 Int))]
                  [xs (rev-onto (mk-cons 1 (mk-cons 2 ((inst-at mk-nil 0 Int)))) ((inst-at mk-nil 0 Int)))])
             (i32+ (unwrap-opt2 o) (sum-list xs)))))))
    (check-regexp-match #rx"export \"probe\"" wat))

  (reject "Direct define-type cycle is rejected"
          #rx"cyclic type alias: A"
          '((define-type A A)
            (: f (→ i32)) (define (f) 0)))
  (reject "Indirect define-type cycle is rejected"
          #rx"cyclic type alias"
          '((define-type A B)
            (define-type B A)
            (: f (→ i32)) (define (f) 0)))
  (reject "Parameterized define-type cycle without nominal break is rejected"
          #rx"cyclic type alias: Loop"
          '((define-type (Loop a) (Box (⊕ (List) (⊗ a (Loop a)))))
            (: f (→ i32)) (define (f) 0)))
  (reject "define-type arity mismatch is rejected"
          #rx"type alias Option expects 1 type argument"
          '((define-type (Option a) (⊕ a (List)))
            (: f (→ (Option i32 i32) i32)) (define (f x) 0)))
  (reject "Nullary define-type with parentheses is rejected"
          #rx"write the nullary type alias Int without parentheses"
          '((define-type Int i32)
            (: f (→ (Int) i32)) (define (f x) x)))
  (reject "define-type cannot collide with nominal type"
          #rx"type alias conflicts with nominal type: Foo"
          '((define-type Foo i32)
            (struct foo () #:type-name Foo)
            (: f (→ i32)) (define (f) 0)))
  (reject "define-type cannot collide with function name"
          #rx"function name conflicts with a type alias"
          '((define-type Foo i32)
            (: Foo (→ i32)) (define (Foo) 0)))

  ;; --- Sol review regressions (alias hygiene/validation) & finite type literals ---

  (test-case "Type aliases preserve definition-site nominal bindings under shadowing ∀ binders"
    (define wat
      (compile-datums
       '((struct point ([x : i32] [y : i32]) #:type-name Point)
         (define-type P Point)
         (: alloc (∀ ([Point : Reg]) (→ (EBox P))))
         (define (alloc) (ebox))
         (: probe (→ i32))
         (define (probe) (begin (debox ((inst-at alloc 0 i32))) 42)))))
    (check-regexp-match #rx"call [$]alloc-8" wat)
    (check-regexp-match #rx"call [$]free-8" wat)
    (check-false (regexp-match? #rx"[$]alloc-4" wat)))

  (reject "Type alias parameters cannot capture free nominal names from another alias body"
          #rx"id return: expected [(]Box i32[)], got [(]Box Point[)]"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (define-type P Point)
            (define-type (A Point) P)
            (: id (→ (Box (A i32)) (Box i32)))
            (define (id b) b)))

  (reject "define-type rejects non-identifier parameters after the first parameter"
          #rx"expected [(]define-type Name Body[)]"
          '((define-type (Bad a 3) a)
            (: probe (→ (Bad i32 i32)))
            (define (probe) 42)))

  (reject "define-type validates unused type arguments in caller scope"
          #rx"expected i32"
          '((define-type (Ignore t) i32)
            (: probe (→ (Ignore UnknownType)))
            (define (probe) 42)))

  (test-case "Finite type literals are the canonical form of (⊕ (List) ... 1) across signatures, aliases, inst-at, and heap"
    (check-equal? (normalize-stack-type #'3) 3)
    (check-equal? (normalize-stack-type #'(⊕ (List) (List) (List))) 3)
    (check-equal? (normalize-stack-type #'2) 2)
    (check-equal? (normalize-stack-type #'(⊕ (List) (List))) 2)
    (check-equal? (normalize-stack-type #'1) 1)
    (check-equal? (normalize-stack-type #'0) 0)
    (check-equal? (normalize-stack-type #'1000000) 1000000)
    (check-equal? (normalize-signature #'(→ 3 i32)) '(→ (3) i32))
    (check-equal? (normalize-signature #'(→ 3 i32))
                  (normalize-signature #'(→ (⊕ (List) (List) (List)) i32)))
    (check-equal? (type-slots 3) 1)
    (check-equal? (type-slots 1000000) 1)
    (check-equal? (type-layout 3) (layout 4 4 '(0)))
    (check-equal? (type-layout 1000000) (layout 4 4 '(0)))
    (check-true (copyable-type? 3))
    (check-false (word-type? 3))
    (check-not-exn
     (λ ()
       (compile-datums
        '((: make-big (→ 1000000))
          (define (make-big) (variant 999999 (list)))
          (: box-big (→ (Box 1000000)))
          (define (box-big) (put (ebox) (make-big)))))))
    (define wat
      (compile-datums
       '((define-type Tri 3)
         (: index (→ Tri i32))
         (define (index x)
           (match x
             [(variant 0 _u) 0]
             [(variant 1 _u) 1]
             [(variant 2 _u) 2]))
         (: box-tri (→ i32))
         (define (box-tri)
           (let*-values ([(eb) ((inst-at ebox 0 3))]
                         [(b) ((inst-at put 0 3) eb (variant 2 (list)))]
                         [(b t1) (peek b)]
                         [(eb2 t2) (take b)])
             (debox eb2)
             (i32+ (index t1) (index t2)))))))
    (check-regexp-match #px"[(]func\\s+[$]index\\s+[(]param [$]v0 i32[)]\\s+[(]result i32[)]" wat)
    (check-regexp-match #rx"call [$]alloc-4" wat))

  (reject "Finite type literal rejects out-of-range variant tag"
          #rx"variant tag 3 out of range for 3-arm sum"
          '((: bad (→ 3))
            (define (bad) (ann (variant 3 (list)) 3))))

  (reject "match/values-at on finite type literal 3 requires all three arms"
          #rx"non-exhaustive match; missing tag 2"
          '((: bad (→ 3 i32))
            (define (bad x)
              (match x
                [(variant 0 _u) 0]
                [(variant 1 _u) 1]))))

  (reject "Negative integer literal in type position is rejected"
          #rx"expected i32"
          '((: bad (→ -1 i32))
            (define (bad x) 0)))

  (test-case "Finite type literal accepts 2^32 boundary (4294967296) with max tag 4294967295"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: max-fin (→ 4294967296))
          (define (max-fin) (variant 4294967295 (list))))))))

  (reject "Finite type literal rejects values above 2^32 (4294967297)"
          #rx"finite type literal exceeds 32-bit tag limit"
          '((: impossible (→ 4294967297))
            (define (impossible) (variant 4294967296 (list)))))

  ;; --- v0.2 Step 2: Single-inhabited-arm sum niche layout & preserved static invariants ---

  (test-case "single-inhabited-sum-arm identifies exactly-one-inhabited sums and leaves multi-arm/all-dead sums tagged"
    (define-values (nominals _ops)
      (parse-nominals (list #'(struct point ([x : i32] [y : i32]) #:type-name Point)
                            #'(struct unit () #:type-name Unit))))
    (define Point (list (hash-ref nominals 'Point)))
    (define Unit (list (hash-ref nominals 'Unit)))
    (check-equal? (single-inhabited-sum-arm '(⊕ 0 i32)) '(1 . i32))
    (check-equal? (single-inhabited-sum-arm '(⊕ 0 (List))) '(1 . (List)))
    (check-equal? (single-inhabited-sum-arm `(⊕ 0 ,Unit)) `(1 . ,Unit))
    (check-equal? (single-inhabited-sum-arm `(⊕ 0 ,Point 0)) `(1 . ,Point))
    (check-equal? (single-inhabited-sum-arm '(⊕ (List 0 i32) (Box i32))) '(1 . (Box i32)))
    (check-false (single-inhabited-sum-arm '(⊕ 0 0)))
    (check-false (single-inhabited-sum-arm '(⊕ i32 (List))))
    (check-false (single-inhabited-sum-arm 2))
    (check-equal? (type-slots `(⊕ 0 ,Point 0)) 2)
    (check-equal? (type-slots `(⊕ 0 ,Unit)) 0)
    (check-equal? (type-layout `(⊕ 0 ,Unit)) (layout 0 4 '()))
    (check-true (zero-slot-object? `(⊕ 0 ,Unit)))
    ;; Nested sums: (⊕ (⊕ 0 i32) (Box i32)) has 1 tag + max(1, 1) = 2 slots.
    (check-equal? (type-slots '(⊕ (⊕ 0 i32) (Box i32))) 2))

  (test-case "Single-inhabited sum (⊕ 0 i32) preserves source tag 1, non-Word/non-Copy-quantifier, and non-exportability"
    (check-false (word-type? '(⊕ 0 i32)))
    (check-false (kind-allows? 'Word '(⊕ 0 i32)))
    (check-false (kind-allows? 'Copy '(⊕ 0 i32)))
    (check-false (scalar-export-scheme? '(∀ () (→ () (⊕ 0 i32)))))
    (check-false (scalar-export-scheme? '(∀ () (→ ((⊕ 0 i32)) i32))))
    (define mod
      (compile-datums-wasm
       '((: mk (→ (⊕ 0 i32)))
         (define (mk) (variant 1 42))
         (: rd (→ (⊕ 0 i32) i32))
         (define (rd s) (match s [(variant 1 x) x]))
         (: probe (→ i32))
         (define (probe) (rd (mk))))))
    (check-equal? (map wasm-export-name (wasm-module-exports mod)) '("probe")))

  (reject "Single-inhabited sum (⊕ 0 i32) still rejects wrong source tag 0 on variant"
          #rx"variant 0 payload 1: expected 0, got i32"
          '((: bad (→ (⊕ 0 i32)))
            (define (bad) (variant 0 42))))

  (reject "Single-inhabited sum (⊕ 0 i32) still rejects wrong source tag 0 in match/values-at"
          #rx"match clause targets uninhabited 0 arm"
          '((: bad (→ (⊕ 0 i32) i32))
            (define (bad s) (match s [(variant 0 x) (absurd x)]))))

  (reject "Single-inhabited sum (⊕ 0 i32) cannot instantiate ∀ ([t : Reg])"
          #rx"id-word: type parameter requires a Word"
          '((: id-word (∀ ([t : Reg]) (→ t t)))
            (define (id-word x) x)
            (: bad (→ (⊕ 0 i32) (⊕ 0 i32)))
            (define (bad s) (id-word s))))

  (reject "Single-inhabited sum (⊕ 0 i32) cannot instantiate ∀ ([t : Copy])"
          #rx"id-copy: type parameter requires a Word.*missing Reg transport"
          '((: id-copy (∀ ([t : Copy]) (→ t t)))
            (define (id-copy x) x)
            (: bad (→ (⊕ 0 i32) (⊕ 0 i32)))
            (define (bad s) (id-copy s))))

  (test-case "Deeply nested single-inhabited sums compute slots in linear time and preserve all-dead sum semantics"
    (define deep-i32 (for/fold ([t 'i32]) ([_ (in-range 4000)]) `(⊕ 0 ,t)))
    (define deep-unit (for/fold ([t '(List)]) ([_ (in-range 4000)]) `(⊕ 0 ,t)))
    (check-equal? (type-slots deep-i32) 1)
    (check-equal? (type-layout deep-i32) (layout 4 4 '(0)))
    (check-equal? (type-slots deep-unit) 0)
    (check-true (zero-slot-object? deep-unit))
    ;; All-dead sums retain 1 tag slot, and remain uninhabited when nested inside an outer sum.
    (check-equal? (type-slots '(⊕ 0 0)) 1)
    (check-equal? (type-slots '(⊕ (⊕ 0 0) i32)) 1)
    (check-equal? (type-slots '(⊕ (⊕ 0 0) (⊕ 0 0))) 2))

  ;; --- Issue #47 Step 1: Kind, ABI, zero-slot arity, and View permission invariants ---

  (test-case "1-slot vs inhabitance vs Word ABI table (Issue #47 counterexample)"
    (for ([row (in-list '((i32 1 #f #t #t 2)
                          ((⊕ 0 i32) 1 #f #f #f 2)
                          ((⊕ 0 0) 1 #t #f #f 1)))])
      (match-define (list a expected-slots expected-uninhab? expected-word? expected-copy? expected-sum-slots) row)
      (check-equal? (type-slots a) expected-slots)
      (check-equal? (uninhabited-type? a) expected-uninhab?)
      (check-equal? (word-type? a) expected-word?)
      (check-equal? (kind-allows? 'Word a) expected-word?)
      (check-equal? (kind-allows? 'Type a) expected-word?)
      (check-equal? (kind-allows? 'Copy a) expected-copy?)
      (check-equal? (type-slots `(⊕ ,a i32)) expected-sum-slots)))

  (reject "Word polymorphism rejects (⊕ 0 0) in (→ i32 (⊕ a i32)) via inference (prevents 2-slot vs 1-slot ABI mismatch)"
          #rx"right: type parameter requires a Word, got [(]⊕ 0 0[)]"
          '((: right (∀ ([a : Reg]) (→ i32 (⊕ a i32))))
            (define (right n) (variant 1 n))
            (: bad (→ i32 (⊕ (⊕ 0 0) i32)))
            (define (bad n) (right n))))

  (reject "Word polymorphism rejects (⊕ 0 0) in (→ i32 (⊕ a i32)) via explicit inst-at"
          #rx"right: type parameter requires a Word, got [(]⊕ 0 0[)]"
          '((: right (∀ ([a : Reg]) (→ i32 (⊕ a i32))))
            (define (right n) (variant 1 n))
            (: bad (→ i32 (⊕ (⊕ 0 0) i32)))
            (define (bad n) ((inst-at right 0 (⊕ 0 0)) n))))

  (test-case "Zero-slot types (0, (List), Void, (Values), and 0-field nominal struct) have distinct inhabitance and logical arities"
    (define-values (nominals _ops)
      (parse-nominals (list #'(struct unit () #:type-name Unit))))
    (define Unit (list (hash-ref nominals 'Unit)))
    ;; 0 / Nothing: 0 slots, uninhabited, 1 logical value, unsized for Box/struct.
    (check-equal? (type-slots '0) 0)
    (check-true (uninhabited-type? '0))
    (check-equal? (unpack-channel-type '0) '(0))
    (check-false (word-type? '0))
    (check-true (copyable-type? '0))
    (check-false (kind-allows? 'Word '0))
    (check-false (kind-allows? 'Copy '0))
    (check-false (type-layout '0))
    ;; (Values): 0 slots, 0 logical values (empty return channel).
    (check-equal? (unpack-channel-type '(Values)) '())
    ;; 1 / (List): 0 slots, inhabited, 1 logical value.
    (check-equal? (type-slots '(List)) 0)
    (check-false (uninhabited-type? '(List)))
    (check-equal? (unpack-channel-type '(List)) '((List)))
    (check-false (word-type? '(List)))
    (check-true (copyable-type? '(List)))
    (check-false (kind-allows? 'Word '(List)))
    (check-false (kind-allows? 'Copy '(List)))
    (check-equal? (type-layout '(List)) (layout 0 4 '()))
    ;; Void (built-in 0-field nominal struct): 0 slots, inhabited, 1 logical value, distinct from (List).
    (check-equal? (type-slots void-type) 0)
    (check-false (uninhabited-type? void-type))
    (check-equal? (unpack-channel-type void-type) (list void-type))
    (check-false (word-type? void-type))
    (check-true (copyable-type? void-type))
    (check-false (kind-allows? 'Word void-type))
    (check-false (kind-allows? 'Copy void-type))
    (check-equal? (type-layout void-type) (layout 0 4 '()))
    ;; 0-field nominal struct Unit: 0 slots, inhabited, 1 logical value.
    (check-equal? (type-slots Unit) 0)
    (check-false (uninhabited-type? Unit))
    (check-equal? (unpack-channel-type Unit) (list Unit))
    (check-false (word-type? Unit))
    (check-true (copyable-type? Unit))
    (check-false (kind-allows? 'Word Unit))
    (check-false (kind-allows? 'Copy Unit))
    (check-equal? (type-layout Unit) (layout 0 4 '()))
    ;; Function call/return logical arities compile cleanly.
    (check-not-exn
     (λ ()
       (compile-datums
        '((struct unit () #:type-name Unit)
          (: diverge (→ Nothing))
          (define (diverge) (diverge))
          (: unwrap-zero-sum (→ (⊕ Nothing i32) i32))
          (define (unwrap-zero-sum s)
            (match s
                            [(variant 1 n) n]))
          (: ret-empty (→ (Values)))
          (define (ret-empty) (values))
          (: ret-void (→ Void))
          (define (ret-void) (void))
          (: take-void (→ Void i32))
          (define (take-void _v) 7)
          (: ret-unit (→ Unit))
          (define (ret-unit) (unit))
          (: take-unit (→ Unit i32))
          (define (take-unit u)
            (match u
              [(unit) 11]))
          (: probe (→ i32))
          (define (probe)
            (let*-values ([() (ret-empty)]
                          [(v) (ret-void)]
                          [(u) (ret-unit)])
              (i32+ (take-void v) (take-unit u)))))))))

  (reject "0 is rejected in function parameter position"
          #rx"function parameter cannot have uninhabited type 0"
          '((: bad (→ 0 i32))
            (define (bad z) (absurd z))))

  (reject "Nothing is rejected in function parameter position"
          #rx"function parameter cannot have uninhabited type 0"
          '((: bad (→ Nothing i32))
            (define (bad z) (absurd z))))

  (reject "zero-factor product (⊗ 0 i32) is rejected in function parameter position"
          #rx"function parameter cannot have uninhabited type \\(List 0 i32\\)"
          '((: bad (→ (⊗ 0 i32) i32))
            (define (bad p) (let-values ([(z _x) (list->values p)]) (absurd z)))))

  (test-case "0 / Nothing remains valid in function return types and ⊕ sum arms"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: diverge (→ Nothing))
          (define (diverge) (diverge))
          (: fail (→ i32 0))
          (define (fail _x) (diverge))
          (: unwrap (→ (⊕ 0 i32) i32))
          (define (unwrap s)
            (match s
                            [(variant 1 n) n])))))))

  (reject "0 / Nothing is rejected in nominal struct fields"
          #rx"cannot contain uninhabited type|field .* cannot be uninhabited|uninhabited"
          '((struct bad ([z : Nothing]))
            (: probe (→ i32))
            (define (probe) 0)))

  (reject "0-field nominal struct Unit requires 1 explicit argument at call site"
          #rx"take-unit: expected 1 argument[(]s[)], got 0"
          '((struct unit () #:type-name Unit)
            (: take-unit (→ Unit i32))
            (define (take-unit u) (match u [(unit) 11]))
            (: bad (→ i32))
            (define (bad) (take-unit))))

  (reject "Void function takes 1 logical parameter (cannot omit the parameter)"
          #rx"parameter count does not match signature"
          '((: bad (→ Void i32))
            (define (bad) 7)))

  (test-case "Owned vs Borrowed (View) 1-slot types have distinct Word, Copy, unrestricted, View, and export permissions"
    (define rows
      (list (list 'i32 1 #t #t #t #f #t #t #t)
            (list '(Box i32) 1 #t #f #f #f #t #f #f)
            (list '(View (Box i32)) 1 #f #f #t #t #f #f #f)))
    (for ([row (in-list rows)])
      (match-define (list ty slots word? copy? unres? has-view? allow-word? allow-copy? export?) row)
      (check-equal? (type-slots ty) slots)
      (check-equal? (word-type? ty) word?)
      (check-equal? (copyable-type? ty) copy?)
      (check-equal? (unrestricted-type? ty) unres?)
      (check-equal? (contains-view? ty) has-view?)
      (check-equal? (kind-allows? 'Word ty) allow-word?)
      (check-equal? (kind-allows? 'Type ty) allow-word?)
      (check-equal? (kind-allows? 'Copy ty) allow-copy?)
      (check-equal? (scalar-export-scheme? `(∀ () (→ (,ty) i32))) export?)))

  (test-case "Concrete copyable-type? vs Copy quantifier vs host scalar-export-scheme?"
    (define-values (nominals _ops)
      (parse-nominals (list #'(struct point ([x : i32] [y : i32]) #:type-name Point))))
    (define Point (list (hash-ref nominals 'Point)))
    (define rows
      (list (list Point 2 #t #f #f #f #f)
            (list 2 1 #t #f #f #f #f)
            (list '(⊕ 0 i32) 1 #t #f #f #f #f)
            (list 'Boolean 1 #t #t #t #t #f)
            (list 'i32 1 #t #t #t #t #t)))
    (for ([row (in-list rows)])
      (match-define (list ty slots copy? word? allow-word? allow-copy? export?) row)
      (check-equal? (type-slots ty) slots)
      (check-equal? (copyable-type? ty) copy?)
      (check-equal? (word-type? ty) word?)
      (check-equal? (kind-allows? 'Word ty) allow-word?)
      (check-equal? (kind-allows? 'Copy ty) allow-copy?)
      (check-equal? (scalar-export-scheme? `(∀ () (→ (,ty) i32))) export?)
      (check-equal? (scalar-export-scheme? `(∀ () (→ () ,ty))) export?)))

  (test-case "Scalar Refine preserves Word/Copy erasure, ABI red line (never uninhabited), and non-exportability"
    (define false-ref (normalize-stack-type #'(Refine ([x : i32]) #f)))
    (check-false (uninhabited-type? false-ref))
    (check-false (zero-factor? false-ref))
    (check-equal? (type-slots false-ref) 1)
    (check-equal? (type-slots `(⊕ ,false-ref i32)) 2)
    (check-true (word-type? false-ref))
    (check-true (copyable-type? false-ref))
    (check-equal? (view-project false-ref) false-ref)
    (check-false (scalar-export-scheme? `(∀ () (→ (,false-ref) i32))))
    (check-exn #rx"reserved type name"
               (λ () (normalize-scheme #'(∀ ([Refine : Reg]) (→ i32)))))))
