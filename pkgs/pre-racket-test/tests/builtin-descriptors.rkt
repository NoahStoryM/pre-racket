#lang racket/base

(module+ test
  (require racket/file
           racket/port
           racket/string
           racket/system
           rackunit
           pre-racket
           pre-racket/eval
           pre-racket/private/check/primitives
           pre-racket/private/structs
           pre-racket/private/types
           "support.rkt")

  (define (compile-tier tier forms)
    (compile-pre-racket (map (λ (f) (datum->syntax #f f)) forms) #:tier tier))

  (define (eval-datums forms fn [args '()])
    (eval-pre-racket-export (compile-datums-checked forms) fn args))

  (define (run-wat-all-exports/wabt wat)
    (define-values (wat2wasm wasm-validate wasm-interp)
      (require-or-find-wabt "tests/builtin-descriptors.rkt"))
    (if (and wat2wasm wasm-validate wasm-interp)
        (let ([tmp-wat (make-temporary-file "builtin-desc-~a.wat")]
              [tmp-wasm (make-temporary-file "builtin-desc-~a.wasm")])
          (dynamic-wind
            void
            (λ ()
              (display-to-file wat tmp-wat #:exists 'replace)
              (check-true (system* wat2wasm tmp-wat "-o" tmp-wasm))
              (check-true (system* wasm-validate tmp-wasm))
              (with-output-to-string
                (λ ()
                  (check-true (system* wasm-interp tmp-wasm "--run-all-exports")))))
            (λ ()
              (when (file-exists? tmp-wat) (delete-file tmp-wat))
              (when (file-exists? tmp-wasm) (delete-file tmp-wasm)))))
        'skipped))

  ;; ------------------------------------------------------------------
  ;; 1. Core registry & structured descriptor contracts
  ;; ------------------------------------------------------------------

  (test-case "builtin-type-descriptors exposes append, append*, flatten, and apply disjoint from primitive-types"
    (check-equal? (sort (hash-keys builtin-type-descriptors) symbol<?)
                  '(append append* apply flatten))
    (for ([name (in-list '(append append* flatten apply))])
      (check-false (hash-has-key? primitive-types name))
      (check-false (hash-has-key? builtin-sequence-types name))
      (check-true (builtin-type-descriptor? (hash-ref builtin-type-descriptors name))))
    (check-equal? (builtin-type-descriptor->datum (hash-ref builtin-type-descriptors 'append))
                  '(builtin-descriptor append ((P : GroupPack))
                     (inputs (splice (TupleEach P)))
                     (output (List (Concat P)))))
    (check-equal? (builtin-type-descriptor->datum (hash-ref builtin-type-descriptors 'append*))
                  '(builtin-descriptor append* ((P : GroupPack) (Q : GroupPack))
                     (inputs (splice (TupleEach P)) (value (List (TupleEach Q))))
                     (output (List (Concat P Q)))))
    (check-equal? (builtin-type-descriptor->datum (hash-ref builtin-type-descriptors 'flatten))
                  '(builtin-descriptor flatten ((A : Pack))
                     (inputs (value (Tree A)))
                     (output (List A))))
    (check-equal? (builtin-type-descriptor->datum (hash-ref builtin-type-descriptors 'apply))
                  '(builtin-descriptor apply ((f : StaticCallee) (A : Pack) (B : Pack))
                     (inputs (static-callee f) (splice A) (value (List B)))
                     (output (Call f (Concat A B)))))
    ;; Tree is a static shape matcher, never a PreRacket value type
    (check-false (value-type? (tree-shape 'A)))
    (check-false (channel-type? (tree-shape 'A)))
    ;; `*` is NOT a reserved name
    (check-false (reserved-name? '*)))

  (test-case "append and append* descriptors distinguish spliced TupleEach(P) from one List(TupleEach(Q)) value"
    (define app-desc (hash-ref builtin-type-descriptors 'append))
    (define apps-desc (hash-ref builtin-type-descriptors 'append*))

    ;; append: 0 args -> 1 empty tuple (List)
    (define app-0 (instantiate-builtin-type-descriptor app-desc (hasheq 'P '())))
    (check-equal? app-0 '(→ () (List)))
    (let-values ([(ins outs) (signature-parts app-0)])
      (check-equal? ins '())
      (check-equal? outs '((List))))

    ;; append: empty groups + heterogeneous + linear + View
    (define app-many
      (instantiate-builtin-type-descriptor
       app-desc
       (hasheq 'P '(() (i32) () (Boolean (Box i32) (View (Box i32)))))))
    (check-equal? app-many
                  '(→ ((List) (List i32) (List) (List Boolean (Box i32) (View (Box i32))))
                      (List i32 Boolean (Box i32) (View (Box i32)))))

    ;; append*: P empty, Q empty -> 1 required trailing (List) argument
    (define apps-00 (instantiate-builtin-type-descriptor apps-desc (hasheq 'P '() 'Q '())))
    (check-equal? apps-00 '(→ ((List)) (List)))
    (let-values ([(ins outs) (signature-parts apps-00)])
      (check-equal? ins '((List)))
      (check-equal? outs '((List))))

    ;; append*: P non-empty, Q empty
    (define apps-p0 (instantiate-builtin-type-descriptor apps-desc (hasheq 'P '((i32) ()) 'Q '())))
    (check-equal? apps-p0 '(→ ((List i32) (List) (List)) (List i32)))

    ;; append*: P empty, Q non-empty with empty inner groups
    (define apps-0q
      (instantiate-builtin-type-descriptor apps-desc (hasheq 'P '() 'Q '(() (Boolean) (i32 (EBox i32))))))
    (check-equal? apps-0q
                  '(→ ((List (List) (List Boolean) (List i32 (EBox i32))))
                      (List Boolean i32 (EBox i32))))

    ;; append*: P and Q independent
    (define apps-pq
      (instantiate-builtin-type-descriptor
       apps-desc
       (hasheq 'P '((i32) ())
               'Q '((Boolean) ((View (Box i32)))))))
    (check-equal? apps-pq
                  '(→ ((List i32) (List) (List (List Boolean) (List (View (Box i32)))))
                      (List i32 Boolean (View (Box i32)))))

    ;; Values channels rejected inside packs/groups
    (check-exn exn:fail:contract?
               (λ () (instantiate-builtin-type-descriptor app-desc (hasheq 'P '(((Values i32 Boolean)))))))
    (check-exn exn:fail:contract?
               (λ () (instantiate-builtin-type-descriptor apps-desc (hasheq 'P '() 'Q '(((Values))))))))

  (test-case "flatten descriptor matches Tree(A) with empty branches, projected Views, rigid leaves, and unknown rejection"
    (define flat-desc (hash-ref builtin-type-descriptors 'flatten))
    (define r-word (rigid 'a 'Word))

    ;; Empty and nested-empty trees
    (check-equal? (instantiate-builtin-type-descriptor flat-desc (hasheq 'tree '(List)))
                  '(→ ((List)) (List)))
    (check-equal? (instantiate-builtin-type-descriptor flat-desc (hasheq 'tree '(List (List) (List (List)))))
                  '(→ ((List (List) (List (List)))) (List)))

    ;; Non-List leaf & rigid leaf stay opaque
    (check-equal? (instantiate-builtin-type-descriptor flat-desc (hasheq 'tree 'i32))
                  '(→ (i32) (List i32)))
    (check-equal? (instantiate-builtin-type-descriptor flat-desc (hasheq 'tree r-word))
                  `(→ (,r-word) (List ,r-word)))

    ;; Projected View over nested Lists + opaque View (Box i32) + rigid leaf
    (define tree-view `(List (View (List (List i32) (Box i32))) (List) (List ,r-word (⊕ i32 Boolean))))
    (check-equal? (instantiate-builtin-type-descriptor flat-desc (hasheq 'tree tree-view))
                  `(→ (,tree-view) (List i32 (View (Box i32)) ,r-word (⊕ i32 Boolean))))

    ;; Unknown shape triggers on-unknown; mismatched A is rejected
    (check-exn exn:fail:contract?
               (λ () (instantiate-builtin-type-descriptor flat-desc (hasheq 'tree `(List ,(unknown))))))
    (check-exn exn:fail:contract?
               (λ () (instantiate-builtin-type-descriptor flat-desc (hasheq 'tree '(List i32) 'A '(Boolean))))))

  (test-case "apply descriptor forwards static callee return channel for 0/1/many inputs and outputs"
    (define apply-desc (hash-ref builtin-type-descriptors 'apply))

    ;; 0 prefix, 0 tail, 0 outputs (Values)
    (define a0
      (instantiate-builtin-type-descriptor
       apply-desc
       (hasheq 'f (static-callee-result 'noop '(Values)) 'A '() 'B '())))
    (check-equal? a0 '(→ ((List)) (Values)))
    (let-values ([(ins outs) (signature-parts a0)])
      (check-equal? ins '((List)))
      (check-equal? outs '()))

    ;; 0 prefix, 1 tail, 1 output
    (define a1
      (instantiate-builtin-type-descriptor
       apply-desc
       (hasheq 'f (static-callee-result 'inc 'i32) 'A '() 'B '(i32))))
    (check-equal? a1 '(→ ((List i32)) i32))

    ;; Many prefix, many tail, multi-value return channel
    (define am
      (instantiate-builtin-type-descriptor
       apply-desc
       (hasheq 'f (static-callee-result 'mix '(Values (Box i32) Boolean i32))
               'A '(i32 Boolean)
               'B '((Box i32) (View (Box i32))))))
    (check-equal? am '(→ (i32 Boolean (List (Box i32) (View (Box i32))))
                         (Values (Box i32) Boolean i32)))
    (let-values ([(ins outs) (signature-parts am)])
      (check-equal? ins '(i32 Boolean (List (Box i32) (View (Box i32)))))
      (check-equal? outs '((Box i32) Boolean i32)))

    ;; Non-static callee or Values inside packs rejected
    (check-exn exn:fail:contract?
               (λ () (instantiate-builtin-type-descriptor
                      apply-desc
                      (hasheq 'f '(→ (i32) i32) 'A '() 'B '(i32)))))
    (check-exn exn:fail:contract?
               (λ () (instantiate-builtin-type-descriptor
                      apply-desc
                      (hasheq 'f (static-callee-result 'f 'i32) 'A '((Values)) 'B '())))))

  ;; ------------------------------------------------------------------
  ;; 2. End-to-end positive tests (Path A + Path C strict WABT)
  ;; ------------------------------------------------------------------

  (test-case "End-to-end append, append*, and flatten across empty, zero/multi-slot, linear, View, and rigid leaves"
    (define prog
      '((struct unit () #:type-name Unit)
        (struct pair ([a : i32] [b : i32]) #:type-name Pair)

        ;; Polymorphic rigid-leaf flatten: does NOT recurse into rigid [a : Reg]
        (: wrap-rigid (All ([a : Reg]) (-> a (List a))))
        (define (wrap-rigid x) (flatten x))

        (: test-append-empty (-> i32))
        (define (test-append-empty)
          (let-values ([() (list->values (append))])
            (let-values ([() (list->values (append (list) (list)))])
              (let-values ([() (list->values (append* (list)))])
                (let-values ([() (list->values (append* (list) (list (list) (list))))])
                  11)))))

        (: test-append-linear-and-view (-> i32))
        (define (test-append-linear-and-view)
          (define b1 (put (ebox) 10))
          (define eb1 (ebox))
          (define u (unit))
          (define p (pair 3 4))
          ;; append with empty groups, zero-slot Unit, multi-slot Pair, linear Box & EBox
          (define merged (append (list) (list b1 u) (list) (list p eb1)))
          ;; projected View through append and append*
          (define view-sum
            (view (merged)
              (let*-values ([(a1 a2) (split-at merged 2)])
                (define vapp (append (list) a1 a2))
                (define vapp* (append* (list) (list a1 (list) a2)))
                (match-define (list vb1 _vu vp _veb1) vapp)
                (match-define (list vb2 _vu2 vp2 _veb2) vapp*)
                (match-define (pair x1 y1) vp)
                (match-define (pair x2 y2) vp2)
                (i32+ (i32+ (box-ref vb1) (box-ref vb2))
                      (i32+ (i32+ x1 y1) (i32+ x2 y2))))))
          ;; consume linear resources cleanly via append*
          (match-define (list b1* _u* p* eb1*)
            (append* (list) (list merged (list))))
          (match-define (pair px py) p*)
          (define-values (eb2 bv) (take b1*))
          (define b2 (put eb1* (i32+ bv (i32+ px py))))
          (define-values (eb3 bv2) (take b2))
          (debox eb2)
          (debox eb3)
          (i32+ view-sum bv2))

        (: test-flatten-shapes (-> i32))
        (define (test-flatten-shapes)
          (define b (put (ebox) 25))
          (define nested (list (list) (list (list 5 (list)) (list b (pair 2 3))) (list (list))))
          (define vsum
            (view (nested)
              (match-define (list n vb vp) (flatten nested))
              (match-define (pair x y) vp)
              (i32+ n (i32+ (box-ref vb) (i32+ x y)))))
          (match-define (list n2 b2 p2) (flatten nested))
          (match-define (pair x2 y2) p2)
          ;; Rigid leaf flatten preserves Box handle as single leaf
          (match-define (list b3) (wrap-rigid b2))
          (define-values (eb bv) (take b3))
          (debox eb)
          (i32+ vsum (i32+ n2 (i32+ bv (i32+ x2 y2)))))))

    (check-equal? (eval-datums prog 'test-append-empty) (eval-ok '(11)))
    (check-equal? (eval-datums prog 'test-append-linear-and-view) (eval-ok '(51)))
    (check-equal? (eval-datums prog 'test-flatten-shapes) (eval-ok '(70)))
    (for ([opt? (in-list '(#f #t))])
      (define wat (compile-pre-racket (map (λ (f) (datum->syntax #f f)) prog) #:opt? opt?))
      (define out (run-wat-all-exports/wabt wat))
      (unless (eq? out 'skipped)
        (check-regexp-match #rx"test-append-empty\\(\\) => i32:11" out)
        (check-regexp-match #rx"test-append-linear-and-view\\(\\) => i32:51" out)
        (check-regexp-match #rx"test-flatten-shapes\\(\\) => i32:70" out))))

  (test-case "End-to-end apply with 0/1/many outputs, . rest vs tuple param, inst-at, Refine, Dead, View, and * identifiers"
    (define prog
      '((define-type Pos (Refine ([x : i32]) (s32> x 0)))
        ;; Existing `*` identifiers (function, local variable, explicit-kind type var) remain valid
        (: * (-> i32 i32 i32))
        (define (* x y)
          (define * 1)
          (i32* (i32* x y) *))

        (: id-star (All ([* : Reg]) (-> * *)))
        (define (id-star x) x)

        (: noop (-> (Values)))
        (define (noop) (values))

        (: add-pos (-> Pos Pos Pos))
        (define (add-pos a b)
          (if (and (s32<= a 1000) (s32<= b 1000))
              (i32+ a b)
              1))

        (: pair-sum-and-diff (-> i32 i32 (Values i32 i32)))
        (define (pair-sum-and-diff x y)
          (values (i32+ x y) (i32- x y)))

        ;; Dotted `. rest` binding vs single `(List ...)` parameter
        (: rest-fn (-> i32 i32 i32 i32))
        (define (rest-fn head . rest)
          (match-define (list a b) rest)
          (i32+ head (i32+ a b)))

        (: single-tuple-fn (-> (List i32 i32) i32))
        (define (single-tuple-fn xs)
          (match-define (list a b) xs)
          (i32+ a b))

        (: read-view-pair (-> (View (Box i32)) i32 i32))
        (define (read-view-pair vb k)
          (i32+ (box-ref vb) k))

        (: diverge (-> Nothing))
        (define (diverge) (diverge))

        (: dead-apply (-> Boolean i32))
        (define (dead-apply flag)
          (if flag (apply add-pos 1 (absurd (diverge))) 0))

        (: test-apply-all (-> i32))
        (define (test-apply-all)
          ;; 0-output apply (both literal and general tail)
          (define empty-xs (list))
          (let*-values ([() (apply noop (list))]
                        [() (apply noop empty-xs)])
              ;; Multi-output apply (general tail)
              (define xy (list 10 3))
              (define-values (s d) (apply pair-sum-and-diff xy))
              ;; `. rest` surface arity vs single tuple parameter
              (define r1 (apply rest-fn 1 (list 2 3)))
              (define r2 (apply rest-fn 1 xy))
              (define t1 (apply single-tuple-fn (list xy)))
              ;; inst-at on user polymorphic fn and eligible specialized builtin (ebox / put)
              (define eb (apply (inst-at ebox 0 i32) (list)))
              (define b (apply (inst-at put 0 i32) eb (list 20)))
              (define b2 (apply (inst-at id-star 0 (Box i32)) (list b)))
              ;; Projected View tail in apply
              (define vres
                (view (b2)
                  (define vargs (list b2 5))
                  (apply read-view-pair vargs)))
              (define-values (eb2 bv) (take b2))
              (debox eb2)
              ;; Refined apply (literal and general tail) + `*` function
              (define pos-tail (ann (list 4) (List Pos)))
              (define p1 (apply add-pos 2 (list 3)))
              (define p2 (apply add-pos 2 pos-tail))
              (define m (apply * 3 (list 4)))
              ;; s=13, d=7, r1=6, r2=14, t1=13, vres=25, bv=20, p1=5, p2=6, m=12 -> total 121
              (i32+ (i32+ (i32+ s d) (i32+ r1 r2))
                    (i32+ (i32+ t1 vres)
                          (i32+ (i32+ bv p1) (i32+ p2 m))))))))

    (check-equal? (eval-datums prog 'test-apply-all) (eval-ok '(121)))
    (for ([opt? (in-list '(#f #t))])
      (define wat (compile-pre-racket (map (λ (f) (datum->syntax #f f)) prog) #:opt? opt?))
      (define out (run-wat-all-exports/wabt wat))
      (unless (eq? out 'skipped)
        (check-regexp-match #rx"test-apply-all\\(\\) => i32:121" out))))
    ;; Separate module verifying `(define-type * i32)` remains accepted
    (check-equal? (eval-datums '((define-type * i32)
                                 (: main (-> *))
                                 (define (main) 7))
                               'main)
                  (eval-ok '(7)))

  ;; ------------------------------------------------------------------
  ;; 3. Negative tests: user .../*, Tree-as-value, first-class apply,
  ;;    inst-at on reserved forms, unresolved flatten, linear errors
  ;; ------------------------------------------------------------------

  (test-case "User .../* pack syntax and Tree value type remain rejected"
    (check-exn #rx"dotted type sequence binders"
               (λ ()
                 (compile-datums
                  '((: bad (All (A ... *) (-> A (List A))))
                    (define (bad x) (list x))))))
    (check-exn #rx"missing kind annotation on type parameter \\*"
               (λ ()
                 (compile-datums
                  '((: bad (All (*) (-> * *)))
                    (define (bad x) x)))))
    (check-exn exn:fail:syntax?
               (λ ()
                 (compile-datums
                  '((: bad (-> (Tree i32) (List i32)))
                    (define (bad x) (flatten x)))))))

  (test-case "apply rejects first-class function values and non-append reserved forms; inst-at rejects append/append*/flatten/apply"
    (check-exn #rx"unknown function: f"
               (λ ()
                 (compile-datums
                  '((: bad (-> i32 i32))
                    (define (bad f) (apply f (list 1)))))))
    (for ([reserved (in-list '(append* flatten apply list list->values))])
      (check-exn (regexp (format "apply: cannot call reserved form ~a" (regexp-quote (symbol->string reserved))))
                 (λ ()
                   (compile-datums
                    `((: bad (-> (List i32)))
                      (define (bad) (apply ,reserved (list (list 1)))))))))
    (for ([reserved (in-list '(append append* flatten apply list list->values))])
      (check-exn (regexp (format "inst-at: cannot instantiate reserved form ~a" (regexp-quote (symbol->string reserved))))
                 (λ ()
                   (compile-datums
                    `((: bad (-> (List i32)))
                      (define (bad) ((inst-at ,reserved 0 i32) (list 1))))))))
    (check-exn #rx"inst-at: cannot instantiate reserved form append"
               (λ ()
                 (compile-datums
                  '((: bad (-> (List i32)))
                    (define (bad) (apply (inst-at append 0 i32) (list (list 1)))))))))

  (test-case "append/append*/flatten shape errors and linear resource violations remain rejected"
    ;; append with non-List arg
    (check-exn #rx"append: argument 1 must be a \\(List \\.\\.\\.\\) type"
               (λ ()
                 (compile-datums
                  '((: bad (-> i32 (List i32)))
                    (define (bad x) (append x))))))
    ;; append* with 0 args
    (check-exn #rx"append\\*: expected at least 1 argument\\(s\\), got 0"
               (λ ()
                 (compile-datums
                  '((: bad (-> (List)))
                    (define (bad) (append*))))))
    ;; append* with non-List inner element in trailing list
    (check-exn #rx"append\\*: element 2 of last argument must be a \\(List \\.\\.\\.\\) type"
               (λ ()
                 (compile-datums
                  '((: bad (-> (List i32)))
                    (define (bad) (append* (list (list 1) 2)))))))
    ;; flatten unresolved-shape diagnostic preserved
    (check-exn #rx"flatten: cannot determine whether type is a List; add a type annotation"
               (λ ()
                 (compile-datums
                  '((: diverge (-> Nothing))
                    (define (diverge) (diverge))
                    (: bad (-> (List)))
                    (define (bad)
                      (let-values ([(x) (absurd (diverge))])
                        (flatten x)))))))
    ;; linear resource leak through append / flatten rejected
    (check-exn exn:fail:syntax?
               (λ ()
                 (compile-datums
                  '((: leak (-> (Box i32) i32))
                    (define (leak b)
                      (define xs (append (list b) (list 1)))
                      0)))))
    (check-exn exn:fail:syntax?
               (λ ()
                 (compile-datums
                  '((: dup (-> (Box i32) (List (Box i32) (Box i32))))
                    (define (dup b)
                      (append (list b) (list b)))))))))
