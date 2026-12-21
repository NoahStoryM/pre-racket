#lang racket/base

(require racket/list rackunit pre-racket pre-racket/eval "support.rkt")

(define (forms datum) (map (λ (x) (datum->syntax #f x)) datum))
(define (checked datum)
  (compile-pre-racket-checked (forms datum) #:tier 'base))
(define (wat datum opt?)
  (compile-pre-racket (forms datum) #:tier 'base #:opt? opt?))
(define (reject rx datum)
  (check-exn (lambda (e) (and (exn:fail:syntax? e) (regexp-match? rx (exn-message e))))
             (lambda () (checked datum))))

(define wrapped
  '((provide run)
    (: sign-boundary
       (Π ([ignored : i32])
          (Refine ([r : i32]) (= (u32->nat r) (u32->nat #x80000000)))))
    (define (sign-boundary ignored)
      (define edge (i32+ #x7fffffff 1))
      edge)
    (: run (→ (Values i32 i32 i32)))
    (define (run)
      (define edge (sign-boundary 0))
      (values
       (ann (i32+ #xffffffff 1) (Refine ([r : i32]) (= (u32->nat r) 0)))
       (ann -1 (Refine ([r : i32]) (= (u32->nat r) 4294967295)))
       (ann edge (Refine ([r : i32]) (= (u32->nat r) 2147483648)))))))

;; A static parameter in a regular value refinement alone does not need
;; Π. The second helper needs the caller's immutable input observation.
(define witness
  '((: from-len (∀ ([n : Nat]) (→ (Refine ([k : i32]) (= (u32->nat k) n)) i32)))
    (define (from-len x) x)
    (: check-next
       (∀ ([n : Nat])
         (Π ([lo : (Refine ([k : i32])
                      (and (s32>= k 0) (= (u32->nat k) n)))]
             [hi : (Refine ([k : i32]) (< (u32->nat lo) (u32->nat k)))])
           (Refine ([out : i32]) (= (u32->nat out) (u32->nat lo))))))
    (define (check-next lo hi)
      (define prev lo)
      (set! lo hi)
      prev)
    (: run (→ (Values i32 i32)))
    (define (run)
      (define x : i32 2)
      (define y ((inst-at check-next 0 2) x 3))
      (set! x 3)
      (values ((inst-at from-len 0 2) y) x))))

(module+ test
  (test-case "a signed guard simplifies only its own Nat-projection conjunction"
    (define bounded '(and (s32>= word 0) (= (u32->nat word) 4294967295)))
    (define high '(= (u32->nat word) 4294967295))
    (define (probe value predicate)
      `((: probe (-> i32))
        (define (probe) (ann ,value (Refine ([word : i32]) ,predicate)))))
    ;; High-half bits have an unsigned projection, but the signed guard
    ;; is false. It must not affect a sibling disjunct, a negation or an arm.
    (for ([predicate (in-list
                     (list `(or ,bounded ,high)
                           `(and (not ,bounded) ,high)
                           `(if (s32>= word 0) ,bounded ,high)))])
      (check-equal? (eval-pre-racket-export (checked (probe -1 predicate)) 'probe)
                    (eval-ok '(-1))))
    (reject #rx"refinement failed" (probe -1 bounded))
    (reject #rx"refinement failed"
            '((: probe (-> i32 i32))
              (define (probe value)
                (ann value (Refine ([word : i32])
                             (and (s32>= word 0) (= (u32->nat word) 7))))))))

  (test-case "a rigid Nat parameter is not restricted to the signed word interval"
    (define high-half
      '((: identity
           (∀ ([n : Nat])
             (Π ([x : (Refine ([w : i32]) (= (u32->nat w) n))])
                (Refine ([r : i32]) (= (u32->nat r) n)))))
        (define (identity x) x)
        (: run (→ i32))
        (define (run) ((inst-at identity 0 4294967295) -1))))
    (check-equal? (cdr (assoc "run" (eval-pre-racket-exports (checked high-half))))
                  (eval-ok '(-1)))
    (reject #rx"refinement failed"
            '((: bad
                 (∀ ([n : Nat])
                   (Π ([x : (Refine ([w : i32]) (= (u32->nat w) n))])
                      (Refine ([r : i32]) (s32>= r 0)))))
              (define (bad x) x)
              (: run (→ i32))
              (define (run) ((inst-at bad 0 4294967295) -1)))))

  (test-case "unsigned projection reads the actual word representation and erases"
    (define runtime wrapped)
    (define oracle
      '((provide run)
        (: sign-boundary (→ i32 i32))
        (define (sign-boundary ignored)
          (define edge (i32+ #x7fffffff 1))
          edge)
        (: run (→ (Values i32 i32 i32)))
        (define (run)
          (define edge (sign-boundary 0))
          (values (i32+ #xffffffff 1) -1 edge))))
    (check-equal? (cdr (assoc "run" (eval-pre-racket-exports (checked runtime))))
                  (eval-ok '(0 -1 -2147483648)))
    (for ([opt? '(#f #t)])
      (define output (wat runtime opt?))
      (check-equal? output (wat oracle opt?))
      (define exec (run-wat-with-wabt output #:suite-label "Nat bridge"))
      (when exec
        (check-true (output-has-exact-line? exec "run() => i32:0, i32:4294967295, i32:2147483648")))))

  (test-case "bounded static Nat quantification with a fixed-arity dependent call"
    (check-equal? (cdr (assoc "run" (eval-pre-racket-exports (checked witness)))) (eval-ok '(2 3)))
    (for ([opt? '(#f #t)])
      (define out (wat witness opt?))
      (check-false (regexp-match? #rx"u32->nat|i64\\." out))
      (define exec (run-wat-with-wabt out #:suite-label "Nat bridge quantified Π"))
      (when exec (check-true (output-has-exact-line? exec "run() => i32:2, i32:3")))))

  (test-case "reject an out-of-range Nat claim, wrong sort, unproved limit, and off by one"
    (reject #rx"refinement failed"
            '((: run (→ i32))
              (define (run)
                (ann (i32+ #xffffffff 1) (Refine ([r : i32]) (= (u32->nat r) 4294967296))))))
    (reject #rx"refinement failed"
            '((: bad (→ i32 i32))
              (define (bad x) (ann x (Refine ([r : i32]) (< (u32->nat r) 4294967295))))))
    (reject #rx"i32 observation"
            '((define-type Bad (Refine ([flag : Boolean]) (= (u32->nat flag) 0)))))
    (reject #rx"Nat comparisons require u32->nat"
            '((define-type Bad (Refine ([word : i32]) (= word 0)))))
    (reject #rx"Refine predicate: unbound or non-i32 observation n"
            '((: bad (∀ ([n : Nat]) (→ (Refine ([x : i32]) (= (u32->nat n) 0)) i32)))
              (define (bad x) x)))
    (reject #rx"refinement failed"
            (append (take witness 4)
                    '((: run (→ i32))
                      (define (run) ((inst-at check-next 0 2) 2 2))))))

  (test-case "lexical binders, resource observations, and runtime evaluation stay separate"
    (reject #rx"Nat comparisons require u32->nat"
            '((: bad (∀ ([n : Nat]) (→ (Refine ([n : i32]) (= (u32->nat n) n)) i32)))
              (define (bad x) x)))
    (reject #rx"unbound or non-i32 observation"
            '((: bad (Π ([p : (Box i32)]) (Refine ([r : i32]) (= (u32->nat p) 0))))
              (define (bad p) 0)))
    (reject #rx"u32->nat: expected an already evaluated i32 observation or literal"
            '((: bad (Π ([x : i32])
                        (Refine ([out : i32]) (= (u32->nat (i32+ x 1)) (u32->nat out)))))
              (define (bad x) (i32+ x 1))))
    (reject #rx"u32->nat"
            '((: bad (→ i32 i32))
              (define (bad x) (u32->nat x))))
    (reject #rx"refinement failed"
            (list (list-ref witness 2)
                  '(define (check-next lo hi)
                     (set! lo hi)
                     lo))))

  (test-case "known signed order can imply unsigned order without a provenance proof"
    (check-not-exn
     (λ ()
       (checked
        (append (take witness 4)
                '((: run (→ i32 i32 i32))
                  (define (run lo hi)
                    (if (and (i32= lo 2) (s32< lo hi))
                        ((inst-at check-next 0 2) lo hi)
                        0)))))))))
