#lang racket/base

(require racket/list rackunit pre-racket pre-racket/eval "support.rkt")

(define (forms datum) (map (lambda (d) (datum->syntax #f d)) datum))
(define (checked datum) (compile-pre-racket-checked (forms datum) #:tier 'base))
(define (wat datum opt?) (compile-pre-racket (forms datum) #:tier 'base #:opt? opt?))
(define index '(define-type Index (Refine ([x : i32]) (s32>= x 0))))
(define alternate '(define-type Cursor (Refine ([v : i32]) (s32<= 0 v))))
(define (reject rx datum)
  (check-exn (lambda (e) (and (exn:fail:syntax? e) (regexp-match? rx (exn-message e))))
             (lambda () (checked datum))))

(define (identity-program domain value word)
  `(,index ,alternate (provide run)
    (: witness (∀ ([n : ,domain])
                 (→ (Refine ([i : ,domain]) (i32= i n)) i32)))
    (define (witness i) i)
    (: run (→ i32))
    (define (run) ((inst-at witness 0 ,value) ,word))))

(module+ test
  (test-case "The erased domain is an ordinary refinement, not a reserved Index spelling"
    (define programs
      (for/list ([domain '(Index Cursor (Refine ([i : i32]) (s32>= i 0)))])
        (identity-program domain 2147483647 2147483647)))
    (for ([p (in-list programs)])
      (check-equal? (eval-pre-racket-exports (checked p)) (list (cons "run" (eval-ok '(2147483647)))))
      (for ([opt? '(#f #t)])
        (check-equal? (wat p opt?) (wat (car programs) opt?))
        (define raw '((provide run) (: witness (→ i32 i32)) (define (witness i) i)
                      (: run (→ i32)) (define (run) (witness 2147483647))))
        (check-equal? (wat p opt?) (wat raw opt?))))
    (reject #rx"erased index binder requires" '((define-type Index Boolean)
                                               (: f (∀ ([n : Index]) (→ i32))) (define (f) 0))))
  (test-case "Unsigned high-half proof is retired without altering machine words"
    (reject #rx"Nat is no longer" '((: f (∀ ([n : Nat]) (→ i32))) (define (f) 0)))
    (reject #rx"u32->nat|static index expression"
            '((: f (→ (Refine ([r : i32]) (= (u32->nat r) 4294967295)))) (define (f) -1)))
    (reject #rx"signed nonnegative i32 range" (identity-program 'Index 4294967295 -1))
    (reject #rx"refinement failed" (identity-program 'Index 0 -1))
    (reject #rx"refinement failed" (identity-program 'Index 0 '(i32+ 2147483647 1)))
    (check-equal? (eval-pre-racket-exports (checked '((: run (→ i32))
                                                      (define (run) (if (u32> -1 0) (i32+ -1 1) -1)))))
                  (list (cons "run" (eval-ok '(0))))))
  (test-case "Exact affine proof addition never reinterprets runtime wrapping operations"
    (define p `(,index (provide run)
                (: f (∀ ([n : Index])
                       (→ (Refine ([x : i32]) (= x (+ n 1))) i32)))
                (define (f x) x)
                (: run (→ i32))
                (define (run) ((inst-at f 0 2147483646) (i32+ 2147483646 1)))))
    (check-equal? (eval-pre-racket-exports (checked p)) (list (cons "run" (eval-ok '(2147483647)))))
    (reject #rx"refinement failed"
            (append (drop-right p 1)
                    '((define (run) ((inst-at f 0 2147483647) (i32+ 2147483647 1))))))
    (reject #rx"signed nonnegative i32 range"
            (identity-program 'Index '(+ 2147483647 1) #x80000000)))
  (test-case "Index proofs do not materialize erased variables; snapshots retain temporal identity"
    (reject #rx"(?i:static|erased|unknown variable|unbound)"
            `(,index (: f (∀ ([n : Index]) (→ i32))) (define (f) n)))
    (define p `(,index (provide run)
                (: f (∀ ([n : Index])
                        (Π ([x : (Refine ([y : Index]) (i32= y n))] [z : i32])
                           (Refine ([out : i32]) (i32= out x)))))
                (define (f x z) (define old x) (set! x z) old)
                (: run (→ i32)) (define (run) ((inst-at f 0 2) 2 3))))
    (check-equal? (eval-pre-racket-exports (checked p)) (list (cons "run" (eval-ok '(2)))))
    (for ([opt? '(#f #t)])
      (define out (run-wat-with-wabt (wat p opt?) #:suite-label "erased Index"))
      (when out (check-true (output-has-exact-line? out "run() => i32:2"))))))
