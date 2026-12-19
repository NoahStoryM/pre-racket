#lang racket/base

(require racket/file racket/port racket/string racket/system
         rackunit
         "../main.rkt" "../eval.rkt"
         (only-in "../private/ast.rkt" parse-module)
         "support.rkt")

(define advance
  '((define-type Nonnegative (Refine ([k : i32]) (s32>= k 0)))
    (: advance
       (Π ([pos : Nonnegative]
           [len : (Refine ([k : i32]) (s32< pos k))])
          (Refine ([at : i32] [end : i32])
            (and (i32= at (i32+ pos 1))
                 (i32= end len)
                 (s32<= at end)))))
    (define (advance p l)
      (values (i32+ p 1) l))))
(define cancel
  '((: cancel-pair
       (Π ([left : i32]
           [right : (Refine ([k : i32]) (i32= (i32+ left k) 0))])
          (Values i32 i32)))
    (define (cancel-pair left right)
      (values left right))))
(define snap
  '((: id-snap (Π ([input : i32])
                  (Refine ([output : i32]) (i32= output input))))
    (define (id-snap x) x)
    (define-type One (Refine ([k : i32]) (i32= k 1)))
    (define-type Two (Refine ([k : i32]) (i32= k 2)))))
(define witness
  (append advance cancel snap
          '((provide run order snapshot)
            (: run (→ (Values i32 i32 i32 i32)))
            (define (run)
              (define-values (at end) (advance 0 1))
              (define-values (left right) (cancel-pair 1 #xffffffff))
              (values at end left right))
            (: order (→ (Values i32 i32 i32)))
            (define (order)
              (: pos i32)
              (define pos 0)
              (define-values (at end)
                (advance pos (begin (set! pos 2) 1)))
              (values at end pos))
            (: snapshot (→ i32))
            (define (snapshot)
              (: x i32)
              (define x 1)
              (define r (id-snap x))
              (set! x 2)
              (ann r One)))))
(define (forms datum)
  (map (lambda (x) (datum->syntax #f x)) datum))
(define (checked datum)
  (compile-pre-racket-checked (forms datum) #:tier 'base))
(define (wat datum opt?)
  (compile-pre-racket (forms datum) #:tier 'base #:opt? opt?))
(define (reject rx datum)
  (check-exn (lambda (e) (and (exn:fail:syntax? e) (regexp-match? rx (exn-message e))))
             (lambda () (checked datum))))

(module+ test
  (test-case "advance, modular cancel, immutable snapshots, and actual argument order"
    (define prog (checked witness))
    (define a (eval-pre-racket-exports prog))
    (check-equal? (cdr (assoc "run" a)) (eval-ok '(1 1 1 -1)))
    (check-equal? (cdr (assoc "order" a)) (eval-ok '(1 1 2)))
    (check-equal? (cdr (assoc "snapshot" a)) (eval-ok '(1)))
    (define erased
      (for/list ([f (in-list witness)])
        (case (and (pair? f) (eq? (car f) ':) (cadr f))
          [(advance cancel-pair) `(: ,(cadr f) (→ i32 i32 (Values i32 i32)))]
          [(id-snap) '(: id-snap (→ i32 i32))]
          ;; Erasure comparator must not rely on the now-absent postcondition.
          [(snapshot) f]
          [else
           (if (and (pair? f) (equal? (cadr f) '(snapshot)))
               '(define (snapshot)
                  (: x i32)
                  (define x 1)
                  (define r (id-snap x))
                  (set! x 2)
                  r)
               f)])))
    (for ([opt? '(#f #t)])
      (define generated (wat witness opt?))
      ;; Same signatures, code, exports and lack of dynamic checks after erasure.
      (check-equal? generated (wat erased opt?))
      (define out (run-wat-with-wabt generated #:suite-label "Phase 1 Π"))
      (when out
        (check-true (output-has-exact-line? out "run() => i32:1, i32:1, i32:1, i32:4294967295"))
        (check-true (output-has-exact-line? out "order() => i32:1, i32:1, i32:2"))
        (check-true (output-has-exact-line? out "snapshot() => i32:1")))))

  (test-case "call obligations reject a wrong relation, a second advance at its bound, and a stale snapshot"
    (reject #rx"cancel-pair input.*left 1.*right 1.*i32\\+"
            (append cancel '((: bad (→ (Values i32 i32)))
                             (define (bad) (cancel-pair 1 1)))))
    (reject #rx"advance input.*refinement failed"
            (append advance '((: bad (→ (Values i32 i32)))
                              (define (bad)
                                (define-values (a end) (advance 0 1))
                                (advance a end)))))
    (reject #rx"bad return|refinement failed"
            (append snap '((: bad (→ Two))
                           (define (bad)
                             (: x i32)
                             (define x 1)
                             (define r (id-snap x))
                             (set! x 2)
                             r))))
    (reject #rx"unknown"
            (append cancel '((: bad (→ i32 (Values i32 i32)))
                             (define (bad x) (cancel-pair x 1))))))

  (test-case "lexical scoping, alpha stability, and same-call result identities"
    (define renamed
      '((: advance (Π ([old : (Refine ([k : i32]) (s32>= k 0))]
                   [bound : (Refine ([k : i32]) (s32< old k))])
                  (Refine ([next : i32] [limit : i32])
                          (and (i32= next (i32+ old 1))
                               (i32= limit bound)
                               (s32<= next limit)))))
        (define (advance p l) (values (i32+ p 1) l))))
    (define main '((: run (→ (Values i32 i32))) (define (run) (advance 0 1))))
    (check-equal? (wat (append advance main) #f) (wat (append renamed main) #f))
    ;; At the post-expansion boundary, a same-spelled identifier in a
    ;; different context must not resolve to the Π binder. The public
    ;; programmatic entry intentionally strips incoming host scopes first.
    (define foreign ((make-syntax-introducer) #'x))
    (check-exn #rx"unbound or non-i32 observation x"
               (lambda ()
                 (parse-module
                  (list #`(: f (Π ([x : i32]) (Refine ([y : i32]) (i32= y #,foreign))))
                        #'(define (f x) x))
                  #:tier 'base)))
    (reject #rx"unbound.* k"
            '((: f (Π ([x : (Refine ([k : i32]) (s32>= k 0))])
                      (Refine ([y : i32]) (i32= y k))))
              (define (f x) x)))
    (reject #rx"capture return.*refinement failed"
            (append advance
                    '((: capture (Π ([at : i32])
                                     (Refine ([y : i32]) (i32= y at))))
                      (define (capture at)
                        (define-values (at-now end) (advance 0 1))
                        at-now))))
    (reject #rx"mix return.*refinement failed"
            (append advance
                    '((: mix (→ (Refine ([at : i32] [end : i32]) (s32<= at end))))
                      (define (mix)
                        (define-values (at-a end-a) (advance 0 1))
                        (define-values (at-b end-b) (advance 9 10))
                        (values at-b end-a))))))

  (test-case "scoped results reprove the enclosing return; explicit Dead has no normal result"
    (define wrapped
      (append advance
              '((: relay
                   (Π ([p : Nonnegative] [l : (Refine ([k : i32]) (s32< p k))])
                      (Refine ([q : i32] [r : i32])
                        (and (i32= q (i32+ p 1)) (i32= r l)))))
                (define (relay p l)
                  (let-values ([(local-q local-r) (advance p l)])
                    (values local-q local-r)))
                (: run (→ (Values i32 i32)))
                (define (run) (relay 0 2)))))
    (check-equal? (eval-pre-racket-export (checked wrapped) 'run) (eval-ok '(1 2)))
    (define no-return
      '((: diverge (→ 0))
        (define (diverge) (diverge))
        (: constrained (Π ([x : i32]) (Refine ([y : i32]) #f)))
        (define (constrained x) (ann (absurd (diverge)) i32))
        (: run (→ i32))
        (define (run) (constrained 0))))
    (check-true (eval-limit? (eval-pre-racket-export (checked no-return) 'run #:fuel 20)))
    (for ([opt? '(#f #t)])
      (define-values (_wasm _output)
        (assemble-wat-with-wabt (wat no-return opt?) #:run? #f
                                #:suite-label "Phase 1 Dead return"))
      (void)))

  (test-case "Π without a contract is the ordinary fixed-arity signature"
    (define plain '((: run (→ i32 i32)) (define (run n) n)))
    (define named '((: run (Π ([n : i32]) i32)) (define (run n) n)))
    (check-equal? (wat plain #f) (wat named #f))
    (reject #rx"expected 2 argument" (append advance '((: bad (→ i32)) (define (bad) (advance 1)))))
    (reject #rx"monomorphic i32 signature" (cons '(provide advance) advance))
    (check-equal? (eval-pre-racket-exports (checked advance)) '()))

  (test-case "#lang pre-racket/base exercises the same checked entry"
    (define source (make-temporary-file "phase1-~a.rkt"))
    (dynamic-wind
      void
      (lambda ()
        (call-with-output-file source
          (lambda (out)
            (displayln "#lang pre-racket/base" out)
            (for ([f (in-list witness)]) (write f out) (newline out)))
          #:exists 'truncate)
        (define out (open-output-string))
        (parameterize ([current-output-port out])
          (check-true (system* (find-system-path 'exec-file) source)))
        (check-equal? (string-trim (get-output-string out))
                      (string-trim (wat witness #t))))
      (lambda () (delete-file source)))))
