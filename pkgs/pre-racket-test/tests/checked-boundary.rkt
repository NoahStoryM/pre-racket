#lang racket/base

(require rackunit racket/match
         pre-racket/private/ast pre-racket/private/check
         pre-racket/private/eval pre-racket/private/lower pre-racket/private/wat
         "support.rkt")

(define (release element cap)
  (compile-datums-checked
   `((: run (→ i32))
     (define (run)
       (define v (ann (empty-vector) (Empty-Vectorof ,element ,cap)))
       (drop-empty-vector! v)
       42))))

;; Only the final seven-element form is consumed by lowering. Leave any
;; pre-rewrite record in place to detect accidental reliance on stale keys.
(define (drop-node checked)
  (match (for/list ([e (in-hash-keys (checked-module-vector-sizes checked))]
                    #:when (match (expression-form e)
                             [(list 'bang-op 'drop-empty-vector! _ _ _ _ _) #t]
                             [_ #f]))
           e)
    [(list e) e]))

(module+ test
  (test-case "emptiness can follow from a refinement even with a rigid filled index"
    (define c
      (compile-datums-checked
       '((: dispose (∀ ([f : (Refine ([i : i32]) (s32>= i 0))])
                      (→ (Vectorof i32 f 3) (Refine ([k : i32]) (and (and (s32>= k 0) (i32= k f)) (i32= k 0))) Void)))
         (define (dispose v k) (drop-empty-vector! v))
         (: run (→ i32))
         (define (run)
           ((inst-at dispose 0 0) (ann (empty-vector) (Empty-Vectorof i32 3)) 0)
           42))))
    (check-equal? (eval-pre-racket-exports c) (list (cons "run" (eval-ok '(42)))))
    (define out (run-wat-with-wabt (emit-wat c) #:suite-label "refined empty release"))
    (when out (check-true (output-has-exact-line? out "run() => i32:42"))))
  (test-case "a missing release size cannot silently suppress a nonzero free"
    (define c (release 'i32 3))
    (define e (drop-node c))
    (check-equal? (hash-ref (checked-module-vector-sizes c) e) 12)
    (for ([opt? '(#f #t)])
      (check-regexp-match #rx"call \\$free-12" (wasm-module->wat (lower-to-wasm c #:opt? opt?))))
    (hash-remove! (checked-module-vector-sizes c) e)
    ;; Path A cannot discover this metadata loss.
    (check-equal? (eval-pre-racket-exports c) (list (cons "run" (eval-ok '(42)))))
    (for ([opt? '(#f #t)])
      (check-exn #rx"drop-empty-vector!: missing" (lambda () (lower-to-wasm c #:opt? opt?))))
    (for ([bad '(0 4 -1 #f)])
      (hash-set! (checked-module-vector-sizes c) e bad)
      (check-exn #rx"drop-empty-vector!: inconsistent" (lambda () (lower-to-wasm c)))))
  (test-case "zero capacity and zero stride have explicit, required zero records"
    (for ([c (list (release 'i32 0) (release 'Void 3))])
      (define e (drop-node c))
      (check-equal? (hash-ref (checked-module-vector-sizes c) e) 0)
      (check-false (regexp-match? #rx"call \\$free-" (emit-wat c)))
      (hash-remove! (checked-module-vector-sizes c) e)
      (check-exn #rx"drop-empty-vector!: missing" (lambda () (emit-wat c)))))
  (test-case "identical result shapes must not hide loss of a dead marker"
    (define c
      (compile-datums-checked
       '((: stop (→ Nothing)) (define (stop) (stop))
         (: dead (→ (Values))) (define (dead) (absurd (stop)))
         (: empty (→ (Values))) (define (empty) (values)))))
    (match-define (list _ d v) (checked-module-definitions c))
    (define (observe def)
      (define e (definition-body def))
      (list (hash-ref (checked-module-results c) e) (hash-has-key? (checked-module-dead c) e)))
    (check-equal? (observe d) '(() #t))
    (check-equal? (observe v) '(() #f))
    (hash-remove! (checked-module-dead c) (definition-body d))
    (check-equal? (observe d) (observe v)))
  (test-case "copying only the six fields widens explicit visibility"
    (define c
      (compile-datums-checked
       '((provide run)
         (: helper (→ i32)) (define (helper) 42)
         (: run (→ i32)) (define (run) (helper)))))
    (match-define (checked-module ds ops rs dead arms sizes) c)
    (define stripped (checked-module ds ops rs dead arms sizes))
    (define (visible m) (map car (eval-pre-racket-exports m)))
    (check-equal? (visible c) '("run"))
    (check-equal? (visible stripped) '("helper" "run"))))
