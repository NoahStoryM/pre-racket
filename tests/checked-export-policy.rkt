#lang racket/base

(require rackunit racket/set
         "../main.rkt" "../private/check.rkt" "../private/eval.rkt"
         "../private/link-core.rkt" "../private/lower.rkt"
         "../private/wasm-ir.rkt" "../private/wat.rkt"
         "support.rkt")

(define fixture
  '((: helper (→ i32))
    (define (helper) 42)
    (: run (→ i32))
    (define (run) (helper))))

(define (forms xs) (map (lambda (x) (datum->syntax #f x)) xs))

(module+ test
  (test-case "default lowerer rejects checked export policy rather than widening it"
    (define bare (compile-datums-checked fixture))
    (define restricted (compile-datums-checked (cons '(provide run) fixture)))
    (check-equal? (eval-pre-racket-exports restricted) (list (cons "run" (eval-ok '(42)))))
    (check-equal? (eval-pre-racket-export restricted "helper") (eval-ok '(42)))
    (for ([policy (in-list (list restricted
                                 (checked-module-with-exports bare (set))
                                 (checked-module-with-exports bare (set "stale"))))])
      (for ([opt? '(#f #t)])
        (check-exn #rx"checked-ir: lower-to-wasm: default emission would discard an export policy"
                   (lambda () (lower-to-wasm policy #:opt? opt?))))
      (check-exn #rx"checked-ir: lower-to-wasm: default emission would discard an export policy"
                 (lambda () (emit-wat policy)))))

  (test-case "public default/singleton and private empty emit exact export records"
    (define bare (compile-datums-checked fixture))
    (for ([opt? '(#f #t)])
      (define implicit (compile-pre-racket-wasm (forms fixture) #:opt? opt?))
      (define explicit (compile-pre-racket-wasm (forms (cons '(provide run) fixture)) #:opt? opt?))
      (define filtered-empty (lower-linked-wasm bare (set) #:opt? opt?))
      (check-equal? (wasm-module-exports implicit)
                    (list (wasm-export "helper" 'func '$helper)
                          (wasm-export "run" 'func '$run)))
      (check-equal? (wasm-module-exports explicit)
                    (list (wasm-export "run" 'func '$run)))
      (check-equal? (wasm-module-exports filtered-empty) '())
      (check-equal? (wasm-module->wat implicit)
                    (wasm-module->wat (lower-to-wasm bare #:opt? opt?)))
      (define out (run-wat-with-wabt (wasm-module->wat explicit) #:suite-label "checked export policy"))
      (when out
        (check-true (output-has-exact-line? out "run() => i32:42"))
        (check-false (output-has-exact-line? out "helper() => i32:42"))))))
