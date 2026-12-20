#lang racket/base

(require rackunit racket/set
         pre-racket pre-racket/private/eval
         pre-racket/private/ast pre-racket/private/check pre-racket/private/lower
         pre-racket/wasm-ir pre-racket/wat
         (only-in pre-racket/private/wasm-opt current-wasm-opt?)
         "support.rkt")

(define fixture
  '((: helper (→ i32))
    (define (helper) 42)
    (: run (→ i32))
    (define (run) (helper))))

(define (forms xs) (map (lambda (x) (datum->syntax #f x)) xs))

(module+ test
  (test-case "checked export policy restricts enumeration but keeps internal functions"
    (define bare (compile-datums-checked fixture))
    (define restricted (compile-datums-checked (cons '(provide run) fixture)))
    (check-equal? (eval-pre-racket-exports bare)
                  (list (cons "helper" (eval-ok '(42))) (cons "run" (eval-ok '(42)))))
    (check-equal? (eval-pre-racket-exports restricted)
                  (list (cons "run" (eval-ok '(42)))))
    (check-equal? (eval-pre-racket-export restricted "helper") (eval-ok '(42))))

  (test-case "public default/singleton and private empty emit exact export records"
    (define bare (compile-datums-checked fixture))
    (define restricted (compile-datums-checked (cons '(provide run) fixture)))
    (check-equal? (checked-module-export-names bare) (set "helper" "run"))
    (check-equal? (checked-module-export-names restricted) (set "run"))
    (for ([opt? '(#f #t)])
      (define implicit (compile-pre-racket-wasm (forms fixture) #:opt? opt?))
      (define explicit (compile-pre-racket-wasm (forms (cons '(provide run) fixture)) #:opt? opt?))
      (define filtered-empty (lower-to-wasm (checked-module-with-exports bare (set)) #:opt? opt?))
      (define filtered-stale (lower-to-wasm (checked-module-with-exports bare (set "stale")) #:opt? opt?))
      (check-equal? (wasm-module-exports implicit)
                    (list (wasm-export "helper" 'func '$helper)
                          (wasm-export "run" 'func '$run)))
      (check-equal? (wasm-module-exports explicit)
                    (list (wasm-export "run" 'func '$run)))
      (check-equal? (wasm-module-exports filtered-empty) '())
      (check-equal? (wasm-module-exports filtered-stale) '())
      (check-equal? (wasm-module->wat implicit)
                    (wasm-module->wat (lower-to-wasm bare #:opt? opt?)))
      (define direct-wat
        (parameterize ([current-wasm-opt? opt?]) (emit-wat restricted)))
      (check-equal? direct-wat (wasm-module->wat explicit))
      (define out (run-wat-with-wabt direct-wat #:suite-label "checked export policy"))
      (when out
        (check-true (output-has-exact-line? out "run() => i32:42"))
        (check-false (output-has-exact-line? out "helper() => i32:42")))))

  (test-case "backend does not recover a discarded export policy or accept a raw AST"
    (define c (compile-datums-checked (cons '(provide run) fixture)))
    (define dropped
      (checked-module (checked-module-definitions c) (checked-module-operations c)
                      (checked-module-results c) (checked-module-dead c)
                      (checked-module-resolved-matches c) (checked-module-vector-sizes c)))
    (check-exn #rx"checked export policy" (lambda () (emit-wat dropped)))
    (check-exn exn:fail:contract? (lambda () (emit-wat (program '() (hasheq)))))))
