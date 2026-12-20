#lang racket/base
(require rackunit "support.rkt" pre-racket/private/eval)

(define (program body)
  `((: run (→ i32)) (define (run) ,@body)))

(module+ test
  (test-case "binding annotations elaborate like an explicit single-value ann"
    (define reference (compile-datums (program '((define x (ann 42 i32)) x))))
    (for ([body '(((define x : i32 42) x)
                  ((: x i32) (define x 42) x)
                  ((define-values (x) : i32 42) x)
                  ((let ([x : i32 42]) x))
                  ((let* ([x : i32 42]) x))
                  ((let*-values ([(x) : i32 42]) x)))])
      (check-equal? (compile-datums (program body)) reference)))
  (test-case "for/fold annotates only the initial expression"
    (define (loop init)
      (program `((for/fold (,init) ([i (in-range 3)]) (i32+ acc i)))))
    (check-equal? (compile-datums (loop '(acc : i32 39)))
                  (compile-datums (loop '(acc (ann 39 i32)))))
    (check-equal? (eval-pre-racket-export (compile-datums-checked (loop '(acc : i32 39))) 'run)
                  (eval-ok '(42))))
  (test-case "ann cannot relay recursive tail position or describe a channel"
    (check-exn #rx"can only be called in tail position"
               (lambda () (compile-datums-checked
                           (program '((let loop : i32 ([i : i32 1]) (ann (loop i) i32)))))))
    (check-exn #rx"Values is only allowed"
               (lambda () (compile-datums-checked
                           (program '((define-values (x y) : (Values i32 i32) (values 20 22))
                                      (i32+ x y))))))))
