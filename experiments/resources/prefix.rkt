#lang racket/base
(require racket/list rackunit "../../pkgs/pre-racket-test/tests/support.rkt" pre-racket/private/eval pre-racket/private/wat)

;; Oracle: materialize initialized slots, with no knowledge of compiler types.
(define (slots cap f) (append (make-list f #t) (make-list (- cap f) #f)))
(define (prefix? xs) (not (member #t (dropf xs values))))

;; Start with an empty parent. Each sibling is filled independently from
;; the beginning. Keep the claimed result type correct even for a hole.
(define (join-case cap cut l r)
  (define (fill id n)
    (for/fold ([v id]) ([i (in-range n)]) `(vector-push ,v ,i ,(+ 10 i))))
  `((: join (→ (Empty-Vectorof i32 ,cap) (Vectorof i32 ,(+ l r) ,(- cap l r))))
    (define (join v)
      (let-values ([(a b) (vector-split-at v ,cut)])
        (vector-append ,(fill 'a l) ,(fill 'b r))))))

(module+ test
  (test-case "0..4: materialized prefix vs acceptance, every sibling occupancy"
    (for* ([cap (in-range 5)] [cut (in-range (add1 cap))]
           [l (in-range (add1 cut))] [r (in-range (add1 (- cap cut)))])
      (define cells (append (slots cut l) (slots (- cap cut) r)))
      (define (check-case) (compile-datums-checked (join-case cap cut l r)))
      (with-check-info (['parent cap] ['left cut] ['occupancy cells])
        (if (prefix? cells)
            (check-not-exn check-case)
            (check-exn #rx"contiguous prefix join condition" check-case)))))
  (test-case "all split points preserve the original slot sequence"
    (for* ([cap (in-range 5)] [f (in-range (add1 cap))] [cut (in-range (add1 cap))])
      (define parent (slots cap f))
      (define-values (l r) (split-at parent cut))
      (check-equal? l (slots cut (min f cut)))
      (check-equal? r (slots (- cap cut) (max 0 (- f cut))))))
  (test-case "even zero-sized siblings need the same split identity"
    (check-exn #rx"do not come from the same vector-split-at"
      (lambda ()
        (compile-datums-checked
         '((define-type V (Empty-Vectorof i32 0))
           (: cross (→ V V (Values V V)))
           (define (cross a b)
             (define-values (l r) (vector-split-at a 0))
             (define-values (u v) (vector-split-at b 0))
             (values (vector-append l v) (vector-append u r))))))))
  (test-case "one initialized slot: replace, return old value, drain and release"
    (define c
      (compile-datums-checked
       '((: box-case (→ (Values i32 i32)))
         (define (box-case)
           (define b (put (ann (ebox) (EBox i32)) 17))
           (define-values (b1 old) (swap b 25))
           (define-values (e new) (take b1))
           (debox e)
           (values old new))
         (: slice-case (→ (Values i32 i32)))
         (define (slice-case)
           (define b (vector-push (ann (empty-vector) (Empty-Vectorof i32 1)) 0 17))
           (define-values (b1 old) (vector-swap b 0 25))
           (define-values (e new) (vector-pop b1 1))
           (drop-empty-vector e)
           (values old new)))))
    (for ([name '(box-case slice-case)])
      (check-equal? (eval-pre-racket-export c name) (eval-ok '(17 25))))
    (define out (run-wat-with-wabt (emit-wat c) #:suite-label "capacity one"))
    (when out
      (for ([name '(box-case slice-case)])
        (check-true (output-has-exact-line? out (format "~a() => i32:17, i32:25" name)))))))
