#lang pre-racket/base

(provide runtime-index-demo)

(define-type Index (Refine ([n : i32]) (s32>= n 0)))

;; The passed count must agree with the existing vector's filled count.
;; The checker proves this; no check runs here.
(: sum-sized
   (Π ([length : Index]
       [samples : (View (Vectorof i32 length 0))])
      i32))
(define (sum-sized length samples)
  (for/fold ([total 0]) #:length length ([sample samples])
    (i32+ total sample)))

(: runtime-index-demo (→ i32))
(define (runtime-index-demo)
  (define samples : (Empty-Vectorof i32 2) (empty-vector))
  (vector-push! samples 0 10)
  (vector-push! samples 1 20)
  (define total (view (samples) (sum-sized 2 samples)))
  (define-values (empty _) (for/foldr ([unused 0]) ([sample samples]) unused))
  (drop-empty-vector! empty)
  total)
