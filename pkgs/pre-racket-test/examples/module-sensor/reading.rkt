#lang pre-racket/base

(provide clamp-reading!)

;; This refinement stays private; the public interface carries its representation.
(define-type Millivolts (Refine ([x : i32]) (and (s32>= x 0) (s32<= x 3300))))

(: clamp (→ i32 Millivolts))
(define (clamp raw)
  (cond
    [(s32< raw 0) 0]
    [(s32> raw 3300) 3300]
    [else raw]))

(: clamp-reading! (→ (Box i32) (Box i32)))
(define (clamp-reading! reading)
  (define raw (take! reading))
  (put! reading (clamp raw))
  reading)
