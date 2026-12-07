#lang pre-racket/base

;; The type 3 is a sum of three empty alternatives. Each value carries only
;; its tag. Here tags 0, 1, and 2 represent red, green, and yellow.
;; Run: racket examples/finite-types.rkt

(define-type Phase 3)

(: next-phase (→ Phase Phase))
(define (next-phase phase)
  (match/values-at phase
    [(0 u) (values-at 1 u)]
    [(1 u) (values-at 2 u)]
    [(2 u) (values-at 0 u)]))

(: seconds (→ Phase i32))
(define (seconds phase)
  (match/values phase
    [(u) 30]
    [(u) 25]
    [(u) 5]))

;; Expected output: (25 5 30)
(: finite-demo (→ (Values i32 i32 i32)))
(define (finite-demo)
  (values (seconds (next-phase (values-at 0 (vector))))
          (seconds (next-phase (values-at 1 (vector))))
          (seconds (next-phase (values-at 2 (vector))))))
