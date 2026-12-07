#lang pre-racket/base

;; The type 3 is a sum of three empty alternatives. Each value carries only
;; its tag. Here tags 0, 1, and 2 represent red, green, and yellow.
;; Run: racket examples/finite-types.rkt

(define-type Phase 3)

(: next-phase (→ Phase Phase))
(define (next-phase phase)
  (match/values-at phase
    [(0) (values-at 1)]
    [(1) (values-at 2)]
    [(2) (values-at 0)]))

(: seconds (→ Phase i32))
(define (seconds phase)
  (match/values phase
    [() 30]
    [() 25]
    [() 5]))

;; Expected output: (25 5 30)
(: finite-demo (→ (Values i32 i32 i32)))
(define (finite-demo)
  (values (seconds (next-phase (values-at 0)))
          (seconds (next-phase (values-at 1)))
          (seconds (next-phase (values-at 2)))))
