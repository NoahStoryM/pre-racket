#lang pre-racket/base

;; The type 3 is Fin 3 = (⊕ (List) (List) (List)). Each value carries only
;; its tag. Here tags 0, 1, and 2 represent red, green, and yellow.
;; Run: racket examples/finite-types.rkt

(define-type Phase 3)

(: next-phase (→ Phase Phase))
(define (next-phase phase)
  (match phase
    [(tag 0) (tag 1)]
    [(tag 1) (tag 2)]
    [(tag 2) (tag 0)]))

(: seconds (→ Phase i32))
(define (seconds phase)
  (match+ phase
    [u 30]
    [u 25]
    [u 5]))

;; Expected output: (25 5 30)
(: finite-demo (→ (Values i32 i32 i32)))
(define (finite-demo)
  (values (seconds (next-phase (tag 0)))
          (seconds (next-phase (tag 1)))
          (seconds (next-phase (tag 2)))))
