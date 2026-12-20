#lang pre-racket/base
(provide add-completed-payload)
(: add-completed-payload (→ i32 i32 i32))
(define (add-completed-payload total payload-sum)
  (i32+ total payload-sum))
