#lang pre-racket/base
(provide payload-step)
(: payload-step (→ i32 i32 i32 (Values i32 i32)))
(define (payload-step remaining sum byte)
  (values (i32- remaining 1) (i32+ sum byte)))
