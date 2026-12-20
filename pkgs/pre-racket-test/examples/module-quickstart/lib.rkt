#lang pre-racket/base

(provide twice)

(: twice (-> i32 i32))
(define (twice n)
  (i32+ n n))
