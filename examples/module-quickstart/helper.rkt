#lang racket/base

(provide parse-bits)

(define (parse-bits digits)
  (string->number digits 2))
