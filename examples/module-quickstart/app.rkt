#lang pre-racket/base

(require "lib.rkt")
(require (for-syntax "helper.rkt"))
(provide main)

(define-syntax (double-bits stx)
  (syntax-parse stx
    [(_ digits:str)
     #`(twice #,(parse-bits (syntax-e #'digits)))]))

(: main (-> i32))
(define (main)
  (double-bits "10101"))
