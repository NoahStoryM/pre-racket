#lang pre-racket/base

(require (for-syntax "helper.rkt"))

;; Phase 1 (compile time): calls `pack-flags` from helper.rkt in host Racket
;; and splices the resulting integer literal into PreRacket code.
(define-syntax (add-flags stx)
  (syntax-parse stx
    [(_ x:expr bit:exact-nonnegative-integer ...+)
     (define mask (pack-flags (syntax->datum #'(bit ...))))
     #`(i32+ x #,mask)]))

;; Phase 0 (runtime Wasm): only the expanded PreRacket code compiles to Wasm.
;; Importing helper.rkt at phase 0 (`(require "helper.rkt")`) or referencing
;; `pack-flags` as a runtime PreRacket value is rejected at compile time.
(: apply-flags (-> i32 i32))
(define (apply-flags n)
  (add-flags n 0 2 5))

(: demo (-> i32))
(define (demo)
  (apply-flags 100))
