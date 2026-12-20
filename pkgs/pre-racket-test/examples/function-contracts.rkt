#lang pre-racket/base

;; Ordinary arrows, qualified polymorphism, and a relation over two results.
(provide function-contracts-demo)

(: cents-to-mills (→ i32 i32))
(define (cents-to-mills cents)
  (i32* cents 10))

(: duplicate (∀ ([A : (∩ Reg Copy)]) (→ A (Values A A))))
(define (duplicate value)
  (values value value))

;; All is an alternate spelling of ∀, not a second kind of polymorphism.
(: pass-through (All ([A : Reg]) (→ A A)))
(define (pass-through value)
  value)

(: flag-and-code
   (Π ([flag : Boolean])
      (Refine ([out : Boolean] [code : i32])
        (and (boolean=? out flag)
             (i32= code (if flag 1 9))))))
(define (flag-and-code flag)
  (if flag (values flag 1) (values flag 9)))

;; The Wasm entry exposes i32s; the internal helper above returns a real Boolean.
(: function-contracts-demo (→ (Values i32 i32 i32 i32)))
(define (function-contracts-demo)
  (define-values (a b) (duplicate (pass-through (cents-to-mills 7))))
  (define-values (on on-code) (flag-and-code #t))
  (define-values (off off-code) (flag-and-code #f))
  (values a b
          (if (boolean=? on #t) on-code 0)
          (if (boolean=? off #f) off-code 0)))
