#lang pre-racket/base

;; Read and update a polymorphic struct through read-only View field projection
;; (`pair-first-ref`) and generated in-place `!` box operations.
;; `pair-first-ref` borrows `p` without consuming or rethreading the handle;
;; `set-pair-first!` requires a Copy first field, while `pair-swap-second!` works
;; with a linear second field and returns the displaced value to its owner.
;; Emit WAT: racket pkgs/pre-racket-test/examples/struct-fields.rkt
;; WAT snapshot: examples/wat/struct-fields.wat
;; Evaluated (Path A ↔ WABT): raco test pkgs/pre-racket-test/tests/examples.rkt

;; Reg uses the existing one-word representation without promising Copy.
(struct ([a : Reg] [b : Reg]) pair ([first : a] [second : b]) #:type-name Pair)

(: unbox-i32 (→ (Box i32) i32))
(define (unbox-i32 b)
  (define n (take! b))
  (debox! b)
  n)

;; Expected output: (10 11 20 30)
(: struct-fields-demo (→ (Values i32 i32 i32 i32)))
(define (struct-fields-demo)
  (define p : (Empty-Boxof (Pair i32 (Box i32))) (ebox))
  (pair-put! p 10 (put (ebox) 20))
  (define before (view (p) (pair-first-ref p)))
  (set-pair-first! p (i32+ before 1))
  (define old (pair-swap-second! p (put (ebox) 30)))
  (define-values (after current) (pair-take! p))
  (debox! p)
  (values before after (unbox-i32 old) (unbox-i32 current)))
