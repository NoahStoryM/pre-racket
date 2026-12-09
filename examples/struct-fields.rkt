#lang pre-racket/base

;; Read and update a polymorphic struct through its generated in-place ! box operations.
;; pair-first and set-pair-first! require a Copy first field. pair-swap-second!
;; works with a linear second field and returns the displaced value to its owner.
;; Run: racket examples/struct-fields.rkt

(struct (a b) pair ([first : a] [second : b]) #:type-name Pair)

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
  (define-values (p2 before) (pair-first p))
  (set-pair-first! p2 (i32+ before 1))
  (define old (pair-swap-second! p2 (put (ebox) 30)))
  (define-values (after current) (pair-take! p2))
  (debox! p2)
  (values before after (unbox-i32 old) (unbox-i32 current)))
