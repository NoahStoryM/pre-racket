#lang pre-racket/base

;; Destination-passing style (DPS) in-place reuse, writeback elision,
;; asymmetric-sum fusion, and hygienic syntax-rules macros.
;;
;; Highlights:
;;   - Straight-line take -> unchanged put elides redundant load/store (0 load / 0 store)
;;   - In-place list reversal (`rev-onto`) reusing every Cons shell with 0 new allocations
;;   - Asymmetric sum (`Empty` 0-slot vs `Quad` 4-slot) with immediate shell reuse
;;   - Hygienic `define-syntax-rule` macro safe even when caller binds `val`
;;
;; Emit WAT: racket pkgs/pre-racket-test/examples/in-place-reuse-and-macros.rkt
;; WAT snapshot: examples/wat/in-place-reuse-and-macros.wat
;; Evaluated (Path A ↔ WABT): raco test pkgs/pre-racket-test/tests/examples.rkt

(struct nil () #:type-name Nil)
(struct ([a : Word]) lcons ([head : a] [tail : (Listof a)]) #:type-name Cons)
(define-type (Listof a) (Box (⊕ Nil (Cons a))))

(struct empty () #:type-name Empty)
(struct quad ([a : i32] [b : i32] [c : i32] [d : i32]) #:type-name Quad)
(define-type Asym (Box (⊕ Empty Quad)))

;; Hygienic user macro: internal `val` never captures caller's `val`.
(define-syntax-rule (unbox-match [eb expr] [pat body0 body ...] ...)
  (let-values ([(eb val) (take expr)])
    (match+ val
      [pat body0 body ...] ...)))

;; Straight-line unchanged-store elision: lowers to 0 i32.load and 0 i32.store.
(: roundtrip (→ (Box i32) (Box i32)))
(define (roundtrip b)
  (let-values ([(eb x) (take b)])
    (put eb x)))

(: mk-nil (∀ ([a : Reg]) (→ (Listof a))))
(define (mk-nil)
  (put (ann (ebox) (Empty-Boxof (⊕ Nil (Cons a)))) (variant 0 (nil))))

(: mk-cons (∀ ([a : Reg]) (→ a (Listof a) (Listof a))))
(define (mk-cons h t)
  (put (ann (ebox) (Empty-Boxof (⊕ Nil (Cons a)))) (variant 1 (lcons h t))))

;; In-place list reversal: reuses each node shell via `put eb ...`, 0 allocations.
(: rev-onto (→ (Listof i32) (Listof i32) (Listof i32)))
(define (rev-onto xs acc)
  (unbox-match [eb xs]
    [(nil) (debox eb) acc]
    [(lcons h t) (rev-onto t (put eb (variant 1 (lcons h acc))))]))

;; Fold digits base-10 while freeing each node.
(: fold-digits (→ (Listof i32) i32 i32))
(define (fold-digits xs acc)
  (unbox-match [eb xs]
    [(nil) (debox eb) acc]
    [(lcons h t) (debox eb) (fold-digits t (i32+ (i32* acc 10) h))]))

;; Asymmetric sum: immediate in-place field reversal on the same 20-byte shell.
(: reverse-quad-in-place (→ Asym i32))
(define (reverse-quad-in-place q)
  (define val 10000)
  (unbox-match [eb q]
    [(empty) (debox eb) val]
    [(quad a b c d)
     (define reused (put eb (variant 1 (quad d c b a))))
     (unbox-match [eb2 reused]
       [(empty) (debox eb2) 0]
       [(quad x0 x1 x2 x3)
        (debox eb2)
        (i32+ val
              (i32+ (i32* x0 1000)
                    (i32+ (i32* x1 100)
                          (i32+ (i32* x2 10) x3))))])]))

;; Expected output: (73 321 18765)
(: reuse-demo (→ (Values i32 i32 i32)))
(define (reuse-demo)
  (define b (roundtrip (put (ann (ebox) (Empty-Boxof i32)) 73)))
  (define v (take! b))
  (debox! b)
  (define xs (mk-cons 1 (mk-cons 2 (mk-cons 3 (mk-nil)))))
  (define rev-digits (fold-digits (rev-onto xs (mk-nil)) 0))
  (define q (put (ann (ebox) (Empty-Boxof (⊕ Empty Quad)))
                 (variant 1 (quad 5 6 7 8))))
  (define q-res (reverse-quad-in-place q))
  (values v rev-digits q-res))
