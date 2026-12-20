#lang pre-racket/base

;; Boxes, linear ownership, polymorphic helpers, and in-place `!` typestate rebinding.
;; Emit WAT: racket pkgs/pre-racket-test/examples/demo.rkt
;; WAT snapshot: examples/wat/demo.wat
;; Evaluated (Path A ↔ WABT): raco test pkgs/pre-racket-test/tests/examples.rkt

(: box (∀ ([t : Reg]) (→ t (Box t))))
(define (box v) (put (ebox) v))

(: unbox (∀ ([t : Reg]) (→ (Box t) t)))
(define (unbox b)
  (define v (take! b))
  (debox! b)
  v)

(: inc-box (→ (Box i32) (Box i32)))
(define (inc-box b)
  (define v (take! b))
  (put! b (i32+ v 1))
  b)

(: put-abs (→ (EBox i32) i32 (Box i32)))
(define (put-abs eb x)
  (if (s32< x 0)
      (put eb (i32- 0 x))
      (put eb x)))

(: replace-inner (→ (Box (Box i32)) (Box i32) (Box (Box i32))))
(define (replace-inner outer new-inner)
  (define old-inner (swap! outer new-inner))
  (take! old-inner)
  (debox! old-inner)
  outer)

;; Expected output: (42 42 7)
(: lifecycle (→ (Values i32 i32 i32)))
(define (lifecycle)
  (define b : (EBox i32) (ebox))
  (put! b 41)
  (set! b (inc-box b))
  (define before (view (b) (box-ref b)))
  (define replaced (swap! b 7))
  (define final (take! b))
  (debox! b)
  (values before replaced final))

;; Expected output: (7 5)
(: abs-demo (→ (Values i32 i32)))
(define (abs-demo)
  (values (unbox (put-abs (ebox) -7))
          (unbox (put-abs (ebox) 5))))

;; Expected output: (23)
(: nested-demo (→ i32))
(define (nested-demo)
  (unbox (unbox (replace-inner (box (box 11)) (box 23)))))
