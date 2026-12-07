#lang pre-racket

(: box (∀ (t) (→ t (Box t))))
(define (box v) (put (ebox) v))

(: unbox (∀ (t) (→ (Box t) t)))
(define (unbox b)
  (let*-values ([(eb v) (take b)])
    (debox eb)
    v))

(: inc-box (→ (Box i32) (Box i32)))
(define (inc-box b)
  (let-values ([(eb v) (take b)])
    (put eb (i32+ v 1))))

(: put-abs (→ (EBox i32) i32 (Box i32)))
(define (put-abs eb x)
  (if (s32< x 0)
      (put eb (i32- 0 x))
      (put eb x)))

(: replace-inner (→ (Box (Box i32)) (Box i32) (Box (Box i32))))
(define (replace-inner outer new-inner)
  (let*-values ([(outer2 old-inner) (swap outer new-inner)]
                [(eb _v) (take old-inner)])
    (debox eb)
    outer2))

(: lifecycle (→ (Values i32 i32 i32)))
(define (lifecycle)
  (let*-values ([(eb) (ebox)]
                [(b) (put eb 41)]
                [(b) (inc-box b)]
                [(b before) (peek b)]
                [(b replaced) (swap b 7)]
                [(eb final) (take b)])
    (debox eb)
    (values before replaced final)))

(: abs-demo (→ (Values i32 i32)))
(define (abs-demo)
  (values (unbox (put-abs (ebox) -7))
          (unbox (put-abs (ebox) 5))))

(: nested-demo (→ i32))
(define (nested-demo)
  (unbox (unbox (replace-inner (box (box 11)) (box 23)))))
