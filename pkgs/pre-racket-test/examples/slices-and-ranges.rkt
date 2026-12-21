#lang pre-racket/base

;; Showcase: Vector Slices, Sub-Ranges, and Refined Indices
;;
;; Highlights:
;;   - `vector-split-at` and `vector-append` for zero-copy slice partitioning
;;   - `vector-swap!` for in-place element replacement returning the previous value
;;   - `(in-vector v start stop)` sub-range iteration with `[pat init]` / `[pat seq]`
;;   - `(in-range start end)` refined indices with zero-assertion `vector-ref`
;;   - `for/foldr` with `[pat init]` / `[pat seq]` to drain and release the vector
;;
;; Emit WAT: racket pkgs/pre-racket-test/examples/slices-and-ranges.rkt
;; WAT snapshot: examples/wat/slices-and-ranges.wat
;; Evaluated (Path A ↔ WABT): raco test pkgs/pre-racket-test/tests/examples.rkt

(struct Sample ([val : i32] [weight : i32]))

;; Sum `val` over indices `[1, 5)` using `(in-range start end)` refined indices
;; and zero-assertion `vector-ref`.
(: sum-window-by-index
   (→ (View (Vectorof Sample 6 0)) i32))
(define (sum-window-by-index v)
  (for/fold ([acc 0]) ([i (in-range 1 5)])
    (match-define (Sample val _w) (vector-ref v i))
    (i32+ acc val)))

;; End-to-end slice and range pipeline:
;;   1. Build 6 samples `(Sample (* (+ i 1) 10) (+ i 1))`:
;;      [(10,1), (20,2), (30,3), (40,4), (50,5), (60,6)]
;;   2. `vector-split-at` at 3 into `left` and `right`; `vector-swap!` index 1 of `right`
;;      (old = (50,5), new = (55,5)); rejoin via `vector-append`
;;      vector is now [(10,1), (20,2), (30,3), (40,4), (55,5), (60,6)]
;;   3. Borrow via `view`:
;;      - `(in-vector v 1 5)` with `[pat init]` and `[pat seq]` sums vals & weights
;;        over indices 1..4 => val-sum = 145, weight-sum = 14
;;      - `sum-window-by-index` uses `(in-range 1 5)` + zero-assertion `vector-ref` => 145
;;   4. Drain the vector with `for/foldr` using `[pat init]` and `[pat seq]`,
;;      computing weighted sum = 60*6 + 55*5 + 40*4 + 30*3 + 20*2 + 10*1 = 935,
;;      then release with `drop-empty-vector!`
(: slices-and-ranges-demo (→ (Values i32 i32 i32)))
(define (slices-and-ranges-demo)
  (define v0
    (for/vector #:length 6 ([i (in-range 6)])
      (Sample (i32* (i32+ i 1) 10) (i32+ i 1))))
  (define-values (v swapped-old-val)
    (let*-values ([(left right) (vector-split-at v0 3)])
      (match-define (Sample old-val _old-w)
        (vector-swap! right 1 (Sample 55 5)))
      (values (vector-append left right) old-val)))
  (define-values (sub-val-sum sub-weight-sum idx-val-sum)
    (view (v)
      (match-define (Sample sv sw)
        (for/fold ([(Sample acc-v acc-w) (Sample 0 0)])
                  ([(Sample x w) (in-vector v 1 5)])
          (Sample (i32+ acc-v x) (i32+ acc-w w))))
      (define by-idx (sum-window-by-index v))
      (values sv sw by-idx)))
  (define-values (empty-v drained)
    (for/foldr ([(list weighted count) (list 0 0)])
               ([(Sample x w) v])
      (list (i32+ weighted (i32* x w)) (i32+ count 1))))
  (drop-empty-vector! empty-v)
  (match-define (list weighted-sum elem-count) drained)
  ;; Return:
  ;;   1. swapped-old-val + sub-weight-sum + elem-count = 50 + 14 + 6 = 70
  ;;   2. sub-val-sum + idx-val-sum = 145 + 145 = 290
  ;;   3. weighted-sum = 935
  (values (i32+ swapped-old-val (i32+ sub-weight-sum elem-count))
          (i32+ sub-val-sum idx-val-sum)
          weighted-sum))
