#lang pre-racket/base

;; Showcase: Linear Resource Pipeline
;;
;; Highlights:
;;   - `for/vector #:length` allocating and populating `(Vectorof (Box i32) N 0)`
;;   - `view` + `for/fold` for read-only aggregation over borrowed linear boxes
;;   - `named-let` + `set!` / `box-set!` / `vector-set!` for in-place updates
;;   - `for/foldr` draining and consuming every linear `Box` before `drop-empty-vector!`
;;
;; Emit WAT: racket pkgs/pre-racket-test/examples/linear-pipeline.rkt
;; WAT snapshot: examples/wat/linear-pipeline.wat
;; Evaluated (Path A ↔ WABT): raco test pkgs/pre-racket-test/tests/examples.rkt

;; The length argument retains its i32 representation; the index parameter is erased.
;; Read-only sum over a borrowed vector of linear `(Box i32)`.
(define-type Index (Refine ([x : i32]) (s32>= x 0)))

(: sum-boxed-view
   (∀ ([n : Index] [e : Index] [p : Prov])
      (→ (View (Slice p (Box i32) n e))
         (Refine ([len : Index]) (i32= len n))
         i32)))
(define (sum-boxed-view boxes len)
  (for/fold ([acc 0]) #:length len ([b boxes])
    (i32+ acc (box-ref b))))

;; In-place prefix accumulation using `named-let`, `set!`, `box-set!`, and `vector-set!`.
;; Updates each slot `i` of `weights` to the running weighted total while tracking the
;; latest running total in a linear `(Box i32)`.
(: prefix-update-weights
   (→ (Vectorof i32 5 0) (Box i32) (Values (Vectorof i32 5 0) (Box i32) i32)))
(define (prefix-update-weights weights0 running0)
  (let loop : (Values (Vectorof i32 5 0) (Box i32) i32)
    ([weights : (Vectorof i32 5 0) weights0]
     [running : (Box i32) running0]
     [i : (Refine ([k : i32]) (and (s32>= k 0) (s32<= k 5))) 0]
     [checksum : i32 0])
    (if (s32< i 5)
        (begin
          (define cur (view (weights) (vector-ref weights i)))
          (define prev (view (running) (box-ref running)))
          (define next-total (i32+ prev cur))
          (box-set! running next-total)
          (vector-set! weights i next-total)
          (set! checksum (i32+ checksum next-total))
          (loop weights running (i32+ i 1) checksum))
        (values weights running checksum))))

;; End-to-end linear pipeline:
;;   1. Populate 5 linear boxes `[10, 20, 30, 40, 50]` with `for/vector #:length 5`
;;   2. Borrow read-only via `view` + `for/fold` -> `raw-sum = 150`
;;   3. Build weights `[1, 2, 3, 4, 5]` and run `prefix-update-weights` ->
;;      weights become `[1, 3, 6, 10, 15]`, running box holds `15`, checksum = `35`
;;   4. Drain both vectors in lockstep with `for/foldr`, consuming every linear `Box`
;;      via `take!` + `debox!` before `drop-empty-vector!`
;;      weighted-sum = 50*15 + 40*10 + 30*6 + 20*3 + 10*1 = 1400
(: linear-pipeline-demo (→ (Values i32 i32 i32)))
(define (linear-pipeline-demo)
  (define boxes
    (for/vector #:length 5 ([i (in-range 5)])
      (put (ebox) (i32* (i32+ i 1) 10))))
  (define raw-sum
    (view (boxes)
      (sum-boxed-view boxes 5)))
  (define weights0
    (for/vector #:length 5 ([i (in-range 5)])
      (i32+ i 1)))
  (define running0 : (EBox i32) (ebox))
  (put! running0 0)
  (define-values (weights running checksum)
    (prefix-update-weights weights0 running0))
  (define final-running (take! running))
  (debox! running)
  (define-values (empty-boxes empty-weights weighted-sum)
    (for/foldr ([acc 0]) ([b boxes] [w weights])
      (define val (take! b))
      (debox! b)
      (i32+ acc (i32* val w))))
  (drop-empty-vector! empty-boxes)
  (drop-empty-vector! empty-weights)
  (values raw-sum (i32+ checksum final-running) weighted-sum))
