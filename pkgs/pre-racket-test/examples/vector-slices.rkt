#lang pre-racket/base

;; Zero-copy linear vector slices, provenance, and in-place checkout.
;;
;; Highlights:
;;   - Erased `Prov` sort (`Root` + `[p : Prov]` quantifiers + generative `(Left κ P)` / `(Right κ P)`)
;;   - `(Slice P A filled empty)` with `(Vectorof A f e)` ≡ `(Slice Root A f e)`
;;   - `vector-split-at` & `vector-append`: zero memory loads/stores, zero allocator calls
;;   - Linear `(Box i32)` in-place checkout via `split(i+1) -> pop! -> mutate! -> push! -> append`
;;   - Sibling read-only `(View (Slice ...))` while mutating the disjoint sibling slice
;;   - Recursive slice traversal with rigid `[p : Prov]` (distinct splits on the call stack)
;;
;; Static safety boundaries (rejected at compile time):
;;   - Escaping a split child slice `(Left κ P)` / `(Right κ P)` out of its `let-values` scope
;;   - Swapping or mismatching child slices in `vector-append` (`(append r l)` or cross-split)
;;   - Calling `drop-empty-vector!` on a non-`Root` slice
;;   - Joining two slices when neither `eL = 0` nor `fR = 0` (would create an internal hole)
;;   - Executable rejection tests: tests/vector.rkt
;;
;; Emit WAT: racket pkgs/pre-racket-test/examples/vector-slices.rkt
;; WAT snapshot: examples/wat/vector-slices.wat
;; Evaluated (Path A ↔ WABT): raco test pkgs/pre-racket-test/tests/examples.rkt

(define-type Index (Refine ([x : i32]) (s32>= x 0)))

(define-type (Full-Slice [p : Prov] a [n : Index]) (Slice p a n 0))

;; Signed equality relates the existing runtime word to the erased Index.
;; Linear `(Box i32)` in-place checkout at dynamic index `0 <= i < f`:
;; splits at `i + 1` (valid because live `Slice` bounds guarantee `f + e <= S32-MAX`),
;; pops the target box from the left slice, adds `delta`, pushes it back, and rejoins.
(: add-to-box-at
   (∀ ([p : Prov] [f : Index] [e : Index] [i : Index])
      (→ (Slice p (Box i32) f e)
         (Refine ([ki : Index]) (and (i32= ki i) (< i f)))
         i32
         (Slice p (Box i32) f e))))
(define (add-to-box-at v ki delta)
  (define-values (l r) (vector-split-at v (i32+ ki 1)))
  (define b (vector-pop! l (i32+ ki 1)))
  (define x (take! b))
  (put! b (i32+ x delta))
  (vector-push! l ki b)
  (vector-append l r))

;; Recursive in-place increment over every `i32` element in a full slice `[0, n)`:
;; each recursive frame opens a fresh split `κ` at index 1 while `[p : Prov]` stays rigid.
(: bump-all
   (∀ ([p : Prov] [n : Index])
      (→ (Full-Slice p i32 n)
         (Refine ([len : Index]) (i32= len n))
         i32
         (Full-Slice p i32 n))))
(define (bump-all s len delta)
  (if (s32> len 0)
      (begin
        (define-values (head tail) (vector-split-at s 1))
        (define x (vector-pop! head 1))
        (vector-push! head 0 (i32+ x delta))
        (define tail1 (bump-all tail (i32- len 1) delta))
        (vector-append head tail1))
      s))

;; Demonstrates sibling disjointness: borrow the left half read-only via `view`
;; while simultaneously mutating the right half, then rejoin.
(: add-left0-into-right0
   (∀ ([p : Prov])
      (→ (Full-Slice p i32 4) (Full-Slice p i32 4))))
(define (add-left0-into-right0 v)
  (define-values (l r) (vector-split-at v 2))
  (view (l)
    (define old (vector-swap! r 0 0))
    (vector-set! r 0 (i32+ old (vector-ref l 0))))
  (vector-append l r))

;; Expected output: (10 120 30)
(: slice-box-demo (→ (Values i32 i32 i32)))
(define (slice-box-demo)
  (define v
    (for/vector #:length 3 ([i (in-range 3)])
      (put (ebox) (i32* (i32+ i 1) 10))))
  (set! v ((inst-at add-to-box-at 3 1) v 1 100))
  (define c (vector-pop! v 3))
  (define b (vector-pop! v 2))
  (define a (vector-pop! v 1))
  (define x (take! a))
  (define y (take! b))
  (define z (take! c))
  (debox! a)
  (debox! b)
  (debox! c)
  (drop-empty-vector! v)
  (values x y z))

;; Expected output: (11 12 24 14)
(: slice-recursive-and-sibling-demo (→ (Values i32 i32 i32 i32)))
(define (slice-recursive-and-sibling-demo)
  (define v
    (for/vector #:length 4 ([i (in-range 4)])
      (i32+ i 1)))
  (set! v (bump-all v 4 10))
  (set! v (add-left0-into-right0 v))
  (define d (vector-pop! v 4))
  (define c (vector-pop! v 3))
  (define b (vector-pop! v 2))
  (define a (vector-pop! v 1))
  (drop-empty-vector! v)
  (values a b c d))
