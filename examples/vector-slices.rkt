#lang pre-racket

;; Zero-copy linear vector slices, provenance, and in-place checkout (Issue #21 Stage 3).
;;
;; Highlights:
;;   - Erased `Prov` sort (`Root` + `[p : Prov]` quantifiers + generative `(Left κ P)` / `(Right κ P)`)
;;   - `(Slice P A filled empty)` with `(Vectorof A f e)` ≡ `(Slice Root A f e)`
;;   - `vector-split-at` & `vector-append`: zero memory loads/stores, zero allocator calls
;;   - Linear `(Box i32)` in-place checkout via `split(i+1) -> pop -> mutate -> push -> append`
;;   - Sibling read-only `(View (Slice ...))` while mutating the disjoint sibling slice
;;   - Recursive slice traversal with rigid `[p : Prov]` (distinct splits on the call stack)
;;
;; Static safety boundaries (rejected at compile time):
;;   - Escaping a split child slice `(Left κ P)` / `(Right κ P)` out of its `let-values` scope
;;   - Swapping or mismatching child slices in `vector-append` (`(append r l)` or cross-split)
;;   - Calling `drop-empty-vector` on a non-`Root` slice
;;   - Joining two slices when neither `eL = 0` nor `fR = 0` (would create an internal hole)
;;
;; Run: racket examples/vector-slices.rkt

(define-type (Full-Slice [p : Prov] a [n : Nat]) (Slice p a n 0))

;; Linear `(Box i32)` in-place checkout at dynamic index `0 <= i < f`:
;; splits at `i + 1` (valid because live `Slice` bounds guarantee `f + e <= S32-MAX`),
;; pops the target box from the left slice, adds `delta`, pushes it back, and rejoins.
(: add-to-box-at
   (∀ ([p : Prov] [f : Nat] [e : Nat] [i : Nat])
      (→ (Slice p (Box i32) f e)
         (Refine [ki : i32] (and (= ki i) (< i f)))
         i32
         (Slice p (Box i32) f e))))
(define (add-to-box-at v ki delta)
  (let*-values ([(l r) (vector-split-at v (i32+ ki 1))]
                [(l-popped b) (vector-pop l (i32+ ki 1))]
                [(eb x) (take b)]
                [(b2) (put eb (i32+ x delta))]
                [(l2) (vector-push l-popped ki b2)])
    (vector-append l2 r)))

;; Recursive in-place increment over every `i32` element in a full slice `[0, n)`:
;; each recursive frame opens a fresh split `κ` at index 1 while `[p : Prov]` stays rigid.
(: bump-all
   (∀ ([p : Prov] [n : Nat])
      (→ (Full-Slice p i32 n)
         (Refine [len : i32] (= len n))
         i32
         (Full-Slice p i32 n))))
(define (bump-all s len delta)
  (if (s32> len 0)
      (let*-values ([(head tail) (vector-split-at s 1)]
                    [(head0 x) (vector-pop head 1)]
                    [(head1) (vector-push head0 0 (i32+ x delta))]
                    [(tail1) (bump-all tail (i32- len 1) delta)])
        (vector-append head1 tail1))
      s))

;; Demonstrates sibling disjointness: borrow the left half read-only via `view`
;; while simultaneously mutating the right half, then rejoin.
(: add-left0-into-right0
   (∀ ([p : Prov])
      (→ (Full-Slice p i32 4) (Full-Slice p i32 4))))
(define (add-left0-into-right0 v)
  (let-values ([(l r) (vector-split-at v 2)])
    (let ([r2 (view (l)
                (let-values ([(r1 old) (vector-swap r 0 0)])
                  (let-values ([(r2 _z) (vector-swap r1 0 (i32+ old (vector-ref l 0)))])
                    r2)))])
      (vector-append l r2))))

(: slice-box-demo (→ (Values i32 i32 i32)))
(define (slice-box-demo)
  (let*-values ([(b0) (put (ebox) 10)]
                [(b1) (put (ebox) 20)]
                [(b2) (put (ebox) 30)]
                [(v0) (ann (empty-vector) (Empty-Vectorof (Box i32) 3))]
                [(v1) (vector-push v0 0 b0)]
                [(v2) (vector-push v1 1 b1)]
                [(v3) (vector-push v2 2 b2)]
                [(v4) ((inst-at add-to-box-at 3 1) v3 1 100)]
                [(v5 c) (vector-pop v4 3)]
                [(v6 b) (vector-pop v5 2)]
                [(v7 a) (vector-pop v6 1)]
                [(ea x) (take a)]
                [(eb y) (take b)]
                [(ec z) (take c)])
    (debox ea)
    (debox eb)
    (debox ec)
    (drop-empty-vector v7)
    (values x y z)))

(: slice-recursive-and-sibling-demo (→ (Values i32 i32 i32 i32)))
(define (slice-recursive-and-sibling-demo)
  (let*-values ([(v0) (ann (empty-vector) (Empty-Vectorof i32 4))]
                [(v1) (vector-push v0 0 1)]
                [(v2) (vector-push v1 1 2)]
                [(v3) (vector-push v2 2 3)]
                [(v4) (vector-push v3 3 4)]
                [(v5) (bump-all v4 4 10)]
                [(v6) (add-left0-into-right0 v5)]
                [(v7 d) (vector-pop v6 4)]
                [(v8 c) (vector-pop v7 3)]
                [(v9 b) (vector-pop v8 2)]
                [(v10 a) (vector-pop v9 1)])
    (drop-empty-vector v10)
    (values a b c d)))
