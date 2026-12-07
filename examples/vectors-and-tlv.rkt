#lang pre-racket

;; Fixed-capacity headerless vectors and zero-bounds-check TLV decoding (Issue #21 Stage 2a).
;;
;; Highlights:
;;   - `Nat` compile-time non-negative index sort (unbounded above, distinct from `i32` / `Word`)
;;   - `(Vectorof A filled empty)` and `(Empty-Vectorof A cap)` ≡ `(Vectorof A 0 cap)`
;;   - Zero-header contiguous Wasm layout (`cap * stride(A)` bytes), zero bounds checks,
;;     and zero allocator calls for ZST / `cap = 0` vectors
;;   - Read-only `(View (Vectorof A f e))` traversal with `vector-ref` (0 `i32.store` instructions)
;;   - Linear `(Box i32)` vector with projected `(View (Box i32))` borrows and `vector-swap`
;;   - Vector-backed length-prefixed TLV decoder over Astra's `tlv-ok` wire buffer
;;
;; Static safety boundaries (rejected at compile time):
;;   - `Nat` indices omit subtraction `-` and negative literals (`(- n 1)` is rejected)
;;   - `vector-push` on full (`empty = 0`), `vector-pop` on empty (`filled = 0`),
;;     and `drop-empty-vector` on non-empty (`filled > 0`) vectors are rejected
;;   - Out-of-bounds `vector-ref` / `vector-swap` indices or wrong cursor witnesses fail `Refine`
;;   - Static capacity exceeding 65532 bytes (stride > 0) or 2147483647 (ZST) is rejected
;;   - `(Vectorof ...)` is linear and not eligible for direct Wasm host export
;;
;; Run: racket examples/vectors-and-tlv.rkt

(define-type (Full-Vec a [n : Nat]) (Vectorof a n 0))

;; Parametric read-only sum over any (View (Vectorof i32 n e)):
;; `0 <= i < n` is statically proved at `vector-ref` (0 bounds checks, 0 stores).
(: sum-vec (∀ ([n : Nat] [e : Nat])
              (→ (View (Vectorof i32 n e))
                 (Refine [i : i32] (and (>= i 0) (<= i n)))
                 (Refine [len : i32] (= len n))
                 i32 i32)))
(define (sum-vec v i len acc)
  (if (s32< i len)
      (sum-vec v (i32+ i 1) len (i32+ acc (vector-ref v i)))
      acc))

;; Vector-backed length-prefixed TLV decoder (tag, len, payload[0..len-1]).
;; Returns (Values status complete-records payload-sum) where status 0 = OK, 1 = truncated.
(: decode-tlv-payload
   (∀ ([n : Nat] [e : Nat])
      (→ (View (Vectorof i32 n e))
         (Refine [pos : i32] (and (>= pos 0) (<= pos n)))
         (Refine [len : i32] (= len n))
         (Refine [rem : i32] (>= rem 0))
         i32 i32 i32
         (Values i32 i32 i32))))
(define (decode-tlv-payload buf pos len rem acc recs total)
  (if (i32= rem 0)
      (decode-tlv buf pos len (i32+ recs 1) (i32+ total acc))
      (if (s32< pos len)
          (let ([b (vector-ref buf pos)])
            (decode-tlv-payload buf (i32+ pos 1) len (i32- rem 1) (i32+ acc b) recs total))
          (values 1 recs total))))

(: decode-tlv
   (∀ ([n : Nat] [e : Nat])
      (→ (View (Vectorof i32 n e))
         (Refine [pos : i32] (and (>= pos 0) (<= pos n)))
         (Refine [len : i32] (= len n))
         i32 i32
         (Values i32 i32 i32))))
(define (decode-tlv buf pos len recs total)
  (if (i32= pos len)
      (values 0 recs total)
      (let ([len-pos (i32+ pos 1)])
        (if (s32< len-pos len)
            (let* ([rec-len (vector-ref buf len-pos)]
                   [payload-pos (i32+ len-pos 1)])
              (if (s32< rec-len 0)
                  (values 1 recs total)
                  (decode-tlv-payload buf payload-pos len rec-len 0 recs total)))
            (values 1 recs total)))))

;; Exported entry point:
;; Expected return tuple: (Values 100 190 0 2 357 99)
;;   - 100: sum of [10, 20, 30, 40]
;;   - 190: sum after swapping slot 1 from 20 to 110
;;   - 0, 2, 357: TLV decode of [1, 2, 0xaa, 0xbb, 2, 0] (OK, 2 records, 170 + 187 = 357)
;;   - 99: projected (View (Box i32)) read + swap on linear (Vectorof (Box i32) 1 0)
(: vector-tlv-demo (→ (Values i32 i32 i32 i32 i32 i32)))
(define (vector-tlv-demo)
  ;; 1. Build, view-sum, swap, and drain a 4-element i32 vector.
  (let* ([v0 (ann (empty-vector) (Empty-Vectorof i32 4))]
         [v1 (vector-push v0 0 10)]
         [v2 (vector-push v1 1 20)]
         [v3 (vector-push v2 2 30)]
         [v4 (ann (vector-push v3 3 40) (Full-Vec i32 4))]
         [s1 (view (v4) (sum-vec v4 0 4 0))])
    (let*-values ([(v4s _old) (vector-swap v4 1 110)]
                  [(s2) (view (v4s) (sum-vec v4s 0 4 0))]
                  [(d3 _e3) (vector-pop v4s 4)]
                  [(d2 _e2) (vector-pop d3 3)]
                  [(d1 _e1) (vector-pop d2 2)]
                  [(d0 _e0) (vector-pop d1 1)])
      (drop-empty-vector d0)
      ;; 2. Decode TLV wire bytes [1, 2, 170, 187, 2, 0] via zero-copy View.
      (let* ([t0 (ann (empty-vector) (Empty-Vectorof i32 6))]
             [t1 (vector-push t0 0 1)]
             [t2 (vector-push t1 1 2)]
             [t3 (vector-push t2 2 170)]
             [t4 (vector-push t3 3 187)]
             [t5 (vector-push t4 4 2)]
             [t6 (vector-push t5 5 0)])
        (let*-values ([(st recs total) (view (t6) (decode-tlv t6 0 6 0 0))]
                      [(u5 _b5) (vector-pop t6 6)]
                      [(u4 _b4) (vector-pop u5 5)]
                      [(u3 _b3) (vector-pop u4 4)]
                      [(u2 _b2) (vector-pop u3 3)]
                      [(u1 _b1) (vector-pop u2 2)]
                      [(u0 _b0) (vector-pop u1 1)])
          (drop-empty-vector u0)
          ;; 3. Linear (Box i32) vector with projected View borrow.
          (let* ([bv0 (ann (empty-vector) (Empty-Vectorof (Box i32) 1))]
                 [bv1 (vector-push bv0 0 (put (ebox) 44))]
                 [r0 (view (bv1) (box-ref (vector-ref bv1 0)))])
            (let*-values ([(bv1s oldb) (vector-swap bv1 0 (put (ebox) 55))]
                          [(eb-old _ov) (take oldb)]
                          [(bv0b newb) (vector-pop bv1s 1)]
                          [(eb-new nv) (take newb)])
              (debox eb-old)
              (debox eb-new)
              (drop-empty-vector bv0b)
              (values s1 s2 st recs total (i32+ r0 nv)))))))))
