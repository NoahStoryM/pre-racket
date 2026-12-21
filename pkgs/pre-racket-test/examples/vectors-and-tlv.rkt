#lang pre-racket/base

;; Fixed-capacity headerless vectors and zero-bounds-check TLV decoding.
;;
;; Highlights:
;;   - Bounded erased Index parameters share a nonnegative i32 refinement with cursor words
;;   - `(Vectorof A filled empty)` and `(Empty-Vectorof A cap)` ≡ `(Vectorof A 0 cap)`
;;   - Zero-header contiguous Wasm layout (`cap * stride(A)` bytes), zero bounds checks,
;;     and zero allocator calls for ZST / `cap = 0` vectors
;;   - Read-only `(View (Vectorof A f e))` traversal via `for/fold` and `vector-ref` (0 `i32.store`)
;;   - Linear `(Box i32)` vector with projected `(View (Box i32))` borrows and `vector-swap!`
;;   - Vector-backed length-prefixed TLV decoder over the `tlv-ok` wire buffer
;;
;; Static safety boundaries (rejected at compile time):
;;   - Static resource expressions omit subtraction `-` and negative literals (`(- n 1)` is rejected)
;;   - `vector-push!` on full (`empty = 0`), `vector-pop!` on empty (`filled = 0`),
;;     and `drop-empty-vector!` on non-empty (`filled > 0`) vectors are rejected
;;   - Out-of-bounds `vector-ref` / `vector-swap!` indices or wrong cursor witnesses fail `Refine`
;;   - Static capacity exceeding 65532 bytes (stride > 0) or 2147483647 (ZST) is rejected
;;   - `(Vectorof ...)` is linear and not eligible for direct Wasm host export
;;   - Executable rejection tests: tests/vector.rkt
;;
;; Signed comparisons describe already evaluated cursor words without a conversion.
;; Emit WAT: racket pkgs/pre-racket-test/examples/vectors-and-tlv.rkt
;; WAT snapshot: examples/wat/vectors-and-tlv.wat
;; Evaluated (Path A ↔ WABT): raco test pkgs/pre-racket-test/tests/examples.rkt

(define-type Index (Refine ([x : i32]) (s32>= x 0)))

(define-type (Full-Vec a [n : Index]) (Vectorof a n 0))

;; Parametric read-only sum over any (View (Vectorof i32 n e)):
;; `for/fold` elaborates onto `named-let` with zero bounds checks and zero stores.
(: sum-vec (∀ ([n : Index] [e : Index])
              (→ (View (Vectorof i32 n e))
                 (Refine ([len : Index]) (i32= len n))
                 i32)))
(define (sum-vec v len)
  (for/fold ([acc 0]) #:length len ([x v])
    (i32+ acc x)))

;; Vector-backed length-prefixed TLV decoder (tag, len, payload[0..len-1]).
;; Returns (Values status complete-records payload-sum) where status 0 = OK, 1 = truncated.
(: decode-tlv-payload
   (∀ ([n : Index] [e : Index])
      (→ (View (Vectorof i32 n e))
         (Refine ([pos : Index]) (and (s32>= pos 0) (s32<= pos n)))
         (Refine ([len : Index]) (i32= len n))
         (Refine ([rem : i32]) (s32>= rem 0))
         i32 i32 i32
         (Values i32 i32 i32))))
(define (decode-tlv-payload buf pos len rem acc recs total)
  (cond
    [(i32= rem 0)
     (decode-tlv buf pos len (i32+ recs 1) (i32+ total acc))]
    [(s32< pos len)
     (define b (vector-ref buf pos))
     (decode-tlv-payload buf (i32+ pos 1) len (i32- rem 1) (i32+ acc b) recs total)]
    [else
     (values 1 recs total)]))

(: decode-tlv
   (∀ ([n : Index] [e : Index])
      (→ (View (Vectorof i32 n e))
         (Refine ([pos : Index]) (and (s32>= pos 0) (s32<= pos n)))
         (Refine ([len : Index]) (i32= len n))
         i32 i32
         (Values i32 i32 i32))))
(define (decode-tlv buf pos len recs total)
  (cond
    [(i32= pos len)
     (values 0 recs total)]
    [else
     (define len-pos (i32+ pos 1))
     (if (s32< len-pos len)
         (begin
           (define rec-len (vector-ref buf len-pos))
           (define payload-pos (i32+ len-pos 1))
           (if (s32< rec-len 0)
               (values 1 recs total)
               (decode-tlv-payload buf payload-pos len rec-len 0 recs total)))
         (values 1 recs total))]))

;; Exported entry point:
;; Expected return tuple: (Values 100 190 0 2 357 99)
;;   - 100: sum of [10, 20, 30, 40]
;;   - 190: sum after updating slot 1 from 20 to 110
;;   - 0, 2, 357: TLV decode of [1, 2, 0xaa, 0xbb, 2, 0] (OK, 2 records, 170 + 187 = 357)
;;   - 99: projected (View (Box i32)) read + swap! on linear (Vectorof (Box i32) 1 0)
(: vector-tlv-demo (→ (Values i32 i32 i32 i32 i32 i32)))
(define (vector-tlv-demo)
  ;; 1. Build, view-sum, update in place, and drain a 4-element i32 vector.
  (define v : (Full-Vec i32 4)
    (for/vector #:length 4 ([i (in-range 4)])
      (i32* (i32+ i 1) 10)))
  (define s1 (view (v) (sum-vec v 4)))
  (vector-set! v 1 110)
  (define s2 (view (v) (sum-vec v 4)))
  (define-values (empty-v _discard1)
    (for/foldr ([acc 0]) ([_x v]) acc))
  (drop-empty-vector! empty-v)
  ;; 2. Decode TLV wire bytes [1, 2, 170, 187, 2, 0] via zero-copy View.
  (define t : (Empty-Vectorof i32 6) (empty-vector))
  (vector-push! t 0 1)
  (vector-push! t 1 2)
  (vector-push! t 2 170)
  (vector-push! t 3 187)
  (vector-push! t 4 2)
  (vector-push! t 5 0)
  (define-values (st recs total) (view (t) (decode-tlv t 0 6 0 0)))
  (define-values (empty-t _discard2)
    (for/foldr ([acc 0]) ([_b t]) acc))
  (drop-empty-vector! empty-t)
  ;; 3. Linear (Box i32) vector with projected View borrow.
  (define bv
    (for/vector #:length 1 ([_i (in-range 1)])
      (put (ebox) 44)))
  (define r0 (view (bv) (box-ref (vector-ref bv 0))))
  (define oldb (vector-swap! bv 0 (put (ebox) 55)))
  (take! oldb)
  (debox! oldb)
  (define newb (vector-pop! bv 1))
  (define nv (take! newb))
  (debox! newb)
  (drop-empty-vector! bv)
  (values s1 s2 st recs total (i32+ r0 nv)))
