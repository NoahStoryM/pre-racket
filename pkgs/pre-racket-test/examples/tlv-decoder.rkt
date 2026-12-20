#lang pre-racket/base

;; Length-prefixed TLV decoder benchmark.
;;
;; Highlights:
;;   - User-defined hygienic `match/box` macro (2 lines via `define-syntax-rule`)
;;     that automatically triggers fused tag-first `br_table` lowering in Wasm
;;   - Consuming linear decoder (frees every byte node as it parses)
;;   - Read-only `View` / `box-ref` decoder (0 stores, 0 allocator calls)
;;   - Both valid and truncated inputs return normally with zero leaks
;;
;; Wire format: linked list of bytes (i32 in [0, 255]).
;; Each record = 1-byte tag, 1-byte length, followed by `length` payload bytes.
;; Result triple: (Values status complete-records completed-payload-sum)
;;   status = 0 (OK) | 1 (truncated)
;;
;; Emit WAT: racket pkgs/pre-racket-test/examples/tlv-decoder.rkt
;; WAT snapshot: examples/wat/tlv-decoder.wat
;; Evaluated (Path A ↔ WABT): raco test pkgs/pre-racket-test/tests/examples.rkt

(struct bnil () #:type-name BNil)
(struct bcons ([byte : i32] [rest : ByteList]) #:type-name BCons)
(define-type ByteList (Box (⊕ BNil BCons)))

;; User-defined `match/box` sugar: expands to `take` + `match+`, which lower.rkt
;; fuses into a single tag-first br_table loading only active arm slots.
(define-syntax-rule (match/box [eb expr] [pat body0 body ...] ...)
  (let-values ([(eb val) (take expr)])
    (match+ val
      [pat body0 body ...] ...)))

;; --- Consuming linear decoder ---

(: decode-payload (→ ByteList i32 i32 i32 i32 (Values i32 i32 i32)))
(define (decode-payload xs rem acc recs total)
  (if (i32= rem 0)
      (decode-records xs (i32+ recs 1) (i32+ total acc))
      (match/box [eb xs]
        [(bnil) (debox eb) (values 1 recs total)]
        [(bcons b rest)
         (debox eb)
         (decode-payload rest (i32- rem 1) (i32+ acc b) recs total)])))

(: decode-records (→ ByteList i32 i32 (Values i32 i32 i32)))
(define (decode-records xs recs total)
  (match/box [eb xs]
    [(bnil) (debox eb) (values 0 recs total)]
    [(bcons _tag after-tag)
     (debox eb)
     (match/box [eb2 after-tag]
       [(bnil) (debox eb2) (values 1 recs total)]
       [(bcons len after-len)
        (debox eb2)
        (decode-payload after-len len 0 recs total)])]))

(: decode-tlv (→ ByteList (Values i32 i32 i32)))
(define (decode-tlv xs)
  (decode-records xs 0 0))

;; --- Read-only View decoder (zero stores, zero allocator calls) ---

(: decode-payload-view (→ (View ByteList) i32 i32 i32 i32 (Values i32 i32 i32)))
(define (decode-payload-view xs rem acc recs total)
  (if (i32= rem 0)
      (decode-records-view xs (i32+ recs 1) (i32+ total acc))
      (match+ (box-ref xs)
        [(bnil) (values 1 recs total)]
        [(bcons b rest)
         (decode-payload-view rest (i32- rem 1) (i32+ acc b) recs total)])))

(: decode-records-view (→ (View ByteList) i32 i32 (Values i32 i32 i32)))
(define (decode-records-view xs recs total)
  (match+ (box-ref xs)
    [(bnil) (values 0 recs total)]
    [(bcons _tag after-tag)
     (match+ (box-ref after-tag)
       [(bnil) (values 1 recs total)]
       [(bcons len after-len)
        (decode-payload-view after-len len 0 recs total)])]))

(: decode-tlv-view (→ (View ByteList) (Values i32 i32 i32)))
(define (decode-tlv-view xs)
  (decode-records-view xs 0 0))

;; --- Helpers & exported test vectors ---

(: make-nil (→ ByteList))
(define (make-nil) (put (ebox) (variant 0 (bnil))))

(: make-cons (→ i32 ByteList ByteList))
(define (make-cons b rest) (put (ebox) (variant 1 (bcons b rest))))

(: free-bytes (→ ByteList Void))
(define (free-bytes xs)
  (match/box [eb xs]
    [(bnil) (debox eb)]
    [(bcons _ rest) (debox eb) (free-bytes rest)]))

;; 01 02 aa bb 02 00 => (0, 2, 357)
(: tlv-ok (→ (Values i32 i32 i32)))
(define (tlv-ok)
  (decode-tlv
   (make-cons 1 (make-cons 2 (make-cons 170 (make-cons 187
     (make-cons 2 (make-cons 0 (make-nil)))))))))

;; 01 02 aa bb 02 00 03 02 ff => (1, 2, 357) (truncated 3rd record)
(: tlv-truncated (→ (Values i32 i32 i32)))
(define (tlv-truncated)
  (decode-tlv
   (make-cons 1 (make-cons 2 (make-cons 170 (make-cons 187
     (make-cons 2 (make-cons 0
       (make-cons 3 (make-cons 2 (make-cons 255 (make-nil))))))))))))

;; Empty input => (0, 0, 0)
(: tlv-empty (→ (Values i32 i32 i32)))
(define (tlv-empty)
  (decode-tlv (make-nil)))

;; Tag only (01) => (1, 0, 0)
(: tlv-tag-only (→ (Values i32 i32 i32)))
(define (tlv-tag-only)
  (decode-tlv (make-cons 1 (make-nil))))

;; Read-only View pass over 01 02 aa bb 02 00, then free => (0, 2, 357)
(: tlv-ok-view (→ (Values i32 i32 i32)))
(define (tlv-ok-view)
  (define xs
    (make-cons 1 (make-cons 2 (make-cons 170 (make-cons 187
      (make-cons 2 (make-cons 0 (make-nil))))))))
  (define-values (st recs sum) (view (xs) (decode-tlv-view xs)))
  (free-bytes xs)
  (values st recs sum))
