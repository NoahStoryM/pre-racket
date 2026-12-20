#lang pre-racket
(require "payload.rkt" "accounting.rkt")
(provide check-ok check-truncated check-empty check-tag-only check-ok-view)

;; Length-prefixed TLV decoder, adapted from ../tlv-decoder.rkt.
;; The entry owns the linked lists, nominal types, and boxes.
;; Both decoders use the same per-byte and per-record scalar functions.
;;
;; Wire format: tag byte, length byte, then length payload bytes.
;; Decoder result: (Values status complete-records completed-payload-sum).
;; Status 0 is success; status 1 means the last record was truncated.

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
      (decode-records xs (i32+ recs 1) (add-completed-payload total acc))
      (match/box [eb xs]
        [(bnil) (debox eb) (values 1 recs total)]
        [(bcons b rest)
         (debox eb)
         (let-values ([(next-rem next-acc) (payload-step rem acc b)])
           (decode-payload rest next-rem next-acc recs total))])))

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
      (decode-records-view xs (i32+ recs 1) (add-completed-payload total acc))
      (match+ (box-ref xs)
        [(bnil) (values 1 recs total)]
        [(bcons b rest)
         (let-values ([(next-rem next-acc) (payload-step rem acc b)])
           (decode-payload-view rest next-rem next-acc recs total))])))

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

;; Wasm exports have scalar signatures in this linked example.
;; Each wrapper returns 1 only if all three decoder results match.
(: check-result (-> i32 i32 i32 i32 i32 i32 i32))
(define (check-result status count sum expected-status expected-count expected-sum)
  (if (and (i32= status expected-status)
           (i32= count expected-count)
           (i32= sum expected-sum))
      1
      0))

(: check-ok (-> i32))
(define (check-ok)
  (define-values (st n total) (tlv-ok))
  (check-result st n total 0 2 357))

(: check-truncated (-> i32))
(define (check-truncated)
  (define-values (st n total) (tlv-truncated))
  (check-result st n total 1 2 357))

(: check-empty (-> i32))
(define (check-empty)
  (define-values (st n total) (tlv-empty))
  (check-result st n total 0 0 0))

(: check-tag-only (-> i32))
(define (check-tag-only)
  (define-values (st n total) (tlv-tag-only))
  (check-result st n total 1 0 0))

(: check-ok-view (-> i32))
(define (check-ok-view)
  (define-values (st n total) (tlv-ok-view))
  (check-result st n total 0 2 357))
