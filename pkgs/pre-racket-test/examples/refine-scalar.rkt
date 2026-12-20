#lang pre-racket/base

;; Concrete scalar refinement types over signed i32.
;;
;; Highlights:
;;   - Erased 1-Word Copy scalar aliases: Byte, nested ASCII, NonZero, and singletons
;;   - Signed branch narrowing (if / cond / and / or / not) and overflow-guarded
;;     linear arithmetic (`to-lower` proves 65 <= c <= 90 => 97 <= c + 32 <= 122)
;;   - Zero-allocation 1-field nominal wrapper (`AsciiChar`) with Reg/Copy polymorphism
;;   - Hygienic `ann` referencing an immutable in-scope local via `define-syntax-rule`
;;
;; Static safety boundaries (rejected at compile time):
;;   - Wrapping overflow: `(i32+ 2147483647 1)` cannot prove `(> x 0)`
;;   - Missing guards: `ASCII(c)` alone cannot prove `ASCII(i32+ c 32)`
;;   - Unsigned comparisons: `(u32< x 128)` never narrows signed predicates
;;   - Host boundary: functions taking or returning `Refine` are not exported to Wasm
;;   - Executable rejection tests: tests/value-refine.rkt and tests/refine.rkt (inside pre-racket-test)
;;
;; Emit WAT: racket pkgs/pre-racket-test/examples/refine-scalar.rkt
;; WAT snapshot: examples/wat/refine-scalar.wat
;; Evaluated (Path A ↔ WABT): raco test pkgs/pre-racket-test/tests/examples.rkt

(define-type Byte    (Refine ([b : i32]) (and (s32>= b 0) (s32< b 256))))
(define-type ASCII   (Refine ([c : Byte]) (s32< c 128)))
(define-type NonZero (Refine ([d : i32]) (i32!= d 0)))

;; Zero-allocation 1-field nominal wrapper (inherits Word and Copy from ASCII).
(struct ascii ([code : ASCII]) #:type-name AsciiChar)

;; Hygienic macro: `ann` references the caller's in-scope `bound` without capture.
(define-syntax-rule (clamp-below val bound)
  (if (s32< val bound)
      (ann val (Refine ([x : i32]) (s32< x bound)))
      0))

(: id-word (∀ ([t : Reg]) (→ t t)))
(define (id-word x) x)

(: dup-copy (∀ ([t : Copy]) (→ t (Values t t))))
(define (dup-copy x) (values x x))

;; Overflow-guarded arithmetic under signed branch narrowing:
;; 65 <= c <= 90 proves both no s32 overflow and 97 <= c + 32 <= 122 < 128.
(: to-lower (→ ASCII ASCII))
(define (to-lower c)
  (if (and (s32>= c 65) (s32<= c 90))
      (i32+ c 32)
      c))

;; Runtime guards narrowing raw i32 into (⊕ Void ASCII) and (⊕ Void Byte).
(: parse-ascii (→ i32 (⊕ Void ASCII)))
(define (parse-ascii x)
  (if (or (s32< x 0) (s32>= x 128))
      (variant 0 (void))
      (variant 1 x)))

(: parse-byte (→ i32 (⊕ Void Byte)))
(define (parse-byte x)
  (cond
    [(not (and (s32>= x 0) (s32< x 256))) (variant 0 (void))]
    [else (variant 1 x)]))

(: unwrap-ascii (→ (⊕ Void ASCII) i32 i32))
(define (unwrap-ascii r fallback)
  (match+ r
    [_ fallback]
    [c (to-lower c)]))

(: unwrap-byte (→ (⊕ Void Byte) i32 i32))
(define (unwrap-byte r fallback)
  (match+ r
    [_ fallback]
    [b b]))

(: use-nz (→ NonZero i32))
(define (use-nz d) d)

(: mk-five (→ (Refine ([x : i32]) (i32= x 5))))
(define (mk-five) 5)

(: clamped (→ i32 i32 i32))
(define (clamped v bound)
  (clamp-below v bound))

;; Expected output: (97 122 -1 255 130 -2 5 0)
(: refine-demo (→ (Values i32 i32 i32 i32 i32 i32 i32 i32)))
(define (refine-demo)
  (define-values (a1 a2) (dup-copy (id-word (ascii 65))))
  (match-define (ascii c1) a1)
  (match-define (ascii c2) a2)
  (values (unwrap-ascii (parse-ascii 65) -1)
          (unwrap-ascii (parse-ascii 90) -1)
          (unwrap-ascii (parse-ascii 128) -1)
          (unwrap-byte (parse-byte 255) -1)
          (i32+ c1 c2)
          (i32+ (use-nz -7) (mk-five))
          (clamped 5 10)
          (clamped 12 10)))
