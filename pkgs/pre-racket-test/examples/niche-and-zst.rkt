#lang pre-racket/base

;; Single-inhabited-arm sum niche layout, ZST boxes, and zero-slot arities.
;;
;; Highlights:
;;   - `(⊕ 0 i32)` keeps source tag 1 while eliding the runtime tag slot and br_table
;;   - `(Box (⊕ 0 (List)))` collapses to a zero-allocation ZST box (sentinel 1, 0 alloc/free)
;;   - Zero-slot logical arities: `Nothing` (0, uninhabited, 1 channel val),
;;     `Void` (1, inhabited, 0 logical vals), and 0-field `struct Unit` (1 logical val)
;;   - Embedding niche sums inside structs and nested sums
;;
;; Emit WAT: racket pkgs/pre-racket-test/examples/niche-and-zst.rkt
;; WAT snapshot: examples/wat/niche-and-zst.wat
;; Evaluated (Path A ↔ WABT): raco test pkgs/pre-racket-test/tests/examples.rkt

(struct point ([x : i32] [y : i32]) #:type-name Point)
(struct unit () #:type-name Unit)
(struct wrap ([s : (⊕ 0 i32)] [y : i32]) #:type-name Wrap)

(: unwrap-niche-i32 (→ (⊕ 0 i32) i32))
(define (unwrap-niche-i32 s)
  (match+ s
    [n n]))

(: unwrap-niche-unit (→ (⊕ 0 (List)) i32))
(define (unwrap-niche-unit s)
  (match+ s
    [_ 7]))

;; Zero-slot logical arity contrast: (Values) (0 results) vs Void (1 value) vs Unit (1 value).
(: ret-empty (→ (Values)))
(define (ret-empty) (values))

(: ret-void (→ Void))
(define (ret-void) (void))

(: take-void (→ Void i32))
(define (take-void v)
  (define-values () (void->values v))
  13)

(: ret-unit (→ Unit))
(define (ret-unit) (unit))

(: take-unit (→ Unit i32))
(define (take-unit (unit))
  17)

(: sum-nested (→ (⊕ (⊕ 0 i32) (⊕ 0 (Box i32))) i32))
(define (sum-nested s)
  (match s
    [(variant 0 (variant 1 x)) x]
    [(variant 1 (variant 1 b))
     (define v (take! b))
     (debox! b)
     v]))

;; Expected output: (42 7 11 33 28 30 123)
(: niche-zst-demo (→ (Values i32 i32 i32 i32 i32 i32 i32)))
(define (niche-zst-demo)
  (define v-i32 (unwrap-niche-i32 (variant 1 42)))
  (define v-unit (unwrap-niche-unit (variant 1 (list))))
  ;; (Box (⊕ 0 (List))) collapses to a 0-slot ZST box (0 allocator calls).
  (define bz : (Empty-Boxof (⊕ 0 (List))) (ebox))
  (put! bz (variant 1 (list)))
  (define bz-view (view (bz) (match+ (box-ref bz) [_ 5])))
  (define vz (take! bz))
  (debox! bz)
  (define v-zst (i32+ bz-view (match+ vz [_ 6])))
  ;; (Box (⊕ 0 Point)): 2 payload loads at offset 0/4, no tag or br_table.
  (define bp : (Empty-Boxof (⊕ 0 Point)) (ebox))
  (put! bp (variant 1 (point 10 20)))
  (match-define (variant 1 (point px py)) (take! bp))
  (put! bp (variant 1 (point (i32+ px 3) py)))
  (match-define (variant 1 (point px2 py2)) (take! bp))
  (debox! bp)
  (define bp-final (i32+ px2 py2))
  ;; Struct embedding a niche sum field.
  (define bw : (Empty-Boxof Wrap) (ebox))
  (wrap-put! bw (variant 1 8) 9)
  (define rs (view (bw) (wrap-s-ref bw)))
  (set-wrap-y! bw 12)
  (define-values (ws wy) (wrap-take! bw))
  (debox! bw)
  (define v-wrap (i32+ (match+ rs [a a]) (i32+ (match+ ws [b b]) wy)))
  ;; (Values) vs Void vs Unit logical arities.
  (define-values () (ret-empty))
  (define vd (ret-void))
  (define u (ret-unit))
  (define v-arity (i32+ (take-void vd) (take-unit u)))
  ;; Nested niche sums.
  (define n0 (sum-nested (variant 0 (variant 1 100))))
  (define n1 (sum-nested (variant 1 (variant 1 (put (ebox) 23)))))
  (values v-i32 v-unit v-zst bp-final v-wrap v-arity (i32+ n0 n1)))
