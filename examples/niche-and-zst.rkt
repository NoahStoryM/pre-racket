#lang pre-racket

;; Single-inhabited-arm sum niche layout, ZST boxes, and zero-slot arities
;; (PRs #29, #45, #48).
;;
;; Highlights:
;;   - `(⊕ 0 i32)` keeps source tag 1 while eliding the runtime tag slot and br_table
;;   - `(Box (⊕ 0 1))` collapses to a zero-allocation ZST box (sentinel 1, 0 alloc/free)
;;   - Zero-slot logical arities: `Nothing` (0, uninhabited, 1 channel val),
;;     `Void` (1, inhabited, 0 logical vals), and 0-field `struct Unit` (1 logical val)
;;   - Embedding niche sums inside structs and nested sums
;;
;; Run: racket examples/niche-and-zst.rkt

(struct point ([x : i32] [y : i32]) #:type-name Point)
(struct unit () #:type-name Unit)
(struct wrap ([s : (⊕ 0 i32)] [y : i32]) #:type-name Wrap)

(: unwrap-niche-i32 (→ (⊕ 0 i32) i32))
(define (unwrap-niche-i32 s)
  (match/values-at s
    [(0 z) (absurd z)]
    [(1 n) n]))

(: unwrap-niche-unit (→ (⊕ 0 1) i32))
(define (unwrap-niche-unit s)
  (match/values-at s
    [(1 _) 7]))

;; Zero-slot logical arity contrast: (Values) (0 results) vs Void (1 value) vs Unit (1 value).
(: ret-empty (→ (Values)))
(define (ret-empty) (values))

(: ret-void (→ Void))
(define (ret-void) (void))

(: take-void (→ Void i32))
(define (take-void v)
  (let-values ([() (void->values v)]) 13))

(: ret-unit (→ Unit))
(define (ret-unit) (unit))

(: take-unit (→ Unit i32))
(define (take-unit u)
  (match u
    [(unit) 17]))

(: sum-nested (→ (⊕ (⊕ 0 i32) (⊕ 0 (Box i32))) i32))
(define (sum-nested s)
  (match/values-at s
    [(0 inner) (match inner [x x])]
    [(1 inner) (match inner [b (let*-values ([(eb v) (take b)]) (debox eb) v)])]))

;; Expected output: (42 7 11 33 28 30 123)
(: niche-zst-demo (→ (Values i32 i32 i32 i32 i32 i32 i32)))
(define (niche-zst-demo)
  (let*-values ([(v-i32) (unwrap-niche-i32 (values-at 1 42))]
                [(v-unit) (unwrap-niche-unit (values-at 1 (vector)))]
                ;; (Box (⊕ 0 1)) collapses to a 0-slot ZST box (0 allocator calls).
                [(bz) (put (ann (ebox) (Empty-Boxof (⊕ 0 1))) (values-at 1 (vector)))]
                [(bz-view) (view (bz) (match/values-at (box-ref bz) [(1 _) 5]))]
                [(ebz vz) (take bz)]
                [(_) (debox ebz)]
                [(v-zst) (i32+ bz-view (match/values-at vz [(1 _) 6]))]
                ;; (Box (⊕ 0 Point)): 2 payload loads at offset 0/4, no tag or br_table.
                [(bp) (put (ann (ebox) (Empty-Boxof (⊕ 0 Point))) (values-at 1 (point 10 20)))]
                [(bp2) (let-values ([(eb pv) (take bp)])
                         (match pv
                           [(point x y) (put eb (values-at 1 (point (i32+ x 3) y)))]))]
                [(bp-final) (let-values ([(eb pv) (take bp2)])
                              (match pv
                                [(point x y) (debox eb) (i32+ x y)]))]
                ;; Struct embedding a niche sum field.
                [(bw) (wrap-put (ebox) (values-at 1 8) 9)]
                [(bw rs) (wrap-s bw)]
                [(bw) (wrap-set-y bw 12)]
                [(ebw ws wy) (wrap-take bw)]
                [(_) (debox ebw)]
                [(v-wrap) (i32+ (match rs [a a]) (i32+ (match ws [b b]) wy))]
                ;; (Values) vs Void vs Unit logical arities.
                [() (ret-empty)]
                [(vd) (ret-void)]
                [(u) (ret-unit)]
                [(v-arity) (i32+ (take-void vd) (take-unit u))]
                ;; Nested niche sums.
                [(n0) (sum-nested (values-at 0 (values-at 1 100)))]
                [(n1) (sum-nested (values-at 1 (values-at 1 (put (ebox) 23))))])
    (values v-i32 v-unit v-zst bp-final v-wrap v-arity (i32+ n0 n1))))
