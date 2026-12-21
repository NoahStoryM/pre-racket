#lang pre-racket/base

;; Showcase: Pattern Matching, Sums, Internal Defines, and Variadics
;;
;; Highlights:
;;   - `define-type` aliases and `struct` definitions
;;   - `⊕` sum types with `variant` / `tag` (including `0` uninhabited arms)
;;   - `match`, `match+` (skipping `0` arms), and `match-define`
;;   - Sequential internal `define` and `define-values`
;;   - Multi-branch `cond`
;;   - Dotted `. rest` parameters and `apply`
;;
;; Emit WAT: racket pkgs/pre-racket-test/examples/pattern-and-defines.rkt
;; WAT snapshot: examples/wat/pattern-and-defines.wat
;; Evaluated (Path A ↔ WABT): raco test pkgs/pre-racket-test/tests/examples.rkt

(struct Item ([unit-price : i32] [qty : i32]))

;; Finite tier tag: 0 = Standard, 1 = Silver, 2 = Gold.
(define-type Tier 3)

;; Sum with uninhabited `0` arms to demonstrate `match+` skipping dead variants:
;;   arm 1 = flat discount (`i32`)
;;   arm 3 = bonus `Item`
(define-type Adjustment (⊕ 0 i32 0 Item))

;; Order line item event: either a priced `Item`, a surcharge (`i32`), or a no-op (`1`).
(define-type OrderEvent (⊕ Item i32 1))

;; Compute per-unit discount from a `Tier` tag and gross subtotal using `match` and `cond`.
(: unit-discount (→ Tier i32 i32))
(define (unit-discount tier subtotal)
  (define base-off
    (match tier
      [(tag 0) 0]
      [(tag 1) 2]
      [(tag 2) 4]))
  (cond
    [(s32>= subtotal 200) (i32+ base-off 2)]
    [(s32>= subtotal 100) (i32+ base-off 1)]
    [else base-off]))

;; Evaluate an `Adjustment` using `match+` (which skips both `0` arms).
(: adjustment-delta (→ Adjustment i32))
(define (adjustment-delta adj)
  (match+ adj
    [flat-discount (i32- 0 flat-discount)]
    [(Item price qty) (i32* price qty)]))

;; Evaluate an `OrderEvent` using `match` and `variant` / `tag`.
(: event-value (→ OrderEvent i32))
(define (event-value ev)
  (match ev
    [(variant 0 (Item price qty)) (i32* price qty)]
    [(variant 1 surcharge) surcharge]
    [(variant 2 (tag 0)) 0]))

;; Dotted `. rest` helper: combines a base amount with three extra adjustments.
(: combine-fees (→ i32 i32 i32 Boolean i32))
(define (combine-fees base . rest)
  (match-define (list shipping handling rush?) rest)
  (define extra (if rush? (i32* handling 2) handling))
  (i32+ base (i32+ shipping extra)))

;; Split an item into its gross total and discounted net total using sequential
;; internal `define`, `define-values`, and `match-define`.
(: price-item (→ Item Tier (Values i32 i32)))
(define (price-item item tier)
  (match-define (Item price qty) item)
  (define gross (i32* price qty))
  (define per-unit-off (unit-discount tier gross))
  (define total-off (i32* per-unit-off qty))
  (values gross (i32- gross total-off)))

;; End-to-end demo combining all Slice 1 surface features:
;;   - `price-item (Item 40 6) (tag 2)` => gross = 240, per-unit-off = 6, total-off = 36, net = 204
;;   - `adjustment-delta` on flat discount (-15) and bonus item (12 * 2 = 24) => +9
;;   - `event-value` on Item (5 * 3 = 15), surcharge (7), and no-op (0) => 22
;;   - `combine-fees` called directly (10 + 5 + 8 = 23) and via `apply` (10 + 5 + 4 = 19) => 42
(: pattern-and-defines-demo (→ (Values i32 i32 i32)))
(define (pattern-and-defines-demo)
  (define-values (gross net)
    (price-item (Item 40 6) (ann (tag 2) Tier)))
  (define adj-net
    (i32+ (adjustment-delta (ann (variant 1 15) Adjustment))
          (adjustment-delta (ann (variant 3 (Item 12 2)) Adjustment))))
  (define ev-total
    (i32+ (event-value (ann (variant 0 (Item 5 3)) OrderEvent))
          (i32+ (event-value (ann (variant 1 7) OrderEvent))
                (event-value (ann (variant 2 (tag 0)) OrderEvent)))))
  (define direct-fee (combine-fees 10 5 4 #t))
  (define applied-fee (apply combine-fees 10 (list 5 4 #f)))
  (values (i32+ gross net)
          (i32+ adj-net ev-total)
          (i32+ direct-fee applied-fee)))
