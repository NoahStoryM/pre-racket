#lang pre-racket/base

;; Showcase: Static Heterogeneous List Operations (Stack Tensor Products)
;;
;; Highlights:
;;   - `cons`, `append`, `append*`, and recursive `flatten` (preserving parametricity)
;;   - Linear-safe `split-at` on owned heterogeneous `List`s (including `(Box i32)` handles)
;;   - Read-only `view` borrowing over `List`s with `split-at` and `c[ad]{1,4}r` accessors
;;   - Owned `c[ad]{1,4}r` projections when discarded elements are `Copy`
;;   - Zero-cost front-end elaboration onto `kernel` forms (`let-values` / `list->values` / `list`)
;;
;; Emit WAT: racket pkgs/pre-racket-test/examples/list-ops.rkt
;; WAT snapshot: examples/wat/list-ops.wat
;; Evaluated (Path A ↔ WABT): raco test pkgs/pre-racket-test/tests/examples.rkt

(: unbox-i32 (→ (Box i32) i32))
(define (unbox-i32 b)
  (define n (take! b))
  (debox! b)
  n)

;; `flatten` stops at abstract type variables `a` (preserving parametricity)
;; and at `Box` handles, while flattening nested `List`s left-to-right.
(: wrap-and-flatten (∀ ([a : Reg]) (→ a i32 (List i32 a i32))))
(define (wrap-and-flatten x n)
  (flatten (list (list n) (list (list x) (list (i32+ n 1))))))

;; Borrow a heterogeneous linear list without consuming its `Box` handles:
;; `split-at` and `c[ad]{1,4}r` work freely on `(View (List ...))`.
(: peek-combined (→ (View (List i32 (Box i32) Boolean i32 (Box i32) (Box i32))) i32))
(define (peek-combined xs)
  (define-values (left right) (split-at xs 3))
  (define head (car left))
  (define b1 (box-ref (cadr left)))
  (define bonus (if (caddr left) 100 0))
  (define mid (car right))
  (define b2 (box-ref (cadr right)))
  (define b3 (box-ref (caddr right)))
  (i32+ (i32+ head b1) (i32+ bonus (i32+ mid (i32+ b2 b3)))))

;; Expected output: (163 163 1000 35)
(: list-ops-demo (→ (Values i32 i32 i32 i32)))
(define (list-ops-demo)
  ;; 1. Linear heterogeneous list construction (`cons`, `append`, `append*`),
  ;;    read-only `view` borrowing, and linear `split-at` teardown.
  (define front (cons 1 (list (put (ebox) 10) #t)))
  (define tail-chunks (list (list 2 (put (ebox) 20)) (append (list (put (ebox) 30)))))
  (define combined (append* front tail-chunks))

  ;; Borrow `combined` via `view` before consuming it linearly.
  (define peeked (view (combined) (peek-combined combined)))

  ;; Split owned `combined` into two owned sublists and free every `Box`.
  (define-values (left right) (split-at combined 3))
  (match-define (list h1 b1 flag) left)
  (match-define (list h2 b2 b3) right)
  (define drained
    (i32+ (i32+ h1 (unbox-i32 b1))
          (i32+ (if flag 100 0)
                (i32+ h2 (i32+ (unbox-i32 b2) (unbox-i32 b3))))))

  ;; 2. Owned `c[ad]{1,4}r` on nested `Copy` lists and recursive `flatten`.
  (define nested (list (list 100 200) (list (list 300 400))))
  (define cxr-sum
    (i32+ (i32+ (caar nested) (cadar nested))
          (i32+ (caaadr nested) (cadr (caadr nested)))))
  (match-define (list a b c d) (flatten nested))
  (define flat-sum (i32+ (i32+ a b) (i32+ c d)))
  (define copy-check (if (i32= cxr-sum flat-sum) flat-sum 0))

  ;; 3. Parametricity & linearity of `flatten`: a boxed `(List i32 i32)`
  ;;    passes through `∀ (a)` intact and is unpacked cleanly by its owner.
  (define wrapped (wrap-and-flatten (put (ebox) (list 10 20)) 2))
  (match-define (list lo boxed-pair hi) wrapped)
  (define inner (take! boxed-pair))
  (debox! boxed-pair)
  (define param-sum
    (i32+ (i32+ lo hi) (i32+ (car inner) (cadr inner))))

  (values peeked drained copy-check param-sum))
