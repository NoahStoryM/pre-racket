#lang pre-racket/base

;; Read-only lexical borrowing: View, view, and box-ref.
;;
;; Highlights:
;;   - Pure read-only recursive traversal (`sum-list`, 0 i32.store in Wasm)
;;   - Returnable sub-views without lifetime annotations (`get-tail`, 2-input `pick`)
;;   - Idempotent nested re-`view` and generic macros over owned Box or View
;;   - Viewing nominal structs containing ZST, Empty-Boxof, and Box fields
;;
;; Emit WAT: racket pkgs/pre-racket-test/examples/views-and-borrowing.rkt
;; WAT snapshot: examples/wat/views-and-borrowing.wat
;; Evaluated (Path A ↔ WABT): raco test pkgs/pre-racket-test/tests/examples.rkt

(struct nil () #:type-name Nil)
(struct ([a : Word]) lcons ([head : a] [tail : (Listof a)]) #:type-name Cons)
(define-type (Listof a) (Box (⊕ Nil (Cons a))))

(struct unit () #:type-name Unit)
(struct bundle ([u : Unit] [eb : (Empty-Boxof i32)] [b : (Box i32)]) #:type-name Bundle)

;; Generic macro works uniformly on both owned (Box i32) and (View (Box i32)).
(define-syntax-rule (read-with-view b)
  (view (b) (box-ref b)))

(: mk-nil (∀ ([a : Reg]) (→ (Listof a))))
(define (mk-nil)
  (put (ann (ebox) (Empty-Boxof (⊕ Nil (Cons a)))) (variant 0 (nil))))

(: mk-cons (∀ ([a : Reg]) (→ a (Listof a) (Listof a))))
(define (mk-cons h t)
  (put (ann (ebox) (Empty-Boxof (⊕ Nil (Cons a)))) (variant 1 (lcons h t))))

(: free-list (→ (Listof i32) i32))
(define (free-list xs)
  (let-values ([(eb v) (take xs)])
    (match+ v
      [(nil) (debox eb) 0]
      [(lcons h t) (debox eb) (i32+ h (free-list t))])))

;; Pure read-only traversal: zero i32.store instructions emitted in Wasm.
(: sum-list (→ (View (Listof i32)) i32))
(define (sum-list xs)
  (match+ (box-ref xs)
    [(nil) 0]
    [(lcons h t) (i32+ h (sum-list t))]))

;; Returnable sub-view: returns a live (View (Listof i32)) without 'a lifetimes.
(: get-tail (→ (View (Listof i32)) (View (Listof i32))))
(define (get-tail xs)
  (match+ (box-ref xs)
    [(nil) xs]
    [(lcons _ t) t]))

;; Two-input view selection across nested freeze scopes.
(: pick (→ Boolean (View (Listof i32)) (View (Listof i32)) (View (Listof i32))))
(define (pick flag a b)
  (if flag a b))

;; Viewing a nominal struct with ZST + Empty-Boxof + Box fields.
(: read-bundle-match (→ (View Bundle) i32))
(define (read-bundle-match bnd)
  (match-define (bundle _u _eb vb) bnd)
  (box-ref vb))

(: read-bundle-unpack (→ (View Bundle) i32))
(define (read-bundle-unpack bnd)
  (define-values (_u _eb vb) (bundle->values bnd))
  (box-ref vb))

;; Expected output: (60 60 50 60 3 77 14)
(: views-demo (→ (Values i32 i32 i32 i32 i32 i32 i32)))
(define (views-demo)
  (define xs (mk-cons 10 (mk-cons 20 (mk-cons 30 (mk-nil)))))
  (define ys (mk-cons 1 (mk-cons 2 (mk-nil))))
  ;; Read xs twice, traverse its tail, and pick across nested views.
  (define-values (s1 tail-sum p-t p-f)
    (view (xs)
      (define s1 (sum-list xs))
      (define ts (sum-list (get-tail xs)))
      (define-values (pt pf)
        (view (ys)
          (values (sum-list (pick #t xs ys))
                  (sum-list (pick #f xs ys)))))
      (values s1 ts pt pf)))
  ;; Original lists remain intact and are freed cleanly afterward.
  (define f-xs (free-list xs))
  (define f-ys (free-list ys))
  ;; Nominal struct containing ZST + Empty-Boxof + Box.
  (define bnd
    (bundle (unit)
            (ann (ebox) (Empty-Boxof i32))
            (put (ann (ebox) (Empty-Boxof i32)) 77)))
  (define-values (bv1 bv2)
    (view (bnd) (values (read-bundle-match bnd)
                        (read-bundle-unpack bnd))))
  (match-define (bundle _u eb b) bnd)
  (debox! eb)
  (define bv3 (take! b))
  (debox! b)
  ;; Idempotent nested re-view through a generic macro.
  (define bx (put (ann (ebox) (Empty-Boxof i32)) 7))
  (define m-owned (read-with-view bx))
  (define m-viewed (view (bx) (read-with-view bx)))
  (define bx-v (take! bx))
  (debox! bx)
  (values s1 f-xs tail-sum p-t p-f
          (i32+ (i32- bv1 bv2) bv3)
          (i32+ (i32- m-owned m-viewed) (i32+ m-viewed bx-v))))
