#lang pre-racket

;; Read-only lexical borrowing: View, view, and box-ref (Issue #39 Layer 2).
;;
;; Highlights:
;;   - Pure read-only recursive traversal (`sum-list`, 0 i32.store in Wasm)
;;   - Returnable sub-views without lifetime annotations (`get-tail`, 2-input `pick`)
;;   - Idempotent nested re-`view` and generic macros over owned Box or View
;;   - Viewing nominal structs containing ZST, Empty-Boxof, and Box fields
;;
;; Run: racket examples/views-and-borrowing.rkt

(struct nil () #:type-name Nil)
(struct (a) cons ([head : a] [tail : (Listof a)]) #:type-name Cons)
(define-type (Listof a) (Box (⊕ Nil (Cons a))))

(struct unit () #:type-name Unit)
(struct bundle ([u : Unit] [eb : (Empty-Boxof i32)] [b : (Box i32)]) #:type-name Bundle)

;; Generic macro works uniformly on both owned (Box i32) and (View (Box i32)).
(define-syntax-rule (read-with-view b)
  (view (b) (box-ref b)))

(: mk-nil (∀ ([a : Word]) (→ (Listof a))))
(define (mk-nil)
  (put (ann (ebox) (Empty-Boxof (⊕ Nil (Cons a)))) (values-at 0 (nil))))

(: mk-cons (∀ ([a : Word]) (→ a (Listof a) (Listof a))))
(define (mk-cons h t)
  (put (ann (ebox) (Empty-Boxof (⊕ Nil (Cons a)))) (values-at 1 (cons h t))))

(: free-list (→ (Listof i32) i32))
(define (free-list xs)
  (let-values ([(eb v) (take xs)])
    (match v
      [(nil) (debox eb) 0]
      [(cons h t) (debox eb) (i32+ h (free-list t))])))

;; Pure read-only traversal: zero i32.store instructions emitted in Wasm.
(: sum-list (→ (View (Listof i32)) i32))
(define (sum-list xs)
  (match (box-ref xs)
    [(nil) 0]
    [(cons h t) (i32+ h (sum-list t))]))

;; Returnable sub-view: returns a live (View (Listof i32)) without 'a lifetimes.
(: get-tail (→ (View (Listof i32)) (View (Listof i32))))
(define (get-tail xs)
  (match (box-ref xs)
    [(nil) xs]
    [(cons _ t) t]))

;; Two-input view selection across nested freeze scopes.
(: pick (→ Boolean (View (Listof i32)) (View (Listof i32)) (View (Listof i32))))
(define (pick flag a b)
  (if flag a b))

;; Viewing a nominal struct with ZST + Empty-Boxof + Box fields.
(: read-bundle-match (→ (View Bundle) i32))
(define (read-bundle-match bnd)
  (match bnd
    [(bundle _u _eb vb) (box-ref vb)]))

(: read-bundle-unpack (→ (View Bundle) i32))
(define (read-bundle-unpack bnd)
  (let-values ([(_u _eb vb) (bundle->values bnd)])
    (box-ref vb)))

;; Expected output: (60 60 50 60 3 77 14)
(: views-demo (→ (Values i32 i32 i32 i32 i32 i32 i32)))
(define (views-demo)
  (let*-values ([(xs) (mk-cons 10 (mk-cons 20 (mk-cons 30 (mk-nil))))]
                [(ys) (mk-cons 1 (mk-cons 2 (mk-nil)))]
                ;; Read xs twice, traverse its tail, and pick across nested views.
                [(s1 tail-sum p-t p-f)
                 (view (xs)
                   (let*-values ([(s1) (sum-list xs)]
                                 [(ts) (sum-list (get-tail xs))]
                                 [(pt pf)
                                  (view (ys)
                                    (values (sum-list (pick #t xs ys))
                                            (sum-list (pick #f xs ys))))])
                     (values s1 ts pt pf)))]
                ;; Original lists remain intact and are freed cleanly afterward.
                [(f-xs) (free-list xs)]
                [(f-ys) (free-list ys)]
                ;; Nominal struct containing ZST + Empty-Boxof + Box.
                [(bnd) (bundle (unit)
                               (ann (ebox) (Empty-Boxof i32))
                               (put (ann (ebox) (Empty-Boxof i32)) 77))]
                [(bv1 bv2) (view (bnd) (values (read-bundle-match bnd)
                                               (read-bundle-unpack bnd)))]
                [(bv3) (match bnd
                         [(bundle _u eb b)
                          (debox eb)
                          (let*-values ([(eb2 v) (take b)])
                            (debox eb2)
                            v)])]
                ;; Idempotent nested re-view through a generic macro.
                [(bx) (put (ann (ebox) (Empty-Boxof i32)) 7)]
                [(m-owned) (read-with-view bx)]
                [(m-viewed) (view (bx) (read-with-view bx))]
                [(eb-bx bx-v) (take bx)]
                [(_) (debox eb-bx)])
    (values s1 f-xs tail-sum p-t p-f
            (i32+ (i32- bv1 bv2) bv3)
            (i32+ (i32- m-owned m-viewed) (i32+ m-viewed bx-v)))))
