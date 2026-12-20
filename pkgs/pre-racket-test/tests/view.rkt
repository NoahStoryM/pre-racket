#lang racket/base

(require racket/file
         racket/match
         racket/port
         racket/string
         racket/system
         rackunit
         pre-racket
         pre-racket/eval
         pre-racket/private/ast
         pre-racket/private/types
         pre-racket/private/check
         pre-racket/private/lower
         pre-racket/private/wasm-ir
         "support.rkt")

(define (compile-kernel forms)
  (compile-pre-racket-checked (map (λ (f) (datum->syntax #f f)) forms) #:tier 'kernel))

(define (compile-base forms)
  (compile-pre-racket-checked (map (λ (f) (datum->syntax #f f)) forms) #:tier 'base))

(define (check-rejected forms [pattern #rx""] #:tier [tier 'main])
  (check-exn
   (λ (e) (and (exn:fail:syntax? e) (regexp-match? pattern (exn-message e))))
   (λ () (compile-pre-racket-checked (map (λ (f) (datum->syntax #f f)) forms) #:tier tier))))

(define-values (wat2wasm wasm-validate wasm-interp)
  (require-or-find-wabt "view Path C checks"))

(define (run-process exe args)
  (define out (open-output-string))
  (define err (open-output-string))
  (define ok?
    (parameterize ([current-output-port out]
                   [current-error-port err]
                   [current-input-port (open-input-string "")])
      (apply system* exe args)))
  (values ok? (get-output-string out) (get-output-string err)))

(define (parse-wabt-output text)
  (for/hash ([line (in-list (string-split text "\n"))]
             #:when (regexp-match? #rx"^[^()]+\\(\\) =>" line))
    (match-define (list _ name rhs) (regexp-match #rx"^([^()]+)\\(\\) =>(.*)$" line))
    (define rhs* (string-trim rhs))
    (cond
      [(string=? rhs* "") (values name (eval-ok '()))]
      [(regexp-match? #rx"^error:" rhs*) (values name 'trap)]
      [else
       (define vals
         (for/list ([part (in-list (string-split rhs* ","))])
           (define m (regexp-match #rx"i32:(-?[0-9]+)" (string-trim part)))
           (string->number (cadr m))))
       (values name (eval-ok vals))])))

(define (check-path-a-and-c! forms expected-alist #:tier [tier 'main])
  (define stxs (map (λ (f) (datum->syntax #f f)) forms))
  (define checked (compile-pre-racket-checked stxs #:tier tier))
  (define actual-a (eval-pre-racket-exports checked))
  (for ([entry (in-list expected-alist)])
    (match-define (cons fn-name want) entry)
    (check-equal? (cdr (assoc fn-name actual-a)) want
                  (format "Path A mismatch for ~a" fn-name)))
  (when (and wat2wasm wasm-validate wasm-interp)
    (for ([opt? (in-list '(#f #t))])
      (define wat (compile-pre-racket stxs #:tier tier #:opt? opt?))
      (define tmp-dir (make-temporary-file "pre-racket-view-~a" 'directory))
      (dynamic-wind
        void
        (λ ()
          (define wat-path (build-path tmp-dir "m.wat"))
          (define wasm-path (build-path tmp-dir "m.wasm"))
          (call-with-output-file wat-path #:exists 'replace (λ (p) (display wat p)))
          (define-values (ok1 _o1 e1) (run-process wat2wasm (list (path->string wat-path) "-o" (path->string wasm-path))))
          (check-true ok1 (format "wat2wasm failed (opt?=~a): ~a" opt? e1))
          (define-values (ok2 _o2 e2) (run-process wasm-validate (list (path->string wasm-path))))
          (check-true ok2 (format "wasm-validate failed (opt?=~a): ~a" opt? e2))
          (define-values (ok3 o3 e3) (run-process wasm-interp (list (path->string wasm-path) "--run-all-exports")))
          (check-true ok3 (format "wasm-interp failed (opt?=~a): ~a" opt? e3))
          (define table (parse-wabt-output o3))
          (for ([entry (in-list expected-alist)])
            (match-define (cons fn-name want) entry)
            (check-equal? (hash-ref table fn-name) want
                          (format "WABT mismatch (opt?=~a) for ~a" opt? fn-name))))
        (λ () (delete-directory/files tmp-dir))))))

(define list-defs
  '((struct nil () #:type-name Nil)
    (struct ([a : Word]) lcons ([head : a] [tail : (Listof a)]) #:type-name Cons)
    (define-type (Listof a) (Box (⊕ Nil (Cons a))))

    (: mk-nil (∀ ([a : Word]) (→ (Listof a))))
    (define (mk-nil)
      (put (ann (ebox) (Empty-Boxof (⊕ Nil (Cons a)))) (variant 0 (nil))))

    (: mk-cons (∀ ([a : Word]) (→ a (Listof a) (Listof a))))
    (define (mk-cons h t)
      (put (ann (ebox) (Empty-Boxof (⊕ Nil (Cons a)))) (variant 1 (lcons h t))))

    (: free-list (→ (Listof i32) i32))
    (define (free-list xs)
      (let-values ([(eb v) (take xs)])
        (match+ v
          [(nil) (debox eb) 0]
          [(lcons h t) (debox eb) (i32+ h (free-list t))])))

    (: sum-list (→ (View (Listof i32)) i32))
    (define (sum-list xs)
      (match+ (box-ref xs)
        [(nil) 0]
        [(lcons h t) (i32+ h (sum-list t))]))

    (: get-tail (→ (View (Listof i32)) (View (Listof i32))))
    (define (get-tail xs)
      (match+ (box-ref xs)
        [(nil) xs]
        [(lcons _ t) t]))))

(module+ test
  ;; --- 1. Positive tests (Path A + lowering + kernel/base/main tiers) ---

  (test-case "View, view, and box-ref are available in pre-racket/kernel"
    (define checked
      (compile-kernel
       '((: read-twice (→ (View (Box i32)) i32))
         (define (read-twice vb)
           (i32+ (box-ref vb) (box-ref vb)))
         (: probe (→ i32))
         (define (probe)
           (let-values ([(b) (put (ann (ebox) (EBox i32)) 21)])
             (let-values ([(s) (view (b) (read-twice b))])
               (let-values ([(eb v) (take b)])
                 (let-values ([(_) (debox eb)])
                   (i32+ s v)))))))))
    (check-equal? (eval-pre-racket-export checked 'probe) (eval-ok '(63)))
    (check-true (wasm-module? (lower-to-wasm checked))))

  (test-case "sum-list called twice inside view, then original list consumed and freed with zero leaks"
    (define checked
      (compile-datums-checked
       (append list-defs
               '((: probe (→ (Values i32 i32 i32)))
                 (define (probe)
                   (let*-values ([(xs) (mk-cons 10 (mk-cons 20 (mk-cons 30 (mk-nil))))]
                                 [(s1 s2) (view (xs) (values (sum-list xs) (sum-list xs)))]
                                 [(s3) (free-list xs)])
                     (values s1 s2 s3)))))))
    (check-equal? (eval-pre-racket-export checked 'probe) (eval-ok '(60 60 60))))

  (test-case "get-tail returns live View on both cons and nil arms; caller reads twice then frees"
    (define checked
      (compile-datums-checked
       (append list-defs
               '((: probe (→ (Values i32 i32 i32 i32)))
                 (define (probe)
                   (let*-values ([(xs) (mk-cons 7 (mk-cons 11 (mk-cons 23 (mk-nil))))]
                                 [(empty) (mk-nil)]
                                 [(t1 t2)
                                  (view (xs empty)
                                    (let* ([tail1 (get-tail xs)]
                                           [tail2 (get-tail empty)])
                                      (values (sum-list tail1) (sum-list tail2))))]
                                 [(orig) (free-list xs)]
                                 [(z) (free-list empty)])
                     (values t1 t2 orig z)))))))
    (check-equal? (eval-pre-racket-export checked 'probe) (eval-ok '(34 0 41 0))))

  (test-case "2-input pick across two roots works for both outcomes when projected before exiting inner view"
    (define checked
      (compile-datums-checked
       (append list-defs
               '((: pick (→ Boolean (View (Listof i32)) (View (Listof i32)) (View (Listof i32))))
                 (define (pick flag a b) (if flag a b))
                 (: probe (→ (Values i32 i32 i32 i32)))
                 (define (probe)
                   (let*-values ([(xs) (mk-cons 1 (mk-cons 2 (mk-nil)))]
                                 [(ys) (mk-cons 10 (mk-cons 20 (mk-nil)))]
                                 [(r1 r2)
                                  (view (xs)
                                    (view (ys)
                                      (values (sum-list (pick #t xs ys))
                                              (sum-list (pick #f xs ys)))))]
                                 [(fx) (free-list xs)]
                                 [(fy) (free-list ys)])
                     (values r1 r2 fx fy)))))))
    (check-equal? (eval-pre-racket-export checked 'probe) (eval-ok '(3 30 3 30))))

  (test-case "Same view passed as two arguments (f xs xs)"
    (define checked
      (compile-datums-checked
       (append list-defs
               '((: sum-pair (→ (View (Listof i32)) (View (Listof i32)) i32))
                 (define (sum-pair a b) (i32+ (sum-list a) (sum-list b)))
                 (: probe (→ (Values i32 i32)))
                 (define (probe)
                   (let* ([xs (mk-cons 4 (mk-cons 5 (mk-nil)))]
                          [doubled (view (xs) (sum-pair xs xs))]
                          [orig (free-list xs)])
                     (values doubled orig)))))))
    (check-equal? (eval-pre-racket-export checked 'probe) (eval-ok '(18 9))))

  (test-case "view body can consume an unrelated owned Box while restoring only the frozen binding"
    (define checked
      (compile-datums-checked
       '((: probe (→ (Values i32 i32)))
         (define (probe)
           (let* ([kept (put (ann (ebox) (Empty-Boxof i32)) 10)]
                  [gone (put (ann (ebox) (Empty-Boxof i32)) 32)]
                  [total
                   (view (kept)
                     (let*-values ([(eb v) (take gone)])
                       (debox eb)
                       (i32+ (box-ref kept) v)))])
             (let*-values ([(eb k) (take kept)])
               (debox eb)
               (values total k)))))))
    (check-equal? (eval-pre-racket-export checked 'probe) (eval-ok '(42 10))))

  (test-case "Nominal struct with ZST, EBox, and Box fields projects read-only via match and <ctor>->values"
    (define checked
      (compile-datums-checked
       '((struct unit () #:type-name Unit)
         (struct bundle ([u : Unit] [eb : (Empty-Boxof i32)] [b : (Box i32)]) #:type-name Bundle)
         (: read-bundle-match (→ (View Bundle) i32))
         (define (read-bundle-match bnd)
           (match bnd
             [(bundle _u _eb vb) (box-ref vb)]))
         (: read-bundle-unpack (→ (View Bundle) i32))
         (define (read-bundle-unpack bnd)
           (let-values ([(_u _eb vb) (bundle->values bnd)])
             (box-ref vb)))
         (: probe (→ (Values i32 i32 i32)))
         (define (probe)
           (let*-values ([(bnd) (bundle (unit) (ann (ebox) (Empty-Boxof i32)) (put (ann (ebox) (Empty-Boxof i32)) 77))]
                         [(v1 v2) (view (bnd) (values (read-bundle-match bnd) (read-bundle-unpack bnd)))])
             (match bnd
               [(bundle _u eb b)
                (debox eb)
                (let*-values ([(eb2 v3) (take b)])
                  (debox eb2)
                  (values v1 v2 v3))]))))))
    (check-equal? (eval-pre-racket-export checked 'probe) (eval-ok '(77 77 77))))

  (test-case "ZST boxes maintain distinct source root identities in Path A"
    (define checked
      (compile-datums-checked
       '((struct unit () #:type-name Unit)
         (: probe (→ i32))
         (define (probe)
           (let* ([z1 (put (ann (ebox) (Empty-Boxof Unit)) (unit))]
                  [z2 (put (ann (ebox) (Empty-Boxof Unit)) (unit))]
                  [r (view (z1)
                       (let ([_ (box-ref z1)])
                         (let*-values ([(eb2 _u2) (take z2)])
                           (debox eb2)
                           ;; z1 must still be valid even though z2 (another ZST box) was freed!
                           (let ([_ (box-ref z1)]) 55))))])
             (let*-values ([(eb1 _u1) (take z1)])
               (debox eb1)
               r))))))
    (check-equal? (eval-pre-racket-export checked 'probe) (eval-ok '(55))))

  (test-case "Polymorphic (View a) for a : Word is duplicable/droppable/passable and (View a) ≡ a for a : Copy"
    (define checked
      (compile-datums-checked
       '((: ignore-view (∀ ([a : Word]) (→ (View a) i32)))
         (define (ignore-view _x) 11)
         (: dup-view (∀ ([a : Word]) (→ (View a) (Values (View a) (View a)))))
         (define (dup-view x) (values x x))
         (: copy-view (∀ ([a : Copy]) (→ (View a) a)))
         (define (copy-view x) x)
         (: probe (→ (Values i32 i32)))
         (define (probe)
           (let* ([b (put (ann (ebox) (Empty-Boxof i32)) 9)]
                  [r (view (b)
                       (let-values ([(v1 v2) (dup-view b)])
                         (i32+ (ignore-view v1) (box-ref v2))))])
             (let*-values ([(eb n) (take b)])
               (debox eb)
               (values r (copy-view n))))))))
    (check-equal? (eval-pre-racket-export checked 'probe) (eval-ok '(20 9))))

  ;; --- 2. Static Negative Tests (Astra's Merge Gate) ---

  (test-case "Rejects returning a View from view directly, via alias, via ⊕, and via Values/⊗"
    ;; Direct
    (check-rejected
     (append list-defs
             '((: bad (→ (Listof i32) (View (Listof i32))))
               (define (bad xs) (view (xs) (get-tail xs)))))
     #rx"view: result type cannot contain View")
    ;; Via type alias
    (check-rejected
     (append list-defs
             '((define-type LV (View (Listof i32)))
               (: bad (→ (Listof i32) LV))
               (define (bad xs) (view (xs) (ann xs LV)))))
     #rx"view: result type cannot contain View")
    ;; Via ⊕
    (check-rejected
     (append list-defs
             '((: bad (→ (Listof i32) (⊕ i32 (View (Listof i32)))))
               (define (bad xs)
                 (view (xs) (ann (variant 0 1) (⊕ i32 (View (Listof i32))))))))
     #rx"view: result type cannot contain View")
    ;; Via Values / ⊗
    (check-rejected
     (append list-defs
             '((: bad (→ (Listof i32) (Values i32 (View (Listof i32)))))
               (define (bad xs) (view (xs) (values 1 (get-tail xs))))))
     #rx"view: result type cannot contain View"))

  (test-case "Rejects coercing a read-only View tail back to owned via ann"
    (check-rejected
     (append list-defs
             '((: bad (→ (View (Listof i32)) (Listof i32)))
               (define (bad xs) (ann (get-tail xs) (Listof i32)))))
     #rx"ann: expected"))

  (test-case "Rejects returning pick's view out of inner nested view even when runtime picks outer root"
    (check-rejected
     (append list-defs
             '((: pick (→ Boolean (View (Listof i32)) (View (Listof i32)) (View (Listof i32))))
               (define (pick flag a b) (if flag a b))
               (: bad (→ i32))
               (define (bad)
                 (let* ([xs (mk-cons 1 (mk-nil))]
                        [ys (mk-cons 2 (mk-nil))]
                        [s (view (xs)
                             (let ([escaped (view (ys) (pick #t xs ys))])
                               (sum-list escaped)))])
                   (i32+ (i32+ s (free-list xs)) (free-list ys))))))
     #rx"view: result type cannot contain View"))

  (test-case "Rejects writing a View into an unrelated owned box via put, swap, or struct setter"
    ;; put into Box (View ...)
    (check-rejected
     '((: bad (→ i32))
       (define (bad)
         (let* ([b (put (ann (ebox) (Empty-Boxof i32)) 1)]
                [eb (ann (ebox) (Empty-Boxof (View (Box i32))))])
           (view (b)
             (let ([_ (put eb b)]) (void)))
           0)))
     #rx"cannot contain View")
    ;; put into inferred ebox
    (check-rejected
     '((: bad (→ (Box i32) (Empty-Boxof i32) i32))
       (define (bad b eb)
         (view (b)
           (let ([c (put (ebox) b)])
             (let-values ([(eb2 _) (take c)]) (debox eb2))))
         (debox eb)
         (let*-values ([(eb3 v) (take b)]) (debox eb3) v)))
     #rx"cannot store View|cannot contain View|requires a")
    ;; swap
    (check-rejected
     '((: bad (→ (Box i32) (Box (Box i32)) i32))
       (define (bad b outer)
         (let ([outer2 (view (b)
                         (let-values ([(o2 old) (swap outer b)])
                           (let*-values ([(eb v) (take old)]) (debox eb) o2)))])
           0)))
     #rx"swap argument 2: expected")
    ;; struct field setter
    (check-rejected
     '((struct cell ([v : (Box i32)]) #:type-name Cell)
       (: bad (→ (Box i32) (Box Cell) i32))
       (define (bad b c)
         (let ([c2 (view (b)
                     (let-values ([(c2 old) (cell-swap-v c b)])
                       (let*-values ([(eb _) (take old)]) (debox eb) c2)))])
           0)))
     #rx"cell-swap-v argument 2: expected"))

  (test-case "Rejects hiding a View via ∀ (Type/Word/Copy) or owned nominal struct constructor"
    ;; ∀ (Type)
    (check-rejected
     '((: poly-id (∀ ([t : Type]) (→ t t)))
       (define (poly-id x) x)
       (: bad (→ (View (Box i32)) i32))
       (define (bad v) (let ([_ (poly-id v)]) 0)))
     #rx"View cannot instantiate a direct function type parameter")
    ;; ∀ ([t : Word]) via inst-at
    (check-rejected
     '((: word-id (∀ ([t : Word]) (→ t t)))
       (define (word-id x) x)
       (: bad (→ (View (Box i32)) i32))
       (define (bad v) (let ([_ ((inst-at word-id 0 (View (Box i32))) v)]) 0)))
     #rx"View cannot instantiate a direct function type parameter")
    ;; ∀ ([t : Copy])
    (check-rejected
     '((: copy-id (∀ ([t : Copy]) (→ t t)))
       (define (copy-id x) x)
       (: bad (→ (View (Box i32)) i32))
       (define (bad v) (let ([_ (copy-id v)]) 0)))
     #rx"View cannot instantiate a direct function type parameter")
    ;; Owned nominal struct constructor
    (check-rejected
     '((struct ([a : Word]) wrap ([x : a]) #:type-name Wrap)
       (: bad (→ (View (Box i32)) i32))
       (define (bad v) (let ([_ (wrap v)]) 0)))
     #rx"requires a Word")
    ;; Struct field declared with View
    (check-rejected
     '((struct bad-s ([x : (View (Box i32))]) #:type-name BadS)
       (: f (→ i32))
       (define (f) 0))
     #rx"struct field cannot contain View"))

  (test-case "Rejects nominal struct mismatch when pattern matching or unpacking a View"
    (check-rejected
     '((struct a-box ([b : (Box i32)]) #:type-name ABox)
       (struct b-box ([b : (Box i32)]) #:type-name BBox)
       (: bad (→ (View ABox) i32))
       (define (bad x) (match x [(b-box vb) (box-ref vb)])))
     #rx"(expected BBox, got ABox|does not match struct type)")
    (check-rejected
     '((struct a-box ([b : (Box i32)]) #:type-name ABox)
       (struct b-box ([b : (Box i32)]) #:type-name BBox)
       (: bad (→ (View ABox) i32))
       (define (bad x) (let-values ([(vb) (b-box->values x)]) (box-ref vb))))
     #rx"(expected BBox, got ABox|does not match struct type)"))

  (test-case "Rejects duplicate bindings in view"
    (check-rejected
     '((: bad (→ (Box i32) i32))
       (define (bad b)
         (let ([r (view (b b) (box-ref b))])
           (let*-values ([(eb v) (take b)]) (debox eb) (i32+ r v)))))
     #rx"duplicate binding in view"))

  (test-case "Idempotent nested re-view works on owned Box, View params, generic macros, and mixed linear+View values"
    ;; 1. Nested (view (x) (view (x) (box-ref x))) on an owned Box, then consume x afterward.
    (define checked-nested
      (compile-datums-checked
       '((: probe (→ (Values i32 i32)))
         (define (probe)
           (let* ([x (put (ann (ebox) (Empty-Boxof i32)) 29)]
                  [r (view (x) (view (x) (box-ref x)))])
             (let*-values ([(eb v) (take x)])
               (debox eb)
               (values r v)))))))
    (check-equal? (eval-pre-racket-export checked-nested 'probe) (eval-ok '(29 29)))
    (check-true (wasm-module? (lower-to-wasm checked-nested)))

    ;; 2. Re-viewing a (View (Listof i32)) parameter inside a helper + generic macro wrapping (view (x) ...).
    (define checked-macro
      (compile-datums-checked
       (append list-defs
               '((define-syntax-rule (read-box-with-view b)
                   (view (b) (box-ref b)))
                 (: sum-via-review (→ (View (Listof i32)) i32))
                 (define (sum-via-review xs)
                   (view (xs) (sum-list xs)))
                 (: probe (→ (Values i32 i32 i32 i32)))
                 (define (probe)
                   (let* ([xs (mk-cons 10 (mk-cons 20 (mk-nil)))]
                          [b (put (ann (ebox) (Empty-Boxof i32)) 7)]
                          [s-list (view (xs) (sum-via-review xs))]
                          [f-list (free-list xs)]
                          [r-owned (read-box-with-view b)]
                          [r-viewed (view (b) (read-box-with-view b))])
                     (let*-values ([(eb bv) (take b)])
                       (debox eb)
                       (values s-list f-list r-owned (i32+ r-viewed bv)))))))))
    (check-equal? (eval-pre-racket-export checked-macro 'probe) (eval-ok '(30 30 7 14)))
    (check-true (wasm-module? (lower-to-wasm checked-macro)))

    ;; 3. Re-viewing a mixed stack sum (⊕ (Box i32) (View (Box i32))) and mixed (b vb) pair.
    (define checked-mixed
      (compile-datums-checked
       '((: read-mixed (→ (View (⊕ (Box i32) (View (Box i32)))) i32))
         (define (read-mixed vm)
           (match vm
             [(variant 0 b) (box-ref b)]
             [(variant 1 vb) (box-ref vb)]))
         (: consume-mixed (→ (⊕ (Box i32) (View (Box i32))) i32))
         (define (consume-mixed m)
           (match m
             [(variant 0 b) (let*-values ([(eb v) (take b)]) (debox eb) v)]
             [(variant 1 vb) (box-ref vb)]))
         (: probe (→ (Values i32 i32 i32 i32 i32)))
         (define (probe)
           (let* ([outer (put (ann (ebox) (Empty-Boxof i32)) 100)]
                  [owned1 (put (ann (ebox) (Empty-Boxof i32)) 11)]
                  [owned2 (put (ann (ebox) (Empty-Boxof i32)) 22)])
             (let-values ([(r0 c0 r1 c1 pair-sum)
                           (view (outer)
                             (let* ([m0 (ann (variant 0 owned1) (⊕ (Box i32) (View (Box i32))))]
                                    [m1 (ann (variant 1 outer) (⊕ (Box i32) (View (Box i32))))]
                                    [r0 (view (m0) (read-mixed m0))]
                                    [c0 (consume-mixed m0)]
                                    [r1 (view (m1) (read-mixed m1))]
                                    [c1 (consume-mixed m1)]
                                    [ps (view (owned2 outer)
                                          (i32+ (box-ref owned2) (box-ref outer)))])
                               (let*-values ([(eb2 v2) (take owned2)])
                                 (debox eb2)
                                 (values r0 c0 r1 c1 (i32+ ps v2)))))])
               (let*-values ([(eb0 v0) (take outer)])
                 (debox eb0)
                 (values r0 c0 r1 c1 (i32+ pair-sum v0)))))))))
    (check-equal? (eval-pre-racket-export checked-mixed 'probe) (eval-ok '(11 11 100 100 244)))
    (check-true (wasm-module? (lower-to-wasm checked-mixed))))

  (test-case "Idempotent re-view still rejects View escape and preserves linearity of mixed values"
    ;; Returning a View out of an idempotent (view (v) v) is rejected.
    (check-rejected
     '((: bad (→ (View (Box i32)) (View (Box i32))))
       (define (bad v) (view (v) v)))
     #rx"view: result type cannot contain View")
    ;; Returning a View out of a mixed (view (m) ...) is rejected.
    (check-rejected
     '((: bad (→ (⊕ (Box i32) (View (Box i32))) (View (Box i32))))
       (define (bad m)
         (let ([leaked (view (m)
                         (match m
                           [(variant 0 b) b]
                           [(variant 1 vb) vb]))])
           (match m
             [(variant 0 b) (let*-values ([(eb _) (take b)]) (debox eb) leaked)]
             [(variant 1 _vb) leaked]))))
     #rx"view: result type cannot contain View")
    ;; Mixed sum remains linear after exiting view: dropping it is rejected.
    (check-rejected
     '((: bad (→ (⊕ (Box i32) (View (Box i32))) i32))
       (define (bad m)
         (view (m)
           (match m
             [(variant 0 b) (box-ref b)]
             [(variant 1 vb) (box-ref vb)]))))
     #rx"unused linear binding: m"))

  (test-case "Rejects accessing frozen outer binding identity inside view (macro hygiene)"
    ;; Hygienic macro trying to take x inside (view (x) ...)
    (check-rejected
     '((define-syntax-rule (steal b)
         (let*-values ([(eb v) (take b)]) (debox eb) v))
       (: bad (→ (Box i32) i32))
       (define (bad x)
         (let ([r (view (x) (steal x))])
           (let*-values ([(eb v) (take x)]) (debox eb) (i32+ r v)))))
     #rx"take argument 1: expected")
    ;; Direct outer binding identity retained inside expanded (view ([x.1 x]) ...)
    (check-exn
     (λ (e) (and (exn:fail:syntax? e)
                 (regexp-match? #rx"cannot access frozen binding inside view" (exn-message e))))
     (λ ()
       (check-module
        (parse-module
         (map (λ (f) (datum->syntax #f f))
              '((: bad (→ (Box i32) i32))
                (define (bad x)
                  (let-values ([(r) (view ([x.1 x])
                                      (let-values ([(eb v) (take x)])
                                        (let-values ([(_) (debox eb)]) v)))])
                    (let-values ([(eb v) (take x)])
                      (let-values ([(_) (debox eb)]) (i32+ r v))))))))))))

  (test-case "Rejects box-ref on owned Box, EBox, and (View (EBox U))"
    (check-rejected
     '((: bad (→ (Box i32) i32))
       (define (bad b) (box-ref b)))
     #rx"box-ref argument 1: expected")
    (check-rejected
     '((: bad (→ (Empty-Boxof i32) i32))
       (define (bad eb) (let* ([_ (box-ref eb)]) (debox eb) 0)))
     #rx"box-ref argument 1: expected")
    (check-rejected
     '((: bad (→ (View (Empty-Boxof i32)) i32))
       (define (bad veb) (box-ref veb)))
     #rx"cannot dereference View of Empty-Boxof"))

  (test-case "Rejects using abstract (View a) (a : Word) as owned a"
    (check-rejected
     '((: bad (∀ ([a : Word]) (→ (View a) a)))
       (define (bad x) x))
     #rx"bad return: expected a, got \\(View a\\)"))

  (test-case "Rejects reusing an unrelated Box that was consumed inside view"
    (check-rejected
     '((: bad (→ i32))
       (define (bad)
         (let* ([kept (put (ann (ebox) (Empty-Boxof i32)) 1)]
                [gone (put (ann (ebox) (Empty-Boxof i32)) 2)]
                [r (view (kept)
                     (let*-values ([(eb v) (take gone)])
                       (debox eb)
                       (i32+ (box-ref kept) v)))])
           (let*-values ([(eb1 v1) (take kept)]
                         [(eb2 v2) (take gone)])
             (debox eb1)
             (debox eb2)
             (i32+ r (i32+ v1 v2))))))
     #rx"linear binding already consumed: gone"))

  (test-case "Host API rejects functions taking or returning View"
    (define checked
      (compile-datums-checked
       (append list-defs
               '((: take-view (→ (View (Box i32)) i32))
                 (define (take-view v) (box-ref v))
                 (: ret-view (→ (View (Box i32)) (View (Box i32))))
                 (define (ret-view v) v)
                 (: ok (→ i32))
                 (define (ok) 1)))))
    (check-exn exn:fail:contract? (λ () (eval-pre-racket-export checked 'take-view '(0))))
    (check-exn exn:fail:contract? (λ () (eval-pre-racket-export checked 'ret-view '(0))))
    (check-exn exn:fail:contract? (λ () (eval-pre-racket-export checked 'sum-list '(0))))
    (check-exn exn:fail:contract? (λ () (eval-pre-racket-export checked 'get-tail '(0))))
    ;; Only scalar export `ok` appears in eval-pre-racket-exports and Wasm exports.
    (check-equal? (eval-pre-racket-exports checked) `(("ok" . ,(eval-ok '(1)))))
    (check-equal? (wasm-module-exports (lower-to-wasm checked))
                  (list (wasm-export "ok" 'func '$ok))))
  (test-case "Parameter-changing recursive struct terminates in contains-view? and still rejects hidden View args"
    ;; Positive regression: non-regular recursive struct with no View compiles and runs cleanly.
    (define checked
      (compile-datums-checked
       '((struct ([a : Word]) nest ([next : (Box (Nest (Box a)))]) #:type-name Nest)
         (: probe (-> i32))
         (define (probe) 42))))
    (check-equal? (eval-pre-racket-export checked 'probe) (eval-ok '(42)))
    (check-true (wasm-module? (lower-to-wasm checked)))
    ;; Negative: a View hidden inside a type argument to Nest (Word or Type kind) is rejected.
    (check-rejected
     '((struct ([a : Word]) nest ([next : (Box (Nest (Box a)))]) #:type-name Nest)
       (: bad (-> (Box (Nest (View (Box i32)))) i32))
       (define (bad b)
         (let*-values ([(eb _) (take b)])
           (debox eb)
           0)))
     #rx"Nest requires a Word type argument")
    ;; Direct predicate check: contains-view? terminates on non-regular Nest(a)
    ;; and still detects a View hidden in an explicit type argument.
    (let ([nest-head (nominal 'Nest '((a : Word)) #f 'struct #f)])
      (set-nominal-fields! nest-head `((Box (,nest-head (Box a)))))
      (check-false (contains-view? `(,nest-head i32)))
      (check-true (contains-view? `(,nest-head (Box (View (Box i32))))))
      (check-true (contains-view? `(,nest-head (,nest-head (View (Box i32))))))))

  (test-case "Unification normalizes (View a) after a is solved to a Copy type"
    (define checked-copy
      (compile-datums-checked
       '((: pair-with-view (All ([a : Word]) (-> a (View a) (Values a (View a)))))
         (define (pair-with-view x y) (values x y))
         (: probe (-> (Values i32 i32)))
         (define (probe) (pair-with-view 12 30)))))
    (check-equal? (eval-pre-racket-export checked-copy 'probe) (eval-ok '(12 30)))
    (check-true (wasm-module? (lower-to-wasm checked-copy)))
    ;; Also works when a is solved to a non-Copy type (Box i32) inside view.
    (define checked-box
      (compile-datums-checked
       '((: pair-with-view (All ([a : Word]) (-> a (View a) (Values a (View a)))))
         (define (pair-with-view x y) (values x y))
         (: probe (-> i32))
         (define (probe)
           (let* ([b1 (put (ann (ebox) (Empty-Boxof i32)) 12)]
                  [b2 (put (ann (ebox) (Empty-Boxof i32)) 30)]
                  [s (view (b2)
                       (let*-values ([(b1* vb2) (pair-with-view b1 b2)]
                                     [(eb1 v1) (take b1*)])
                         (debox eb1)
                         (i32+ v1 (box-ref vb2))))])
             (let*-values ([(eb2 v2) (take b2)])
               (debox eb2)
               (i32+ s v2)))))))
    (check-equal? (eval-pre-racket-export checked-box 'probe) (eval-ok '(72)))
    (check-true (wasm-module? (lower-to-wasm checked-box))))
  (test-case "contains-view? visits each nominal field template once on a depth-26 diamond boxed struct DAG"
    (define depth 26)
    (define dag-decls
      (append
       (for/list ([i (in-range depth)])
         (define ctor (string->symbol (format "s~a" i)))
         (define tname (string->symbol (format "T~a" i)))
         (define next-t (string->symbol (format "T~a" (add1 i))))
         `(struct ,ctor ([x : (Box ,next-t)] [y : (Box ,next-t)]) #:type-name ,tname))
       `((struct last ([x : i32]) #:type-name ,(string->symbol (format "T~a" depth)))
         (: probe (-> i32))
         (define (probe) 42))))
    (define checked (compile-datums-checked dag-decls))
    (check-equal? (eval-pre-racket-export checked 'probe) (eval-ok '(42)))
    (check-true (wasm-module? (lower-to-wasm checked))))

  ;; --- Struct View field projection (<ctor>-<field>-ref) ---

  (test-case "Struct <ctor>-<field>-ref: Copy fields (1-slot, niche sum, multi-slot nested, 0-slot ZST) + WAT checks"
    (define forms
      '((struct unit () #:type-name Unit)
        (struct point ([x : i32] [y : i32]) #:type-name Point)
        (struct rec ([a : i32] [s : (⊕ 0 i32)] [pt : Point] [u : Unit] [tail : i32]) #:type-name Rec)
        (struct zwrap ([u : Unit]) #:type-name ZWrap)

        (: read-pt-only (→ (View (Box Rec)) i32))
        (define (read-pt-only r)
          (match-define (point px py) (rec-pt-ref r))
          (i32+ px py))

        (: read-zst-field (→ (View (Box Rec)) i32))
        (define (read-zst-field r)
          (match-define (unit) (rec-u-ref r))
          99)

        (: read-zst-struct (→ (View (Box ZWrap)) i32))
        (define (read-zst-struct z)
          (match-define (unit) (zwrap-u-ref z))
          77)

        (: probe (→ (Values i32 i32 i32 i32 i32 i32)))
        (define (probe)
          (define r : (Empty-Boxof Rec) (ebox))
          (rec-put! r 10 (variant 1 20) (point 30 40) (unit) 50)
          (define-values (va vs vpt vu vtail)
            (view (r)
              (define a (rec-a-ref r))
              (define s (match+ (rec-s-ref r) [n n]))
              (define pt (read-pt-only r))
              (define u (read-zst-field r))
              (define t (rec-tail-ref r))
              (values a s pt u t)))
          (define-values (_a _s _pt _u _tail) (rec-take! r))
          (debox! r)
          (define z : (Empty-Boxof ZWrap) (ebox))
          (zwrap-put! z (unit))
          (define vz (view (z) (read-zst-struct z)))
          (define _zu (zwrap-take! z))
          (debox! z)
          (values va vs vpt vu vtail vz))))
    (check-path-a-and-c! forms `(("probe" . ,(eval-ok '(10 20 70 99 50 77)))))

    ;; Inspect lowered WAT for targeted field loads and zero stores / zero ZST loads.
    (define stxs (map (λ (f) (datum->syntax #f f)) forms))
    (for ([opt? (in-list '(#f #t))])
      (define wm (compile-pre-racket-wasm stxs #:opt? opt?))
      (define (find-fn sym)
        (for/first ([f (in-list (wasm-module-functions wm))]
                    #:when (eq? (wasm-func-id f) sym))
          f))
      ;; read-pt-only: pt is at byte offsets 8 and 12 (a=0, s=4, pt=8,12, u=ZST, tail=16).
      ;; Must emit only offset=8 and offset=12 loads, no sibling loads, and zero stores.
      (define read-pt-body (wasm-func-body (find-fn '$read-pt-only)))
      (define pt-loads (filter (λ (i) (and (pair? i) (eq? (car i) 'i32.load))) read-pt-body))
      (define pt-stores (filter (λ (i) (and (pair? i) (eq? (car i) 'i32.store))) read-pt-body))
      (check-equal? pt-loads '((i32.load offset=8) (i32.load offset=12)))
      (check-equal? pt-stores '())
      ;; read-zst-field & read-zst-struct: 0-slot fields emit zero loads and zero stores.
      (for ([fn-sym (in-list '($read-zst-field $read-zst-struct))])
        (define body (wasm-func-body (find-fn fn-sym)))
        (check-equal? (filter (λ (i) (and (pair? i) (memq (car i) '(i32.load i32.store)))) body)
                      '()))))

  (test-case "Struct <ctor>-<field>-ref: linear fields, chained borrow, subview helper, polymorphism, and inst-at"
    (define forms
      '((struct ([a : Word] [b : Word]) pair ([first : a] [second : b]) #:type-name Pair)

        (: get-second-view (→ (View (Box (Pair i32 (Box i32)))) (View (Box i32))))
        (define (get-second-view p)
          (pair-second-ref p))

        (: read-copy-first (∀ ([a : Copy] [b : Word]) (→ (View (Box (Pair a b))) a)))
        (define (read-copy-first p)
          (pair-first-ref p))

        (: read-linear-second-via-box (→ (View (Box (Pair i32 (Box i32)))) i32))
        (define (read-linear-second-via-box p)
          (box-ref (get-second-view p)))

        (: unbox-i32 (→ (Box i32) i32))
        (define (unbox-i32 b)
          (define n (take! b))
          (debox! b)
          n)

        (: probe (→ (Values i32 i32 i32 i32 i32)))
        (define (probe)
          ;; Monomorphic linear second field + chained view + subview helper + inst-at.
          (define p : (Empty-Boxof (Pair i32 (Box i32))) (ebox))
          (pair-put! p 11 (put (ebox) 22))
          (define-values (r1 r2 r3 r4)
            (view (p)
              (values
               (pair-first-ref p)
               (box-ref (pair-second-ref p))
               (read-linear-second-via-box p)
               (i32+ (read-copy-first p)
                     (box-ref ((inst-at (inst-at pair-second-ref 0 i32) 0 (Box i32)) p))))))
          (define-values (a b) (pair-take! p))
          (debox! p)
          ;; Same polymorphic Pair instantiated with two Copy fields.
          (define q : (Empty-Boxof (Pair i32 i32)) (ebox))
          (pair-put! q 3 4)
          (define r5
            (view (q)
              (i32+ ((inst-at (inst-at pair-first-ref 0 i32) 0 i32) q)
                    (pair-second-ref q))))
          (define-values (qx qy) (pair-take! q))
          (debox! q)
          (values r1 r2 r3 r4 (i32+ (i32+ r5 (i32+ a (unbox-i32 b))) (i32+ qx qy))))))
    ;; r1=11, r2=22, r3=22, r4=11+22=33, r5=7, a=11, b=22, qx=3, qy=4 -> 7+11+22+3+4 = 47
    (check-path-a-and-c! forms `(("probe" . ,(eval-ok '(11 22 22 33 47))))))

  (test-case "Struct <ctor>-<field>-ref: static rejections (kernel tier, unborrowed Box/EBox, escaping View)"
    ;; 1. Rejected in pre-racket/kernel.
    (check-rejected
     '((struct point ([x : i32] [y : i32]) #:type-name Point)
       (: bad (→ (View (Box Point)) i32))
       (define (bad p) (point-x-ref p)))
     #rx"not available in pre-racket/kernel"
     #:tier 'kernel)
    ;; 2. Rejected on unborrowed (Box S).
    (check-rejected
     '((struct point ([x : i32] [y : i32]) #:type-name Point)
       (: bad (→ (Box Point) i32))
       (define (bad p)
         (define x (point-x-ref p))
         (define-values (_a _b) (point-take! p))
         (debox! p)
         x))
     #rx"point-x-ref argument 1: expected")
    ;; 3. Rejected on (EBox S) and (View (EBox S)).
    (check-rejected
     '((struct point ([x : i32] [y : i32]) #:type-name Point)
       (: bad (→ (Empty-Boxof Point) i32))
       (define (bad eb)
         (define x (point-x-ref eb))
         (debox! eb)
         x))
     #rx"point-x-ref argument 1: expected")
    (check-rejected
     '((struct point ([x : i32] [y : i32]) #:type-name Point)
       (: bad (→ (View (Empty-Boxof Point)) i32))
       (define (bad veb) (point-x-ref veb)))
     #rx"point-x-ref argument 1: expected")
    ;; 4. Rejects escaping a linear field's (View ...) out of (view (p) ...).
    (check-rejected
     '((struct ([a : Word] [b : Word]) pair ([first : a] [second : b]) #:type-name Pair)
       (: bad (→ (Box (Pair i32 (Box i32))) (View (Box i32))))
       (define (bad p)
         (define leaked (view (p) (pair-second-ref p)))
         (define-values (_a b) (pair-take! p))
         (define _v (take! b))
         (debox! b)
         (debox! p)
         leaked))
     #rx"view: result type cannot contain View")))
