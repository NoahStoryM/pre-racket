#lang racket/base

(require rackunit
         racket/port
         "../main.rkt"
         "../private/ast.rkt"
         "../private/check.rkt"
         "../private/eval.rkt"
         "../private/lower.rkt"
         "../private/refine.rkt"
         "../private/types.rkt"
         "support.rkt")

(define (check-rejects forms rx)
  (check-exn (λ (e) (and (exn:fail:syntax? e) (regexp-match? rx (exn-message e))))
             (λ () (compile-datums-checked forms))))

(module+ test
  ;; =========================================================================
  ;; Category 1: Mixed-Sort Solver Soundness ('s32 vs 'nat)
  ;; =========================================================================
  (test-case "mixed-sort solver: Nat is unbounded above, s32 is bounded [S32-MIN, S32-MAX]"
    (define n (rigid 'n 'Nat))
    (define k (gensym 'k)) ; default sort is 's32
    (define gamma-n (list (pred-cmp '>= (lin-var n) (lin-const 0))))
    ;; Must NOT prove n <= S32-MAX from n : Nat alone!
    (check-not-equal? (refine-prove gamma-n (pred-cmp '<= (lin-var n) (lin-const S32-MAX)))
                      'proved)
    ;; Must NOT prove n = 2147483648 |- #f for Nat n!
    (define gamma-big (cons (pred-eq (lin-var n) (lin-const (+ S32-MAX 1))) gamma-n))
    (check-not-equal? (refine-prove gamma-big pred-false)
                      'proved)
    ;; Explicit runtime equality s32(k) = n DOES establish n <= S32-MAX!
    (define gamma-eq (cons (pred-eq (lin-var k) (lin-var n)) gamma-n))
    (check-equal? (refine-prove gamma-eq (pred-cmp '<= (lin-var n) (lin-const S32-MAX)))
                  'proved)
    ;; And n >= 0 IS proved for Nat n even without explicit assumption in gamma
    (check-equal? (refine-prove '() (pred-cmp '>= (lin-var n) (lin-const 0)))
                  'proved)
    ;; Unresolved Nat inference variables (nat-unknown) must also have the unbounded Nat domain!
    (define nu (nat-unknown))
    (define gamma-nu (list (pred-cmp '>= (lin-var nu) (lin-const 0))))
    (check-equal? (refine-prove gamma-nu (pred-cmp '<= (lin-var nu) (lin-const S32-MAX)))
                  'refuted)
    (check-equal? (refine-prove (cons (pred-eq (lin-var nu) (lin-const (+ S32-MAX 1))) gamma-nu)
                                pred-false)
                  'refuted)
    ;; End-to-end: refinement proof on arg 1 before arg 2 resolves inferred Nat must NOT assume n <= S32-MAX
    (check-rejects '((: need-small-nat (∀ ([n : Nat])
                                          (→ (Refine [x : i32] (<= n 2147483647))
                                             (Vectorof i32 n 0)
                                             (Vectorof i32 n 0))))
                     (define (need-small-nat x v) v)
                     (: caller (→ Void))
                     (define (caller)
                       (let* ([v0 (ann (empty-vector) (Empty-Vectorof i32 1))]
                              [v1 (vector-push v0 0 7)]
                              [v2 (need-small-nat 0 v1)])
                         (let*-values ([(v0b _) (vector-pop v2 1)])
                           (drop-empty-vector v0b)))))
                   #rx"refinement|Refine"))

  (test-case "Nat index grammar rejects subtraction and negative literals"
    (check-rejects '((: f (∀ ([n : Nat]) (→ (Vectorof i32 (- n 1) 0) (Vectorof i32 (- n 1) 0))))
                     (define (f v) v))
                   #rx"Nat index")
    (check-rejects '((: f (→ (Vectorof i32 -1 0) (Vectorof i32 -1 0)))
                     (define (f v) v))
                   #rx"Nat index"))

  (test-case "Nat and Type/Word/Copy sorts are strictly distinct"
    (check-rejects '((: id-nat (∀ ([n : Nat]) (→ (Vectorof i32 n 0) (Vectorof i32 n 0))))
                     (define (id-nat v) v)
                     (: bad (→ (Vectorof i32 2 0) (Vectorof i32 2 0)))
                     (define (bad v) ((inst-at id-nat 0 i32) v)))
                   #rx"Nat index")
    (check-rejects '((: id-word (∀ ([t : Word]) (→ t t)))
                     (define (id-word x) x)
                     (: bad (∀ ([n : Nat]) (→ i32 i32)))
                     (define (bad x) ((inst-at id-word 0 n) x)))
                   #rx"cannot be instantiated with Nat index"))

  ;; =========================================================================
  ;; Category 2: Parametric Helpers, Aliases, & Local Branch Index Equality
  ;; =========================================================================
  (test-case "parametric vector helpers, define-type with Nat, and local branch equality"
    (define prog
      '((define-type (Buf [n : Nat]) (Vectorof i32 n 0))
        (: push-two (∀ ([f : Nat] [e : Nat])
                       (→ (Vectorof i32 f (+ e 2))
                          (Refine [k : i32] (and (= k f) (< k 2147483647)))
                          i32 i32
                          (Vectorof i32 (+ f 2) e))))
        (define (push-two v k a b)
          (let ([v1 (vector-push v k a)])
            (vector-push v1 (i32+ k 1) b)))
        ;; Branch-narrowed Vectorof return: n = 2 proved locally in then-branch
        (: expect-two (∀ ([n : Nat])
                         (→ (Buf n) (Refine [k : i32] (= k n))
                            (⊕ (Buf 2) (Buf n)))))
        (define (expect-two v k)
          (if (i32= k 2)
              (values-at 0 v)
              (values-at 1 v)))
        (: run (→ i32))
        (define (run)
          (let* ([v0 (ann (empty-vector) (Empty-Vectorof i32 2))]
                 [v2 (push-two v0 0 10 20)]
                 [res (expect-two v2 2)])
            (match/values-at res
              [(0 v)
               (let ([sum (view (v) (i32+ (vector-ref v 0) (vector-ref v 1)))])
                 (let*-values ([(v1 x1) (vector-pop v 2)]
                               [(v0b x0) (vector-pop v1 1)])
                   (drop-empty-vector v0b)
                   (i32+ sum (i32+ x0 x1))))]
              [(1 v)
               (let*-values ([(v1 _x1) (vector-pop v 2)]
                             [(v0b _x0) (vector-pop v1 1)])
                 (drop-empty-vector v0b)
                 0)])))))
    (define checked (compile-datums-checked prog))
    (check-equal? (eval-pre-racket-export checked 'run) (eval-ok '(60))))

  (test-case "local branch entailment does not leak to sibling branch"
    (check-rejects '((: bad (∀ ([n : Nat])
                               (→ (Vectorof i32 n 0) (Refine [k : i32] (= k n))
                                  (Vectorof i32 2 0))))
                     (define (bad v k)
                       (if (i32= k 2)
                           v
                           v)))
                   #rx"Nat index mismatch"))

  (test-case "static bounds and witness rejections for all vector primitives"
    ;; push on full vector (empty = 0)
    (check-rejects '((: bad (→ (Vectorof i32 1 0) (Vectorof i32 2 0)))
                     (define (bad v) (vector-push v 1 99)))
                   #rx"remaining capacity")
    ;; pop on empty vector (filled = 0)
    (check-rejects '((: bad (→ (Vectorof i32 0 2) (⊗ (Vectorof i32 0 2) i32)))
                     (define (bad v) (vector-pop v 0)))
                   #rx"non-empty")
    ;; wrong cursor witness on push (k != f)
    (check-rejects '((: bad (→ (Vectorof i32 0 2) (Vectorof i32 1 1)))
                     (define (bad v) (vector-push v 1 42)))
                   #rx"refinement failed")
    ;; wrong cursor witness on pop (k != f)
    (check-rejects '((: bad (→ (Vectorof i32 2 0) (⊗ (Vectorof i32 1 1) i32)))
                     (define (bad v) (vector-pop v 1)))
                   #rx"refinement failed")
    ;; out-of-bounds index on vector-ref (i = f)
    (check-rejects '((: bad (→ (View (Vectorof i32 2 0)) i32))
                     (define (bad v) (vector-ref v 2)))
                   #rx"refinement failed")
    ;; negative index on vector-swap (i = -1)
    (check-rejects '((: bad (→ (Vectorof i32 2 0) (⊗ (Vectorof i32 2 0) i32)))
                     (define (bad v) (vector-swap v -1 7)))
                   #rx"refinement failed")
    ;; drop-empty-vector on non-empty vector
    (check-rejects '((: bad (→ (Vectorof i32 1 1) Void))
                     (define (bad v) (drop-empty-vector v)))
                   #rx"Nat index mismatch"))

  ;; =========================================================================
  ;; Category 3: Capacity Limits, ZST, Linear Elements, Views, & Kernel Tier
  ;; =========================================================================
  (test-case "static capacity boundaries: stride 4 (16383 ok, 16384 err) and ZST (S32-MAX ok, +1 err)"
    ;; stride 4 at exact limit 16383 * 4 = 65532
    (define ok-max
      (compile-datums-checked '((: f (→ i32))
                                (define (f)
                                  (let ([v (ann (empty-vector) (Empty-Vectorof i32 16383))])
                                    (begin (drop-empty-vector v) 1))))))
    (check-equal? (eval-pre-racket-export ok-max 'f) (eval-ok '(1)))
    ;; stride 4 over limit 16384 * 4 = 65536 > 65532
    (check-rejects '((: f (→ i32))
                     (define (f)
                       (let ([v (ann (empty-vector) (Empty-Vectorof i32 16384))])
                         (begin (drop-empty-vector v) 1))))
                   #rx"exceeds maximum 65532 bytes")
    ;; ZST at exact S32-MAX = 2147483647 (sparse Path A, 0-alloc Path C)
    (define ok-zst
      (compile-datums-checked '((: f (→ i32))
                                (define (f)
                                  (let* ([v0 (ann (empty-vector) (Empty-Vectorof Void 2147483647))]
                                         [v1 (vector-push v0 0)]
                                         [v2 (vector-pop v1 1)])
                                    (begin (drop-empty-vector v2) 7))))))
    (check-equal? (eval-pre-racket-export ok-zst 'f) (eval-ok '(7)))
    ;; ZST over S32-MAX = 2147483648
    (check-rejects '((: f (→ i32))
                     (define (f)
                       (let ([v (ann (empty-vector) (Empty-Vectorof Void 2147483648))])
                         (begin (drop-empty-vector v) 1))))
                   #rx"exceeds maximum signed 32-bit cursor limit")
    ;; Non-constant capacity at empty-vector rejected
    (check-rejects '((: f (∀ ([n : Nat]) (→ (Empty-Vectorof i32 n))))
                     (define (f) (empty-vector)))
                   #rx"compile-time non-negative integer constant"))

  (test-case "cap=0, linear Box elements, View projection, multi-slot elements, and kernel tier"
    (define prog
      '((struct pair ([x : i32] [y : i32]) #:type-name Pair)
        (: run (→ i32))
        (define (run)
          ;; cap = 0
          (let ([vz (ann (empty-vector) (Empty-Vectorof i32 0))])
            (drop-empty-vector vz))
          ;; Linear (Box i32) elements with view + vector-ref + box-ref + swap + pop
          (let* ([b0 (put (ebox) 10)]
                 [b1 (put (ebox) 20)]
                 [v0 (ann (empty-vector) (Empty-Vectorof (Box i32) 2))]
                 [v1 (vector-push v0 0 b0)]
                 [v2 (vector-push v1 1 b1)]
                 [r0 (view (v2) (i32+ (box-ref (vector-ref v2 0))
                                      (box-ref (vector-ref v2 1))))]
                 [b2 (put (ebox) 100)])
            (let*-values ([(v2s old0) (vector-swap v2 0 b2)]
                          [(eb-old x-old) (take old0)]
                          [(v1p p1) (vector-pop v2s 2)]
                          [(eb1 x1) (take p1)]
                          [(v0p p0) (vector-pop v1p 1)]
                          [(eb0 x0) (take p0)])
              (debox eb-old)
              (debox eb1)
              (debox eb0)
              (drop-empty-vector v0p)
              ;; Multi-slot struct Pair elements
              (let* ([pv0 (ann (empty-vector) (Empty-Vectorof Pair 1))]
                     [pv1 (vector-push pv0 0 (pair 3 4))]
                     [ps (view (pv1)
                           (match/values (vector-ref pv1 0)
                             [((pair px py)) (i32+ px py)]))])
                (let*-values ([(pv0b p) (vector-pop pv1 1)])
                  (drop-empty-vector pv0b)
                  (match/values p
                    [((pair qx qy))
                     (i32+ r0 (i32+ x-old (i32+ x1 (i32+ x0 (i32+ ps (i32+ qx qy))))))]))))))))
    (define checked (compile-datums-checked prog))
    ;; r0=30, x-old=10, x1=20, x0=100, ps=7, qx=3, qy=4 => 174
    (check-equal? (eval-pre-racket-export checked 'run) (eval-ok '(174)))
    ;; Kernel tier has all 6 vector primitives
    (define kforms
      (map (λ (f) (datum->syntax #f f))
           '((: run (→ i32))
             (define (run)
               (let-values ([(v0) (ann (empty-vector) (Empty-Vectorof i32 1))])
                 (let-values ([(v1) (vector-push v0 0 55)])
                   (let-values ([(r) (view (v1) (vector-ref v1 0))])
                     (let-values ([(v1s old) (vector-swap v1 0 77)])
                       (let-values ([(v0b x) (vector-pop v1s 1)])
                         (let-values ([() (drop-empty-vector v0b)])
                           (i32+ r (i32+ old x))))))))))))
    (define kprog (compile-pre-racket-checked kforms #:tier 'kernel))
    (check-equal? (eval-pre-racket-export kprog 'run) (eval-ok '(187))))

  (test-case "ownership, view escape, and host export boundary rejections"
    ;; View escape from vector-ref on (Vectorof (Box i32) ...)
    (check-rejects '((: bad (→ (Vectorof (Box i32) 1 0) (⊗ (Vectorof (Box i32) 1 0) (View (Box i32)))))
                     (define (bad v)
                       (let ([r (view (v) (vector-ref v 0))])
                         (values v r))))
                   #rx"result type cannot contain View")
    ;; vector-ref requires View
    (check-rejects '((: bad (→ (Vectorof i32 1 0) i32))
                     (define (bad v) (vector-ref v 0)))
                   #rx"expected \\(View \\(Vectorof")
    ;; Unused linear vector
    (check-rejects '((: bad (→ i32))
                     (define (bad)
                       (let ([v (ann (empty-vector) (Empty-Vectorof i32 2))])
                         0)))
                   #rx"unused linear binding")
    ;; Cannot store View inside Vectorof
    (check-rejects '((: bad (→ (Vectorof (View (Box i32)) 0 1) Void))
                     (define (bad v) (drop-empty-vector v)))
                   #rx"cannot contain View")
    ;; Vectorof is not a scalar host export
    (check-false (scalar-export-scheme? (normalize-scheme #'(→ (Vectorof i32 1 0) i32)))))

  ;; =========================================================================
  ;; Category 4: Path A Dynamic Oracle Negative Tests (Retired Handle & Expired Borrow)
  ;; =========================================================================
  (test-case "Path A oracle traps on retired vector handle, vector leak, and expired projected borrow"
    (define scheme0 (normalize-scheme #'(→ i32)))
    (define empty-vec-ty `(Vectorof i32 ,(lin-const 0) ,(lin-const 2)))
    (define empty-box-vec-ty `(Vectorof (Box i32) ,(lin-const 0) ,(lin-const 1)))

    ;; 1. Vector leak (not freed with drop-empty-vector)
    (let* ([v (binding 'v #f)]
           [mk (expression '(call empty-vector ()) #f)]
           [body (expression `(let-values (,v) ,mk ,(expression '(const 0) #f)) #f)]
           [results (hasheq mk (list empty-vec-ty))]
           [mod (checked-module (list (definition 'leak '() scheme0 body #f))
                                (hasheq) results (hasheq) (hasheq) (hasheq))])
      (check-equal? (eval-pre-racket-export mod 'leak) (eval-trap 'leak)))

    ;; 2. Retired owner handle reused after vector-push
    (let* ([v0 (binding 'v0 #f)]
           [v1 (binding 'v1 #f)]
           [mk (expression '(call empty-vector ()) #f)]
           [push1 (expression `(call vector-push (,(expression `(var ,v0) #f)
                                                  ,(expression '(const 0) #f)
                                                  ,(expression '(const 11) #f))) #f)]
           ;; Illegally reuse retired v0!
           [reuse (expression `(call drop-empty-vector (,(expression `(var ,v0) #f))) #f)]
           [body (expression `(let-values (,v0) ,mk
                                ,(expression `(let-values (,v1) ,push1
                                                ,(expression `(let-values () ,reuse
                                                                ,(expression '(const 0) #f)) #f)) #f)) #f)]
           [results (hasheq mk (list empty-vec-ty))]
           [mod (checked-module (list (definition 'retired '() scheme0 body #f))
                                (hasheq) results (hasheq) (hasheq) (hasheq))])
      (check-equal? (eval-pre-racket-export mod 'retired) (eval-trap 'ownership)))

    ;; 3. Expired projected (View (Box i32)) from vector-ref used after view exits
    (let* ([b (binding 'b #f)]
           [v0 (binding 'v0 #f)]
           [v1 (binding 'v1 #f)]
           [vv (binding 'vv #f)]
           [escaped (binding 'escaped #f)]
           [mk-eb (expression '(call ebox ()) #f)]
           [mk-b (expression `(call put (,mk-eb ,(expression '(const 42) #f))) #f)]
           [mk-v (expression '(call empty-vector ()) #f)]
           [push-b (expression `(call vector-push (,(expression `(var ,v0) #f)
                                                   ,(expression '(const 0) #f)
                                                   ,(expression `(var ,b) #f))) #f)]
           [ref-inside (expression `(view ((,vv . ,v1))
                                          ,(expression `(call vector-ref (,(expression `(var ,vv) #f)
                                                                          ,(expression '(const 0) #f))) #f)) #f)]
           [use-after (expression `(call box-ref (,(expression `(var ,escaped) #f))) #f)]
           [body (expression `(let-values (,b) ,mk-b
                                ,(expression `(let-values (,v0) ,mk-v
                                                ,(expression `(let-values (,v1) ,push-b
                                                                ,(expression `(let-values (,escaped) ,ref-inside
                                                                                ,use-after) #f)) #f)) #f)) #f)]
           [results (hasheq mk-v (list empty-box-vec-ty))]
           [mod (checked-module (list (definition 'expired-borrow '() scheme0 body #f))
                                (hasheq) results (hasheq) (hasheq) (hasheq))])
      (check-equal? (eval-pre-racket-export mod 'expired-borrow) (eval-trap 'ownership))))

  ;; =========================================================================
  ;; Category 5: Sort-Directed inst-at Parsing & Hygienic Macro Nat Forwarding
  ;; =========================================================================
  (test-case "inst-at parses arguments according to the selected binder's sort"
    ;; 1. Nat binder accepts plain integer literal in pre-racket/kernel (not treated as finite type)
    (define kernel-nat-ok
      (parameterize ([current-pre-racket-tier 'kernel])
        (compile-datums-checked
         '((: witness (∀ ([n : Nat]) (→ i32)))
           (define (witness) 42)
           (: run (→ i32))
           (define (run) ((inst-at witness 0 2)))))))
    (check-equal? (eval-pre-racket-export kernel-nat-ok 'run) (eval-ok '(42)))
    ;; 2. Nat binder accepts large integer literal (> 2^32) in pre-racket
    (define big-nat-ok
      (compile-datums-checked
       '((: witness (∀ ([n : Nat]) (→ i32)))
         (define (witness) 42)
         (: run (→ i32))
         (define (run) ((inst-at witness 0 4294967297))))))
    (check-equal? (eval-pre-racket-export big-nat-ok 'run) (eval-ok '(42)))
    ;; 3. Nat binder rejects value types like Void or (⊕ 1 1)
    (check-rejects '((: witness (∀ ([n : Nat]) (→ i32)))
                     (define (witness) 42)
                     (: run (→ i32))
                     (define (run) ((inst-at witness 0 Void))))
                   #rx"Nat")
    (check-rejects '((: witness (∀ ([n : Nat]) (→ i32)))
                     (define (witness) 42)
                     (: run (→ i32))
                     (define (run) ((inst-at witness 0 (⊕ 1 1)))))
                   #rx"Nat")
    ;; 4. Type binder still rejects Nat expressions (including on box-ref / put)
    (check-rejects '((: id (∀ (t) (→ t t)))
                     (define (id x) x)
                     (: f (∀ ([n : Nat]) (→ i32 i32)))
                     (define (f x) ((inst-at id 0 n) x)))
                   #rx"cannot be instantiated with Nat")
    (check-rejects '((: f (∀ ([n : Nat]) (→ (View (Box i32)) i32)))
                     (define (f b) ((inst-at box-ref 0 n) b)))
                   #rx"cannot be instantiated with Nat"))

  (test-case "macro-forwarded caller Nat references resolve by lexical identity while macro-introduced free Nat stays unbound"
    (define (read-forms src)
      (define in (open-input-string src))
      (port-count-lines! in)
      (port->list (λ (p) (read-syntax 'macro-nat-test in)) in))
    ;; Positive: caller supplies type referencing in-scope Nat n through a macro
    (define forwarded-src
      #<<SOURCE
(define-syntax-rule (as expression type) (ann expression type))
(: witness (∀ ([n : Nat]) (→ (Refine [k : i32] (= k n)) i32)))
(define (witness x) (as x (Refine [v : i32] (= v n))))
(: run (→ i32))
(define (run) ((inst-at witness 0 2) 2))
SOURCE
      )
    (define forwarded-checked (compile-pre-racket-checked (read-forms forwarded-src)))
    (check-equal? (eval-pre-racket-export forwarded-checked 'run) (eval-ok '(2)))
    (check-not-exn (λ () (lower-to-wasm forwarded-checked)))
    ;; Negative: macro template introduces a free n (must NOT capture caller's [n : Nat])
    (define unhygienic-src
      #<<SOURCE
(define-syntax-rule (bad-as expression) (ann expression (Refine [v : i32] (= v n))))
(: witness (∀ ([n : Nat]) (→ (Refine [k : i32] (= k n)) i32)))
(define (witness x) (bad-as x))
SOURCE
      )
    (check-exn (λ (e) (and (exn:fail:syntax? e) (regexp-match? #rx"unbound variable n" (exn-message e))))
               (λ () (compile-pre-racket-checked (read-forms unhygienic-src))))
    ;; Positive: macro introduces a local term binding `n` while forwarding caller's Nat `n` in Refine
    (define shadowed-local-src
      #<<SOURCE
(define-syntax-rule (with-local-n value type)
  (let ([n 7]) (ann value type)))
(: witness (∀ ([n : Nat]) (→ (Refine [k : i32] (= k n)) i32)))
(define (witness x)
  (with-local-n x (Refine [v : i32] (= v n))))
(: probe (→ i32))
(define (probe) ((inst-at witness 0 2) 2))
SOURCE
      )
    (define shadowed-checked (compile-pre-racket-checked (read-forms shadowed-local-src)))
    (check-equal? (eval-pre-racket-export shadowed-checked 'probe) (eval-ok '(2)))
    (check-not-exn (λ () (lower-to-wasm shadowed-checked)))
    ;; Negative: macro-introduced free `n` in inst-at Nat position must stay unbound
    (define inst-free-nat-src
      #<<SOURCE
(: ignore-index (∀ ([k : Nat]) (→ i32)))
(define (ignore-index) 42)
(define-syntax-rule (call-free)
  ((inst-at ignore-index 0 n)))
(: call (∀ ([n : Nat]) (→ i32)))
(define (call) (call-free))
(: probe (→ i32))
(define (probe) ((inst-at call 0 2)))
SOURCE
      )
    (check-exn (λ (e) (and (exn:fail:syntax? e) (regexp-match? #rx"unbound Nat variable n" (exn-message e))))
               (λ () (compile-pre-racket-checked (read-forms inst-free-nat-src))))
    ;; Positive: caller passes Nat index as macro argument to inst-at
    (define inst-arg-nat-src
      #<<SOURCE
(: ignore-index (∀ ([k : Nat]) (→ i32)))
(define (ignore-index) 42)
(define-syntax-rule (call-arg idx)
  ((inst-at ignore-index 0 idx)))
(: call (∀ ([n : Nat]) (→ i32)))
(define (call) (call-arg n))
(: probe (→ i32))
(define (probe) ((inst-at call 0 2)))
SOURCE
      )
    (define inst-arg-checked (compile-pre-racket-checked (read-forms inst-arg-nat-src)))
    (check-equal? (eval-pre-racket-export inst-arg-checked 'probe) (eval-ok '(42)))
    (check-not-exn (λ () (lower-to-wasm inst-arg-checked)))
    ;; Negative: macro-introduced free `n` inside Vectorof index must stay unbound
    (define vec-free-nat-src
      #<<SOURCE
(define-syntax-rule (ann-free-vec v)
  (ann v (Vectorof i32 n 0)))
(: id-vec (∀ ([n : Nat]) (→ (Vectorof i32 n 0) (Vectorof i32 n 0))))
(define (id-vec v) (ann-free-vec v))
SOURCE
      )
    (check-exn (λ (e) (and (exn:fail:syntax? e) (regexp-match? #rx"unbound Nat variable n" (exn-message e))))
               (λ () (compile-pre-racket-checked (read-forms vec-free-nat-src))))
    ;; Positive: caller passes Nat index as macro argument into Vectorof
    (define vec-arg-nat-src
      #<<SOURCE
(define-syntax-rule (ann-arg-vec v idx)
  (ann v (Vectorof i32 idx 0)))
(: id-vec (∀ ([n : Nat]) (→ (Vectorof i32 n 0) (Vectorof i32 n 0))))
(define (id-vec v) (ann-arg-vec v n))
(: probe (→ i32))
(define (probe)
  (let* ([v0 (ann (empty-vector) (Empty-Vectorof i32 1))]
         [v1 (id-vec (vector-push v0 0 19))])
    (let*-values ([(v0b x) (vector-pop v1 1)])
      (drop-empty-vector v0b)
      x)))
SOURCE
      )
    (define vec-arg-checked (compile-pre-racket-checked (read-forms vec-arg-nat-src)))
    (check-equal? (eval-pre-racket-export vec-arg-checked 'probe) (eval-ok '(19)))
    (check-not-exn (λ () (lower-to-wasm vec-arg-checked)))
    ;; Positive: Nat binder does not shadow same-named expression macro
    (define nat-macro-name-src
      #<<SOURCE
(define-syntax-rule (n) 42)
(: call (∀ ([n : Nat]) (→ i32)))
(define (call) (n))
(: probe (→ i32))
(define (probe) ((inst-at call 0 2)))
SOURCE
      )
    (define nat-macro-checked (compile-pre-racket-checked (read-forms nat-macro-name-src)))
    (check-equal? (eval-pre-racket-export nat-macro-checked 'probe) (eval-ok '(42)))
    (check-not-exn (λ () (lower-to-wasm nat-macro-checked)))
    ;; Negative: macro-introduced free `n` in inst-at stays unbound even when `(define-type n i32)` exists
    (define alias-inst-free-src
      #<<SOURCE
(define-type n i32)
(: ignore-index (∀ ([k : Nat]) (→ i32)))
(define (ignore-index) 42)
(define-syntax-rule (call-free) ((inst-at ignore-index 0 n)))
(: call (∀ ([n : Nat]) (→ i32)))
(define (call) (call-free))
(: probe (→ i32))
(define (probe) ((inst-at call 0 2)))
SOURCE
      )
    (check-exn (λ (e) (and (exn:fail:syntax? e) (regexp-match? #rx"unbound Nat variable n" (exn-message e))))
               (λ () (compile-pre-racket-checked (read-forms alias-inst-free-src))))
    ;; Negative: macro-introduced free `n` in Vectorof stays unbound even when `(define-type n i32)` exists
    (define alias-vec-free-src
      #<<SOURCE
(define-type n i32)
(define-syntax-rule (ann-free-vec v) (ann v (Vectorof i32 n 0)))
(: id-vec (∀ ([n : Nat]) (→ (Vectorof i32 n 0) (Vectorof i32 n 0))))
(define (id-vec v) (ann-free-vec v))
SOURCE
      )
    (check-exn (λ (e) (and (exn:fail:syntax? e) (regexp-match? #rx"unbound Nat variable n" (exn-message e))))
               (λ () (compile-pre-racket-checked (read-forms alias-vec-free-src))))
    ;; Positive: `(define-type n i32)` works in value-type position `(ann 7 n)` alongside lexically bound Nat `n`
    (define alias-and-nat-ok-src
      #<<SOURCE
(define-type n i32)
(: ignore-index (∀ ([k : Nat]) (→ i32)))
(define (ignore-index) 42)
(define-syntax-rule (as-n x) (ann x n))
(define-syntax-rule (call-with-idx idx) ((inst-at ignore-index 0 idx)))
(: call (∀ ([n : Nat]) (→ i32)))
(define (call) (i32+ (as-n 7) (call-with-idx n)))
(: probe (→ i32))
(define (probe) ((inst-at call 0 2)))
SOURCE
      )
    (define alias-and-nat-checked (compile-pre-racket-checked (read-forms alias-and-nat-ok-src)))
    (check-equal? (eval-pre-racket-export alias-and-nat-checked 'probe) (eval-ok '(49)))
    (check-not-exn (λ () (lower-to-wasm alias-and-nat-checked)))
    ;; Positive: `+` operator in macro template works when caller has a `[+ : Nat]` binder
    (define plus-binder-ok-src
      #<<SOURCE
(: witness (∀ ([n : Nat]) (→ (Refine [x : i32] (= x n)) i32)))
(define (witness x) x)
(define-syntax-rule (check-next idx x)
  ((inst-at witness 0 (+ idx 1)) x))
(: call (∀ ([+ : Nat]) (→ (Refine [x : i32] (= x (+ + 1))) i32)))
(define (call x) (check-next + x))
(: probe (→ i32))
(define (probe) ((inst-at call 0 2) 3))
SOURCE
      )
    (define plus-binder-checked (compile-pre-racket-checked (read-forms plus-binder-ok-src)))
    (check-equal? (eval-pre-racket-export plus-binder-checked 'probe) (eval-ok '(3)))
    (check-not-exn (λ () (lower-to-wasm plus-binder-checked)))
    ;; Negative: macro-introduced free `+` in operand position stays unbound even with `[+ : Nat]`
    (define plus-binder-free-src
      #<<SOURCE
(: witness (∀ ([n : Nat]) (→ (Refine [x : i32] (= x n)) i32)))
(define (witness x) x)
(define-syntax-rule (check-free-plus x)
  ((inst-at witness 0 (+ + 1)) x))
(: call (∀ ([+ : Nat]) (→ (Refine [x : i32] (= x (+ + 1))) i32)))
(define (call x) (check-free-plus x))
(: probe (→ i32))
(define (probe) ((inst-at call 0 2) 3))
SOURCE
      )
    (check-exn (λ (e) (and (exn:fail:syntax? e) (regexp-match? #rx"unbound Nat variable \\+" (exn-message e))))
               (λ () (compile-pre-racket-checked (read-forms plus-binder-free-src)))))

  ;; =========================================================================
  ;; Category 6: Scoped Nat Inference (No Branch-Local Leak) & Dead Negative Index
  ;; =========================================================================
  (test-case "branch-local Nat evidence cannot leak to outer nat-unknown, while guarded inner inference works"
    ;; Negative 1: outer `seed` before `(if (s32> k 0) ...)` must NOT solve m = n - 1 from then-branch
    (check-rejects '((define-type Positive (Refine [z : i32] (> z 0)))
                     (: seed (All ([m : Nat])
                               (-> (Values (EBox (Vectorof i32 (+ m 1) 0))
                                           (Refine [z : i32] (or (>= m 0) (> z 0)))))))
                     (define (seed) (values (ebox) 0))
                     (: bad (All ([n : Nat]) (-> (Refine [k : i32] (= k n)) Positive)))
                     (define (bad k)
                       (let-values ([(b x) (seed)])
                         (if (s32> k 0)
                             (begin (debox (ann b (EBox (Vectorof i32 n 0)))) 1)
                             (begin (debox b) (ann x Positive)))))
                     (: probe (-> i32))
                     (define (probe) ((inst-at bad 0 0) 0)))
                   #rx"Nat index mismatch|cannot be proved non-negative|refinement failed")
    ;; Negative 2: outer `seed` before literal-false untaken arm + coercion after join must NOT leak
    (check-rejects '((define-type Positive (Refine [z : i32] (> z 0)))
                     (: seed (All ([m : Nat])
                               (-> (Values (EBox (Vectorof i32 (+ m 1) 0))
                                           (Refine [z : i32] (or (>= m 0) (> z 0)))))))
                     (define (seed) (values (ebox) 0))
                     (: bad-dead (All ([n : Nat]) (-> (Refine [k : i32] (= k n)) Positive)))
                     (define (bad-dead k)
                       (let*-values ([(b x) (seed)])
                         (if #f
                             (debox (ann b (EBox (Vectorof i32 n 0))))
                             (debox b))
                         (ann x Positive)))
                     (: probe (-> i32))
                     (define (probe) ((inst-at bad-dead 0 0) 0)))
                   #rx"refinement failed|cannot infer Nat|Nat index mismatch")
    ;; Positive: predecessor inferred wholly inside its guard `(if (s32> k 0) ...)` is valid
    (define inner-ok
      (compile-datums-checked
       '((: seed (All ([m : Nat])
                   (-> (Values (EBox (Vectorof i32 (+ m 1) 0))
                               (Refine [z : i32] (or (>= m 0) (> z 0)))))))
         (define (seed) (values (ebox) 0))
         (: good (All ([n : Nat]) (-> (Refine [k : i32] (= k n)) i32)))
         (define (good k)
           (if (s32> k 0)
               (let*-values ([(b x) (seed)])
                 (debox (ann b (EBox (Vectorof i32 n 0))))
                 (i32+ x 1))
               0))
         (: probe (-> i32))
         (define (probe) (i32+ ((inst-at good 0 2) 2) ((inst-at good 0 0) 0))))))
    (check-equal? (eval-pre-racket-export inner-ok 'probe) (eval-ok '(1)))
    (check-not-exn (λ () (lower-to-wasm inner-ok)))
    ;; Live negative control for constant negative index on vector-ref
    (check-rejects '((: read-bad (-> (View (Vectorof i32 1 0)) i32))
                     (define (read-bad v) (vector-ref v -1)))
                   #rx"refinement failed")))
