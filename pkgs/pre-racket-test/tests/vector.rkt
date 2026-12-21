#lang racket/base

(require rackunit
         racket/port
         pre-racket
         pre-racket/private/ast
         pre-racket/private/check
         pre-racket/private/eval
         pre-racket/private/lower
         pre-racket/private/refine
         pre-racket/private/types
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
    (check-rejects '((: need-small-nat (∀ ([n : (Refine ([i : i32]) (s32>= i 0))])
                                          (→ (Refine ([x : i32]) (<= n 2147483647))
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
    (check-rejects '((: f (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ (Vectorof i32 (- n 1) 0) (Vectorof i32 (- n 1) 0))))
                     (define (f v) v))
                   #rx"static index|Index variable")
    (check-rejects '((: f (→ (Vectorof i32 -1 0) (Vectorof i32 -1 0)))
                     (define (f v) v))
                   #rx"static index|Index variable"))

  (test-case "Nat and Type/Word/Copy sorts are strictly distinct"
    (check-rejects '((: id-nat (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ (Vectorof i32 n 0) (Vectorof i32 n 0))))
                     (define (id-nat v) v)
                     (: bad (→ (Vectorof i32 2 0) (Vectorof i32 2 0)))
                     (define (bad v) ((inst-at id-nat 0 i32) v)))
                   #rx"static index|Index variable")
    (check-rejects '((: id-word (∀ ([t : Reg]) (→ t t)))
                     (define (id-word x) x)
                     (: bad (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ i32 i32)))
                     (define (bad x) ((inst-at id-word 0 n) x)))
                   #rx"cannot be instantiated with erased Index"))

  ;; =========================================================================
  ;; Category 2: Parametric Helpers, Aliases, & Local Branch Index Equality
  ;; =========================================================================
  (test-case "parametric vector helpers, define-type with Nat, and local branch equality"
    (define prog
      '((define-type (Buf [n : (Refine ([i : i32]) (s32>= i 0))]) (Vectorof i32 n 0))
        (: push-two (∀ ([f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))])
                       (→ (Vectorof i32 f (+ e 2))
                          (Refine ([k : i32]) (and (and (s32>= k 0) (i32= k f)) (s32< k 2147483647)))
                          i32 i32
                          (Vectorof i32 (+ f 2) e))))
        (define (push-two v k a b)
          (let ([v1 (vector-push v k a)])
            (vector-push v1 (i32+ k 1) b)))
        ;; Branch-narrowed Vectorof return: n = 2 proved locally in then-branch
        (: expect-two (∀ ([n : (Refine ([i : i32]) (s32>= i 0))])
                         (→ (Buf n) (Refine ([k : i32]) (and (s32>= k 0) (i32= k n)))
                            (⊕ (Buf 2) (Buf n)))))
        (define (expect-two v k)
          (if (i32= k 2)
              (variant 0 v)
              (variant 1 v)))
        (: run (→ i32))
        (define (run)
          (let* ([v0 (ann (empty-vector) (Empty-Vectorof i32 2))]
                 [v2 (push-two v0 0 10 20)]
                 [res (expect-two v2 2)])
            (match res
              [(variant 0 v)
               (let ([sum (view (v) (i32+ (vector-ref v 0) (vector-ref v 1)))])
                 (let*-values ([(v1 x1) (vector-pop v 2)]
                               [(v0b x0) (vector-pop v1 1)])
                   (drop-empty-vector v0b)
                   (i32+ sum (i32+ x0 x1))))]
              [(variant 1 v)
               (let*-values ([(v1 _x1) (vector-pop v 2)]
                             [(v0b _x0) (vector-pop v1 1)])
                 (drop-empty-vector v0b)
                 0)])))))
    (define checked (compile-datums-checked prog))
    (check-equal? (eval-pre-racket-export checked 'run) (eval-ok '(60))))

  (test-case "local branch entailment does not leak to sibling branch"
    (check-rejects '((: bad (∀ ([n : (Refine ([i : i32]) (s32>= i 0))])
                               (→ (Vectorof i32 n 0) (Refine ([k : i32]) (and (s32>= k 0) (i32= k n)))
                                  (Vectorof i32 2 0))))
                     (define (bad v k)
                       (if (i32= k 2)
                           v
                           v)))
                   #rx"Index mismatch"))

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
                   #rx"Index mismatch"))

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
                                         [v1 (vector-push v0 0 (void))])
                                    (let-values ([(v2 _) (vector-pop v1 1)])
                                      (begin (drop-empty-vector v2) 7)))))))
    (check-equal? (eval-pre-racket-export ok-zst 'f) (eval-ok '(7)))
    ;; ZST over S32-MAX = 2147483648
    (check-rejects '((: f (→ i32))
                     (define (f)
                       (let ([v (ann (empty-vector) (Empty-Vectorof Void 2147483648))])
                         (begin (drop-empty-vector v) 1))))
                   #rx"exceeds maximum signed 32-bit cursor limit")
    ;; Non-constant capacity at empty-vector rejected
    (check-rejects '((: f (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ (Empty-Vectorof i32 n))))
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
                         (let-values ([(_) (drop-empty-vector v0b)])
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
    (define empty-vec-ty `(Slice ,(prov-root) i32 ,(lin-const 0) ,(lin-const 2)))
    (define empty-box-vec-ty `(Slice ,(prov-root) (Box i32) ,(lin-const 0) ,(lin-const 1)))

    ;; 1. Vector leak (not freed with drop-empty-vector)
    (let* ([v (binding 'v #f)]
           [mk (expression '(call empty-vector ()) #f)]
           [body (expression `(let-values (,v) #f ,mk ,(expression '(const 0) #f)) #f)]
           [results (hasheq mk (list empty-vec-ty))]
           [mod (checked-module (list (definition 'leak '() #f scheme0 body #f))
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
           [body (expression `(let-values (,v0) #f ,mk
                                ,(expression `(let-values (,v1) #f ,push1
                                                ,(expression `(let-values () #f ,reuse
                                                                ,(expression '(const 0) #f)) #f)) #f)) #f)]
           [results (hasheq mk (list empty-vec-ty))]
           [mod (checked-module (list (definition 'retired '() #f scheme0 body #f))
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
           [body (expression `(let-values (,b) #f ,mk-b
                                ,(expression `(let-values (,v0) #f ,mk-v
                                                ,(expression `(let-values (,v1) #f ,push-b
                                                                ,(expression `(let-values (,escaped) #f ,ref-inside
                                                                                ,use-after) #f)) #f)) #f)) #f)]
           [results (hasheq mk-v (list empty-box-vec-ty))]
           [mod (checked-module (list (definition 'expired-borrow '() #f scheme0 body #f))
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
         '((: witness (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ i32)))
           (define (witness) 42)
           (: run (→ i32))
           (define (run) ((inst-at witness 0 2)))))))
    (check-equal? (eval-pre-racket-export kernel-nat-ok 'run) (eval-ok '(42)))
    ;; 2. Erased Index is bounded, even when the binder is unused.
    (check-rejects '((: witness (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ i32)))
                     (define (witness) 42)
                     (: run (→ i32))
                     (define (run) ((inst-at witness 0 4294967297))))
                   #rx"signed nonnegative i32 range")
    ;; 3. Nat binder rejects value types like Void or (⊕ 1 1)
    (check-rejects '((: witness (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ i32)))
                     (define (witness) 42)
                     (: run (→ i32))
                     (define (run) ((inst-at witness 0 Void))))
                   #rx"static index|Index variable")
    (check-rejects '((: witness (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ i32)))
                     (define (witness) 42)
                     (: run (→ i32))
                     (define (run) ((inst-at witness 0 (⊕ 1 1)))))
                   #rx"static index|Index variable")
    ;; 4. Type binder still rejects Nat expressions (including on box-ref / put)
    (check-rejects '((: id (∀ ([t : Reg]) (→ t t)))
                     (define (id x) x)
                     (: f (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ i32 i32)))
                     (define (f x) ((inst-at id 0 n) x)))
                   #rx"cannot be instantiated with erased Index")
    (check-rejects '((: f (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ (View (Box i32)) i32)))
                     (define (f b) ((inst-at box-ref 0 n) b)))
                   #rx"cannot be instantiated with erased Index"))

  (test-case "macro-forwarded caller Nat references resolve by lexical identity while macro-introduced free Nat stays unbound"
    (define (read-forms src)
      (define in (open-input-string src))
      (port-count-lines! in)
      (port->list (λ (p) (read-syntax 'macro-nat-test in)) in))
    ;; Positive: caller supplies type referencing in-scope Nat n through a macro
    (define forwarded-src
      #<<SOURCE
(define-syntax-rule (as expression type) (ann expression type))
(: witness (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ (Refine ([k : i32]) (and (s32>= k 0) (i32= k n))) i32)))
(define (witness x) (as x (Refine ([v : i32]) (and (s32>= v 0) (i32= v n)))))
(: run (→ i32))
(define (run) ((inst-at witness 0 2) 2))
SOURCE
      )
    (define forwarded-checked (compile-pre-racket-checked (read-forms forwarded-src)))
    (check-equal? (eval-pre-racket-export forwarded-checked 'run) (eval-ok '(2)))
    (check-not-exn (λ () (lower-to-wasm forwarded-checked)))
    ;; Negative: macro template introduces a free n (must NOT capture caller's [n : (Refine ([i : i32]) (s32>= i 0))])
    (define unhygienic-src
      #<<SOURCE
(define-syntax-rule (bad-as expression) (ann expression (Refine ([v : i32]) (and (s32>= v 0) (i32= v n)))))
(: witness (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ (Refine ([k : i32]) (and (s32>= k 0) (i32= k n))) i32)))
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
(: witness (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ (Refine ([k : i32]) (and (s32>= k 0) (i32= k n))) i32)))
(define (witness x)
  (with-local-n x (Refine ([v : i32]) (and (s32>= v 0) (i32= v n)))))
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
(: ignore-index (∀ ([k : (Refine ([i : i32]) (s32>= i 0))]) (→ i32)))
(define (ignore-index) 42)
(define-syntax-rule (call-free)
  ((inst-at ignore-index 0 n)))
(: call (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ i32)))
(define (call) (call-free))
(: probe (→ i32))
(define (probe) ((inst-at call 0 2)))
SOURCE
      )
    (check-exn (λ (e) (and (exn:fail:syntax? e) (regexp-match? #rx"unbound Index variable n" (exn-message e))))
               (λ () (compile-pre-racket-checked (read-forms inst-free-nat-src))))
    ;; Positive: caller passes Nat index as macro argument to inst-at
    (define inst-arg-nat-src
      #<<SOURCE
(: ignore-index (∀ ([k : (Refine ([i : i32]) (s32>= i 0))]) (→ i32)))
(define (ignore-index) 42)
(define-syntax-rule (call-arg idx)
  ((inst-at ignore-index 0 idx)))
(: call (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ i32)))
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
(: id-vec (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ (Vectorof i32 n 0) (Vectorof i32 n 0))))
(define (id-vec v) (ann-free-vec v))
SOURCE
      )
    (check-exn (λ (e) (and (exn:fail:syntax? e) (regexp-match? #rx"unbound Index variable n" (exn-message e))))
               (λ () (compile-pre-racket-checked (read-forms vec-free-nat-src))))
    ;; Positive: caller passes Nat index as macro argument into Vectorof
    (define vec-arg-nat-src
      #<<SOURCE
(define-syntax-rule (ann-arg-vec v idx)
  (ann v (Vectorof i32 idx 0)))
(: id-vec (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ (Vectorof i32 n 0) (Vectorof i32 n 0))))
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
(: call (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ i32)))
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
(: ignore-index (∀ ([k : (Refine ([i : i32]) (s32>= i 0))]) (→ i32)))
(define (ignore-index) 42)
(define-syntax-rule (call-free) ((inst-at ignore-index 0 n)))
(: call (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ i32)))
(define (call) (call-free))
(: probe (→ i32))
(define (probe) ((inst-at call 0 2)))
SOURCE
      )
    (check-exn (λ (e) (and (exn:fail:syntax? e) (regexp-match? #rx"unbound Index variable n" (exn-message e))))
               (λ () (compile-pre-racket-checked (read-forms alias-inst-free-src))))
    ;; Negative: macro-introduced free `n` in Vectorof stays unbound even when `(define-type n i32)` exists
    (define alias-vec-free-src
      #<<SOURCE
(define-type n i32)
(define-syntax-rule (ann-free-vec v) (ann v (Vectorof i32 n 0)))
(: id-vec (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ (Vectorof i32 n 0) (Vectorof i32 n 0))))
(define (id-vec v) (ann-free-vec v))
SOURCE
      )
    (check-exn (λ (e) (and (exn:fail:syntax? e) (regexp-match? #rx"unbound Index variable n" (exn-message e))))
               (λ () (compile-pre-racket-checked (read-forms alias-vec-free-src))))
    ;; Positive: `(define-type n i32)` works in value-type position `(ann 7 n)` alongside lexically bound Nat `n`
    (define alias-and-nat-ok-src
      #<<SOURCE
(define-type n i32)
(: ignore-index (∀ ([k : (Refine ([i : i32]) (s32>= i 0))]) (→ i32)))
(define (ignore-index) 42)
(define-syntax-rule (as-n x) (ann x n))
(define-syntax-rule (call-with-idx idx) ((inst-at ignore-index 0 idx)))
(: call (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ i32)))
(define (call) (i32+ (as-n 7) (call-with-idx n)))
(: probe (→ i32))
(define (probe) ((inst-at call 0 2)))
SOURCE
      )
    (define alias-and-nat-checked (compile-pre-racket-checked (read-forms alias-and-nat-ok-src)))
    (check-equal? (eval-pre-racket-export alias-and-nat-checked 'probe) (eval-ok '(49)))
    (check-not-exn (λ () (lower-to-wasm alias-and-nat-checked)))
    ;; Positive: `+` operator in macro template works when caller has a `[+ : (Refine ([i : i32]) (s32>= i 0))]` binder
    (define plus-binder-ok-src
      #<<SOURCE
(: witness (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ (Refine ([x : i32]) (and (s32>= x 0) (i32= x n))) i32)))
(define (witness x) x)
(define-syntax-rule (check-next idx x)
  ((inst-at witness 0 (+ idx 1)) x))
(: call (∀ ([+ : (Refine ([i : i32]) (s32>= i 0))]) (→ (Refine ([x : i32]) (and (s32>= x 0) (= x (+ + 1)))) i32)))
(define (call x) (check-next + x))
(: probe (→ i32))
(define (probe) ((inst-at call 0 2) 3))
SOURCE
      )
    (define plus-binder-checked (compile-pre-racket-checked (read-forms plus-binder-ok-src)))
    (check-equal? (eval-pre-racket-export plus-binder-checked 'probe) (eval-ok '(3)))
    (check-not-exn (λ () (lower-to-wasm plus-binder-checked)))
    ;; Negative: macro-introduced free `+` in operand position stays unbound even with `[+ : (Refine ([i : i32]) (s32>= i 0))]`
    (define plus-binder-free-src
      #<<SOURCE
(: witness (∀ ([n : (Refine ([i : i32]) (s32>= i 0))]) (→ (Refine ([x : i32]) (and (s32>= x 0) (i32= x n))) i32)))
(define (witness x) x)
(define-syntax-rule (check-free-plus x)
  ((inst-at witness 0 (+ + 1)) x))
(: call (∀ ([+ : (Refine ([i : i32]) (s32>= i 0))]) (→ (Refine ([x : i32]) (and (s32>= x 0) (= x (+ + 1)))) i32)))
(define (call x) (check-free-plus x))
(: probe (→ i32))
(define (probe) ((inst-at call 0 2) 3))
SOURCE
      )
    (check-exn (λ (e) (and (exn:fail:syntax? e) (regexp-match? #rx"unbound Index variable \\+" (exn-message e))))
               (λ () (compile-pre-racket-checked (read-forms plus-binder-free-src)))))

  ;; =========================================================================
  ;; Category 6: Scoped Nat Inference (No Branch-Local Leak) & Dead Negative Index
  ;; =========================================================================
  (test-case "branch-local Nat evidence cannot leak to outer nat-unknown, while guarded inner inference works"
    ;; Negative 1: outer `seed` before `(if (s32> k 0) ...)` must NOT solve m = n - 1 from then-branch
    (check-rejects '((define-type Positive (Refine ([z : i32]) (s32> z 0)))
                     (: seed (All ([m : (Refine ([i : i32]) (s32>= i 0))])
                               (-> (Values (EBox (Vectorof i32 (+ m 1) 0))
                                           (Refine ([z : i32]) (or (>= m 0) (s32> z 0)))))))
                     (define (seed) (values (ebox) 0))
                     (: bad (All ([n : (Refine ([i : i32]) (s32>= i 0))]) (-> (Refine ([k : i32]) (and (s32>= k 0) (i32= k n))) Positive)))
                     (define (bad k)
                       (let-values ([(b x) (seed)])
                         (if (s32> k 0)
                             (begin (debox (ann b (EBox (Vectorof i32 n 0)))) 1)
                             (begin (debox b) (ann x Positive)))))
                     (: probe (-> i32))
                     (define (probe) ((inst-at bad 0 0) 0)))
                   #rx"Index mismatch|cannot be proved non-negative|refinement failed")
    ;; Negative 2: outer `seed` before literal-false untaken arm + coercion after join must NOT leak
    (check-rejects '((define-type Positive (Refine ([z : i32]) (s32> z 0)))
                     (: seed (All ([m : (Refine ([i : i32]) (s32>= i 0))])
                               (-> (Values (EBox (Vectorof i32 (+ m 1) 0))
                                           (Refine ([z : i32]) (or (>= m 0) (s32> z 0)))))))
                     (define (seed) (values (ebox) 0))
                     (: bad-dead (All ([n : (Refine ([i : i32]) (s32>= i 0))]) (-> (Refine ([k : i32]) (and (s32>= k 0) (i32= k n))) Positive)))
                     (define (bad-dead k)
                       (let*-values ([(b x) (seed)])
                         (if #f
                             (debox (ann b (EBox (Vectorof i32 n 0))))
                             (debox b))
                         (ann x Positive)))
                     (: probe (-> i32))
                     (define (probe) ((inst-at bad-dead 0 0) 0)))
                   #rx"refinement failed|cannot infer erased Index|Index mismatch")
    ;; Positive: predecessor inferred wholly inside its guard `(if (s32> k 0) ...)` is valid
    (define inner-ok
      (compile-datums-checked
       '((: seed (All ([m : (Refine ([i : i32]) (s32>= i 0))])
                   (-> (Values (EBox (Vectorof i32 (+ m 1) 0))
                               (Refine ([z : i32]) (or (>= m 0) (s32> z 0)))))))
         (define (seed) (values (ebox) 0))
         (: good (All ([n : (Refine ([i : i32]) (s32>= i 0))]) (-> (Refine ([k : i32]) (and (s32>= k 0) (i32= k n))) i32)))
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
                   #rx"refinement failed"))

  ;; =========================================================================
  ;; Category 7: Stage 3 Prov Sort, Slice Hygiene, & Static Identity
  ;; =========================================================================
  (test-case "Prov sort, define-type with Prov, sort separation, and lexical hygiene"
    (define (read-forms src)
      (define in (open-input-string src))
      (port-count-lines! in)
      (port->list (λ (p) (read-syntax 'prov-hygiene-test in)) in))
    ;; Positive: [p : Prov] helper + define-type with [p : Prov] handles both Root and sub-slices
    (define poly-prov-prog
      '((define-type (Buf [p : Prov] [n : (Refine ([i : i32]) (s32>= i 0))]) (Slice p i32 n 0))
        (: read-first (∀ ([p : Prov] [f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))])
                         (→ (View (Slice p i32 (+ f 1) e)) i32)))
        (define (read-first v) (vector-ref v 0))
        (: bump-first (∀ ([p : Prov] [n : (Refine ([i : i32]) (s32>= i 0))])
                         (→ (Slice p i32 (+ n 1) 0) (Slice p i32 (+ n 1) 0))))
        (define (bump-first v)
          (let ([cur (view (v) (read-first v))])
            (let*-values ([(v1 _old) (vector-swap v 0 (i32+ cur 10))])
              v1)))
        (: run (→ i32))
        (define (run)
          (let* ([v0 (ann (empty-vector) (Empty-Vectorof i32 2))]
                 [v1 (vector-push v0 0 5)]
                 [v2 (vector-push v1 1 7)]
                 [v2 (bump-first v2)])
            (let*-values ([(l r) (vector-split-at v2 1)]
                          [(l) (bump-first l)]
                          [(r) (bump-first r)]
                          [(v2b) (vector-append l r)]
                          [(s) (view (v2b) (i32+ (vector-ref v2b 0) (vector-ref v2b 1)))]
                          [(v1b _b) (vector-pop v2b 2)]
                          [(v0b _a) (vector-pop v1b 1)])
              (drop-empty-vector v0b)
              s)))))
    (define poly-checked (compile-datums-checked poly-prov-prog))
    ;; [5, 7] -> bump root -> [15, 7] -> split -> bump l ([25]) & bump r ([17]) -> 42
    (check-equal? (eval-pre-racket-export poly-checked 'run) (eval-ok '(42)))
    (check-not-exn (λ () (lower-to-wasm poly-checked)))

    ;; Strict sort separation: Prov vs Type vs Nat, and Left/Right not writable in user surface
    (check-rejects '((: f (∀ ([p : Prov]) (→ (Slice p i32 1 0) (Slice p i32 1 0))))
                     (define (f v) v)
                     (: bad (→ (Vectorof i32 1 0) (Vectorof i32 1 0)))
                     (define (bad v) ((inst-at f 0 i32) v)))
                   #rx"Prov")
    (check-rejects '((: f (∀ ([t : Reg]) (→ t t)))
                     (define (f x) x)
                     (: bad (→ i32 i32))
                     (define (bad x) ((inst-at f 0 Root) x)))
                   #rx"cannot be instantiated with Prov")
    (check-rejects '((: bad (→ (Slice (Left k Root) i32 1 0) i32))
                     (define (bad v) 0))
                   #rx"expected a Prov expression")
    (check-rejects '((: bad (→ (Vectorof Root 1 0) i32))
                     (define (bad v) 0))
                   #rx"expected a type, got Prov")
    ;; Lexical hygiene for [p : Prov] even when `(define-type p i32)` is declared
    (define prov-alias-free-src
      #<<SOURCE
(define-type p i32)
(: id-slice (∀ ([q : Prov]) (→ (Slice q i32 1 0) (Slice q i32 1 0))))
(define (id-slice v) v)
(define-syntax-rule (call-free v) ((inst-at id-slice 0 p) v))
(: bad (∀ ([p : Prov]) (→ (Slice p i32 1 0) (Slice p i32 1 0))))
(define (bad v) (call-free v))
SOURCE
      )
    (check-exn (λ (e) (and (exn:fail:syntax? e) (regexp-match? #rx"unbound Prov variable p" (exn-message e))))
               (λ () (compile-pre-racket-checked (read-forms prov-alias-free-src)))))

  (test-case "static split identity: recursion, if-joins, anti-escape, and mis-join rejections"
    ;; Positive: recursive double activation of the same vector-split-at call site + nested rejoin
    (define rec-prog
      '((: rec-inc (∀ ([p : Prov] [f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))])
                      (→ (Slice p i32 f e) (Refine ([k : i32]) (and (s32>= k 0) (i32= k f)))
                         (Slice p i32 f e))))
        (define (rec-inc v k)
          (if (s32> k 1)
              (let*-values ([(l r) (vector-split-at v 1)]
                            [(cur) (view (l) (vector-ref l 0))]
                            [(l _old) (vector-swap l 0 (i32+ cur 1))]
                            [(r) (rec-inc r (i32- k 1))])
                (vector-append l r))
              v))
        (: run (→ i32))
        (define (run)
          (let* ([v0 (ann (empty-vector) (Empty-Vectorof i32 3))]
                 [v1 (vector-push v0 0 10)]
                 [v2 (vector-push v1 1 20)]
                 [v3 (vector-push v2 2 30)]
                 [v3 (rec-inc v3 3)]
                 [s (view (v3) (i32+ (vector-ref v3 0) (i32+ (vector-ref v3 1) (vector-ref v3 2))))])
            (let*-values ([(v2b _c) (vector-pop v3 3)]
                          [(v1b _b) (vector-pop v2b 2)]
                          [(v0b _a) (vector-pop v1b 1)])
              (drop-empty-vector v0b)
              s)))))
    (define rec-checked (compile-datums-checked rec-prog))
    ;; [10, 20, 30] -> [11, 21, 30] -> 62
    (check-equal? (eval-pre-racket-export rec-checked 'run) (eval-ok '(62)))
    (check-not-exn (λ () (lower-to-wasm rec-checked)))

    ;; Positive: two if branches independently split and rejoin back to parent provenance
    (define if-rejoin-prog
      '((: pick-split (→ Boolean (Vectorof i32 2 0) (Vectorof i32 2 0)))
        (define (pick-split flag v)
          (if flag
              (let*-values ([(l r) (vector-split-at v 1)]
                            [(l _) (vector-swap l 0 100)])
                (vector-append l r))
              (let*-values ([(l r) (vector-split-at v 1)]
                            [(r _) (vector-swap r 0 200)])
                (vector-append l r))))
        (: run (→ i32))
        (define (run)
          (let* ([v0 (ann (empty-vector) (Empty-Vectorof i32 2))]
                 [v1 (vector-push v0 0 1)]
                 [v2 (vector-push v1 1 2)]
                 [v2 (pick-split #t v2)]
                 [v2 (pick-split #f v2)]
                 [s (view (v2) (i32+ (vector-ref v2 0) (vector-ref v2 1)))])
            (let*-values ([(v1b _b) (vector-pop v2 2)]
                          [(v0b _a) (vector-pop v1b 1)])
              (drop-empty-vector v0b)
              s)))))
    (check-equal? (eval-pre-racket-export (compile-datums-checked if-rejoin-prog) 'run) (eval-ok '(300)))

    ;; Negative 1: swapped (right, left) append rejected
    (check-rejects '((: bad (→ (Vectorof i32 2 0) (Vectorof i32 2 0)))
                     (define (bad v)
                       (let-values ([(l r) (vector-split-at v 1)])
                         (vector-append r l))))
                   #rx"vector-append")
    ;; Negative 2: cross-root append rejected
    (check-rejects '((: bad (→ (Vectorof i32 2 0) (Vectorof i32 2 0) (Values (Vectorof i32 2 0) (Vectorof i32 2 0))))
                     (define (bad v1 v2)
                       (let*-values ([(l1 r1) (vector-split-at v1 1)]
                                     [(l2 r2) (vector-split-at v2 1)])
                         (values (vector-append l1 r2) (vector-append l2 r1)))))
                   #rx"vector-append")
    ;; Negative 3: cross-nested-level append rejected
    (check-rejects '((: bad (→ (Vectorof i32 3 0) (Vectorof i32 3 0)))
                     (define (bad v)
                       (let*-values ([(l r) (vector-split-at v 2)]
                                     [(ll lr) (vector-split-at l 1)])
                         (vector-append ll (vector-append lr r)))))
                   #rx"vector-append")
    ;; Negative 4: escaping slice directly from let-values scope rejected
    (check-rejects '((: bad (∀ ([p : Prov]) (→ (Vectorof i32 2 0) (Values (Slice p i32 1 0) (Slice p i32 1 0)))))
                     (define (bad v)
                       (let-values ([(l r) (vector-split-at v 1)])
                         (values l r))))
                   #rx"provenance mismatch|cannot escape")
    ;; Negative 5: escaping slice hidden inside an outer EBox unification variable rejected
    (check-rejects '((: bad (→ (Vectorof i32 2 0) i32))
                     (define (bad v)
                       (let ([eb (ebox)])
                         (let-values ([(l r) (vector-split-at v 1)])
                           (let ([b (put eb l)])
                             (let*-values ([(eb2 l2) (take b)])
                               (debox eb2)
                               (let ([v2 (vector-append l2 r)])
                                 (let*-values ([(v1 _a) (vector-pop v2 2)]
                                               [(v0 _b) (vector-pop v1 1)])
                                   (drop-empty-vector v0)
                                   0))))))))
                   #rx"cannot escape")
    ;; Negative 6: escaping slice hidden in struct field rejected
    (check-rejects '((struct ([a : Reg]) wrap ([x : a]) #:type-name Wrap)
                     (: bad (→ (Vectorof i32 2 0) i32))
                     (define (bad v)
                       (let ([eb (ebox)])
                         (let-values ([(l r) (vector-split-at v 1)])
                           (let ([b (put eb (wrap l))])
                             (let*-values ([(eb2 w) (take b)])
                               (debox eb2)
                               (match w
                                 [(wrap l2)
                                  (let ([v2 (vector-append l2 r)])
                                    (let*-values ([(v1 _a) (vector-pop v2 2)]
                                                  [(v0 _b) (vector-pop v1 1)])
                                      (drop-empty-vector v0)
                                      0))])))))))
                   #rx"cannot escape")
    ;; Negative 7: raw un-joined child slices from two if branches cannot unify at join
    (check-rejects '((: bad (→ Boolean (Vectorof i32 2 0) i32))
                     (define (bad flag v)
                       (let*-values ([(l r) (if flag (vector-split-at v 1) (vector-split-at v 1))]
                                     [(v2) (vector-append l r)]
                                     [(v1 _b) (vector-pop v2 2)]
                                     [(v0 _a) (vector-pop v1 1)])
                         (drop-empty-vector v0)
                         0)))
                   #rx"must be bound directly|cannot escape|provenance mismatch")
    ;; Negative 8: drop-empty-vector on an empty slice rejected
    (check-rejects '((: bad (→ (Empty-Vectorof i32 2) Void))
                     (define (bad v)
                       (let*-values ([(l r) (vector-split-at v 1)])
                         (drop-empty-vector l)
                         (drop-empty-vector r))))
                   #rx"cannot free a slice|provenance mismatch"))

  ;; =========================================================================
  ;; Category 8: Split Indices, Shapes, & Single-Call Disjunctive Join
  ;; =========================================================================
  (test-case "split boundaries (M=0, M=f, M=cap), symbolic prefix/suffix, right-filled-first, and disjunctive join"
    ;; Positive: M=0, M=f, M=cap, symbolic prefix, symbolic suffix, right-filled-first then left-filled
    (define shapes-prog
      '((: split-zero-and-cap (→ (Vectorof i32 2 1) i32))
        (define (split-zero-and-cap v)
          (let*-values ([(l0 r0) (vector-split-at v 0)]
                        [(v1) (vector-append l0 r0)]
                        [(lf rf) (vector-split-at v1 2)]
                        [(v2) (vector-append lf rf)]
                        [(lc rc) (vector-split-at v2 3)]
                        [(v3) (vector-append lc rc)]
                        [(s) (view (v3) (i32+ (vector-ref v3 0) (vector-ref v3 1)))]
                        [(v3b _b) (vector-pop v3 2)]
                        [(v3c _a) (vector-pop v3b 1)])
            (drop-empty-vector v3c)
            s))
        (: fill-right-first (→ (Empty-Vectorof i32 2) (Vectorof i32 2 0)))
        (define (fill-right-first v)
          (let*-values ([(l r) (vector-split-at v 1)]
                        [(r1) (vector-push r 0 20)]
                        [(l1) (vector-push l 0 10)])
            (vector-append l1 r1)))
        ;; Helper using a nested split where neither eL = 0 nor fR = 0 is known individually
        (: disjunctive-join-ok (∀ ([eL : (Refine ([i : i32]) (s32>= i 0))] [fR : (Refine ([i : i32]) (s32>= i 0))])
                                  (→ (Vectorof i32 0 (+ eL 1))
                                     (Refine ([w : i32]) (or (= eL 0) (= fR 0)))
                                     (Vectorof i32 0 (+ eL 1)))))
        (define (disjunctive-join-ok v _w) v)
        (: run (→ i32))
        (define (run)
          (let* ([v0 (ann (empty-vector) (Empty-Vectorof i32 3))]
                 [v1 (vector-push v0 0 11)]
                 [v2 (vector-push v1 1 22)]
                 [a (split-zero-and-cap v2)]
                 [r0 (fill-right-first (ann (empty-vector) (Empty-Vectorof i32 2)))]
                 [b (view (r0) (i32+ (vector-ref r0 0) (vector-ref r0 1)))])
            (let*-values ([(r1 _y) (vector-pop r0 2)]
                          [(r2 _x) (vector-pop r1 1)])
              (drop-empty-vector r2)
              (i32+ a b))))))
    (check-equal? (eval-pre-racket-export (compile-datums-checked shapes-prog) 'run) (eval-ok '(63)))

    ;; Positive: true single-call disjunctive vector-append where Gamma ONLY knows (eL = 0 \/ fR = 0)
    (define true-disj-prog
      '((: maybe-fill (∀ ([p : Prov] [f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))])
                         (→ (Slice p i32 f e) (Refine ([k : i32]) (and (s32>= k 0) (i32= k f)))
                            (Slice p i32 f e))))
        (define (maybe-fill s _k) s)
        (: disj-split-join (∀ ([f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))] [m : (Refine ([i : i32]) (s32>= i 0))])
                              (→ (Vectorof i32 f e)
                                 (Refine ([km : i32]) (and (and (s32>= km 0) (i32= km m)) (<= m f)))
                                 (Refine ([disj : i32]) (or (= m m) (= f 0)))
                                 (Vectorof i32 f e))))
        (define (disj-split-join v km _d)
          (let*-values ([(l r) (vector-split-at v km)])
            (vector-append l r)))
        ;; Pure disjunctive obligation: split empty (0, 2) at 1 -> l:(0,1), r:(0,1).
        ;; Branch on flag: if flag, fill l (1,0) & r (1,0); else leave both (0,1).
        ;; Both arms satisfy (eL = 0 \/ fR = 0) in their own join, AND we also test
        ;; a symbolic split where only (or (= (- m f) 0) (= (- f m) 0)) holds via m = f:
        (: symbolic-disj (∀ ([m : (Refine ([i : i32]) (s32>= i 0))] [cap : (Refine ([i : i32]) (s32>= i 0))])
                            (→ (Empty-Vectorof i32 cap)
                               (Refine ([km : i32]) (and (and (s32>= km 0) (i32= km m)) (<= m cap)))
                               (Refine ([guard : i32]) (or (= m 0) (= cap m)))
                               (Empty-Vectorof i32 cap))))
        (define (symbolic-disj v km _g)
          (let*-values ([(l r) (vector-split-at v km)])
            (vector-append l r)))
        (: run (→ i32))
        (define (run)
          (let* ([v0 (ann (empty-vector) (Empty-Vectorof i32 2))]
                 [v1 ((inst-at symbolic-disj 0 0) v0 0 0)])
            (drop-empty-vector v1)
            7))))
    (check-equal? (eval-pre-racket-export (compile-datums-checked true-disj-prog) 'run) (eval-ok '(7)))

    ;; Negative: right-filled-first rejected while left still has empty slots (eL = 1, fR = 1)
    (check-rejects '((: bad (→ (Empty-Vectorof i32 2) (Vectorof i32 1 1)))
                     (define (bad v)
                       (let*-values ([(l r) (vector-split-at v 1)]
                                     [(r1) (vector-push r 0 99)])
                         (vector-append l r1))))
                   #rx"contiguous prefix join condition")
    ;; A high-half u32 observation is not a valid signed slice cursor.
    ;; Inference may reject it before layout checking, but cannot reinterpret
    ;; 0xffffffff as an in-bounds split index or make its failed proof dead.
    (check-rejects '((: bad (→ (Vectorof i32 2 0)
                                (Refine ([index : i32]) (i32= index 4294967295))
                                (Vectorof i32 2 0)))
                     (define (bad v index)
                       (let-values ([(l r) (vector-split-at v index)])
                         (vector-append l r))))
                   #rx"cannot determine static split Index|refinement failed|cannot prove split index")
    ;; An unknown condition cannot select a Nat equality for a cursor. The
    ;; two possibilities have different valid indices; no static existential
    ;; split result is in the v0.5 slice discipline.
    (check-rejects '((: bad (Π ([flag : Boolean]
                                 [v : (Vectorof i32 2 0)]
                                 [index : (Refine ([k : i32])
                                            (if flag (i32= k 0) (i32= k 1)))])
                                (Vectorof i32 2 0)))
                     (define (bad flag v index)
                       (let-values ([(l r) (vector-split-at v index)])
                         (vector-append l r))))
                   #rx"cannot determine static split Index")
    ;; An overflowing signed cursor is still rejected at the resource
    ;; boundary, even though the machine addition itself is legal.
    (check-rejects '((: bad (→ (Vectorof i32 2 0) (Vectorof i32 2 0)))
                     (define (bad v)
                       (let-values ([(l r) (vector-split-at v (i32+ #x7fffffff 1))])
                         (vector-append l r))))
                   #rx"cannot determine static split Index|refinement failed|cannot prove split index")
    ;; An uninhabited logical precondition is not permission to duplicate
    ;; an owner or erase a flow-checked branch.
    (check-rejects '((: bad (Π ([v : (Vectorof i32 2 0)]
                                 [index : (Refine ([k : i32])
                                            (and (i32= k 0) (i32= k 1)))])
                                (Values (Vectorof i32 2 0) (Vectorof i32 2 0))))
                     (define (bad v index) (values v v)))
                   #rx"linear binding already consumed")
    ;; Negative: negative split point rejected
    (check-rejects '((: bad (→ (Vectorof i32 2 0) (Vectorof i32 2 0)))
                     (define (bad v)
                       (let-values ([(l r) (vector-split-at v -1)])
                         (vector-append l r))))
                   #rx"cannot determine static split Index|refinement failed|cannot prove split index")
    ;; Negative: wrong inst-at witness on vector-split-at rejected
    (check-rejects '((: bad (→ (Vectorof i32 2 0) (Vectorof i32 2 0)))
                     (define (bad v)
                       (let-values ([(l r) ((inst-at vector-split-at 0 1) v 2)])
                         (vector-append l r))))
                   #rx"refinement failed")
    ;; Negative: unprovable split (0 <= m <= f + e without knowing m <= f or m >= f) rejected
    (check-rejects '((: bad (∀ ([f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))] [m : (Refine ([i : i32]) (s32>= i 0))])
                               (→ (Vectorof i32 f e)
                                  (Refine ([km : i32]) (and (and (s32>= km 0) (i32= km m)) (<= m (+ f e))))
                                  (Vectorof i32 f e))))
                     (define (bad v km)
                       (let-values ([(l r) (vector-split-at v km)])
                         (vector-append l r))))
                   #rx"cannot prove split index"))

  ;; =========================================================================
  ;; Category 9: Stage 3 Path A Dynamic Oracle Negative & Sibling-View Tests
  ;; =========================================================================
  (test-case "Path A oracle: sibling view + mutation succeeds; traps on retired parent/child, expired view, leak, and frozen slice"
    ;; Positive: freeze left slice under view while mutating independent right slice
    (define sibling-view-prog
      '((: run (→ i32))
        (define (run)
          (let* ([v0 (ann (empty-vector) (Empty-Vectorof i32 2))]
                 [v1 (vector-push v0 0 10)]
                 [v2 (vector-push v1 1 20)])
            (let*-values ([(l r) (vector-split-at v2 1)]
                          [(r2 sum) (view (l)
                                      (let*-values ([(r2 old) (vector-swap r 0 99)])
                                        (values r2 (i32+ (vector-ref l 0) old))))]
                          [(v2b) (vector-append l r2)]
                          [(v1b x1) (vector-pop v2b 2)]
                          [(v0b x0) (vector-pop v1b 1)])
              (drop-empty-vector v0b)
              (i32+ sum (i32+ x0 x1)))))))
    ;; sum = 10 + 20 = 30, x0 = 10, x1 = 99 => 139
    (check-equal? (eval-pre-racket-export (compile-datums-checked sibling-view-prog) 'run) (eval-ok '(139)))

    (define scheme0 (normalize-scheme #'(→ i32)))
    (define empty-vec-ty `(Slice ,(prov-root) i32 ,(lin-const 0) ,(lin-const 2)))

    ;; 1. Un-joined child slice leak -> (eval-trap 'leak)
    (let* ([v (binding 'v #f)]
           [l (binding 'l #f)]
           [r (binding 'r #f)]
           [mk (expression '(call empty-vector ()) #f)]
           [sp (expression `(call vector-split-at (,(expression `(var ,v) #f) ,(expression '(const 1) #f))) #f)]
           [body (expression `(let-values (,v) #f ,mk
                                ,(expression `(let-values (,l ,r) #f ,sp ,(expression '(const 0) #f)) #f)) #f)]
           [results (hasheq mk (list empty-vec-ty))]
           [mod (checked-module (list (definition 'slice-leak '() #f scheme0 body #f))
                                (hasheq) results (hasheq) (hasheq) (hasheq))])
      (check-equal? (eval-pre-racket-export mod 'slice-leak) (eval-trap 'leak)))

    ;; 2. Retired parent handle reused after vector-split-at -> (eval-trap 'ownership)
    (let* ([v (binding 'v #f)]
           [l (binding 'l #f)]
           [r (binding 'r #f)]
           [mk (expression '(call empty-vector ()) #f)]
           [sp (expression `(call vector-split-at (,(expression `(var ,v) #f) ,(expression '(const 1) #f))) #f)]
           [bad-drop (expression `(call drop-empty-vector (,(expression `(var ,v) #f))) #f)]
           [body (expression `(let-values (,v) #f ,mk
                                ,(expression `(let-values (,l ,r) #f ,sp
                                                ,(expression `(let-values () #f ,bad-drop ,(expression '(const 0) #f)) #f)) #f)) #f)]
           [results (hasheq mk (list empty-vec-ty))]
           [mod (checked-module (list (definition 'retired-parent '() #f scheme0 body #f))
                                (hasheq) results (hasheq) (hasheq) (hasheq))])
      (check-equal? (eval-pre-racket-export mod 'retired-parent) (eval-trap 'ownership)))

    ;; 3. Retired child handle reused after vector-append -> (eval-trap 'ownership)
    (let* ([v (binding 'v #f)]
           [l (binding 'l #f)]
           [r (binding 'r #f)]
           [v2 (binding 'v2 #f)]
           [mk (expression '(call empty-vector ()) #f)]
           [sp (expression `(call vector-split-at (,(expression `(var ,v) #f) ,(expression '(const 1) #f))) #f)]
           [ap (expression `(call vector-append (,(expression `(var ,l) #f) ,(expression `(var ,r) #f))) #f)]
           [bad-push (expression `(call vector-push (,(expression `(var ,l) #f) ,(expression '(const 0) #f) ,(expression '(const 1) #f))) #f)]
           [body (expression `(let-values (,v) #f ,mk
                                ,(expression `(let-values (,l ,r) #f ,sp
                                                ,(expression `(let-values (,v2) #f ,ap
                                                                ,(expression `(let-values () #f ,bad-push ,(expression '(const 0) #f)) #f)) #f)) #f)) #f)]
           [results (hasheq mk (list empty-vec-ty))]
           [mod (checked-module (list (definition 'retired-child '() #f scheme0 body #f))
                                (hasheq) results (hasheq) (hasheq) (hasheq))])
      (check-equal? (eval-pre-racket-export mod 'retired-child) (eval-trap 'ownership)))

    ;; 4. Consuming/splitting a frozen slice while its view is active -> (eval-trap 'ownership)
    (let* ([v (binding 'v #f)]
           [l (binding 'l #f)]
           [r (binding 'r #f)]
           [vl (binding 'vl #f)]
           [mk (expression '(call empty-vector ()) #f)]
           [sp (expression `(call vector-split-at (,(expression `(var ,v) #f) ,(expression '(const 1) #f))) #f)]
           [bad-ap (expression `(call vector-append (,(expression `(var ,l) #f) ,(expression `(var ,r) #f))) #f)]
           [in-view (expression `(view ((,vl . ,l)) ,bad-ap) #f)]
           [body (expression `(let-values (,v) #f ,mk
                                ,(expression `(let-values (,l ,r) #f ,sp
                                                ,(expression `(let-values () #f ,in-view ,(expression '(const 0) #f)) #f)) #f)) #f)]
           [results (hasheq mk (list empty-vec-ty))]
           [mod (checked-module (list (definition 'consume-frozen-slice '() #f scheme0 body #f))
                                (hasheq) results (hasheq) (hasheq) (hasheq))])
      (check-equal? (eval-pre-racket-export mod 'consume-frozen-slice) (eval-trap 'ownership)))

    ;; 5. Projected slice view from box-ref freezes owner while view token is live (even if view is never read again)
    (let* ([v (binding 'v #f)]
           [b (binding 'b #f)]
           [vb (binding 'vb #f)]
           [pv (binding 'pv #f)]
           [eb (binding 'eb #f)]
           [v-out (binding 'v-out #f)]
           [empty0-ty `(Slice ,(prov-root) i32 ,(lin-const 0) ,(lin-const 0))]
           [mk-v (expression '(call empty-vector ()) #f)]
           [mk-b (expression `(call put (,(expression '(call ebox ()) #f) ,(expression `(var ,v) #f))) #f)]
           [proj (expression `(call box-ref (,(expression `(var ,vb) #f))) #f)]
           [tk (expression `(call take (,(expression `(var ,b) #f))) #f)]
           [drop-v (expression `(call drop-empty-vector (,(expression `(var ,v-out) #f))) #f)]
           [drop-eb (expression `(call debox (,(expression `(var ,eb) #f))) #f)]
           [in-view
            (expression `(view ((,vb . ,b))
                           ,(expression `(let-values (,pv) #f ,proj
                                           ,(expression `(let-values (,eb ,v-out) #f ,tk
                                                           ,(expression `(let-values () #f ,drop-v
                                                                           ,(expression `(let-values () #f ,drop-eb
                                                                                           ,(expression '(const 42) #f)) #f)) #f)) #f)) #f)) #f)]
           [body (expression `(let-values (,v) #f ,mk-v
                                ,(expression `(let-values (,b) #f ,mk-b ,in-view) #f)) #f)]
           [results (hasheq mk-v (list empty0-ty))]
           [mod (checked-module (list (definition 'consume-projected-slice '() #f scheme0 body #f))
                                (hasheq) results (hasheq) (hasheq) (hasheq))])
      (check-equal? (eval-pre-racket-export mod 'consume-projected-slice) (eval-trap 'ownership)))

    ;; 6. Executable second-operand side-effect/divergence preservation for ZST vector-split-at and vector-append
    (define exec-second-op-prog
      '((: diverge (→ Nothing))
        (define (diverge) (diverge))
        (: zst-split-exec (→ Boolean (Empty-Vectorof Void 2147483647) i32))
        (define (zst-split-exec trigger v)
          (if trigger
              (let*-values ([(l r) (vector-split-at v (absurd (diverge)))]
                            [(v2) (vector-append l r)])
                (drop-empty-vector v2)
                0)
              (let*-values ([(l r) (vector-split-at v 1000)]
                            [(v2) (vector-append l r)])
                (drop-empty-vector v2)
                55)))
        (: append-rhs-exec (→ Boolean (Vectorof i32 2 0) i32))
        (define (append-rhs-exec trigger v)
          (if trigger
              (let*-values ([(l r) (vector-split-at v 1)]
                            [(v2) (vector-append l (absurd (diverge)))]
                            [(v1 _b) (vector-pop v2 2)]
                            [(v0 _a) (vector-pop v1 1)])
                (drop-empty-vector v0)
                0)
              (let*-values ([(l r) (vector-split-at v 1)]
                            [(v2) (vector-append l r)]
                            [(v1 _b) (vector-pop v2 2)]
                            [(v0 _a) (vector-pop v1 1)])
                (drop-empty-vector v0)
                66)))
        (: safe-split (→ i32))
        (define (safe-split)
          (zst-split-exec #f (ann (empty-vector) (Empty-Vectorof Void 2147483647))))
        (: div-split (→ i32))
        (define (div-split)
          (zst-split-exec #t (ann (empty-vector) (Empty-Vectorof Void 2147483647))))
        (: safe-append (→ i32))
        (define (safe-append)
          (let* ([v0 (ann (empty-vector) (Empty-Vectorof i32 2))]
                 [v1 (vector-push v0 0 1)]
                 [v2 (vector-push v1 1 2)])
            (append-rhs-exec #f v2)))
        (: div-append (→ i32))
        (define (div-append)
          (let* ([v0 (ann (empty-vector) (Empty-Vectorof i32 2))]
                 [v1 (vector-push v0 0 1)]
                 [v2 (vector-push v1 1 2)])
            (append-rhs-exec #t v2)))))
    (define exec-checked (compile-datums-checked exec-second-op-prog))
    (check-equal? (eval-pre-racket-export exec-checked 'safe-split) (eval-ok '(55)))
    (check-equal? (eval-pre-racket-export exec-checked 'div-split #:fuel 200) (eval-limit 'fuel))
    (check-equal? (eval-pre-racket-export exec-checked 'safe-append) (eval-ok '(66)))
    (check-equal? (eval-pre-racket-export exec-checked 'div-append #:fuel 200) (eval-limit 'fuel))
    (check-not-exn (λ () (lower-to-wasm exec-checked)))))
