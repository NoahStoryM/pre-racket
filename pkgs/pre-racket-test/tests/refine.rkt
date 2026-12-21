#lang racket/base

(require rackunit
         pre-racket
         pre-racket/eval
         pre-racket/private/refine
         pre-racket/private/types
         pre-racket/private/structs
         pre-racket/private/wasm-ir
         "support.rkt")

(define (check-rejected forms pattern #:tier [tier 'main])
  (check-exn
   (λ (e) (and (exn:fail:syntax? e) (regexp-match? pattern (exn-message e))))
   (λ () (compile-pre-racket-checked (map (λ (f) (datum->syntax #f f)) forms) #:tier tier))))

(module+ test
  ;; --- 1. Pure-Racket Solver Unit Tests (3-valued: 'proved | 'refuted | 'unknown) ---

  (test-case "Solver proves interval, difference-constraint, equality-substitution, and integer-unsat obligations"
    (define x 'x)
    (define y 'y)
    (define z 'z)
    ;; Interval: 65 <= x <= 90, y = x + 32 ⊢ 97 <= y <= 122
    (define gamma-ascii
      (list (pred-cmp '>= (lin-var x) (lin-const 65))
            (pred-cmp '<= (lin-var x) (lin-const 90))
            (pred-eq (lin-var y) (lin-add (lin-var x) (lin-const 32)))))
    (check-equal? (refine-prove gamma-ascii
                                (pred-and (pred-cmp '>= (lin-var y) (lin-const 97))
                                          (pred-cmp '<= (lin-var y) (lin-const 122))))
                  'proved)
    ;; Difference constraints: x < y, y <= z ⊢ x + 1 <= z
    (define gamma-diff
      (list (pred-cmp '< (lin-var x) (lin-var y))
            (pred-cmp '<= (lin-var y) (lin-var z))))
    (check-equal? (refine-prove gamma-diff
                                (pred-cmp '<= (lin-add (lin-var x) (lin-const 1)) (lin-var z)))
                  'proved)
    ;; Integer unsatisfiability: 2*x = 1 ⊢ #f
    (define gamma-odd (list (pred-eq (lin-scale 2 (lin-var x)) (lin-const 1))))
    (check-equal? (refine-prove gamma-odd pred-false) 'proved)
    ;; Refuted with concrete counterexample: 0 <= x < 128 ⊢ 0 <= x + 32 < 128
    (define gamma-c
      (list (pred-cmp '>= (lin-var x) (lin-const 0))
            (pred-cmp '< (lin-var x) (lin-const 128))))
    (check-equal? (refine-prove gamma-c
                                (pred-and (pred-cmp '>= (lin-add (lin-var x) (lin-const 32)) (lin-const 0))
                                          (pred-cmp '< (lin-add (lin-var x) (lin-const 32)) (lin-const 128))))
                  'refuted)
    ;; Unknown outside interval/difference fragment:
    ;; 0 <= x <= 10, 0 <= y <= 10, 2*x + 2*y = 10 ⊢ x + y = 5
    ;; Neither variable has unit coeff in 2x + 2y = 10, so interval/diff solver must return 'unknown (not 'proved).
    (define sum2 (lin-add (lin-scale 2 (lin-var x)) (lin-scale 2 (lin-var y))))
    (define sum1 (lin-add (lin-var x) (lin-var y)))
    (define gamma-unk
      (list (pred-cmp '>= (lin-var x) (lin-const 0))
            (pred-cmp '<= (lin-var x) (lin-const 10))
            (pred-cmp '>= (lin-var y) (lin-const 0))
            (pred-cmp '<= (lin-var y) (lin-const 10))
            (pred-eq sum2 (lin-const 10))))
    (check-equal? (refine-prove gamma-unk (pred-eq sum1 (lin-const 5))) 'unknown))

  ;; --- 2. Representation, Kind, Layout Red Line, and Host Export Boundary ---

  (test-case "Refine erases to 1-Word Copy, preserves ABI red line on false predicate, and blocks host export"
    (define false-ref (normalize-stack-type #'(Refine ([x : i32]) #f)))
    (define ascii-ref (normalize-stack-type #'(Refine ([c : i32]) (and (s32>= c 0) (s32< c 128)))))
    (for ([t (in-list (list false-ref ascii-ref))])
      (check-true (refine-type? t))
      (check-equal? (type-slots t) 1)
      (check-equal? (type-layout t) (layout 4 4 '()))
      (check-true (word-type? t))
      (check-true (copyable-type? t))
      (check-true (unrestricted-type? t))
      (check-false (contains-view? t))
      (check-equal? (view-project t) t)
      (check-true (kind-allows? 'Word t))
      (check-true (kind-allows? 'Type t))
      (check-true (kind-allows? 'Copy t))
      ;; CRITICAL ABI RED LINE (#47): never uninhabited, never zero-factor!
      (check-false (uninhabited-type? t))
      (check-false (zero-factor? t))
      ;; Host boundary: Refine is not a bare scalar export type.
      (check-false (scalar-type? t))
      (check-false (scalar-export-scheme? `(∀ () (→ (,t) i32))))
      (check-false (scalar-export-scheme? `(∀ () (→ () ,t)))))
    ;; CRITICAL ABI RED LINE (#47): (⊕ (Refine ([x : i32]) #f) i32) MUST stay 2 slots (no niche elision)!
    (check-false (single-inhabited-sum-arm `(⊕ ,false-ref i32)))
    (check-equal? (type-slots `(⊕ ,false-ref i32)) 2)
    (check-equal? (type-layout `(⊕ ,false-ref i32)) (layout 8 4 '(0 4))))

  ;; --- 3. Positive Tests (Kernel + Base + Main + Path A) ---

  (test-case "Refine is available in pre-racket/kernel and supports Byte, ASCII, NonZero, and checked singletons"
    (define checked
      (compile-pre-racket-checked
       (map (λ (f) (datum->syntax #f f))
            '((: use-byte (→ (Refine ([b : i32]) (and (s32>= b 0) (s32< b 256))) i32))
              (define (use-byte b) b)
              (: use-ascii (→ (Refine ([c : i32]) (and (s32>= c 0) (s32< c 128))) i32))
              (define (use-ascii c) c)
              (: use-nz (→ (Refine ([d : i32]) (i32!= d 0)) i32))
              (define (use-nz d) d)
              (: mk-five (→ (Refine ([x : i32]) (i32= x 5))))
              (define (mk-five) 5)
              (: probe (→ i32))
              (define (probe)
                (i32+ (i32+ (use-byte 255) (use-ascii 65))
                      (i32+ (use-nz -7) (mk-five))))))
       #:tier 'kernel))
    (check-equal? (eval-pre-racket-export checked 'probe) (eval-ok '(318))))

  (test-case "Astra's to-lower probe: 65 <= c <= 90 proves 97 <= c + 32 <= 122 (no overflow + valid ASCII)"
    (define checked
      (compile-datums-checked
       '((define-type ASCII (Refine ([c : i32]) (and (s32>= c 0) (s32< c 128))))
         (: to-lower (→ ASCII ASCII))
         (define (to-lower c)
           (if (and (s32>= c 65) (s32<= c 90))
               (i32+ c 32)
               c))
         (: probe (→ (Values i32 i32 i32)))
         (define (probe)
           (values (to-lower 65) (to-lower 90) (to-lower 127))))))
    (check-equal? (eval-pre-racket-export checked 'probe) (eval-ok '(97 122 127))))

  (test-case "Runtime guards via if / cond / and / or / not refine raw i32 into (⊕ Void ASCII) and (⊕ Void Byte)"
    (define checked
      (compile-datums-checked
       '((define-type ASCII (Refine ([c : i32]) (and (s32>= c 0) (s32< c 128))))
         (define-type Byte  (Refine ([b : i32]) (and (s32>= b 0) (s32< b 256))))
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
         (: unwrap-or (→ (⊕ Void ASCII) i32 i32))
         (define (unwrap-or r fallback)
           (match r
             [(variant 0 _) fallback]
             [(variant 1 c) c]))
         (: unwrap-byte (→ (⊕ Void Byte) i32 i32))
         (define (unwrap-byte r fallback)
           (match r
             [(variant 0 _) fallback]
             [(variant 1 b) b]))
         (: probe (→ (Values i32 i32 i32 i32)))
         (define (probe)
           (values (unwrap-or (parse-ascii 65) -1)
                   (unwrap-or (parse-ascii 128) -1)
                   (unwrap-byte (parse-byte 255) -1)
                   (unwrap-byte (parse-byte -1) -1))))))
    (check-equal? (eval-pre-racket-export checked 'probe) (eval-ok '(65 -1 255 -1))))

  (test-case "Zero-allocation nominal 1-field struct wrapper over ASCII is Word + Copy and checked at construction"
    (define forms
      '((define-type ASCII (Refine ([c : i32]) (and (s32>= c 0) (s32< c 128))))
        (struct ascii ([code : ASCII]) #:type-name AsciiChar)
        (: id-word (∀ ([t : Reg]) (→ t t)))
        (define (id-word x) x)
        (: dup-copy (∀ ([t : Copy]) (→ t (Values t t))))
        (define (dup-copy x) (values x x))
        (: probe (→ i32))
        (define (probe)
          (let*-values ([(a) (id-word (ascii 65))]
                        [(a1 a2) (dup-copy a)])
            (i32+ (ascii->values a1) (ascii->values a2))))))
    (define checked (compile-datums-checked forms))
    (check-equal? (eval-pre-racket-export checked 'probe) (eval-ok '(130)))
    (define wat (compile-datums forms))
    (check-false (regexp-match? #rx"\\$alloc-|\\$free-" wat)))

  (test-case "Polymorphic Word / Copy quantifiers and Box/View work with Refine types"
    (define checked
      (compile-datums-checked
       '((define-type Byte (Refine ([b : i32]) (and (s32>= b 0) (s32< b 256))))
         (: id-word (∀ ([t : Reg]) (→ t t)))
         (define (id-word x) x)
         (: dup-copy (∀ ([t : Copy]) (→ t (Values t t))))
         (define (dup-copy x) (values x x))
         (: probe (→ i32))
         (define (probe)
           (let*-values ([(b0) (id-word (ann 200 Byte))]
                         [(b1 b2) (dup-copy b0)]
                         [(bx) (put (ann (ebox) (EBox Byte)) b1)]
                         [(v) (view (bx) (box-ref bx))]
                         [(eb out) (take bx)])
             (debox eb)
             (i32+ (i32+ b2 v) out))))))
    (check-equal? (eval-pre-racket-export checked 'probe) (eval-ok '(600))))

  (test-case "Refine predicates in ann can reference immutable in-scope local variables (and work under macros)"
    (define checked
      (compile-datums-checked
       '((define-syntax-rule (check-lt val bound)
           (if (s32< val bound)
               (ann val (Refine ([x : i32]) (s32< x bound)))
               0))
         (: clamped (→ i32 i32 i32))
         (define (clamped v n)
           (check-lt v n))
         (: probe (→ (Values i32 i32)))
         (define (probe)
           (values (clamped 5 10) (clamped 12 10))))))
    (check-equal? (eval-pre-racket-export checked 'probe) (eval-ok '(5 0))))

  ;; --- 4. Negative Tests (Overflow, Counterexamples, Unknown, Host Boundary, Immutability) ---

  (test-case "Overflow boundaries: INT_MAX + 1 and INT_MIN - 1 cannot prove mathematical bounds"
    ;; Literal INT_MAX + 1 must NOT prove (> x 0)
    (check-rejected
     '((: bad (→ (Refine ([x : i32]) (s32> x 0))))
       (define (bad) (i32+ 2147483647 1)))
     #rx"refinement failed \\(refuted\\)")
    ;; Literal INT_MAX + 1 must NOT prove (= x 2147483648)
    (check-rejected
     '((: bad (→ (Refine ([x : i32]) (and (s32>= x 0) (= (u32->nat x) 2147483648)))))
       (define (bad) (i32+ 2147483647 1)))
     #rx"refinement failed \\(refuted\\)")
    ;; Literal INT_MIN - 1 must NOT prove (< x 0)
    (check-rejected
     '((: bad (→ (Refine ([x : i32]) (s32< x 0))))
       (define (bad) (i32- -2147483648 1)))
     #rx"refinement failed \\(refuted\\)")
    ;; Variable x = 2147483647: (i32+ x 1) must NOT prove (> r 0)
    (check-rejected
     '((: bad (→ (Refine ([x : i32]) (i32= x 2147483647)) (Refine ([r : i32]) (s32> r 0))))
       (define (bad x) (i32+ x 1)))
     #rx"refinement failed \\(refuted\\)"))

  (test-case "Astra's ASCII counterexample: ASCII(c) alone cannot prove ASCII(i32+ c 32)"
    (check-rejected
     '((define-type ASCII (Refine ([c : i32]) (and (s32>= c 0) (s32< c 128))))
       (: bad (→ ASCII ASCII))
       (define (bad c) (i32+ c 32)))
     #rx"refinement failed \\(refuted\\)"))

  (test-case "Out-of-range constants, missing guards, negated guards, and unsigned u32* comparisons are rejected"
    ;; Out-of-range constant
    (check-rejected
     '((define-type ASCII (Refine ([c : i32]) (and (s32>= c 0) (s32< c 128))))
       (: bad (→ ASCII))
       (define (bad) (ann 128 ASCII)))
     #rx"refinement failed \\(refuted\\)")
    ;; Missing branch guard
    (check-rejected
     '((define-type ASCII (Refine ([c : i32]) (and (s32>= c 0) (s32< c 128))))
       (: bad (→ i32 ASCII))
       (define (bad x) x))
     #rx"refinement failed \\(refuted\\)")
    ;; Negated branch guard (wrong branch)
    (check-rejected
     '((define-type ASCII (Refine ([c : i32]) (and (s32>= c 0) (s32< c 128))))
       (: bad (→ i32 (⊕ Void ASCII)))
       (define (bad x)
         (if (and (s32>= x 0) (s32< x 128))
             (variant 0 (void))
             (variant 1 x))))
     #rx"refinement failed \\(refuted\\)")
    ;; Unsigned u32< must NOT derive signed facts
    (check-rejected
     '((: bad (→ i32 (Refine ([y : i32]) (s32< y 128))))
       (define (bad x)
         (if (u32< x 128)
             x
             0)))
     #rx"refinement failed \\(refuted\\)"))

  (test-case "Unknown obligation outside the interval/difference fragment is statically rejected as unknown"
    (check-rejected
     '((: bad (→ (Refine ([x : i32]) (and (s32>= x 0) (s32<= x 10)))
                 (Refine ([y : i32]) (and (s32>= y 0) (s32<= y 10)))
                 i32))
       (define (bad x y)
         (if (i32= (i32+ (i32* 2 x) (i32* 2 y)) 10)
             (ann (i32+ x y) (Refine ([s : i32]) (i32= s 5)))
             0)))
     #rx"refinement failed \\(unknown\\)"))

  (test-case "Non-linear multiplication in Refine predicate is rejected"
    (check-rejected
     '((: bad (→ (Refine ([x : i32]) (i32= (* x x) 4)) i32))
       (define (bad x) x))
     #rx"expected an i32 literal, snapshot, if, or i32[+]/i32- expression"))

  (test-case "Immutability: swap does not carry stale facts from before mutation"
    (check-rejected
     '((: bad (→ (Box i32) (Refine ([x : i32]) (i32= x 7))))
       (define (bad b)
         (let*-values ([(b2 old) (swap b 7)]
                       [(eb _v) (take b2)])
           (debox eb)
           old)))
     #rx"refinement failed \\(refuted\\)"))

  (test-case "Host boundary: functions taking or returning Refine are not exported in Wasm or eval-pre-racket-export"
    (define forms
      '((define-type ASCII (Refine ([c : i32]) (and (s32>= c 0) (s32< c 128))))
        (: takes-ref (→ ASCII i32))
        (define (takes-ref c) c)
        (: returns-ref (→ ASCII))
        (define (returns-ref) 65)
        (: ok-export (→ i32))
        (define (ok-export) (takes-ref (returns-ref)))))
    (define mod (compile-datums-wasm forms))
    (check-equal? (map wasm-export-name (wasm-module-exports mod)) '("ok-export"))
    (define checked (compile-datums-checked forms))
    (check-equal? (eval-pre-racket-export checked 'ok-export) (eval-ok '(65)))
    (check-exn #rx"not host-exportable|export"
               (λ () (eval-pre-racket-export checked 'takes-ref '(65))))
    (check-exn #rx"not host-exportable|export"
               (λ () (eval-pre-racket-export checked 'returns-ref))))
  ;; --- 5. Sol Review Regression Tests (Operator-Named Binders, Macro Hygiene, Branch Widening) ---

  (test-case "Operator-named refinement binders keep operators intact during alpha-equivalence and container equality"
    (define two-t (normalize-stack-type #'(Refine ([+ : i32]) (and (s32>= + 0) (= (+ (u32->nat +) 1) 3)))))
    (define two-renamed (normalize-stack-type #'(Refine ([x : i32]) (and (s32>= x 0) (= (+ (u32->nat x) 1) 3)))))
    (define four-t (normalize-stack-type #'(Refine ([- : i32]) (and (s32>= - 0) (= (+ (u32->nat -) 1) 5)))))
    (check-true (refine-alpha-equal? two-t two-renamed))
    (check-false (refine-alpha-equal? two-t four-t))
    (check-equal? (type-datum two-t) '(Refine ([+ : i32]) (and (>= + 0) (= (+ (u32->nat +) 1) 3))))
    (check-equal? (type-datum four-t) '(Refine ([- : i32]) (and (>= - 0) (= (+ (u32->nat -) 1) 5))))
    ;; Negative test across Box container (exercises invariant type equality, not just scalar implication):
    (check-rejected
     '((define-type Two (Refine ([+ : i32]) (and (s32>= + 0) (= (+ (u32->nat +) 1) 3))))
       (define-type Four (Refine ([- : i32]) (and (s32>= - 0) (= (+ (u32->nat -) 1) 5))))
       (: use-four (→ Four i32))
       (define (use-four x) (ann x (Refine ([v : i32]) (i32= v 4))))
       (: probe (→ i32))
       (define (probe)
         (let*-values ([(d) (ann (ebox) (Empty-Boxof Two))]
                       [(b) (put d (ann 2 Two))]
                       [(r n) (take (ann b (Box Four)))]
                       [(_) (debox r)])
           (use-four n))))
     #rx"expected \\(Box \\(Refine"))

  (test-case "Refinement binders resolve by syntax identity under macros when caller shares the printed name"
    ;; Equal value passes:
    (define checked
      (compile-datums-checked
       '((define-syntax-rule (same-as v outer)
           (ann v (Refine ([x : i32]) (i32= x outer))))
         (: probe (→ i32))
         (define (probe)
           (let ([x 7])
             (same-as 7 x))))))
    (check-equal? (eval-pre-racket-export checked 'probe) (eval-ok '(7)))
    ;; Unequal value is rejected as refuted (must not turn (= x outer) into tautology (= x x)):
    (check-rejected
     '((define-syntax-rule (same-as v outer)
         (ann v (Refine ([x : i32]) (i32= x outer))))
       (: probe (→ i32))
       (define (probe)
         (let ([x 7])
           (same-as 1 x))))
     #rx"refinement failed \\(refuted\\)")
    ;; Unbound use-site identifier sharing the binder's spelling must be rejected as unbound:
    (check-rejected
     '((define-syntax-rule (same-as v outer)
         (ann v (Refine ([x : i32]) (i32= x outer))))
       (: probe (→ i32))
       (define (probe)
         (same-as 1 x)))
     #rx"unbound variable")
    ;; Unbound macro-template identifier sharing a caller local's spelling must be rejected as unbound:
    (check-rejected
     '((define-syntax-rule (other-as v)
         (ann v (Refine ([w : i32]) (i32= w x))))
       (: probe (→ i32))
       (define (probe)
         (let ([x 7])
           (other-as 7))))
     #rx"unbound variable")
    ;; Astra review: inst-at Refine must not capture caller's local variable by spelling:
    (check-rejected
     '((: ident (All ([a : Reg]) (→ a a)))
       (define (ident v) v)
       (define-syntax-rule (same rhs outer)
         ((inst-at ident 0 (Refine ([x : i32]) (i32= x outer))) rhs))
       (: probe (→ i32))
       (define (probe)
         (let ([x 7])
           (same 9 x))))
     #rx"unbound variable")
    ;; Alpha-renamed binder in inst-at rejects identically as unbound:
    (check-rejected
     '((: ident (All ([a : Reg]) (→ a a)))
       (define (ident v) v)
       (define-syntax-rule (same rhs outer)
         ((inst-at ident 0 (Refine ([q : i32]) (i32= q outer))) rhs))
       (: probe (→ i32))
       (define (probe)
         (let ([x 7])
           (same 9 x))))
     #rx"unbound variable")
    ;; Closed Refine in inst-at continues to compile and evaluate cleanly:
    (define closed-inst
      (compile-datums-checked
       '((: ident (All ([a : Reg]) (→ a a)))
         (define (ident v) v)
         (: probe (→ i32))
         (define (probe)
           (let ([x 7])
             ((inst-at ident 0 (Refine ([x : i32]) (i32= x x))) 9))))))
    (check-equal? (eval-pre-racket-export closed-inst 'probe) (eval-ok '(9))))

  (test-case "Inferred branch types widen to i32 across if and match without imposing a sibling refinement"
    (define checked
      (compile-datums-checked
       '((define-type Positive (Refine ([v : i32]) (s32> v 0)))
         (struct left () #:type-name Left)
         (struct right () #:type-name Right)
         (define-type Choice (⊕ Left Right))

         (: f-if (→ Boolean i32))
         (define (f-if b)
           (let ([x (if b (ann 1 Positive) 0)]) x))

         (: f-if-swap (→ Boolean i32))
         (define (f-if-swap b)
           (let ([x (if b 0 (ann 1 Positive))]) x))

         (: f-match-sum (→ Choice i32))
         (define (f-match-sum c)
           (let ([x (match+ c
                      [(left) (ann 1 Positive)]
                      [(right) 0])])
             x))

         (: f-match-fin (→ 2 i32))
         (define (f-match-fin tag)
           (let ([x (match tag
                      [(variant 0 _) (ann 1 Positive)]
                      [(variant 1 _) 0])])
             x))

         (: probe (→ (Values i32 i32 i32 i32 i32 i32 i32 i32)))
         (define (probe)
           (values (f-if #t) (f-if #f)
                   (f-if-swap #t) (f-if-swap #f)
                   (f-match-sum (variant 0 (left)))
                   (f-match-sum (variant 1 (right)))
                   (f-match-fin (variant 0 (list)))
                   (f-match-fin (variant 1 (list))))))))
    (check-equal? (eval-pre-racket-export checked 'probe)
                  (eval-ok '(1 0 0 1 1 0 1 0)))
    ;; Enclosing expected refinement must still enforce both arms:
    (check-rejected
     '((define-type Positive (Refine ([v : i32]) (s32> v 0)))
       (: bad-if (→ Boolean Positive))
       (define (bad-if b)
         (if b (ann 1 Positive) 0)))
     #rx"refinement failed \\(refuted\\)")
    (check-rejected
     '((define-type Positive (Refine ([v : i32]) (s32> v 0)))
       (: bad-match (→ 2 Positive))
       (define (bad-match tag)
         (match tag
           [(variant 0 _) (ann 1 Positive)]
           [(variant 1 _) 0])))
     #rx"refinement failed \\(refuted\\)"))

  (test-case "Identical refinements returned by both arms through values and let are preserved"
    (define checked
      (compile-datums-checked
       '((define-type Positive (Refine ([v : i32]) (s32> v 0)))
         (: f-values (→ Boolean i32))
         (define (f-values b)
           (let-values ([(x y) (if b
                                   (values (ann 1 Positive) 12)
                                   (values (ann 2 Positive) 12))])
             (ann x Positive)))
         (: f-let (→ Boolean i32))
         (define (f-let b)
           (let ([x (if b
                        (ann 1 Positive)
                        (let ([z (ann 2 Positive)]) z))])
             (ann x Positive)))
         (: f-match-values (→ 2 i32))
         (define (f-match-values tag)
           (let-values ([(x y) (match tag
                                 [(variant 0 _) (values (ann 3 Positive) 10)]
                                 [(variant 1 _) (values (ann 4 Positive) 20)])])
             (ann x Positive)))
         (: f-variant0 (→ Boolean i32))
         (define (f-variant0 b)
           (let ([x (ann (if b (variant 0 (ann 1 Positive)) (variant 0 (ann 2 Positive)))
                         (⊕ Positive))])
             (match x [(variant 0 p) (ann p Positive)])))
         (: f-variant0-mixed (→ Boolean i32))
         (define (f-variant0-mixed b)
           (let ([x (if b (ann 1 Positive) (ann 2 Positive))])
             x))
         (: mk-box-from-values (→ (Box i32)))
         (define (mk-box-from-values)
           (put (ebox) (values (ann 1 Positive))))
         (: mk-box-direct (→ (Box i32)))
         (define (mk-box-direct)
           (put (ebox) (ann 5 Positive)))
         (: unbox-i32 (→ (Box i32) i32))
         (define (unbox-i32 b)
           (let*-values ([(eb v) (take b)])
             (debox eb)
             v))
         (: probe (→ (Values i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32)))
         (define (probe)
           (values (f-values #t) (f-values #f)
                   (f-let #t) (f-let #f)
                   (f-match-values (variant 0 (list)))
                   (f-match-values (variant 1 (list)))
                   (f-variant0 #t) (f-variant0 #f)
                   (f-variant0-mixed #t) (f-variant0-mixed #f)
                   (unbox-i32 (mk-box-from-values))
                   (unbox-i32 (mk-box-direct)))))))
    (check-equal? (eval-pre-racket-export checked 'probe)
                  (eval-ok '(1 2 1 2 3 4 1 2 1 2 1 5)))
    ;; Existing typed box remains invariant (cannot coerce Box Positive to Box i32):
    (check-rejected
     '((define-type Positive (Refine ([v : i32]) (s32> v 0)))
       (: bad-box (→ (Box i32)))
       (define (bad-box)
         (let ([d (ann (ebox) (Empty-Boxof Positive))])
           (put d (ann 1 Positive)))))
     #rx"expected \\(Box i32\\)")
    ;; Unreachable payload after annotated absurd in fresh put must not fail refinement proof:
    (check-not-exn
     (λ ()
       (compile-datums
        '((define-type Positive (Refine ([v : i32]) (s32> v 0)))
          (: diverge (→ Nothing))
          (define (diverge) (diverge))
          (: f (→ (Box (List i32 Positive))))
          (define (f)
            (put (ebox) (list (ann (absurd (diverge)) i32) 0)))))))
    ;; Ordering control: reachable bad payload before annotated absurd must still be rejected:
    (check-rejected
     '((define-type Positive (Refine ([v : i32]) (s32> v 0)))
       (: diverge (→ Nothing))
       (define (diverge) (diverge))
       (: f (→ (Box (List Positive i32))))
       (define (f)
         (put (ebox) (list 0 (ann (absurd (diverge)) i32)))))
     #rx"list element: refinement failed \\(refuted\\)")
    ;; Non-returning annotated absurd argument itself never produces a value for scalar proof:
    (check-not-exn
     (λ ()
       (compile-datums
        '((define-type Positive (Refine ([v : i32]) (s32> v 0)))
          (: needs-positive (→ Positive i32))
          (define (needs-positive x) x)
          (: diverge (→ Nothing))
          (define (diverge) (diverge))
          (: dead-put (→ (Box Positive)))
          (define (dead-put)
            (put (ebox) (ann (absurd (diverge)) i32)))
          (: dead-call (→ i32))
          (define (dead-call)
            (needs-positive (ann (absurd (diverge)) i32)))))))))
