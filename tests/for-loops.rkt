#lang racket/base

(require racket/file
         racket/match
         racket/port
         racket/runtime-path
         racket/string
         racket/system
         rackunit
         "../main.rkt"
         "../eval.rkt")

(define-runtime-path repo-root "..")

(define wat2wasm (find-executable-path "wat2wasm"))
(define wasm-validate (find-executable-path "wasm-validate"))
(define wasm-interp (find-executable-path "wasm-interp"))

(define (compile-datums forms #:tier [tier 'main] #:opt? [opt? #t])
  (compile-pre-racket (map (λ (f) (datum->syntax #f f)) forms) #:tier tier #:opt? opt?))

(define (compile-datums-checked forms #:tier [tier 'main])
  (compile-pre-racket-checked (map (λ (f) (datum->syntax #f f)) forms) #:tier tier))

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

(define (check-path-a-and-c! forms expected-alist #:tier [tier 'main] #:fuel [fuel 500000])
  (define checked (compile-datums-checked forms #:tier tier))
  (define actual-a (eval-pre-racket-exports checked #:fuel fuel))
  (for ([entry (in-list expected-alist)])
    (match-define (cons fn-name want) entry)
    (check-equal? (cdr (assoc fn-name actual-a)) want
                  (format "Path A mismatch for ~a" fn-name)))
  (when (and wat2wasm wasm-validate wasm-interp)
    (for ([opt? (in-list '(#f #t))])
      (define wat (compile-datums forms #:tier tier #:opt? opt?))
      (define tmp-dir (make-temporary-file "pre-racket-for-~a" 'directory))
      (dynamic-wind
        void
        (λ ()
          (define wat-path (build-path tmp-dir "prog.wat"))
          (define wasm-path (build-path tmp-dir "prog.wasm"))
          (call-with-output-file wat-path (λ (out) (display wat out)) #:exists 'truncate)
          (define-values (ok1 _out1 err1) (run-process wat2wasm (list (path->string wat-path) "-o" (path->string wasm-path))))
          (check-true ok1 (format "wat2wasm failed (opt?=~a): ~a" opt? err1))
          (define-values (ok2 _out2 err2) (run-process wasm-validate (list (path->string wasm-path))))
          (check-true ok2 (format "wasm-validate failed (opt?=~a): ~a" opt? err2))
          (define-values (ok3 out3 err3) (run-process wasm-interp (list "--run-all-exports" (path->string wasm-path))))
          (check-true ok3 (format "wasm-interp failed (opt?=~a): ~a" opt? err3))
          (define actual-c (parse-wabt-output out3))
          (for ([entry (in-list expected-alist)])
            (match-define (cons fn-name want) entry)
            (check-equal? (hash-ref actual-c fn-name 'missing) want
                          (format "WABT mismatch for ~a (opt?=~a)" fn-name opt?))))
        (λ () (delete-directory/files tmp-dir))))))

(define (check-reject! forms pattern #:tier [tier 'main])
  (check-exn (λ (e)
               (and (exn:fail:syntax? e)
                    (regexp-match? pattern (exn-message e))))
             (λ () (compile-datums-checked forms #:tier tier))
             (format "Expected syntax error matching ~a" pattern)))

(module+ test
  (test-case "for/fold with in-range (1-arg, 2-arg, 3-arg, empty, negative)"
    (check-path-a-and-c!
     '((: sum-to (→ (Refine [n : i32] (>= n 0)) i32))
       (define (sum-to n)
         (for/fold ([acc 0]) ([i (in-range n)])
           (define idx (ann i (Refine [k : i32] (and (>= k 0) (< k n)))))
           (i32+ acc idx)))
       (: sum-range (→ i32 i32 i32))
       (define (sum-range start end)
         (for/fold ([acc 0]) ([i (in-range start end)])
           (define idx (ann i (Refine [k : i32] (and (>= k start) (< k end)))))
           (i32+ acc idx)))
       (: sum-step-pos (→ (Refine [n : i32] (<= n 1000)) i32))
       (define (sum-step-pos n)
         (for/fold ([acc 0]) ([i (in-range 1 n 3)])
           (i32+ acc i)))
       (: sum-step-neg (→ i32))
       (define (sum-step-neg)
         (for/fold ([acc 0]) ([i (in-range 10 0 -2)])
           (i32+ (i32* acc 100) i)))
       (: t-sum-to (→ i32))
       (define (t-sum-to) (sum-to 10))
       (: t-sum-zero (→ i32))
       (define (t-sum-zero) (sum-to 0))
       (: t-range-normal (→ i32))
       (define (t-range-normal) (sum-range -3 4))
       (: t-range-empty (→ i32))
       (define (t-range-empty) (sum-range 5 2))
       (: t-step-pos (→ i32))
       (define (t-step-pos) (sum-step-pos 10))
       (: t-step-neg (→ i32))
       (define (t-step-neg) (sum-step-neg)))
     (list (cons "t-sum-to" (eval-ok '(45)))
           (cons "t-sum-zero" (eval-ok '(0)))
           (cons "t-range-normal" (eval-ok '(0)))
           (cons "t-range-empty" (eval-ok '(0)))
           (cons "t-step-pos" (eval-ok '(12)))       ;; 1 + 4 + 7 = 12
           (cons "t-step-neg" (eval-ok '(1008060402)))))) ;; 10,8,6,4,2

  (test-case "for/foldr order-sensitive in-range (1-arg, 2-arg, step -1, const step > 1)"
    (check-path-a-and-c!
     '((: rev-digits (→ i32))
       (define (rev-digits)
         (for/foldr ([acc 0]) ([i (in-range 1 5)])
           (i32+ (i32* acc 10) i)))
       (: rev-empty (→ i32))
       (define (rev-empty)
         (for/foldr ([acc 77]) ([i (in-range 5 2)])
           (i32+ acc i)))
       (: rev-neg-step (→ i32))
       (define (rev-neg-step)
         ;; (in-range 4 0 -1) yields 4,3,2,1; foldr visits 1,2,3,4
         (for/foldr ([acc 0]) ([i (in-range 4 0 -1)])
           (i32+ (i32* acc 10) i)))
       (: rev-const-step (→ i32))
       (define (rev-const-step)
         ;; (in-range 1 10 3) yields 1,4,7; foldr visits 7,4,1
         (for/foldr ([acc 0]) ([i (in-range 1 10 3)])
           (i32+ (i32* acc 10) i))))
     (list (cons "rev-digits" (eval-ok '(4321)))
           (cons "rev-empty" (eval-ok '(77)))
           (cons "rev-neg-step" (eval-ok '(1234)))
           (cons "rev-const-step" (eval-ok '(741))))))

  (test-case "read-only View vector iteration: direct, in-vector, sub-range, polymorphic #:length"
    (check-path-a-and-c!
     '((: sum-poly (∀ ([n : Nat] [e : Nat] [p : Prov])
                     (→ (View (Slice p i32 n e)) (Refine [len : i32] (= len n)) i32)))
       (define (sum-poly v len)
         (for/fold ([acc 0]) #:length len ([x v])
           (i32+ acc x)))
       (: t-view-ops (→ i32))
       (define (t-view-ops)
         (define v (for/vector ([i (in-range 5)]) (i32+ i 1)))
         ;; v = [1, 2, 3, 4, 5]
         (define s1 (view (v) (for/fold ([acc 0]) ([x v]) (i32+ acc x))))
         (define s2 (view (v) (for/fold ([acc 0]) ([x (in-vector v)]) (i32+ acc x))))
         (define s3 (view (v) (for/fold ([acc 0]) ([x (in-vector v 1 4)]) (i32+ (i32* acc 10) x))))
         (define s4 (view (v) (for/foldr ([acc 0]) ([x (in-vector v 1 4)]) (i32+ (i32* acc 10) x))))
         (define s5 (view (v) (sum-poly v 5)))
         ;; Drop v via for/foldr
         (define empty-v (for/foldr () ([_x v]) (void)))
         (drop-empty-vector! empty-v)
         ;; s1=15, s2=15, s3=234, s4=432, s5=15 => 15+15+234+432+15 = 711
         (i32+ s1 (i32+ s2 (i32+ s3 (i32+ s4 s5))))))
     (list (cons "t-view-ops" (eval-ok '(711))))))

  (test-case "owned Slice consumption in for/foldr (linear Box, multi-owned lockstep, polymorphic, 0-acc)"
    (check-path-a-and-c!
     '((: consume-poly-boxes (∀ ([n : Nat] [e : Nat] [p : Prov])
                               (→ (Slice p (Box i32) n e)
                                  (Refine [len : i32] (= len n))
                                  (Values (Slice p (Box i32) 0 (+ n e)) i32))))
       (define (consume-poly-boxes v len)
         (for/foldr ([acc 0]) #:length len ([b v])
           (define x (take! b))
           (debox! b)
           (i32+ (i32* acc 10) x)))
       (: t-owned-single (→ i32))
       (define (t-owned-single)
         (define v (for/vector ([i (in-range 4)]) (put (ebox) (i32+ i 1))))
         (define-values (ev res) (consume-poly-boxes v 4))
         (drop-empty-vector! ev)
         res)
       (: t-owned-lockstep (→ i32))
       (define (t-owned-lockstep)
         (define v1 (for/vector ([i (in-range 3)]) (put (ebox) (i32+ i 1))))
         (define v2 (for/vector ([i (in-range 3)]) (put (ebox) (i32* (i32+ i 1) 10))))
         (define-values (ev1 ev2 sum)
           (for/foldr ([acc 0]) ([b1 v1] [b2 v2] [k (in-range 3)])
             (define x1 (take! b1))
             (debox! b1)
             (define x2 (take! b2))
             (debox! b2)
             (i32+ acc (i32+ (i32* x1 x2) k))))
         (drop-empty-vector! ev1)
         (drop-empty-vector! ev2)
         ;; k=2: 3*30+2=92, k=1: 2*20+1=41, k=0: 1*10+0=10 => 143
         sum)
       (: t-owned-zero-acc (→ i32))
       (define (t-owned-zero-acc)
         (define v (for/vector ([i (in-range 3)]) (put (ebox) i)))
         (define ev
           (for/foldr () ([b v])
             (define _ (take! b))
             (debox! b)
             (void)))
         (drop-empty-vector! ev)
         99))
     (list (cons "t-owned-single" (eval-ok '(4321)))
           (cons "t-owned-lockstep" (eval-ok '(143)))
           (cons "t-owned-zero-acc" (eval-ok '(99))))))

  (test-case "irrefutable patterns, parallel accumulators, internal define/set!, nested loops, match cloning"
    (check-path-a-and-c!
     '((struct Point ([x : i32] [y : i32]))
       (: fib (→ (Refine [n : i32] (>= n 0)) i32))
       (define (fib n)
         (define-values (a _b)
           (for/fold ([a 0] [b 1]) ([_i (in-range n)])
             (values b (i32+ a b))))
         a)
       (: acc-list-pat (→ i32))
       (define (acc-list-pat)
         (match-define (list a b)
           (for/fold ([(list x y) (list 0 1)]) ([_i (in-range 6)])
             (list y (i32+ x y))))
         (i32+ a b))
       (: acc-struct-pat (→ i32))
       (define (acc-struct-pat)
         (define pts (for/vector ([i (in-range 4)]) (Point i (i32* i 2))))
         (define res
           (view (pts)
             (for/fold ([(Point sx sy) (Point 0 0)]) ([(Point px py) pts])
               (set! sx (i32+ sx px))
               (set! sy (i32+ sy py))
               (Point sx sy))))
         (define ev (for/foldr () ([_p pts]) (void)))
         (drop-empty-vector! ev)
         (match-define (Point fx fy) res)
         ;; sx = 0+1+2+3 = 6, sy = 0+2+4+6 = 12 => 18
         (i32+ fx fy))
       (: nested-and-match (→ i32 i32))
       (define (nested-and-match tag)
         (match tag
           [0 (for/fold ([s 0]) ([i (in-range 4)])
                (define row (for/fold ([r 0]) ([j (in-range 3)]) (i32+ r (i32+ i j))))
                (i32+ s row))]
           [_ 0]))
       (: t-fib (→ i32))
       (define (t-fib) (fib 10))
       (: t-acc-list (→ i32))
       (define (t-acc-list) (acc-list-pat))
       (: t-acc-struct (→ i32))
       (define (t-acc-struct) (acc-struct-pat))
       (: t-nested (→ i32))
       (define (t-nested) (nested-and-match 0)))
     (list (cons "t-fib" (eval-ok '(55)))
           (cons "t-acc-list" (eval-ok '(21)))
           (cons "t-acc-struct" (eval-ok '(18)))
           (cons "t-nested" (eval-ok '(30))))))

  (test-case "for/vector with lockstep, #:length, cap=0, and O(1) stack depth loop"
    (check-path-a-and-c!
     '((: t-for-vector (→ i32))
       (define (t-for-vector)
         (define v0 (for/vector ([i (in-range 0)]) (i32+ i 1)))
         (drop-empty-vector! v0)
         (define a (for/vector #:length 4 ([i (in-range 10 14)]) i))
         (define b (for/vector ([i (in-range 4)]) (i32* i 10)))
         (define c (view (a b)
                     (for/vector ([x a] [y b]) (i32+ x y))))
         (define sum (view (c) (for/fold ([s 0]) ([z c]) (i32+ s z))))
         (define ea (for/foldr () ([_ a]) (void)))
         (define eb (for/foldr () ([_ b]) (void)))
         (define ec (for/foldr () ([_ c]) (void)))
         (drop-empty-vector! ea)
         (drop-empty-vector! eb)
         (drop-empty-vector! ec)
         ;; a=[10,11,12,13], b=[0,10,20,30], c=[10,21,32,43] => sum = 106
         sum)
       (: t-compound-bounds (→ (Refine [x : i32] (and (>= x 0) (<= x 100))) i32))
       (define (t-compound-bounds x)
         ;; Compound start/end in for/vector must not leak internal binders into vector elem type
         (define v (for/vector #:length 4 ([i (in-range (i32+ x 0) (i32+ x 4))]) i))
         (define-values (ev sum) (for/foldr ([s 0]) ([e v]) (i32+ s e)))
         (drop-empty-vector! ev)
         sum)
       (: t-call-compound (→ i32))
       (define (t-call-compound) (t-compound-bounds 10))
       (: t-outer-once (→ i32))
       (define (t-outer-once)
         (define b (put (ebox) (ann 5 (Refine [k : i32] (>= k 0)))))
         (define res (for/fold ([s 0]) ([i (in-range (take! b))]) (i32+ s i)))
         (debox! b)
         res)
       (: t-deep-loop (→ i32))
       (define (t-deep-loop)
         (for/fold ([s 0]) ([i (in-range 5000)])
           (i32+ s 1))))
     (list (cons "t-for-vector" (eval-ok '(106)))
           (cons "t-call-compound" (eval-ok '(46)))
           (cons "t-outer-once" (eval-ok '(10)))
           (cons "t-deep-loop" (eval-ok '(5000))))
     #:fuel 2000000)
    ;; Verify direct Wasm loop lowering under #:opt? #f
    (define wat
      (compile-datums
       '((: deep (→ i32))
         (define (deep) (for/fold ([s 0]) ([i (in-range 5000)]) (i32+ s 1))))
       #:opt? #f))
    (check-true (regexp-match? #rx"[(]loop[ \n\t]" wat) "for/fold must lower to a direct Wasm loop"))

  (test-case "tier boundaries and standalone sequence forms rejected"
    (check-reject! '((: f (→ i32)) (define (f) (for/fold ([s 0]) ([i (in-range 3)]) s)))
                   #rx"for/fold" #:tier 'kernel)
    (check-reject! '((: f (→ i32)) (define (f) (for/foldr ([s 0]) ([i (in-range 3)]) s)))
                   #rx"for/foldr" #:tier 'kernel)
    (check-reject! '((: f (→ (Vectorof i32 3 0))) (define (f) (for/vector ([i (in-range 3)]) i)))
                   #rx"for/vector" #:tier 'kernel)
    (check-reject! '((: f (→ i32)) (define (f) (in-range 3)))
                   #rx"in-range")
    (check-reject! '((: f (→ (View (Vectorof i32 3 0)) i32)) (define (f v) (in-vector v)))
                   #rx"in-vector"))

  (test-case "negative soundness tests"
    ;; Owned Slice in for/fold and for/vector
    (check-reject! '((: f (→ (Vectorof i32 3 0) i32))
                     (define (f v) (for/fold ([s 0]) ([x v]) (i32+ s x))))
                   #rx"for/fold cannot consume an owned vector/slice")
    (check-reject! '((: f (→ (Vectorof i32 3 0) (Vectorof i32 3 0)))
                     (define (f v) (for/vector ([x v]) x)))
                   #rx"for/vector cannot consume an owned vector/slice")
    ;; Sub-range in-vector on owned Slice in for/foldr
    (check-reject! '((: f (→ (Vectorof i32 3 0) i32))
                     (define (f v) (for/foldr ([s 0]) ([x (in-vector v 0 2)]) (i32+ s x))))
                   #rx"in-vector with start/stop requires a [(]View [(]Slice")
    ;; Missing #:length on non-constant Nat vector
    (check-reject! '((: f (∀ ([n : Nat] [e : Nat] [p : Prov]) (→ (View (Slice p i32 n e)) i32)))
                     (define (f v) (for/fold ([s 0]) ([x v]) (i32+ s x))))
                   #rx"requires #:length")
    ;; Mismatched lockstep lengths
    (check-reject! '((: f (→ i32))
                     (define (f) (for/fold ([s 0]) ([i (in-range 3)] [j (in-range 4)]) (i32+ s (i32+ i j)))))
                   #rx"length does not match")
    (check-reject! '((: f (→ (View (Vectorof i32 4 0)) i32))
                     (define (f v) (for/fold ([s 0]) #:length 3 ([x v]) (i32+ s x))))
                   #rx"vector length does not match")
    ;; Unproved in-range n >= 0
    (check-reject! '((: f (→ i32 i32))
                     (define (f n) (for/fold ([s 0]) ([i (in-range n)]) (i32+ s i))))
                   #rx"upper bound must be provably >= 0")
    ;; step = 0, non-constant step, overflowing step
    (check-reject! '((: f (→ i32))
                     (define (f) (for/fold ([s 0]) ([i (in-range 0 10 0)]) (i32+ s i))))
                   #rx"step cannot be 0")
    (check-reject! '((: f (→ i32 i32))
                     (define (f st) (for/fold ([s 0]) ([i (in-range 0 10 st)]) (i32+ s i))))
                   #rx"compile-time non-zero integer constant")
    (check-reject! '((: f (→ i32 i32))
                     (define (f n) (for/fold ([s 0]) ([i (in-range 0 n 2)]) (i32+ s i))))
                   #rx"overflow-free")
    ;; Out-of-bounds in-vector sub-range
    (check-reject! '((: f (→ (View (Vectorof i32 3 0)) i32))
                     (define (f v) (for/fold ([s 0]) ([x (in-vector v 0 5)]) (i32+ s x))))
                   #rx"sub-range bounds must satisfy")
    (check-reject! '((: f (→ (View (Vectorof i32 3 0)) i32))
                     (define (f v) (for/fold ([s 0]) ([x (in-vector v 2 1)]) (i32+ s x))))
                   #rx"sub-range bounds must satisfy")
    ;; Non-constant capacity in for/vector
    (check-reject! '((: f (→ (Refine [n : i32] (>= n 0)) (Vectorof i32 3 0)))
                     (define (f n) (for/vector ([i (in-range n)]) i)))
                   #rx"compile-time non-negative integer constant")
    ;; Refutable patterns in accumulator or sequence
    (check-reject! '((: f (→ i32))
                     (define (f) (for/fold ([0 0]) ([i (in-range 3)]) i)))
                   #rx"non-exhaustive match")
    (check-reject! '((: f (→ i32))
                     (define (f) (for/fold ([s 0]) ([0 (in-range 3)]) s)))
                   #rx"non-exhaustive match")
    ;; Unconsumed linear element in owned for/foldr
    (check-reject! '((: f (→ (Vectorof (Box i32) 3 0) (Values (Vectorof (Box i32) 0 3) i32)))
                     (define (f v) (for/foldr ([s 0]) ([b v]) s)))
                   #rx"unused linear")
    (check-reject! '((: f (→ (Vectorof (Box i32) 3 0) (Values (Vectorof (Box i32) 0 3) i32)))
                     (define (f v) (for/foldr ([s 0]) ([_ v]) s)))
                   #rx"unused linear")
    ;; set! on outer variable across for/fold boundary
    (check-reject! '((: f (→ i32))
                     (define (f)
                       (define outer 0)
                       (for/fold ([s 0]) ([i (in-range 3)])
                         (set! outer i)
                         (i32+ s i))))
                   #rx"cannot mutate outer binding")
    ;; Capturing outer owned linear binding inside for/fold
    (check-reject! '((: f (→ (Box i32) i32))
                     (define (f b)
                       (for/fold ([s 0]) ([i (in-range 3)])
                         (define-values (eb x) (take b))
                         (debox eb)
                         (i32+ s x))))
                   #rx"cannot capture outer owned linear binding")))
