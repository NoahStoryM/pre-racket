#lang racket/base

(require racket/file
         racket/match
         racket/port
         racket/runtime-path
         racket/string
         racket/system
         rackunit
         pre-racket
         pre-racket/eval
         (only-in "support.rkt" require-or-find-wabt))

(define repo-root (collection-path "pre-racket"))

(define-values (wat2wasm wasm-validate wasm-interp)
  (require-or-find-wabt "set-bang Path C checks"))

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
      (define tmp-dir (make-temporary-file "pre-racket-setb-~a" 'directory))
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

(define (reject label rx forms #:tier [tier 'main])
  (test-case label
    (check-exn
     (λ (e) (and (exn:fail:syntax? e) (regexp-match? rx (exn-message e))))
     (λ () (compile-datums forms #:tier tier)))))

(module+ test
  ;; ------------------------------------------------------------------
  ;; Positive differential tests (Path A <-> WABT opt?=#f/#t)
  ;; ------------------------------------------------------------------
  (test-case "unified set! in kernel tier: Copy updates, self-ref, and consumed linear rebind"
    (define prog
      '((: test-kernel-set (→ i32))
        (define (test-kernel-set)
          (define x 10)
          (define snap x)
          (set! x (i32+ x 5))
          (set! x (i32* x 2))
          (define eb (ann (ebox) (EBox i32)))
          (set! eb (put eb x))
          (define-values (eb2 v) (take eb))
          (debox eb2)
          (i32+ snap v))))
    (check-path-a-and-c! prog `(("test-kernel-set" . ,(eval-ok '(40)))) #:tier 'kernel))

  (test-case "set! across slot widths, snapshot alias safety, and consumed linear re-allocation"
    (define prog
      '((: test-slot-widths (→ i32))
        (define (test-slot-widths)
          (define x 7)
          (define y x)
          (set! x (list 10 20))
          (match-define (list a b) x)
          (set! x (void))
          (set! x (i32+ (i32+ y a) b))
          x)
        (: test-rebind-consumed (→ i32))
        (define (test-rebind-consumed)
          (define eb (ann (ebox) (EBox i32)))
          (put! eb 11)
          (define v1 (take! eb))
          (debox! eb)
          ;; eb is now consumed; set! can rebind it to a fresh allocation
          (set! eb (ann (ebox) (EBox i32)))
          (put! eb 31)
          (define v2 (take! eb))
          (debox! eb)
          (i32+ v1 v2))))
    (check-path-a-and-c! prog
                         `(("test-slot-widths" . ,(eval-ok '(37)))
                           ("test-rebind-consumed" . ,(eval-ok '(42))))))

  (test-case "all Box ! primitives: put!, box-set!, swap!, take!, debox! (scalar, struct, and linear payload)"
    (define prog
      '((struct Pair ([a : i32] [b : i32]))
        (: test-box-ops (→ i32))
        (define (test-box-ops)
          (define b (ann (ebox) (EBox i32)))
          (put! b 10)
          (box-set! b 20)
          (define old (swap! b 35))
          (define cur (take! b))
          (debox! b)
          (i32+ old cur))
        (: test-box-struct (→ i32))
        (define (test-box-struct)
          (define p (ann (ebox) (EBox Pair)))
          (put! p (Pair 1 2))
          (box-set! p (Pair 10 20))
          (match-define (Pair o1 o2) (swap! p (Pair 3 4)))
          (match-define (Pair c1 c2) (take! p))
          (debox! p)
          (i32+ (i32+ o1 o2) (i32+ c1 c2)))
        (: test-box-linear-payload (→ i32))
        (define (test-box-linear-payload)
          (define inner1 (ann (ebox) (EBox i32)))
          (put! inner1 100)
          (define inner2 (ann (ebox) (EBox i32)))
          (put! inner2 23)
          (define outer (ann (ebox) (EBox (Box i32))))
          (put! outer inner1)
          (define old-inner (swap! outer inner2))
          (define v1 (take! old-inner))
          (debox! old-inner)
          (define cur-inner (take! outer))
          (debox! outer)
          (define v2 (take! cur-inner))
          (debox! cur-inner)
          (i32+ v1 v2))))
    (check-path-a-and-c! prog
                         `(("test-box-ops" . ,(eval-ok '(55)))
                           ("test-box-struct" . ,(eval-ok '(37)))
                           ("test-box-linear-payload" . ,(eval-ok '(123))))))

  (test-case "all Vector ! primitives: vector-push!, vector-set!, vector-swap!, vector-pop!, drop-empty-vector! (const, struct, ZST, slices)"
    (define prog
      '((struct Pt ([x : i32] [y : i32]))
        (: test-vec-const (→ i32))
        (define (test-vec-const)
          (define v (ann (empty-vector) (Empty-Vectorof i32 3)))
          (vector-push! v 0 10)
          (vector-push! v 1 20)
          (vector-push! v 2 30)
          (vector-set! v 1 200)
          (define old2 (vector-swap! v 2 300))
          (define a (vector-pop! v 3))
          (define b (vector-pop! v 2))
          (define c (vector-pop! v 1))
          (drop-empty-vector! v)
          (i32+ (i32+ old2 a) (i32+ b c)))
        (: test-vec-struct (→ i32))
        (define (test-vec-struct)
          (define v (ann (empty-vector) (Empty-Vectorof Pt 2)))
          (vector-push! v 0 (Pt 1 2))
          (vector-push! v 1 (Pt 3 4))
          (vector-set! v 0 (Pt 10 20))
          (match-define (Pt ox oy) (vector-swap! v 1 (Pt 5 6)))
          (match-define (Pt p1x p1y) (vector-pop! v 2))
          (match-define (Pt p0x p0y) (vector-pop! v 1))
          (drop-empty-vector! v)
          (i32+ (i32+ (i32+ ox oy) (i32+ p1x p1y)) (i32+ p0x p0y)))
        (: test-vec-zst (→ i32))
        (define (test-vec-zst)
          (define v (ann (empty-vector) (Empty-Vectorof Void 2)))
          (vector-push! v 0 (void))
          (vector-push! v 1 (void))
          (vector-set! v 0 (void))
          (vector-swap! v 1 (void))
          (vector-pop! v 2)
          (vector-pop! v 1)
          (drop-empty-vector! v)
          99)
        (: test-vec-split-bang (→ i32))
        (define (test-vec-split-bang)
          (define v (ann (empty-vector) (Empty-Vectorof i32 4)))
          (vector-push! v 0 1)
          (vector-push! v 1 2)
          (vector-push! v 2 3)
          (vector-push! v 3 4)
          (define v2
            (let*-values ([(l r) (vector-split-at v 2)])
              (vector-set! l 0 10)
              (define old-r (vector-swap! r 1 40))
              (vector-set! r 0 (i32+ old-r 26))
              (vector-append l r)))
          (define s (view (v2)
                      (i32+ (i32+ (vector-ref v2 0) (vector-ref v2 1))
                            (i32+ (vector-ref v2 2) (vector-ref v2 3)))))
          (vector-pop! v2 4)
          (vector-pop! v2 3)
          (vector-pop! v2 2)
          (vector-pop! v2 1)
          (drop-empty-vector! v2)
          s)))
    (check-path-a-and-c! prog
                         `(("test-vec-const" . ,(eval-ok '(540)))
                           ("test-vec-struct" . ,(eval-ok '(48)))
                           ("test-vec-zst" . ,(eval-ok '(99)))
                           ("test-vec-split-bang" . ,(eval-ok '(82))))))

  (test-case "named-let + set! + ! primitives (imperative Nat-polymorphic fill, update, and drain)"
    (define prog
      '((: test-imperative-loop (→ i32))
        (define (test-imperative-loop)
          (define v0 (ann (empty-vector) (Empty-Vectorof i32 6)))
          (define filled
            (let fill #:forall ([f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))]) : (Vectorof i32 (+ f e) 0)
              ([v : (Vectorof i32 f e) v0]
               [i : (Refine ([k : i32]) (and (s32>= k 0) (i32= k f))) 0]
               [rem : (Refine ([k : i32]) (and (s32>= k 0) (i32= k e))) 6])
              (if (i32= rem 0)
                  v
                  (begin
                    (vector-push! v i (i32* (i32+ i 1) 10))
                    (set! i (i32+ i 1))
                    (set! rem (i32- rem 1))
                    (fill v i rem)))))
          ;; In-place double every element using dynamic vector-swap! + set!
          (define doubled
            (let upd : (Vectorof i32 6 0)
              ([v : (Vectorof i32 6 0) filled]
               [i : (Refine ([k : i32]) (and (s32>= k 0) (s32<= k 6))) 0])
              (if (i32= i 6)
                  v
                  (begin
                    (define cur (view (v) (vector-ref v i)))
                    (vector-set! v i (i32* cur 2))
                    (set! i (i32+ i 1))
                    (upd v i)))))
          ;; Drain and sum using vector-pop! + set!
          (define-values (empty-v total)
            (let drain #:forall ([f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))]) : (Values (Vectorof i32 0 (+ f e)) i32)
              ([v : (Vectorof i32 f e) doubled]
               [len : (Refine ([k : i32]) (and (s32>= k 0) (i32= k f))) 6]
               [acc : i32 0])
              (if (i32= len 0)
                  (values v acc)
                  (begin
                    (define x (vector-pop! v len))
                    (set! len (i32- len 1))
                    (set! acc (i32+ acc x))
                    (drain v len acc)))))
          (drop-empty-vector! empty-v)
          total)))
    ;; 2 * (10 + 20 + 30 + 40 + 50 + 60) = 420
    (check-path-a-and-c! prog `(("test-imperative-loop" . ,(eval-ok '(420))))))

  (test-case "branch joins for set! and ! across if, match, Dead branches, and Refine preservation"
    (define prog
      '((: branch-set (→ Boolean i32))
        (define (branch-set flag)
          (define x 1)
          (define eb (ann (ebox) (EBox i32)))
          (if flag
              (begin
                (set! x (ann 10 (Refine ([k : i32]) (s32> k 0))))
                (put! eb 100))
              (begin
                (set! x (ann 20 (Refine ([k : i32]) (s32> k 0))))
                (put! eb 200)))
          ;; Joined Refine (> k 0) is preserved!
          (define pos (ann x (Refine ([k : i32]) (s32> k 0))))
          (define v (take! eb))
          (debox! eb)
          (i32+ pos v))
        (: die (→ i32 0))
        (define (die n) (die n))
        (: branch-dead-join (→ Boolean i32))
        (define (branch-dead-join flag)
          (define eb (ann (ebox) (EBox i32)))
          (if flag
              (put! eb 77)
              (absurd (die 0)))
          (define v (take! eb))
          (debox! eb)
          v)
        (: branch-match-join (→ (⊕ i32 i32) i32))
        (define (branch-match-join s)
          (define acc 0)
          (define eb (ann (ebox) (EBox i32)))
          (match s
            [(variant 0 a)
             (set! acc (i32+ a 1))
             (put! eb acc)]
            [(variant 1 b)
             (set! acc (i32* b 2))
             (put! eb acc)])
          (define v (take! eb))
          (debox! eb)
          (i32+ acc v))
        (: test-branches (→ i32))
        (define (test-branches)
          (i32+ (i32+ (branch-set #t) (branch-set #f))
                (i32+ (branch-dead-join #t)
                      (branch-match-join (ann (variant 1 15) (⊕ i32 i32))))))))
    ;; 110 + 220 + 77 + 60 = 467
    (check-path-a-and-c! prog `(("test-branches" . ,(eval-ok '(467))))))

  (test-case "box-set! and vector-set! emit store without dead load in WAT"
    (define wat
      (compile-datums
       '((: f-box (→ (Box i32) i32 (Box i32)))
         (define (f-box b v)
           (box-set! b v)
           b)
         (: f-vec (→ (Vectorof i32 2 0) i32 (Vectorof i32 2 0)))
         (define (f-vec vec v)
           (vector-set! vec 1 v)
           vec))
       #:opt? #f))
    (check-true (regexp-match? #rx"i32\\.store" wat))
    (check-false (regexp-match? #rx"i32\\.load" wat)))

  ;; ------------------------------------------------------------------
  ;; Negative soundness tests
  ;; ------------------------------------------------------------------
  ;; 1. Target restrictions & kernel tier boundaries
  (reject "set! rejects top-level function target"
          #rx"cannot set!|unbound|local"
          '((: helper (→ i32))
            (define (helper) 1)
            (: bad (→ i32))
            (define (bad) (set! helper 2) 0)))

  (reject "set! rejects named-let loop name target"
          #rx"loop|local|set!"
          '((: bad (→ i32))
            (define (bad)
              (let loop : i32 ([i : i32 0])
                (set! loop 1)
                i))))

  (reject "set! rejects _ target"
          #rx"cannot|_|reserved|set!"
          '((: bad (→ i32))
            (define (bad) (set! _ 1) 0)))

  (reject "set! rejects unbound variable"
          #rx"local lexical variable|unbound"
          '((: bad (→ i32))
            (define (bad) (set! nope 1) 0)))

  (reject "! primitive rejects non-identifier first argument"
          #rx"identifier|variable|put!"
          '((: bad (→ i32))
            (define (bad)
              (put! (ann (ebox) (EBox i32)) 1)
              0)))

  (for ([op (in-list '(put! take! swap! box-set! debox! drop-empty-vector!
                       vector-push! vector-pop! vector-swap! vector-set!))])
    (reject (format "~a is rejected in kernel tier" op)
            #rx"not available in pre-racket/kernel"
            `((: bad (→ i32))
              (define (bad)
                (define x 0)
                (,op x)
                0))
            #:tier 'kernel))

  ;; 2. Post-RHS writability, linearity & Copy checks
  (reject "set! rejects overwriting live linear binding"
          #rx"cannot overwrite live non-Copy binding"
          '((: bad (→ i32))
            (define (bad)
              (define b (put (ann (ebox) (EBox i32)) 1))
              (set! b (put (ann (ebox) (EBox i32)) 2))
              (define v (take! b))
              (debox! b)
              v)))

  (reject "set! rejects leaking newly assigned linear value"
          #rx"unused linear binding"
          '((: bad (→ i32))
            (define (bad)
              (define x 0)
              (set! x (ann (ebox) (EBox i32)))
              0)))

  (reject "debox! followed by put! on consumed binding is rejected"
          #rx"linear binding already consumed"
          '((: bad (→ i32))
            (define (bad)
              (define eb (ann (ebox) (EBox i32)))
              (debox! eb)
              (put! eb 1)
              0)))

  (reject "drop-empty-vector! followed by vector-push! is rejected"
          #rx"linear binding already consumed"
          '((: bad (→ i32))
            (define (bad)
              (define v (ann (empty-vector) (Empty-Vectorof i32 2)))
              (drop-empty-vector! v)
              (vector-push! v 0 1)
              0)))

  (reject "box-set! rejects non-Copy linear element type"
          #rx"element type must be Copy"
          '((: bad (→ i32))
            (define (bad)
              (define b1 (put (ann (ebox) (EBox i32)) 1))
              (define b2 (put (ann (ebox) (EBox i32)) 2))
              (define outer (put (ann (ebox) (EBox (Box i32))) b1))
              (box-set! outer b2)
              (define cur (take! outer))
              (debox! outer)
              (define v (take! cur))
              (debox! cur)
              v)))

  (reject "vector-set! rejects non-Copy linear element type"
          #rx"element type must be Copy"
          '((: bad (→ i32))
            (define (bad)
              (define b1 (put (ann (ebox) (EBox i32)) 1))
              (define b2 (put (ann (ebox) (EBox i32)) 2))
              (define v (ann (empty-vector) (Empty-Vectorof (Box i32) 1)))
              (vector-push! v 0 b1)
              (vector-set! v 0 b2)
              (define cur (vector-pop! v 1))
              (drop-empty-vector! v)
              (define r (take! cur))
              (debox! cur)
              r)))

  (reject "drop-empty-vector! rejects non-empty vector"
          #rx"filled = 0|must be empty"
          '((: bad (→ i32))
            (define (bad)
              (define v (ann (empty-vector) (Empty-Vectorof i32 2)))
              (vector-push! v 0 1)
              (drop-empty-vector! v)
              0)))

  (reject "drop-empty-vector! rejects split slice (non-Root provenance)"
          #rx"only Root vectors|cannot free a slice"
          '((: bad (→ i32))
            (define (bad)
              (define v (ann (empty-vector) (Empty-Vectorof i32 2)))
              (let*-values ([(l r) (vector-split-at v 1)])
                (drop-empty-vector! l)
                (drop-empty-vector! r)
                0))))

  ;; 3. Astra Advisory #1: acquisition during ! argument evaluation
  (reject "cannot read acquired owner during put! argument evaluation"
          #rx"acquired"
          '((: bad (→ i32))
            (define (bad)
              (define eb (ann (ebox) (EBox i32)))
              (put! eb (begin (debox eb) 1))
              0)))

  (reject "cannot mutate acquired owner during swap! argument evaluation"
          #rx"acquired"
          '((: bad (→ i32))
            (define (bad)
              (define b (put (ann (ebox) (EBox i32)) 1))
              (define old (swap! b (begin (box-set! b 2) 3)))
              (define cur (take! b))
              (debox! b)
              (i32+ old cur))))

  (reject "cannot set! acquired owner during put! argument evaluation"
          #rx"acquired"
          '((: bad (→ i32))
            (define (bad)
              (define eb (ann (ebox) (EBox i32)))
              (put! eb (begin (set! eb (ann (ebox) (EBox i32))) 1))
              0)))

  ;; 4. Astra Advisory #2: stale relational and boolean facts after set!
  (reject "stale bool-fact on x is not valid after (set! x ...)"
          #rx"refinement|cannot prove"
          '((: bad (→ i32 i32))
            (define (bad a)
              (define x a)
              (define p (s32< x 10))
              (set! x 20)
              (if p
                  (ann x (Refine ([k : i32]) (s32< k 10)))
                  0))))

  (reject "stale snapshot equality on x is not valid after (set! x ...)"
          #rx"refinement|cannot prove"
          '((: bad (→ i32 i32))
            (define (bad a)
              (define x a)
              (define y x)
              (set! x 20)
              (ann x (Refine ([k : i32]) (i32= k y))))))

  (reject "stale vector-push! index after set! is rejected"
          #rx"refinement|cannot prove"
          '((: bad (→ i32))
            (define (bad)
              (define v (ann (empty-vector) (Empty-Vectorof i32 2)))
              (define i 0)
              (set! i (i32+ i 1))
              (vector-push! v i 42)
              0)))

  ;; 5. Astra Advisory #3: frozen view & escape checks
  (reject "cannot apply box-set! to View binding inside view"
          #rx"expected [(]Box|View"
          '((: bad (→ i32))
            (define (bad)
              (define b (put (ann (ebox) (EBox i32)) 1))
              (define r (view (b)
                          (box-set! b 2)
                          (box-ref b)))
              (define v (take! b))
              (debox! b)
              (i32+ r v))))

  (reject "cannot apply vector-push! to View binding inside view"
          #rx"expected a Vectorof or Slice|View"
          '((: bad (→ i32))
            (define (bad)
              (define v (ann (empty-vector) (Empty-Vectorof i32 2)))
              (view (v)
                (vector-push! v 0 1)
                0)
              (drop-empty-vector! v)
              0)))

  (reject "cannot apply debox! to View binding inside view"
          #rx"expected [(]EBox|View"
          '((: bad (→ i32))
            (define (bad)
              (define eb (ann (ebox) (EBox i32)))
              (view (eb)
                (debox! eb)
                0)
              (debox! eb)
              0))))

  (reject "cannot escape View via set! to outer Copy variable"
          #rx"cannot contain View|escape"
          '((: bad (→ i32))
            (define (bad)
              (define b (put (ann (ebox) (EBox i32)) 1))
              (define escape 0)
              (view (b)
                (set! escape b)
                0)
              (define v (take! b))
              (debox! b)
              v)))

  (reject "cannot escape nested View in List via set! to outer Copy variable"
          #rx"cannot contain View|escape"
          '((: bad (→ i32))
            (define (bad)
              (define b (put (ann (ebox) (EBox i32)) 1))
              (define escape 0)
              (view (b)
                (set! escape (list b))
                0)
              (define v (take! b))
              (debox! b)
              v)))

  (reject "cannot escape split Slice provenance via set! to outer consumed variable"
          #rx"provenance|escape"
          '((: bad (→ i32))
            (define (bad)
              (define v (ann (empty-vector) (Empty-Vectorof i32 2)))
              (define out 0)
              (let*-values ([(l r) (vector-split-at v 1)])
                (set! out l)
                (drop-empty-vector! r)
                0)
              0)))

  ;; 6. Astra Advisory #4: branch joins & named-let boundaries
  (reject "if branch liveness disagreement (debox! in one branch only)"
          #rx"different linear bindings|disagree on liveness"
          '((: bad (→ Boolean i32))
            (define (bad flag)
              (define eb (ann (ebox) (EBox i32)))
              (if flag
                  (debox! eb)
                  (void))
              0)))

  (reject "if branch typestate disagreement (EBox vs Box)"
          #rx"incompatible types|mismatch"
          '((: bad (→ Boolean i32))
            (define (bad flag)
              (define eb (ann (ebox) (EBox i32)))
              (if flag
                  (put! eb 1)
                  (void))
              (debox! eb)
              0)))

  (reject "if branch Nat index disagreement (vector-push! in one branch only)"
          #rx"incompatible types|Nat|mismatch"
          '((: bad (→ Boolean i32))
            (define (bad flag)
              (define v (ann (empty-vector) (Empty-Vectorof i32 2)))
              (if flag
                  (vector-push! v 0 1)
                  (void))
              (drop-empty-vector! v)
              0)))

  (reject "if branch incompatible scalar vs aggregate types after set!"
          #rx"incompatible types|mismatch"
          '((: bad (→ Boolean i32))
            (define (bad flag)
              (define x 0)
              (if flag
                  (set! x 1)
                  (set! x (list 1 2)))
              0)))

  (reject "match branch typestate disagreement"
          #rx"incompatible types|mismatch"
          '((: bad (→ (⊕ i32 i32) i32))
            (define (bad s)
              (define eb (ann (ebox) (EBox i32)))
              (match s
                [(variant 0 a) (put! eb a)]
                [(variant 1 _) (void)])
              (debox! eb)
              0)))

  (reject "cannot set! outer Copy binding across named-let boundary"
          #rx"cannot mutate outer binding.*named-let"
          '((: bad (→ i32))
            (define (bad)
              (define outer 0)
              (let loop : i32 ([i : i32 3])
                (if (i32= i 0)
                    outer
                    (begin
                      (set! outer (i32+ outer 1))
                      (loop (i32- i 1))))))))

  ;; ------------------------------------------------------------------
  ;; PR #70 Sol review regressions (P1 / P2 / P3)
  ;; ------------------------------------------------------------------
  (test-case "P1: new Refine annotation resolves current SSA version; prior snapshot keeps old version"
    (define prog
      '((: test-refine-ssa (→ i32))
        (define (test-refine-ssa)
          (define x 0)
          (define y (ann 0 (Refine ([r : i32]) (i32= r x))))
          (set! x 1)
          (define z (ann 1 (Refine ([r : i32]) (i32= r x))))
          (define y0 (ann y (Refine ([r : i32]) (i32= r 0))))
          (i32+ y0 z))))
    (check-path-a-and-c! prog `(("test-refine-ssa" . ,(eval-ok '(1))))))

  (reject "P1: new Refine annotation rejects pre-assignment value after set!"
          #rx"refinement|cannot prove|refuted"
          '((: probe (→ i32))
            (define (probe)
              (define x 0)
              (set! x 1)
              (ann 0 (Refine ([r : i32]) (i32= r x))))))

  (reject "P1: Refine annotation rejects binding whose type was mutated to non-scalar"
          #rx"must have type i32 or Refine"
          '((: probe (→ i32))
            (define (probe)
              (define x 0)
              (set! x (list 1 2))
              (ann 0 (Refine ([r : i32]) (i32= r x))))))

  (test-case "P2: branches inside ! operand preserve acquired owner across join"
    (define prog
      '((: put-branch (→ Boolean i32))
        (define (put-branch flag)
          (define b (ann (ebox) (EBox i32)))
          (put! b (if flag 1 2))
          (define n (take! b))
          (debox! b)
          n)
        (: test-put-branch (→ i32))
        (define (test-put-branch)
          (i32+ (put-branch #t) (put-branch #f)))))
    (check-path-a-and-c! prog `(("test-put-branch" . ,(eval-ok '(3))))))

  (reject "P2: acquired owner inside ! branch operand still rejects consumption"
          #rx"acquired"
          '((: bad (→ Boolean i32))
            (define (bad flag)
              (define b (ann (ebox) (EBox i32)))
              (put! b (if flag (begin (debox b) 1) 2))
              0)))

  (test-case "P2: non-returning (Dead) operands in set! and ! primitives compile and validate"
    (define prog
      '((: stop (→ 0))
        (define (stop) (stop))
        (: dead-set (→ Boolean i32))
        (define (dead-set flag)
          (define x 10)
          (if flag
              (set! x (absurd (stop)))
              (set! x 20))
          x)
        (: dead-put (→ Boolean i32))
        (define (dead-put flag)
          (define b (ann (ebox) (EBox i32)))
          (if flag
              (put! b (absurd (stop)))
              (put! b 30))
          (define v (take! b))
          (debox! b)
          v)
        (: dead-vec (→ Boolean i32))
        (define (dead-vec flag)
          (define v (ann (empty-vector) (Empty-Vectorof i32 2)))
          (if flag
              (vector-push! v (absurd (stop)) 42)
              (vector-push! v 0 50))
          (define r (vector-pop! v 1))
          (drop-empty-vector! v)
          r)
        (: test-dead-ops (→ i32))
        (define (test-dead-ops)
          (i32+ (i32+ (dead-set #f) (dead-put #f)) (dead-vec #f)))))
    (check-path-a-and-c! prog `(("test-dead-ops" . ,(eval-ok '(100))))))

  (reject "P2: set! rejects live non-Copy View parameter"
          #rx"cannot overwrite live non-Copy binding"
          '((: f (→ (View (Box i32)) i32))
            (define (f b)
              (set! b 3)
              b)))

  (reject "P2: set! rejects live aggregate containing View"
          #rx"cannot overwrite live non-Copy binding"
          '((: f (→ (List (View (Box i32)) i32) i32))
            (define (f p)
              (set! p 3)
              p)))

  (test-case "P3: state join preserves shared scalar refinements across branches"
    (define prog
      '((: join-ref (→ Boolean i32))
        (define (join-ref flag)
          (define x 0)
          (if flag
              (set! x (ann 1 (Refine ([r : i32]) (and (s32>= r 0) (s32<= r 5)))))
              (set! x (ann 2 (Refine ([r : i32]) (and (s32>= r 0) (s32<= r 8))))))
          (ann x (Refine ([r : i32]) (and (s32>= r 0) (s32<= r 8)))))
        (: test-join-ref (→ i32))
        (define (test-join-ref)
          (i32+ (join-ref #t) (join-ref #f)))))
    (check-path-a-and-c! prog `(("test-join-ref" . ,(eval-ok '(3))))))

  (reject "P3: state join drops tighter bound not satisfied by both branches"
          #rx"refinement|cannot prove"
          '((: bad (→ Boolean i32))
            (define (bad flag)
              (define x 0)
              (if flag
                  (set! x (ann 1 (Refine ([r : i32]) (and (s32>= r 0) (s32<= r 5)))))
                  (set! x (ann 2 (Refine ([r : i32]) (and (s32>= r 0) (s32<= r 8))))))
              (ann x (Refine ([r : i32]) (s32<= r 5))))))

  (test-case "P3: straight-line put! emits zero extra locals and zero handle moves"
    (for ([opt? (in-list '(#f #t))])
      (define wat
        (compile-datums
         '((: f (→ (EBox i32) i32 (Box i32)))
           (define (f b n) (put! b n) b))
         #:opt? opt?))
      (check-false (regexp-match? #rx"[(]local " wat)
                   (format "unexpected extra local in put! WAT (opt?=~a): ~a" opt? wat))
      (check-false (regexp-match? #rx"local[.]set" wat)
                   (format "unexpected local.set in put! WAT (opt?=~a): ~a" opt? wat))))

  (reject "cannot apply ! primitive to outer binding across named-let boundary"
          #rx"cannot mutate outer binding.*named-let"
          '((: bad (→ i32))
            (define (bad)
              (define b (put (ann (ebox) (EBox i32)) 0))
              (define r
                (let loop : i32 ([i : i32 3])
                  (if (i32= i 0)
                      0
                      (begin
                        (box-set! b i)
                        (loop (i32- i 1))))))
              (define v (take! b))
              (debox! b)
              (i32+ r v))))

  ;; ── set!-values ────────────────────────────────────────────────────────────

  (test-case "set!-values: multi-value update, Copy swap, 0-target, 1-target Refine, branches, named-let"
    (check-path-a-and-c!
     '((: swap-copy (→ (Values i32 i32)))
       (define (swap-copy)
         (define a 10)
         (define b 20)
         (set!-values (a b) (values b a))
         (values a b))

       (: swap-linear-boxes (→ (Values i32 i32)))
       (define (swap-linear-boxes)
         (define b1 : (Empty-Boxof i32) (ebox))
         (put! b1 11)
         (define b2 : (Empty-Boxof i32) (ebox))
         (put! b2 22)
         ;; Both b1 and b2 are consumed by RHS, so post-RHS set! rebinds both cleanly.
         (set!-values (b1 b2) (values b2 b1))
         (define x (take! b1))
         (define y (take! b2))
         (debox! b1)
         (debox! b2)
         (values x y))

       (: zero-targets (→ i32))
       (define (zero-targets)
         (define x 7)
         (set!-values () (values))
         (set!-values (x) (i32+ x 5))
         x)

       (: set-values-in-loop (→ i32))
       (define (set-values-in-loop)
         (let loop : i32 ([n : i32 5] [a : i32 0] [b : i32 1])
           (if (i32= n 0)
               a
               (begin
                 (set!-values (a b) (values b (i32+ a b)))
                 (loop (i32- n 1) a b)))))

       (: set-values-in-branch (→ i32))
       (define (set-values-in-branch)
         (define x 1)
         (define y 2)
         (if #t
             (set!-values (x y) (values 30 40))
             (set!-values (x y) (values 50 60)))
         (i32+ x y))

       (: set-values-refine (→ i32))
       (define (set-values-refine)
         (define x 1)
         (set!-values (x) (ann 42 (Refine ([k : i32]) (s32> k 0))))
         (ann x (Refine ([k : i32]) (s32> k 0)))))
     `(("swap-copy" . ,(eval-ok '(20 10)))
       ("swap-linear-boxes" . ,(eval-ok '(22 11)))
       ("zero-targets" . ,(eval-ok '(12)))
       ("set-values-in-loop" . ,(eval-ok '(5)))
       ("set-values-in-branch" . ,(eval-ok '(70)))
       ("set-values-refine" . ,(eval-ok '(42))))))

  (reject "set!-values is rejected in pre-racket/kernel"
          #rx"set!-values is not available in pre-racket/kernel"
          '((: bad (→ i32))
            (define (bad)
              (let-values ([(a) 1])
                (let-values ([(b) 2])
                  (let-values ([() (void->values (set!-values (a b) (values 3 4)))])
                    (i32+ a b))))))
          #:tier 'kernel)

  (reject "set!-values rejects duplicate targets"
          #rx"duplicate target in set!-values"
          '((: bad (→ i32))
            (define (bad)
              (define x 1)
              (set!-values (x x) (values 2 3))
              x)))

  (reject "set!-values rejects _ wildcard target"
          #rx"set!-values target must be a local variable identifier"
          '((: bad (→ i32))
            (define (bad)
              (define x 1)
              (set!-values (x _) (values 2 3))
              x)))

  (reject "set!-values rejects top-level function name"
          #rx"set!-values target must be a local lexical variable"
          '((: helper (→ i32))
            (define (helper) 1)
            (: bad (→ i32))
            (define (bad)
              (set!-values (helper) 2)
              0)))

  (reject "set!-values rejects named-let loop name"
          #rx"cannot set!-values named-let loop name"
          '((: bad (→ i32))
            (define (bad)
              (let loop : i32 ([n : i32 0])
                (set!-values (loop) 1)
                n))))

  (reject "set!-values rejects arity mismatch"
          #rx"expected 2 value"
          '((: bad (→ i32))
            (define (bad)
              (define a 1)
              (define b 2)
              (set!-values (a b) 3)
              (i32+ a b))))

  (reject "set!-values rejects overwriting live non-Copy handle"
          #rx"cannot overwrite live non-Copy binding"
          '((: bad (→ i32))
            (define (bad)
              (define b : (Empty-Boxof i32) (ebox))
              (define x 1)
              (set!-values (b x) (values (ann (ebox) (Empty-Boxof i32)) 2))
              (debox! b)
              x)))

  (reject "set!-values rejects mutating View binding inside view"
          #rx"cannot overwrite live non-Copy binding|View"
          '((: bad (→ i32))
            (define (bad)
              (define b : (Empty-Boxof i32) (ebox))
              (put! b 5)
              (define y 0)
              (view (b)
                (set!-values (b y) (values (put (ebox) 6) 1)))
              (define v (take! b))
              (debox! b)
              (i32+ v y))))

  (reject "set!-values rejects mutating outer binding across named-let boundary"
          #rx"cannot mutate outer binding.*named-let"
          '((: bad (→ i32))
            (define (bad)
              (define x 0)
              (define y 0)
              (let loop : i32 ([i : i32 1])
                (if (i32= i 0)
                    (i32+ x y)
                    (begin
                      (set!-values (x y) (values 1 2))
                      (loop (i32- i 1))))))))

  ;; ── In-place struct ! operations ───────────────────────────────────────────

  (test-case "struct ! ops: concrete multi-field, 1-field, 0-field ZST, multi-slot field, and polymorphic struct"
    (check-path-a-and-c!
     '((struct Point ([x : i32] [y : i32]))
       (struct Wrapper ([val : i32]))
       (struct Tag ())
       (struct Rect ([tl : Point] [br : Point]))
       (struct ([a : Reg]) Cell ([item : a]))

       (: point-demo (→ (Values i32 i32 i32)))
       (define (point-demo)
         (define p : (Empty-Boxof Point) (ebox))
         (Point-put! p 3 4)
         (set-Point-x! p 30)
         (define old-y (Point-swap-y! p 40))
         (define-values (x y) (Point-take! p))
         (debox! p)
         (values old-y x y))

       (: wrapper-demo (→ (Values i32 i32)))
       (define (wrapper-demo)
         (define w : (Empty-Boxof Wrapper) (ebox))
         (Wrapper-put! w 10)
         (set-Wrapper-val! w 25)
         (define old (Wrapper-swap-val! w 99))
         ;; 1-field take! returns single value, not (Values ...)
         (define cur (Wrapper-take! w))
         (debox! w)
         (values old cur))

       (: tag-demo (→ i32))
       (define (tag-demo)
         (define t : (Empty-Boxof Tag) (ebox))
         (Tag-put! t)
         ;; 0-field take! returns Void
         (Tag-take! t)
         (debox! t)
         77)

       (: rect-demo (→ (Values i32 i32 i32 i32)))
       (define (rect-demo)
         (define r : (Empty-Boxof Rect) (ebox))
         (Rect-put! r (Point 1 2) (Point 3 4))
         (set-Rect-tl! r (Point 10 20))
         (define old-br (Rect-swap-br! r (Point 30 40)))
         (define-values (tl br) (Rect-take! r))
         (debox! r)
         (define-values (ox oy) (Point->values old-br))
         (define-values (tx ty) (Point->values tl))
         (define-values (bx by) (Point->values br))
         (values (i32+ ox oy) (i32+ tx ty) bx by))

       (: poly-cell-demo (→ (Values i32 i32 i32)))
       (define (poly-cell-demo)
         ;; Copy instantiation: set-Cell-item! allowed
         (define c1 : (Empty-Boxof (Cell i32)) (ebox))
         (Cell-put! c1 5)
         (set-Cell-item! c1 15)
         (define v1 (Cell-take! c1))
         (debox! c1)
         ;; Linear instantiation: Cell-put!, Cell-swap-item!, Cell-take!
         (define c2 : (Empty-Boxof (Cell (Box i32))) (ebox))
         (Cell-put! c2 (put (ebox) 100))
         (define old-b (Cell-swap-item! c2 (put (ebox) 200)))
         (define cur-b (Cell-take! c2))
         (debox! c2)
         (define v2 (take! old-b))
         (debox! old-b)
         (define v3 (take! cur-b))
         (debox! cur-b)
         (values v1 v2 v3)))
     `(("point-demo" . ,(eval-ok '(4 30 40)))
       ("wrapper-demo" . ,(eval-ok '(25 99)))
       ("tag-demo" . ,(eval-ok '(77)))
       ("rect-demo" . ,(eval-ok '(7 30 30 40)))
       ("poly-cell-demo" . ,(eval-ok '(15 100 200))))))

  (test-case "set-<ctor>-<field>! lowers to direct field-offset store without dead load"
    (for ([opt? (in-list '(#f #t))])
      (define wat
        (compile-datums
         '((struct Point ([x : i32] [y : i32]))
           (: bump-y (→ (Box Point) i32 (Box Point)))
           (define (bump-y p ny)
             (set-Point-y! p ny)
             p))
         #:opt? opt?))
      (check-true (regexp-match? #rx"i32[.]store offset=4" wat)
                  (format "expected direct offset=4 store in WAT (opt?=~a): ~a" opt? wat))
      (check-false (regexp-match? #rx"i32[.]load" wat)
                   (format "unexpected dead i32.load in set-Point-y! WAT (opt?=~a): ~a" opt? wat))))

  (for ([bad-form
         (in-list
          (list
           '((struct Point ([x : i32] [y : i32]))
             (: bad (→ (EBox Point) (Box Point)))
             (define (bad p) (let-values ([() (void->values (Point-put! p 1 2))]) p)))
           '((struct Point ([x : i32] [y : i32]))
             (: bad (→ (Box Point) (Values (EBox Point) i32 i32)))
             (define (bad p) (let-values ([(x y) (Point-take! p)]) (values p x y))))
           '((struct Point ([x : i32] [y : i32]))
             (: bad (→ (Box Point) (Box Point)))
             (define (bad p) (let-values ([() (void->values (set-Point-x! p 9))]) p)))
           '((struct Point ([x : i32] [y : i32]))
             (: bad (→ (Box Point) (Values (Box Point) i32)))
             (define (bad p) (let-values ([(old) (Point-swap-x! p 9)]) (values p old))))))])
    (reject "struct ! op is rejected in pre-racket/kernel"
            #rx"not available in pre-racket/kernel"
            bad-form
            #:tier 'kernel))

  (reject "set-<ctor>-<field>! rejects concrete non-Copy field"
          #rx"unknown function: set-Holder-b!"
          '((struct Holder ([b : (Box i32)]))
            (: bad (→ (Box Holder) (Box i32) (Box Holder)))
            (define (bad h nb)
              (set-Holder-b! h nb)
              h)))

  (reject "set-<ctor>-<field>! rejects non-Copy instantiation of polymorphic field"
          #rx"Copy"
          '((struct ([a : Reg]) Cell ([item : a]))
            (: bad (→ (Box (Cell (Box i32))) (Box i32) (Box (Cell (Box i32)))))
            (define (bad c nb)
              (set-Cell-item! c nb)
              c)))

  (reject "struct ! op acquires owner before evaluating remaining arguments"
          #rx"acquired"
          '((struct Point ([x : i32] [y : i32]))
            (: bad (→ (Box Point) (Values (Box Point) i32)))
            (define (bad p)
              (define old (Point-swap-x! p (begin (set-Point-x! p 1) 2)))
              (values p old))))

  (reject "struct ! op rejects View binding inside view"
          #rx"expected [(]Box|View"
          '((struct Point ([x : i32] [y : i32]))
            (: bad (→ (Box Point) (Box Point)))
            (define (bad p)
              (view (p)
                (set-Point-x! p 9))
              p)))

  (reject "struct ! op rejects outer binding across named-let boundary"
          #rx"cannot mutate outer binding.*named-let"
          '((struct Point ([x : i32] [y : i32]))
            (: bad (→ (Box Point) (Box Point)))
            (define (bad p)
              (define _r
                (let loop : i32 ([i : i32 2])
                  (if (i32= i 0)
                      0
                      (begin
                        (set-Point-x! p i)
                        (loop (i32- i 1))))))
              p)))

  (reject "struct ! op rejects non-local first argument"
          #rx"first argument must be a local variable identifier"
          '((struct Point ([x : i32] [y : i32]))
            (: bad (→ Void))
            (define (bad)
              (set-Point-x! (Point-put (ebox) 1 2) 3))))

  (reject "struct ! op rejects wrong box state (Point-put! on full Box)"
          #rx"EBox|Box"
          '((struct Point ([x : i32] [y : i32]))
            (: bad (→ (Box Point) (Box Point)))
            (define (bad p)
              (Point-put! p 1 2)
              p)))

  (test-case "struct ! operations reject ordinary inst-at and apply, including a dead apply tail"
    (for ([body (in-list
                 '(((inst-at item-put! 0 i32) eb 17)
                   (apply item-put! eb (list 17))
                   (let ([fields (list 17)]) (apply item-put! eb fields))
                   (apply item-put! eb (absurd (diverge)))))])
      (check-exn #rx"item-put!: use a direct ! operation"
                 (λ ()
                   (compile-datums-checked
                    `((struct ([a : Reg]) item ([val : a]) #:type-name Item)
                      (: diverge (→ 0))
                      (define (diverge) (diverge))
                      (: demo (→ i32))
                      (define (demo)
                        (define eb (ann (ebox) (EBox (Item i32))))
                        ,body
                        7)))))))

  (test-case "only registered struct setters take precedence over ordinary functions"
    (check-path-a-and-c!
     '((define-type Owned (Box i32))
       (define-type Number i32)
       (struct hold ([owned : Owned]) #:type-name Hold)
       (struct meter ([n : Number]) #:type-name Meter)
       (: set-hold-owned! (→ i32))
       (define (set-hold-owned!) 23)
       (: probe (→ (Values i32 i32)))
       (define (probe)
         (define m (ann (ebox) (EBox Meter)))
         (meter-put! m 5)
         (set-meter-n! m 37)
         (define n (meter-take! m))
         (debox! m)
         (values (set-hold-owned!) n)))
     (list (cons "set-hold-owned!" (eval-ok '(23)))
           (cons "probe" (eval-ok '(23 37))))))
