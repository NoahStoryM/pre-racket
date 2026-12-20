#lang racket/base

(require racket/file
         racket/path
         racket/runtime-path
         racket/string
         racket/system
         rackunit
         pre-racket/private/wasm-ir
         pre-racket/private/wat
         "support.rkt")

(define repo-root (collection-path "pre-racket"))

(define (run tool . args)
  (define out (open-output-string))
  (define success?
    (parameterize ([current-output-port out] [current-error-port out])
      (apply system* tool args)))
  (define output (get-output-string out))
  (unless success?
    (fail-check (format "~a failed: ~a" tool output)))
  output)

;; Hold several slots per frame to fit ordinary Wasm runtime stack limits.
;; The 16,383 usable slots include the target and the two spares passed to fill.
(define slots-per-frame 60)
(define frames 273)
(define scratch-slots
  (for/list ([i (in-range slots-per-frame)])
    (string->symbol (format "scratch-~a" i))))

;; At capacity, the allocator can service the RHS of put or swap only after
;; the LHS makes a slot available.
(define order-program
  `((: release-target (→ (EBox (Box i32)) (EBox i32) (EBox (Box i32))))
    (define (release-target target spare) (begin (debox spare) target))

    (: release-box (→ (Box (Box i32)) (EBox i32) (Box (Box i32))))
    (define (release-box outer spare) (begin (debox spare) outer))

    (: at-capacity (→ (EBox (Box i32)) (EBox i32) (EBox i32) (Values i32 i32)))
    (define (at-capacity target spare-put spare-swap)
      (let*-values ([(outer) (put (release-target target spare-put) (put (ebox) 11))]
                    [(outer old) (swap (release-box outer spare-swap) (put (ebox) 22))]
                    [(eb a) (take old)]
                    [(_) (debox eb)]
                    [(eb new) (take outer)]
                    [(_) (debox eb)]
                    [(eb b) (take new)])
        (debox eb)
        (values a b)))

    (: fill (→ i32 (EBox (Box i32)) (EBox i32) (EBox i32) (Values i32 i32)))
    (define (fill n target spare-put spare-swap)
      (if (i32!= n 0)
          (let*-values (,@(for/list ([slot (in-list scratch-slots)])
                            `((,slot) (ann (ebox) (EBox i32))))
                        [(a b) (fill (i32- n 1) target spare-put spare-swap)])
            ,@(for/list ([slot (in-list scratch-slots)]) `(debox ,slot))
            (values a b))
          (at-capacity target spare-put spare-swap)))

    (: order-demo (→ (Values i32 i32)))
    (define (order-demo) (fill ,frames (ebox) (ebox) (ebox)))

    (: repeat-demo (→ (Values i32 i32)))
    (define (repeat-demo) (order-demo))

    (: nonzero-demo (→ (Values i32 i32)))
    (define (nonzero-demo) (if #t (values 1 2) (values 3 4)))

    (: zero-demo (→ (Values i32 i32)))
    (define (zero-demo) (if #f (values 1 2) (values 3 4)))))

(module+ test
  (define-values (wat2wasm wasm-validate wasm-interp)
    (require-or-find-wabt "PreRacket Wasm tests"))

  (when (and wat2wasm wasm-validate wasm-interp)
     (define (compile-and-run wat)
       (define dir (make-temporary-file "pre-racket-wasm-~a" 'directory))
       (define text-path (build-path dir "program.wat"))
       (define binary-path (build-path dir "program.wasm"))
       (dynamic-wind
         void
         (λ ()
           (display-to-file wat text-path)
           (run wat2wasm text-path "-o" binary-path)
           (when wasm-validate (run wasm-validate binary-path))
           (run wasm-interp "-V" "200000" "--run-all-exports" binary-path))
         (λ () (delete-directory/files dir))))

     (define (check-exports output expected)
       (check-equal? (string-split output "\n") expected))

(test-case "Struct field snapshots survive in-place writes and allocation of the freed box"
       (check-exports (compile-and-run (compile-datums struct-match-program))
                      '("point-match-probe() => i32:10, i32:20, i32:31, i32:42"
                        "pair-match-probe() => i32:7, i32:31, i32:9, i32:42"
                        "node-match-probe() => i32:77")))

(test-case "Demo runs and returns the expected scalar and multi-value results"
       (check-exports (compile-and-run (demo-wat))
                      '("lifecycle() => i32:42, i32:42, i32:7"
                        "abs-demo() => i32:7, i32:5"
                        "nested-demo() => i32:23")))

     (test-case "Polymorphic functions run with scalar, boxed, and empty-box arguments"
       (check-exports (compile-and-run (compile-datums polymorphic-program))
                      '("polymorphic-demo() => i32:17, i32:31, i32:23")))

     (test-case "Polymorphic recursion preserves the scalar and empty-box ownership"
       (check-exports (compile-and-run (compile-datums climb-program))
                      '("probe() => i32:11, i32:37")))

     (test-case "Copy polymorphism duplicates, drops, reads, and replaces a payload"
       (check-exports (compile-and-run (compile-datums copy-kind-program))
                      '("copy-probe() => i32:7, i32:7, i32:33")))

     (test-case "Structures support DPS, linear swaps, recursive fields, and mixed-size reuse"
       (check-exports (compile-and-run (compile-datums structure-program))
                      '("bucket-probe() => i32:41, i32:72, i32:101, i32:102"
                        "point-probe() => i32:10, i32:14, i32:19, i32:39, i32:10"
                        "pair-probe() => i32:7, i32:31, i32:42"
                        "node-probe() => i32:77"
                        "recycle-point-probe() =>")))

     (test-case "Compound operands run left to right at capacity, and freed slots are reused"
       (check-exports (compile-and-run (compile-datums order-program))
                      '("order-demo() => i32:11, i32:22"
                        "repeat-demo() => i32:11, i32:22"
                        "nonzero-demo() => i32:1, i32:2"
                        "zero-demo() => i32:3, i32:4")))

     (test-case "Hygienic syntax-rules macros compile and run end-to-end via #lang pre-racket"
       (define macro-source
         #<<SOURCE
#lang pre-racket
(define-syntax update-box
  (syntax-rules ()
    [(_ b val-var expr)
     (let*-values ([(eb val-var) (take b)])
       (put eb expr))]))

(define-syntax unbox-add
  (syntax-rules (plus)
    [(_ plus a b)
     (let*-values ([(eb x) (take a)]
                   [(eb2 y) (take b)])
       (debox eb)
       (debox eb2)
       (i32+ x y))]))

(: macro-probe (→ i32))
(define (macro-probe)
  (let* ([eb (put (ebox) 10)]
         [eb (update-box eb v (i32+ v 5))]
         [other (put (ebox) 27)])
    (unbox-add plus eb other)))
SOURCE
         )
       (define links-path (make-temporary-file "pre-racket-links-~a.rktd"))
       (define wat
         (dynamic-wind
           void
           (λ ()
             (write-to-file (list (list "pre-racket" (path->string (simplify-path repo-root))))
                            links-path #:exists 'truncate)
             (parameterize ([current-library-collection-links
                             (cons links-path (current-library-collection-links))]
                            [current-namespace (make-base-namespace)]
                            [read-accept-reader #t])
               (define in (open-input-string macro-source))
               (port-count-lines! in)
               (eval (read-syntax 'macro-wasm in))
               (dynamic-require ''anonymous-module 'wat)))
           (λ () (delete-file links-path))))
       (check-exports (compile-and-run wat)
                      '("macro-probe() => i32:42")))

     (test-case "Unboxed n-ary sums lower via br_table, preserve nested tags, and move linear payloads"
       (define sum-program
         '((: box (∀ ([t : Word]) (→ t (Box t))))
           (define (box v) (put (ebox) v))
           (: unbox (∀ ([t : Word]) (→ (Box t) t)))
           (define (unbox b) (let*-values ([(eb v) (take b)]) (debox eb) v))

           ;; Multi-branch sum with unit, 2-word tuple, and 1-word scalar (3 slots total).
           (: dispatch-wide (→ (⊕ (List) (⊗ i32 i32) i32) (Values i32 i32)))
           (define (dispatch-wide s)
             (match s
               [(variant 2 n) (values n (i32+ n 1))]
               [(variant 0 _) (values 10 20)]
               [(variant 1 p) (let-values ([(a b) (list->values p)]) (values (i32+ a b) (i32- b a)))]))

           (: wide-probe (→ (Values i32 i32 i32 i32 i32 i32)))
           (define (wide-probe)
             (let*-values ([(a0 b0) (dispatch-wide (variant 0 (list)))]
                           [(a1 b1) (dispatch-wide (variant 1 (list 3 10)))]
                           [(a2 b2) (dispatch-wide (variant 2 7))])
               (values a0 b0 a1 b1 a2 b2)))

           ;; Nested non-flattening sum: (⊕ (⊕ i32 (List)) i32).
           (: eval-nested (→ (⊕ (⊕ i32 (List)) i32) i32))
           (define (eval-nested s)
             (match s
               [(variant 0 inner)
                (match inner
                  [(variant 0 x) (i32+ x 100)]
                  [(variant 1 _) 200])]
               [(variant 1 y) (i32+ y 300)]))

           (: nested-sum-probe (→ (Values i32 i32 i32)))
           (define (nested-sum-probe)
             (let* ([s0 (ann (variant 0 (variant 0 5)) (⊕ (⊕ i32 (List)) i32))]
                    [s1 (ann (variant 0 (variant 1 (list))) (⊕ (⊕ i32 (List)) i32))]
                    [s2 (ann (variant 1 9) (⊕ (⊕ i32 (List)) i32))])
               (values (eval-nested s0) (eval-nested s1) (eval-nested s2))))

           ;; Linear Box i32 payload inside unboxed sum passed through let-values and function boundary.
           (: consume-linear-sum (→ (⊕ (Box i32) i32) i32))
           (define (consume-linear-sum s)
             (let ([s2 s])
               (match s2
                 [(variant 0 b) (unbox b)]
                 [(variant 1 n) n])))

           (: linear-sum-probe (→ (Values i32 i32)))
           (define (linear-sum-probe)
             (values (consume-linear-sum (variant 0 (box 41)))
                     (consume-linear-sum (variant 1 59))))

           ;; Dead arm + Live arm on (⊕ 0 i32) returning multi-value.
           (: unwrap-nonempty (→ (⊕ 0 i32) (Box i32) (Values i32 i32)))
           (define (unwrap-nonempty s b)
             (match s
                [(variant 1 x) (values x (unbox b))]))

           (: dead-live-probe (→ (Values i32 i32)))
           (define (dead-live-probe)
             (unwrap-nonempty (variant 1 13) (box 29)))))
       (check-exports (compile-and-run (compile-datums sum-program))
                      '("wide-probe() => i32:10, i32:20, i32:13, i32:7, i32:7, i32:8"
                        "nested-sum-probe() => i32:105, i32:200, i32:309"
                        "linear-sum-probe() => i32:41, i32:59"
                        "dead-live-probe() => i32:13, i32:29")))

     (test-case "Dead operand truncation, strict dead propagation, unary channels, and contextual expected types assemble and run"
       (define review-program
         '((: diverge (→ Nothing))
           (define (diverge) (diverge))
           (: dead-values (→ Boolean i32))
           (define (dead-values flag)
             (if flag (values (absurd (diverge)) 1 2) 42))
           (: dead-call (→ Boolean (Values i32 i32)))
           (define (dead-call flag)
             (if flag (i32+ (absurd (diverge)) 1) (values 20 22)))
           (: dead-ann (→ Boolean (Values i32 i32)))
           (define (dead-ann flag)
             (if flag (ann (absurd (diverge)) i32) (values 20 22)))
           (: dead-if-test (→ Boolean (Values i32 i32)))
           (define (dead-if-test flag)
             (if flag (if (absurd (diverge)) 1 2) (values 20 22)))

           (: unit-sig (→ (Values)))
           (define (unit-sig) (values))
           (: pair-sig (→ (Values i32 i32)))
           (define (pair-sig) (values 20 22))
           (: in-pair (→ (⊕ (⊗ i32 i32)) i32))
           (define (in-pair p) (match p [(variant 0 (list a b)) (i32+ a b)]))

           (: nothing (∀ ([t : Word]) (→ (⊕ t (List)))))
           (define (nothing) (variant 1 (list)))
           (: id (∀ ([t : Word]) (→ t t)))
           (define (id x) x)
           (: choose-opt (→ Boolean (⊕ i32 (List))))
           (define (choose-opt flag)
             (if flag (nothing) (variant 0 42)))

           (: copy-id (∀ ([t : Copy]) (→ t t)))
           (define (copy-id x) x)
           (: unwrap-dead-arg (→ (⊕ 0 i32) i32))
           (define (unwrap-dead-arg s)
             (match s
               [(variant 1 n) n]))
           (: unwrap-dead-copy (→ (⊕ 0 i32) i32))
           (define (unwrap-dead-copy s)
             (match s
               [(variant 1 n) n]))
           (: pair (→ i32 (Values i32 i32)))
           (define (pair x) (values x x))
           (: pick (→ (⊕ 0 i32) i32))
           (define (pick s)
             (match s
               [(variant 1 x) x]))
           (: dead-let (→ (⊕ 0 i32) i32))
           (define (dead-let s)
             (match s
               [(variant 1 n) n]))

           (: review-probe (→ (Values i32 i32 i32 i32 i32 i32)))
           (define (review-probe)
             (let-values ([() (unit-sig)])
               (let-values ([(a b) (pair-sig)])
                 (values (in-pair (variant 0 (list a b)))
                         (match (choose-opt #f) [(variant 0 x) x] [(variant 1 _) 0])
                         (match (ann (variant 0 7) (⊕ i32)) [(variant 0 x) (id x)])
                         (unwrap-dead-arg (variant 1 42))
                         (unwrap-dead-copy (variant 1 42))
                         (pick (variant 1 42))))))))
       (check-exports (compile-and-run (compile-datums review-program))
                      '("unit-sig() =>"
                        "pair-sig() => i32:20, i32:22"
                        "review-probe() => i32:42, i32:42, i32:7, i32:42, i32:42, i32:42")))

     (test-case "Generalized Box/EBox heap primitives support 1, ⊗, and ⊕ with canonical zero-padded overwrites"
       (define heap-sum-program
         '((: box (∀ ([t : Word]) (→ t (Box t))))
           (define (box v) (put (ebox) v))
           (: unbox (∀ ([t : Word]) (→ (Box t) t)))
           (define (unbox b) (let*-values ([(eb v) (take b)]) (debox eb) v))

           ;; 1. Box 1 / EBox 1 cycle (ZST)
           (: unit-box-probe (→ i32))
           (define (unit-box-probe)
             (let*-values ([(eb) (ann (ebox) (EBox (List)))]
                           [(b) (put eb (list))]
                           [(b _u1) (peek b)]
                           [(b _u2) (swap b (list))]
                           [(eb _u3) (take b)])
               (debox eb)
               77))

           ;; 2. Box (⊗ i32 i32) & Box (⊗ (Box i32) i32)
           (: tuple-box-probe (→ (Values i32 i32 i32 i32)))
           (define (tuple-box-probe)
             (let*-values ([(eb) (ann (ebox) (EBox (⊗ i32 i32)))]
                           [(b) (put eb (list 10 20))]
                           [(b pv) (peek b)]
                           [(p1 p2) (list->values pv)]
                           [(b ov) (swap b (list 30 40))]
                           [(o1 o2) (list->values ov)]
                           [(eb nv) (take b)]
                           [(n1 n2) (list->values nv)]
                           [(_) (debox eb)]
                           [(leb) (ann (ebox) (EBox (⊗ (Box i32) i32)))]
                           [(lb) (put leb (list (box 5) 6))]
                           [(lb old-v) (swap lb (list (box 7) 8))]
                           [(old-b old-n) (list->values old-v)]
                           [(leb new-v) (take lb)]
                           [(new-b new-n) (list->values new-v)])
               (debox leb)
               (values (i32+ p1 p2) (i32+ o1 n1) (i32+ (unbox old-b) old-n) (i32+ (unbox new-b) new-n))))

           ;; 3. Short-arm overwrite regression (swap & take+put) on Box (⊕ (List) (⊗ i32 i32) i32)
           (: eval-wide (→ (⊕ (List) (⊗ i32 i32) i32) i32))
           (define (eval-wide s)
             (match s
               [(variant 0 _) 1000]
               [(variant 1 p) (let-values ([(a b) (list->values p)]) (i32+ a b))]
               [(variant 2 n) n]))

           (: sum-overwrite-probe (→ (Values i32 i32 i32 i32)))
           (define (sum-overwrite-probe)
             (let*-values ([(eb) (ann (ebox) (EBox (⊕ (List) (⊗ i32 i32) i32)))]
                           [(b) (put eb (variant 1 (list 111 222)))]
                           [(b old1) (swap b (variant 0 (list)))]
                           [(b peeked) (peek b)]
                           [(eb short1) (take b)]
                           [(b2) (put eb (variant 1 (list 300 400)))]
                           [(eb2 old2) (take b2)]
                           [(b3) (put eb2 (variant 2 55))]
                           [(eb3 final) (take b3)])
               (debox eb3)
               (values (eval-wide old1)
                       (eval-wide peeked)
                       (i32+ (eval-wide short1) (eval-wide old2))
                       (eval-wide final))))

           ;; 4. Nested sum inside Box + linear sum inside Box + inhabited (⊕ 0 i32) inside Box
           (: eval-nested (→ (⊕ (⊕ i32 (List)) i32) i32))
           (define (eval-nested s)
             (match s
               [(variant 0 inner) (match inner [(variant 0 x) (i32+ x 10)] [(variant 1 _) 20])]
               [(variant 1 y) (i32+ y 30)]))

           (: nested-and-linear-box-probe (→ (Values i32 i32 i32 i32)))
           (define (nested-and-linear-box-probe)
             (let*-values ([(nb) (put (ann (ebox) (EBox (⊕ (⊕ i32 (List)) i32)))
                                      (variant 0 (variant 0 5)))]
                           [(nb old-n) (swap nb (variant 0 (variant 1 (list))))]
                           [(neb new-n) (take nb)]
                           [(_) (debox neb)]
                           [(lb) (put (ann (ebox) (EBox (⊕ (Box i32) i32)))
                                      (variant 0 (box 91)))]
                           [(leb ls) (take lb)]
                           [(_) (debox leb)]
                           [(zb) (put (ann (ebox) (EBox (⊕ 0 i32))) (variant 1 64))]
                           [(zeb zs) (take zb)]
                           [(_) (debox zeb)])
               (values (eval-nested old-n)
                       (eval-nested new-n)
                       (match ls [(variant 0 inner) (unbox inner)] [(variant 1 n) n])
                       (match zs [(variant 1 n) n]))))

           ;; 5. Deferred peek copyability, contextual put refinement, dead put, and zero-factor sum arm
           (: none-box (∀ ([t : Word]) (→ (Box (⊕ t (List))))))
           (define (none-box) (put (ebox) (variant 1 (list))))
           (: empty-opt (∀ ([t : Word]) (→ (EBox (⊕ t (List))))))
           (define (empty-opt) (ebox))
           (: wrap-opt (→ (Box (⊕ i32 (List)))))
           (define (wrap-opt) (put (empty-opt) (variant 0 42)))
           (: diverge (→ Nothing))
           (define (diverge) (diverge))
           (: dead-put (→ (Box (⊗ i32 i32))))
           (define (dead-put) (put (ebox) (list (absurd (diverge)) 17)))
           (: shared-dead-first (→ (⊕ 0 i32) (Box (⊕ i32 (List)))))
           (define (shared-dead-first s)
             (let ([eb (ebox)])
               (match s
                  [(variant 1 n)
                  (let*-values ([(b) (put eb n)]
                                [(d n2) (take b)])
                    (debox d)
                    (put (ebox) (variant 0 n2)))])))
           (: review-regressions-probe (→ (Values i32 i32 i32 i32)))
           (define (review-regressions-probe)
             (let*-values ([(b1 s1) (peek (none-box))]
                           [(eb1 _s1b) (take b1)]
                           [(_) (debox eb1)]
                           [(eb2 s2) (take (wrap-opt))]
                           [(_) (debox eb2)]
                           [(b3) (put (ann (ebox) (EBox (⊕ (⊗ 0 i32) i32))) (variant 1 88))]
                           [(eb3 s3) (take b3)]
                           [(_) (debox eb3)]
                           [(eb4 s4) (take (shared-dead-first (variant 1 42)))]
                           [(_) (debox eb4)])
               (values (match s1 [(variant 0 n) (i32+ n 1)] [(variant 1 _) 42])
                       (match s2 [(variant 0 n) n] [(variant 1 _) 0])
                       (match s3 [(variant 1 n) n])
                       (match s4 [(variant 0 n) n] [(variant 1 _) 0]))))))
       (check-exports (compile-and-run (compile-datums heap-sum-program))
                      '("unit-box-probe() => i32:77"
                        "tuple-box-probe() => i32:30, i32:40, i32:11, i32:15"
                        "sum-overwrite-probe() => i32:333, i32:1000, i32:1700, i32:55"
                        "nested-and-linear-box-probe() => i32:15, i32:20, i32:91, i32:64"
                        "review-regressions-probe() => i32:42, i32:42, i32:88, i32:42")))
     (test-case "Nested ∀, positional inst-at, and parameterized define-type (Option & Listof) run end-to-end"
       (define alias-inst-program
         '((define-type Int i32)
           (define-type (Option a) (⊕ a (List)))
           (struct nil () #:type-name Nil)
           (struct ([a : Word]) lcons ([head : a] [tail : (Listof a)]) #:type-name Cons)
           (define-type (Listof a) (Box (⊕ Nil (Cons a))))

           (: mk-nil (∀ ([a : Word]) (→ (Listof a))))
           (define (mk-nil) (put (ebox) (variant 0 (nil))))

           (: mk-cons (∀ ([a : Word]) (→ a (Listof a) (Listof a))))
           (define (mk-cons x xs) (put (ebox) (variant 1 (lcons x xs))))

           (: swap-pair (∀ ([a : Word]) (∀ ([b : Word]) (→ a b (Values b a)))))
           (define (swap-pair x y) (values y x))

           (: rev-onto (∀ ([a : Word]) (→ (Listof a) (Listof a) (Listof a))))
           (define (rev-onto xs acc)
             (let-values ([(eb v) (take xs)])
               (match+ v
                 [(nil) (debox eb) acc]
                 [(lcons h t) (rev-onto t (put eb (variant 1 (lcons h acc))))])))

           (: sum-list (→ (Listof Int) Int))
           (define (sum-list xs)
             (let-values ([(eb v) (take xs)])
               (match+ v
                 [(nil) (debox eb) 0]
                 [(lcons h t) (debox eb) (i32+ h (sum-list t))])))

           (: alias-inst-probe (→ (Values Int Int Int)))
           (define (alias-inst-probe)
             (let*-values ([(b-opt) ((inst-at put 0 (Option Int))
                                     ((inst-at ebox 0 (Option Int)))
                                     (variant 0 42))]
                           [(eb-opt o) (take b-opt)]
                           [(_) (debox eb-opt)]
                           [(v1) (match o [(variant 0 n) n] [(variant 1 _) 0])]
                           [(b-num n-num) ((inst-at (inst-at swap-pair 0 Int) 0 (Box Int))
                                           10 (put (ebox) 25))]
                           [(eb-num v-box) (take b-num)]
                           [(_) (debox eb-num)]
                           [(xs) (rev-onto (mk-cons 3 (mk-cons 7 (mk-cons 11 ((inst-at mk-nil 0 Int)))))
                                           ((inst-at mk-nil 0 Int)))])
               (values v1 (i32+ n-num v-box) (sum-list xs))))))
       (check-exports (compile-and-run (compile-datums alias-inst-program))
                      '("alias-inst-probe() => i32:42, i32:35, i32:21")))

     (test-case "Finite type literals (Fin n) assemble and execute identically to n-way unit sums"
       (define fin-program
         '((define-type Bool 2)
           (: index (→ 3 i32))
           (define (index x)
             (match x
               [(variant 0 _) 0]
               [(variant 1 _) 1]
               [(variant 2 _) 2]))
           (: probe (→ i32))
           (define (probe)
             (index (ann (variant 2 (list)) 3)))
           (: max-fin (→ 4294967296))
           (define (max-fin)
             (variant 4294967295 (list)))
           (: bool-and-box-probe (→ (Values i32 i32)))
           (define (bool-and-box-probe)
             (let*-values ([(flag) (ann (variant 1 (list)) Bool)]
                           [(eb) ((inst-at ebox 0 3))]
                           [(b) (put eb (variant 1 (list)))]
                           [(b t) (peek b)]
                           [(eb2 t2) (take b)]
                           [(mb) (put ((inst-at ebox 0 4294967296)) (max-fin))]
                           [(meb _m) (take mb)])
               (debox eb2)
               (debox meb)
               (values (match flag [(variant 0 _) 10] [(variant 1 _) 20])
                       (i32+ (index t) (index t2)))))))
       (check-exports (compile-and-run (compile-datums fin-program))
                      '("probe() => i32:2"
                        "bool-and-box-probe() => i32:20, i32:2")))

     (test-case "Lower-once wasm-module for demo and multi-result match/values-at assembles, validates, and runs"
       (define demo-mod (demo-wasm))
       (check-equal? (map wasm-export-name (wasm-module-exports demo-mod))
                     '("lifecycle" "abs-demo" "nested-demo"))
       (check-exports (compile-and-run (wasm-module->wat demo-mod))
                      '("lifecycle() => i32:42, i32:42, i32:7"
                        "abs-demo() => i32:7, i32:5"
                        "nested-demo() => i32:23"))

       (define br-table-mod
         (compile-datums-wasm
          '((: pick (→ (⊕ (List) i32) (Values i32 i32)))
            (define (pick s)
              (match s
                [(variant 0 _) (values 7 8)]
                [(variant 1 x) (values x (i32+ x 1))]))
            (: probe (→ (Values i32 i32)))
            (define (probe) (pick (variant 1 19))))))
       (check-equal? (map wasm-export-name (wasm-module-exports br-table-mod))
                     '("probe"))
       (check-exports (compile-and-run (wasm-module->wat br-table-mod))
                      '("probe() => i32:19, i32:20")))

     (test-case "Stack-passable 0+ field structs and boxed Listof rev-onto assemble, validate, and run"
       (define listof-program
         '((struct nil () #:type-name Nil)
           (struct ([a : Word]) lcons ([head : a] [tail : (Listof a)]) #:type-name Cons)
           (define-type (Listof a) (Box (⊕ Nil (Cons a))))
           (: mk-nil (∀ ([a : Word]) (→ (Listof a))))
           (define (mk-nil) (put (ebox) (variant 0 (nil))))
           (: mk-cons (∀ ([a : Word]) (→ a (Listof a) (Listof a))))
           (define (mk-cons x xs) (put (ebox) (variant 1 (lcons x xs))))
           (: rev-onto (∀ ([a : Word]) (→ (Listof a) (Listof a) (Listof a))))
           (define (rev-onto xs acc)
             (let-values ([(eb val) (take xs)]) (match+ val [(nil) (debox eb) acc]
               [(lcons h t)
                (rev-onto t (put eb (variant 1 (lcons h acc))))])))
           (: fold-digits (→ (Listof i32) i32 i32))
           (define (fold-digits xs acc)
             (let-values ([(eb val) (take xs)]) (match+ val [(nil) (debox eb) acc]
               [(lcons h t)
                (debox eb)
                (fold-digits t (i32+ (i32+ (i32+ acc acc) (i32+ (i32+ acc acc) (i32+ acc acc)))
                                  (i32+ (i32+ acc acc) (i32+ (i32+ acc acc) h))))])))
           (: rev-onto-probe (→ i32))
           (define (rev-onto-probe)
             (fold-digits (rev-onto (mk-cons 2 (mk-cons 5 (mk-cons 9 (mk-nil))))
                                    (mk-cons 7 (mk-nil)))
                          0))))
       (check-exports (compile-and-run (compile-datums listof-program))
                      '("rev-onto-probe() => i32:9527")))

     (test-case "Sparse custom tag sums and Result ok 0 assemble, validate, and run"
       (define sparse-program
         '((define-type Sparse (⊕ 0 0 i32 0 0 (Box i32)))
           (define-type (Result ok err) (⊕ err ok))
           (: eval-at (→ Sparse i32))
           (define (eval-at s)
             (match s
               [(variant 2 n) (i32+ n 10)]
               [(variant 5 b)
                (match-let*-values ([(eb v) (take b)])
                  (debox eb)
                  (i32+ v 20))]))
           (: eval-match (→ Sparse i32))
           (define (eval-match s)
             (match+ s
               [n (i32+ n 100)]
               [b
                (match-let*-values ([(eb v) (take b)])
                  (debox eb)
                  (i32+ v 200))]))
           (: result-probe (→ (Result i32 0) i32))
           (define (result-probe r)
             (match-let* ([v (match+ r [x x])])
               (i32+ (match+ r [x x])
                  (i32+ (match+ r [x x])
                     (i32+ (match r [(variant 1 x) x]) v)))))
           (: zero-factor-probe (→ (⊕ (⊗ 0 i32) i32) i32))
           (define (zero-factor-probe s)
             (i32+ (match s [(variant 1 n) n])
                (match+ s [n n])))
           (: all-dead-at (→ (⊕ 0 0) i32))
           (define (all-dead-at s) (match s))
           (: all-dead-match (→ (⊕ 0 0) i32))
           (define (all-dead-match s) (match s))
           (: sparse-probe (→ (Values i32 i32 i32 i32 i32 i32)))
           (define (sparse-probe)
             (values (eval-at (variant 2 5))
                     (eval-at (variant 5 (put (ebox) 7)))
                     (eval-match (variant 2 5))
                     (eval-match (variant 5 (put (ebox) 7)))
                     (result-probe (variant 1 11))
                     (zero-factor-probe (variant 1 21))))))
       (check-exports (compile-and-run (compile-datums sparse-program))
                      '("sparse-probe() => i32:15, i32:27, i32:105, i32:207, i32:44, i32:42")))

     (test-case "ZST boxes emit zero allocator buckets and hold >16,384 live handles without OOM"
       (define zst-slots
         (for/list ([i (in-range slots-per-frame)])
           (string->symbol (format "zst-~a" i))))
       ;; 280 frames × 60 handles = 16,800 live Box 1 / Box Nil handles simultaneously (> 16,384 words).
       (define zst-unlimited-program
         `((struct nil () #:type-name Nil)
           (struct unit () #:type-name Unit)
           (: id (∀ ([t : Word]) (→ t t)))
           (define (id x) x)
           (: hold-unit-boxes (→ i32 i32))
           (define (hold-unit-boxes n)
             (if (i32!= n 0)
                 (let*-values (,@(for/list ([s (in-list zst-slots)])
                                   `((,s) (id (put (ann (ebox) (EBox (List))) (list)))))
                               [(r) (hold-unit-boxes (i32- n 1))])
                   ,@(for/list ([s (in-list zst-slots)])
                       `(let-values ([(eb _u) (take ,s)]) (debox eb)))
                   r)
                 16800))
           (: hold-nil-boxes (→ i32 i32))
           (define (hold-nil-boxes n)
             (if (i32!= n 0)
                 (let*-values (,@(for/list ([s (in-list zst-slots)])
                                   `((,s) (id (put (ebox) (nil)))))
                               [(r) (hold-nil-boxes (i32- n 1))])
                   ,@(for/list ([s (in-list zst-slots)])
                       `(let-values ([(eb _n) (take ,s)]) (debox eb)))
                   r)
                 16800))
           (: zst-probe (→ (Values i32 i32 i32)))
           (define (zst-probe)
             (let ([u (id (put (ebox) (unit)))])
               (let-values ([(eb v) (take u)])
                 (match v
                   [(unit)
                    (debox eb)
                    (values (hold-unit-boxes 280)
                            (hold-nil-boxes 280)
                            42)]))))))
       (define wat (compile-datums zst-unlimited-program))
       (check-false (regexp-match? #rx"[$]alloc-|[$]free-|[$]free-head-" wat))
       (check-exports (compile-and-run wat)
                      '("zst-probe() => i32:16800, i32:16800, i32:42")))

     (test-case "Boolean, cond, and trap-free Wasm 32-bit primitives assemble, validate, and run"
       (define bool-prims-program
         '((: b2i (→ Boolean i32))
           (define (b2i b) (if b 1 0))
           (: classify (→ i32 i32))
           (define (classify n)
             (cond
               [(s32< n 0) -1]
               [(i32= n 0) 0]
               [else 1]))
           (: bool-prims-probe (→ (Values i32 i32 i32 i32 i32 i32)))
           (define (bool-prims-probe)
             (let*-values ([(bb) (put (ebox) (u32< 1 -1))]
                           [(eb flag) (take bb)]
                           [(_) (debox eb)])
               (values (i32+ (classify -7) (i32+ (classify 0) (classify 9)))
                       (b2i flag)
                       (b2i (s32< -1 1))
                       (s32shr -1 1)
                       (u32shr -1 1)
                       (i32shl 1 33))))))
       (check-exports (compile-and-run (compile-datums bool-prims-program))
                      '("bool-prims-probe() => i32:0, i32:1, i32:1, i32:4294967295, i32:2147483647, i32:2")))

     (test-case "Trap-free i32 bit-count and rotation primitives emit Wasm MVP ops and run"
       (define bit-ops-program
         '((: bit-ops-probe (→ (Values i32 i32 i32 i32 i32)))
           (define (bit-ops-probe)
             (values (i32clz 0)
                     (i32ctz 8)
                     (i32popcnt 1431655765)
                     (i32rotl -2147483648 1)
                     (i32rotr 1 1)))))
       (define wat (compile-datums bit-ops-program))
       (for ([op (in-list '("i32.clz" "i32.ctz" "i32.popcnt" "i32.rotl" "i32.rotr"))])
         (check-true (string-contains? wat op) (format "expected ~a in WAT" op)))
       (check-exports (compile-and-run wat)
                      '("bit-ops-probe() => i32:32, i32:3, i32:16, i32:1, i32:2147483648")))))
