#lang racket/base

(require racket/file
         racket/port
         racket/runtime-path
         racket/string
         racket/system
         rackunit
         pre-racket
         pre-racket/eval
         pre-racket/private/types
         pre-racket/private/wasm-ir
         pre-racket/wat
         "support.rkt")

(define repo-root (collection-path "pre-racket"))

(define-values (wat2wasm wasm-validate wasm-interp)
  (require-or-find-wabt "slice1b Path C checks"))

(define (compile-datums forms #:tier [tier 'main] #:opt? [opt? #t])
  (compile-pre-racket (map (λ (f) (datum->syntax #f f)) forms) #:tier tier #:opt? opt?))

(define (compile-datums-checked forms #:tier [tier 'main])
  (compile-pre-racket-checked (map (λ (f) (datum->syntax #f f)) forms) #:tier tier))

(define (compile-source source [source-name 'slice1b-test])
  (define links-path (make-temporary-file "pre-racket-s1b-links-~a.rktd"))
  (dynamic-wind
    void
    (λ ()
      (write-to-file (list (list "pre-racket" (path->string (simplify-path repo-root))))
                     links-path #:exists 'truncate)
      (parameterize ([current-library-collection-links
                      (cons links-path (current-library-collection-links))]
                     [current-namespace (make-base-namespace)]
                     [read-accept-reader #t])
        (define in (open-input-string source))
        (port-count-lines! in)
        (eval (read-syntax source-name in))
        (dynamic-require ''anonymous-module 'wat)))
    (λ () (delete-file links-path))))

(define (run-tool tool . args)
  (define out (open-output-string))
  (define ok?
    (parameterize ([current-output-port out] [current-error-port out])
      (apply system* tool args)))
  (define output (get-output-string out))
  (unless ok?
    (fail-check (format "~a failed: ~a" tool output)))
  output)

(define (run-wasm wat)
  (define dir (make-temporary-file "pre-racket-s1b-wasm-~a" 'directory))
  (define text-path (build-path dir "program.wat"))
  (define binary-path (build-path dir "program.wasm"))
  (dynamic-wind
    void
    (λ ()
      (display-to-file wat text-path)
      (run-tool wat2wasm text-path "-o" binary-path)
      (when wasm-validate (run-tool wasm-validate binary-path))
      (string-split (run-tool wasm-interp "-V" "200000" "--run-all-exports" binary-path) "\n"))
    (λ () (delete-directory/files dir))))

(define (check-path-a-and-c! forms expected-exports)
  (define checked (compile-datums-checked forms))
  (define actual-a (eval-pre-racket-exports checked))
  (for ([entry (in-list expected-exports)])
    (check-equal? (cdr (assoc (car entry) actual-a)) (cdr entry)
                  (format "Path A mismatch for ~a" (car entry))))
  (when (and wat2wasm wasm-interp)
    (for ([opt? (in-list '(#f #t))])
      (define wat (compile-datums forms #:opt? opt?))
      (define lines (run-wasm wat))
      (for ([entry (in-list expected-exports)])
        (define name (car entry))
        (define vals (eval-ok-values (cdr entry)))
        (define expected-line
          (if (null? vals)
              (format "~a() => " name)
              (format "~a() => ~a" name
                      (string-join (map (λ (v) (format "i32:~a" v)) vals) ", "))))
        (check-true (and (member expected-line lines) #t)
                    (format "Path C (opt?=~a) missing ~s in ~s" opt? expected-line lines))))))

(define (reject label rx forms #:tier [tier 'main])
  (test-case label
    (check-exn (λ (exn) (and (exn:fail:syntax? exn) (regexp-match? rx (exn-message exn))))
               (λ () (compile-datums forms #:tier tier)))))

(module+ test
  ;; --- 1. Positive end-to-end Path A <-> Path C (opt=#f/#t) ---
  (test-case "Slice 1b features run identically on Path A and WABT (opt=#f and opt=#t)"
    (define prog
      '((struct point ([x : i32] [y : i32]) #:type-name Point)
        (define-type Choice (⊕ 0 i32 0 (List i32 Boolean)))
        (define-type WrapI32 (⊕ i32))

        ;; (tag n) + Fin n + 1 = (⊕ (List)) (0 Wasm slots)
        (: fin1-id (→ 1 1))
        (define (fin1-id u) (match u [(tag 0) (tag 0)]))

        (: fin3-val (→ 3 i32))
        (define (fin3-val t)
          (match t
            [(tag 0) 10]
            [(tag 1) 20]
            [(tag 2) 30]))

        ;; Single-arm (⊕ T)
        (: wrap-inc (→ WrapI32 i32))
        (define (wrap-inc w)
          (match w [(variant 0 n) (i32+ n 1)]))

        ;; match+ skipping 0 arms
        (: sum-choice (→ Choice i32))
        (define (sum-choice c)
          (match+ c
            [n n]
            [(list a b) (if b a (i32- 0 a))]))

        ;; match* + nested literals + _ + list . rest
        (: eval-pair (→ i32 Boolean i32))
        (define (eval-pair x b)
          (match* (x b)
            [(0 #t) 100]
            [(0 #f) 101]
            [(_ #t) (i32+ x 1)]
            [(_ _) (i32- x 1)]))

        ;; define/match
        (: fib-like (→ i32 i32))
        (define/match (fib-like n)
          [(0) 1]
          [(1) 1]
          [(k) (i32+ k 10)])

        ;; let-values with . rest and single-id rest
        (: split-vals (→ i32))
        (define (split-vals)
          (let*-values ([(a . rs) (values 5 6 7)]
                        [all (values 1 2 3)])
            (match* (rs all)
              [((list x y) (list p . q))
               (match q
                 [(list q1 q2) (i32+ (i32+ a x) (i32+ y (i32+ p (i32+ q1 q2))))])])))

        ;; Relaxed begin with Copy values and (Values)
        (: relaxed-begin (→ i32))
        (define (relaxed-begin)
          (begin
            42
            (list 1 2)
            (ann (tag 0) 1)
            (values)
            (values 3 4)
            99))

        ;; define with . rest + flat calls + apply
        (: sum-rest (→ i32 i32 i32 Boolean i32))
        (define (sum-rest base . rest)
          (match rest
            [(list x y flag) (if flag (i32+ base (i32+ x y)) base)]))

        ;; base parameter destructuring with struct, list, and . rest
        (: destruct-params (→ Point (List i32 i32) i32 i32 i32))
        (define (destruct-params (point px py) (list a b) . rs)
          (match rs
            [(list r1 r2) (i32+ (i32+ px py) (i32+ (i32+ a b) (i32+ r1 r2)))]))

        ;; apply with prefix args and polymorphic inst-at
        (: poly-pair (∀ ([a : Reg] [b : Reg]) (→ a b (List a b))))
        (define (poly-pair x y) (list x y))

        (: probe (→ (Values i32 i32 i32 i32 i32 i32 i32 i32 i32)))
        (define (probe)
          (let* ([u (fin1-id (tag 0))]
                 [f (match u [(tag 0) (fin3-val (tag 2))])]
                 [w (wrap-inc (ann (variant 0 41) WrapI32))]
                 [c (i32+ (sum-choice (variant 1 7))
                          (sum-choice (variant 3 (list 5 #f))))]
                 [ms (i32+ (eval-pair 0 #f) (eval-pair 9 #t))]
                 [dm (i32+ (fib-like 0) (fib-like 5))]
                 [lv (split-vals)]
                 [bg (relaxed-begin)]
                 [sr (i32+ (sum-rest 10 20 30 #t)
                           (apply sum-rest 10 (list 20 30 #f)))]
                 [dp (destruct-params (point 1 2) (list 3 4) 5 6)]
                 [ap (match (apply (inst-at (inst-at poly-pair 0 i32) 0 Boolean)
                                   7 (list #t))
                       [(list pv pb) (if pb pv 0)])])
            (values (i32+ f w) c ms dm lv bg sr dp ap)))))

    (check-path-a-and-c!
     prog
     (list (cons "probe" (eval-ok '(72 2 111 16 24 99 70 21 7))))))

  (test-case "Linear resources work through nested match, list . rest, and apply"
    (define prog
      '((: box-pair-sum (→ (List (Box i32) i32) i32))
        (define (box-pair-sum xs)
          (match xs
            [(list b 0)
             (let*-values ([(eb v) (take b)]) (debox eb) (i32+ v 100))]
            [(list b _)
             (let*-values ([(eb v) (take b)]) (debox eb) v)]))
        (: probe (→ i32))
        (define (probe)
          (i32+ (box-pair-sum (list (put (ebox) 5) 0))
                (apply box-pair-sum (list (list (put (ebox) 7) 1)))))))
    (check-path-a-and-c! prog (list (cons "probe" (eval-ok '(112))))))

  (test-case "Fin 1 = (⊕ (List)) uses 0 Wasm slots and single-arm (⊕ T) uses 0 tag slots"
    (check-equal? (type-slots 1) 0)
    (check-equal? (type-layout 1) (layout 0 4 '()))
    (check-equal? (normalize-stack-type #'(⊕ (List))) 1)
    (check-equal? (normalize-stack-type #'(⊕ i32)) '(⊕ i32))
    (check-equal? (type-slots '(⊕ i32)) 1)
    (define wat
      (compile-datums
       '((: id1 (→ 1 1))
         (define (id1 x) x)
         (: id-wrap (→ (⊕ i32) (⊕ i32)))
         (define (id-wrap x) x))))
    (check-false (regexp-match? #rx"br_table" wat)))

  ;; --- 2. Negative tests from Acceptance Matrix ---
  (reject "begin rejects dropping a linear Box"
          #rx"unused linear binding: _"
          '((: bad (→ i32))
            (define (bad) (begin (put (ebox) 1) 0))))

  (reject "begin rejects dropping a linear multi-value channel"
          #rx"unused linear binding: _"
          '((: bad (→ i32))
            (define (bad) (begin (values 1 (ann (ebox) (EBox i32))) 0))))

  (reject "match statically rejects clauses targeting 0 arm"
          #rx"match clause targets uninhabited 0 arm"
          '((: bad (→ (⊕ 0 i32) i32))
            (define (bad s)
              (match s
                [(variant 0 z) (absurd z)]
                [(variant 1 n) n]))))

  (reject "(⊕ T) cannot be used where T is expected"
          #rx"expected i32, got [(]⊕ i32[)]"
          '((: bad (→ (⊕ i32) i32))
            (define (bad s) s)))

  (reject "T cannot be used where (⊕ T) is expected"
          #rx"expected [(]⊕ i32[)], got i32"
          '((: bad (→ i32 (⊕ i32)))
            (define (bad x) x)))

  (reject "1 = (⊕ (List)) cannot be forged by (list)"
          #rx"expected 1, got [(]List[)]"
          '((: bad (→ 1))
            (define (bad) (list))))

  (reject "(tag 0) cannot be used where (List) is expected"
          #rx"variant 0: expected a sum or finite type, got [(]List[)]"
          '((: bad (→ (List)))
            (define (bad) (tag 0))))

  (reject "[(tag k) ...] on non-(List) arm is rejected"
          #rx"expected [(]list ...[)] pattern for type i32"
          '((: bad (→ (⊕ i32 (List)) i32))
            (define (bad s)
              (match s
                [(tag 0) 0]
                [(tag 1) 1]))))

  (reject "match+ active branch count mismatch is rejected"
          #rx"match[+] on [(]⊕ 0 i32 0 Boolean[)] requires 2 active branch[(]es[)], got 1"
          '((: bad (→ (⊕ 0 i32 0 Boolean) i32))
            (define (bad s) (match+ s [n n]))))

  (reject "match+ on non-sum i32 is rejected"
          #rx"match[+] requires a sum or finite type scrutinee, got i32"
          '((: bad (→ i32 i32))
            (define (bad n) (match+ n [x x]))))

  (reject "define/match rejects patterns in header parameters"
          #rx"define/match parameters must be plain identifiers"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ Point i32))
            (define/match (bad (point x y))
              [(p) 0])))

  (reject "define . rest rejects overlong fixed parameter prefix"
          #rx"too many fixed parameters for signature: expected at most 1, got 2"
          '((: bad (→ i32 i32))
            (define (bad a b . rest) a)))

  (test-case "kernel tier rejects base/main forms from Slice 1b"
    (for ([src (in-list
                (list "#lang pre-racket/kernel\n(: f (→ 2 i32))\n(define (f x) (match+ x [_ 0] [_ 1]))"
                      "#lang pre-racket/kernel\n(: f (→ i32 i32))\n(define (f x) (match* (x) [(a) a]))"
                      "#lang pre-racket/kernel\n(: f (→ i32 i32))\n(define/match (f x) [(a) a])"
                      "#lang pre-racket/kernel\n(: f (→ (⊕ (List)) (⊕ (List))))\n(define (f x) (tag 0))"
                      "#lang pre-racket/kernel\n(: f (→ i32 i32))\n(define (f x) (apply i32+ (list x 1)))"
                      "#lang pre-racket/kernel\n(struct p ([x : i32]))\n(: f (→ p i32))\n(define (f (p x)) x)"))])
      (check-exn exn:fail:syntax? (λ () (compile-source src)))))

  ;; Review regression tests (PR #63)
  (test-case "dead apply tail and dead match+ scrutinee compile cleanly across both backends"
    (define prog
      '((: stop (→ 0))
        (define (stop) (stop))
        (: dead-apply (→ i32 i32))
        (define (dead-apply _x)
          (apply i32+ 1 (ann (absurd (stop)) (List i32))))
        (: consume-void-and-i32 (→ Void i32 i32))
        (define (consume-void-and-i32 _u n) n)
        (: dead-apply-prefix-consume (→ (Box i32) i32))
        (define (dead-apply-prefix-consume b)
          (let-values ([(eb _v) (take b)])
            (apply consume-void-and-i32 (debox eb) (ann (absurd (stop)) (List i32)))))
        (: dead-match-plus (→ i32 i32))
        (define (dead-match-plus _x)
          (match+ (absurd (stop))))
        (: live (→ i32))
        (define (live) 42)))
    (check-path-a-and-c! prog `(("live" . ,(eval-ok '(42))))))

  (test-case "apply preserves argument type context and scalar refinement evidence"
    (define prog
      '((: pick (→ 2 i32))
        (define (pick t) (match t [(tag 0) 10] [(tag 1) 20]))
        (: positive (→ (Refine ([n : i32]) (s32> n 0)) i32))
        (define (positive n) n)
        (: run (→ (Values i32 i32 i32 i32)))
        (define (run)
          (let ([empty (ann (list) (List))])
            (values (apply pick (list (tag 1)))
                    (apply pick (tag 1) (list))
                    (apply pick (tag 1) empty)
                    (apply positive (list 1)))))))
    (check-path-a-and-c! prog `(("run" . ,(eval-ok '(20 20 20 1))))))

  (reject "pattern targeting 0 arm after wildcard is rejected statically"
          #rx"match clause targets uninhabited 0 arm"
          '((: bad (→ (⊕ 0 i32) i32))
            (define (bad s) (match s [_ 10] [(variant 0 z) (absurd z)]))))

  (reject "out-of-range (tag 2) after wildcard is rejected statically"
          #rx"match tag 2 out of range for 2-arm sum 2"
          '((: bad (→ 2 i32))
            (define (bad x) (match x [_ 10] [(tag 2) 20]))))

  (test-case "fallback binder for borrowed struct preserves View type"
    (define prog
      '((struct owner ([b : (Box i32)] [flag : Boolean]) #:type-name Owner)
        (: read-viewed (→ (View Owner) i32))
        (define (read-viewed viewed)
          (match viewed
            [(owner b #t) (box-ref b)]
            [other
             (let-values ([(b _flag) (owner->values other)])
               (box-ref b))]))
        (: run (→ (Values i32 i32)))
        (define (run)
          (let* ([o1 (owner (put (ebox) 11) #t)]
                 [o2 (owner (put (ebox) 22) #f)]
                 [r1 (view (o1) (read-viewed o1))]
                 [r2 (view (o2) (read-viewed o2))])
            (let*-values ([(b1 _f1) (owner->values o1)]
                          [(b2 _f2) (owner->values o2)])
              (debox (let-values ([(eb _) (take b1)]) eb))
              (debox (let-values ([(eb _) (take b2)]) eb))
              (values r1 r2))))))
    (check-path-a-and-c! prog `(("run" . ,(eval-ok '(11 22))))))

  (test-case "wildcard on large Fin n shares default branch without materializing every tag"
    (define prog
      '((: f (→ 3000 i32))
        (define (f x) (match x [(tag 0) 0] [_ 1]))
        (: run (→ (Values i32 i32)))
        (define (run) (values (f (tag 0)) (f (tag 2999))))))
    (define wat (compile-datums prog #:opt? #f))
    (check-true (< (string-length wat) 20000))
    (check-path-a-and-c! prog `(("run" . ,(eval-ok '(0 1))))))

  (test-case "polymorphic apply with list variable does not leave unconstrained instances"
    (define prog
      '((: choose (∀ ([a : Copy]) (→ a i32 a)))
        (define (choose x ignored) x)
        (: f (→ i32))
        (define (f)
          (let ([tail (list 1)])
            (apply choose 42 tail)))))
    (check-path-a-and-c! prog `(("f" . ,(eval-ok '(42))))))

  (reject "dead-tail apply rejects unknown callee"
          #rx"unknown function: typo"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: bad (→ i32))
            (define (bad) (apply typo (ann (absurd (stop)) (List i32))))))

  (reject "dead-tail apply rejects arity mismatch"
          #rx"i32[+]: expected 2 argument[(]s[)], got 3"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: bad (→ i32))
            (define (bad) (apply i32+ 1 (ann (absurd (stop)) (List i32 i32))))))

  (reject "dead-tail apply rejects non-List annotated tail"
          #rx"apply: last argument must have a [(]List ...[)] type, got i32"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: bad (→ i32))
            (define (bad) (apply i32+ 1 (ann (absurd (stop)) i32)))))

  (reject "dead-tail apply rejects ill-typed prefix argument"
          #rx"expected i32, got Boolean"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: bad (→ i32))
            (define (bad) (apply i32+ #t (ann (absurd (stop)) (List i32))))))

  (reject "unannotated dead-tail apply rejects ill-typed prefix argument"
          #rx"expected i32, got Boolean"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: bad (→ i32))
            (define (bad) (apply i32+ #t (absurd (stop))))))

  (test-case "unannotated dead-tail apply preserves prefix type context and leaves unknown tail type params unconstrained"
    (define prog
      '((: stop (→ 0))
        (define (stop) (stop))
        (: consume (→ (EBox i32) i32 i32))
        (define (consume eb n) (debox eb) n)
        (: pick-fin (→ 2 i32 i32))
        (define (pick-fin t n) (match t [(tag 0) n] [(tag 1) (i32+ n 1)]))
        (: poly-two (∀ ([a : Copy] [b : Copy]) (→ a b i32)))
        (define (poly-two _x _y) 0)
        (: dead-ebox (→ i32 i32))
        (define (dead-ebox _x) (apply consume (ebox) (absurd (stop))))
        (: dead-tag (→ i32 i32))
        (define (dead-tag _x) (apply pick-fin (tag 1) (absurd (stop))))
        (: dead-poly (→ i32 i32))
        (define (dead-poly _x) (apply poly-two 42 (absurd (stop))))
        (: live (→ i32))
        (define (live) 7)))
    (define wat (compile-datums prog #:opt? #f))
    (check-true (regexp-match? #rx"call [$]alloc-4" wat))
    (check-path-a-and-c! prog `(("live" . ,(eval-ok '(7))))))

  (reject "unannotated dead-tail apply enforces resolved kind constraints from prefix"
          #rx"pick-copy: type parameter requires a Copy type, got [(]Box i32[)]"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: pick-copy (∀ ([a : Copy]) (→ a i32 i32)))
            (define (pick-copy ignored n) n)
            (: bad (→ i32))
            (define (bad) (apply pick-copy (put (ebox) 1) (absurd (stop))))))

  (test-case "high-tag sparse Fin n dispatch stays compact in both checking and lowering"
    (define prog
      '((: f (→ 12000 i32))
        (define (f x) (match x [(tag 11999) 10] [_ 20]))
        (: big (→ 1000000000 i32))
        (define (big x) (match x [(tag 999999999) 100] [_ 200]))
        (: run (→ (Values i32 i32 i32 i32)))
        (define (run)
          (values (f (tag 0)) (f (tag 11999))
                  (big (tag 0)) (big (tag 999999999))))))
    (define wat (compile-datums prog #:opt? #f))
    (check-true (< (string-length wat) 4000))
    (check-false (regexp-match? #rx"br_table" wat))
    (check-path-a-and-c! prog `(("run" . ,(eval-ok '(20 10 200 100))))))

  (test-case "single-pass match preserves linear use, true/false facts, and Dead evaluation"
    (define prog
      '((struct holder ([b : (Box i32)]) #:type-name Holder)
        (: linear (→ (Values i32 i32)))
        (define (linear)
          (define first (match (holder (put (ebox) 44)) [(holder b) b]))
          (define tagged (holder (put (ebox) 17)))
          (define second (match tagged [(holder b) b]))
          (define a (take! first))
          (define b (take! second))
          (debox! first)
          (debox! second)
          (values a b))
        (: classify (→ i32 i32))
        (define (classify x)
          (match (s32< x 0)
            [#t (i32- 0 (ann x (Refine ([r : i32]) (s32< r 0))))]
            [#f (ann x (Refine ([r : i32]) (s32>= r 0)))]))
        (: proof (→ (Values i32 i32)))
        (define (proof) (values (classify -9) (classify 7)))
        (: stop (→ 0))
        (define (stop) (stop))
        (: dead (→ i32))
        (define (dead)
          (if #f
              (match (ann (absurd (stop)) i32) [n (i32+ n 555)])
              73))))
    (check-path-a-and-c!
     prog
     (list (cons "linear" (eval-ok '(44 17)))
           (cons "proof" (eval-ok '(9 7)))
           (cons "dead" (eval-ok '(73)))))
    (for ([opt? (in-list '(#f #t))])
      (check-false (regexp-match? #rx"i32[.]const 555" (compile-datums prog #:opt? opt?))))))
