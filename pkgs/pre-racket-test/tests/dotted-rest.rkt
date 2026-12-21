#lang racket/base

(require rackunit
         racket/file
         racket/match
         racket/port
         racket/string
         racket/system
         pre-racket
         pre-racket/private/ast
         pre-racket/private/check
         pre-racket/private/eval
         pre-racket/private/lower
         pre-racket/private/wat)

(define (compile-datums datums #:tier [tier 'main] #:opt? [opt? #t])
  (compile-pre-racket (map (λ (d) (datum->syntax #f d)) datums) #:tier tier #:opt? opt?))

(define (eval-datums datums export-name [args '()] #:tier [tier 'main])
  (define checked (compile-pre-racket-checked (map (λ (d) (datum->syntax #f d)) datums) #:tier tier))
  (eval-pre-racket-export checked export-name args))

(define (run-tool tool . args)
  (define exe (find-executable-path tool))
  (and exe
       (let ([out (open-output-string)]
             [err (open-output-string)])
         (define ok?
           (parameterize ([current-output-port out]
                          [current-error-port err])
             (apply system* exe args)))
         (values ok? (get-output-string out) (get-output-string err)))))

(define (parse-interp-output text)
  (define m (regexp-match #rx"=>([^\r\n]*)" text))
  (unless m (error 'parse-interp-output "unexpected wasm-interp output: ~s" text))
  (define rhs (string-trim (cadr m)))
  (cond
    [(string=? rhs "") '()]
    [else
     (for/list ([tok (in-list (regexp-match* #rx"i32:(-?[0-9]+)" rhs #:match-select cadr))])
       (define u (string->number tok))
       (if (>= u #x80000000) (- u #x100000000) u))]))

(define (check-path-a-and-c! datums calls #:tier [tier 'main])
  (define wat2wasm (find-executable-path "wat2wasm"))
  (define wasm-validate (find-executable-path "wasm-validate"))
  (define wasm-interp (find-executable-path "wasm-interp"))
  (define require-wabt? (and (getenv "PRE_RACKET_REQUIRE_WABT") #t))
  (when (and require-wabt? (not (and wat2wasm wasm-validate wasm-interp)))
    (fail "PRE_RACKET_REQUIRE_WABT is set but wat2wasm/wasm-validate/wasm-interp not found"))
  (for ([call (in-list calls)])
    (match-define (list name args expected) call)
    (check-equal? (eval-datums datums (string->symbol name) args #:tier tier)
                  expected
                  (format "Path A mismatch for ~a" name)))
  (for ([opt? (in-list '(#f #t))])
    (define wat (compile-datums datums #:tier tier #:opt? opt?))
    (when (and wat2wasm wasm-interp)
      (define tmp-wat (make-temporary-file "pr95-~a.wat"))
      (define tmp-wasm (make-temporary-file "pr95-~a.wasm"))
      (dynamic-wind
        void
        (λ ()
          (display-to-file wat tmp-wat #:exists 'replace)
          (define-values (ok1 _o1 e1) (run-tool "wat2wasm" (path->string tmp-wat) "-o" (path->string tmp-wasm)))
          (check-true ok1 (format "wat2wasm failed (opt=~a): ~a" opt? e1))
          (when wasm-validate
            (define-values (okv _ov ev) (run-tool "wasm-validate" (path->string tmp-wasm)))
            (check-true okv (format "wasm-validate failed (opt=~a): ~a" opt? ev)))
          (for ([call (in-list calls)])
            (match-define (list name args expected) call)
            (define arg-flags
              (for/list ([a (in-list args)])
                (format "--argument=i32:~a" a)))
            (define-values (ok2 o2 e2)
              (apply run-tool "wasm-interp" (path->string tmp-wasm) (format "--run-export=~a" name) arg-flags))
            (check-true ok2 (format "wasm-interp failed for ~a (opt=~a): ~a" name opt? e2))
            (check-equal? (eval-ok (parse-interp-output o2))
                          expected
                          (format "WABT mismatch for ~a (opt=~a)" name opt?))))
        (λ ()
          (when (file-exists? tmp-wat) (delete-file tmp-wat))
          (when (file-exists? tmp-wasm) (delete-file tmp-wasm)))))))

(define (reject label rx datums #:tier [tier 'main])
  (test-case label
    (check-exn
     (λ (e) (and (exn:fail:syntax? e) (regexp-match? rx (exn-message e))))
     (λ () (compile-datums datums #:tier tier)))))

(module+ test
  (test-case "Zero args, empty rest (k = n), heterogeneous rest, and logical-value vs Wasm-slot matching"
    (define prog
      '((struct pair ([x : i32] [y : i32]) #:type-name Pair)
        (struct nil () #:type-name Nil)

        ;; k = n = 0 => rest : (List)
        (: zero-args (-> i32))
        (define (zero-args . rest)
          (match rest
            [(list) 11]))

        ;; k = n = 1 => rest : (List)
        (: exact-fixed (-> i32 i32))
        (define (exact-fixed a . rest)
          (match rest
            [(list) (i32+ a 1)]))

        ;; 0-slot Void is still 1 logical input position => rest : (List Void)
        (: void-in-rest (-> Void i32))
        (define (void-in-rest . rest)
          (match rest
            [(list u)
             (let-values ([() (void->values u)]) 22)]))

        ;; 0-slot Nil and 2-slot Pair match by logical position, not Wasm slot count
        (: logical-positions (-> Pair Nil i32 Boolean i32))
        (define (logical-positions p . rest)
          (match-define (pair px py) p)
          (match-define (list (nil) n flag) rest)
          (if flag (i32+ (i32+ px py) n) px))

        ;; k = 0 with heterogeneous inputs including a nested List
        (: all-rest (-> i32 Boolean (List i32 i32) i32))
        (define (all-rest . rest)
          (match-define (list base flag (list a b)) rest)
          (if flag (i32+ base (i32+ a b)) base))

        (: run (-> (Values i32 i32 i32 i32 i32)))
        (define (run)
          (define empty-xs (list))
          (define r0 (i32+ (zero-args)
                           (i32+ (apply zero-args (list))
                                 (apply zero-args empty-xs))))
          (define r1 (i32+ (exact-fixed 4)
                           (i32+ (apply exact-fixed 4 (list))
                                 (apply exact-fixed 4 empty-xs))))
          (define r2 (void-in-rest (void)))
          (define tail-lp (list (nil) 7 #t))
          (define r3 (i32+ (logical-positions (pair 3 4) (nil) 7 #t)
                           (apply logical-positions (pair 3 4) tail-lp)))
          (define nested (list 5 6))
          (define r4 (i32+ (all-rest 10 #t nested)
                           (apply all-rest 10 (list #f (list 5 6)))))
          ;; r0=33, r1=15, r2=22, r3=28, r4=31
          (values r0 r1 r2 r3 r4))))

    (check-path-a-and-c! prog `(("run" () ,(eval-ok '(33 15 22 28 31)))))
    ;; Pure stack-only module emits zero allocator calls/memory
    (define wat (compile-datums prog #:opt? #t))
    (check-false (regexp-match? #rx"\\$alloc" wat)))

  (test-case "Declared List input is one value (never implicitly spliced), including empty (List)"
    (define prog
      '(;; Deliberately keeping old-style List parameter: rest is (List (List i32 i32 Boolean))
        (: kept-old-sig (-> i32 (List i32 i32 Boolean) i32))
        (define (kept-old-sig base . rest)
          (match-define (list (list a b flag)) rest)
          (if flag (i32+ base (i32+ a b)) base))

        ;; Zero-slot empty (List) in declared input position: rest is (List (List)), NOT (List)
        (: take-empty-list (-> i32 (List) i32))
        (define (take-empty-list base . rest)
          (match-define (list (list)) rest)
          (i32+ base 100))

        (: run (-> (Values i32 i32)))
        (define (run)
          (define inner (list 5 4 #t))
          (define wrapped (list inner))
          (define v1 (i32+ (kept-old-sig 10 (list 5 4 #f))
                           (i32+ (apply kept-old-sig 10 (list (list 5 4 #t)))
                                 (apply kept-old-sig 10 wrapped))))
          (define empty-arg (list (list)))
          (define v2 (i32+ (take-empty-list 7 (list))
                           (apply take-empty-list 8 empty-arg)))
          ;; v1 = 10 + 19 + 19 = 48, v2 = 107 + 108 = 215
          (values v1 v2))))

    (check-path-a-and-c! prog `(("run" () ,(eval-ok '(48 215))))))

  (test-case "Same signature with ordinary vs dotted headers has identical callers and Wasm ABI"
    (define prog
      '((: ord (-> i32 i32 Boolean i32))
        (define (ord a b flag)
          (if flag (i32+ a b) (i32- a b)))

        (: dot (-> i32 i32 Boolean i32))
        (define (dot a . rest)
          (match-define (list b flag) rest)
          (if flag (i32+ a b) (i32- a b)))

        (: run (-> (Values i32 i32)))
        (define (run)
          (define tail (list 4 #f))
          (values (i32+ (ord 10 4 #t)
                        (i32+ (apply ord 10 (list 4 #t))
                              (apply ord 10 tail)))
                  (i32+ (dot 10 4 #t)
                        (i32+ (apply dot 10 (list 4 #t))
                              (apply dot 10 tail)))))))

    (check-path-a-and-c! prog `(("run" () ,(eval-ok '(34 34)))))
    ;; Verify identical Wasm function parameter/result signatures for $ord and $dot
    (define wat (compile-datums prog #:opt? #t))
    (define forms (cdr (call-with-input-string wat read)))
    (define (func-sig sym)
      (for/first ([f (in-list forms)]
                  #:when (and (pair? f) (eq? (car f) 'func) (eq? (cadr f) sym)))
        (filter (λ (x) (and (pair? x) (memq (car x) '(param result)))) (cddr f))))
    (check-equal? (func-sig '$ord) (func-sig '$dot))
    (check-equal? (length (filter (λ (x) (eq? (car x) 'param)) (func-sig '$dot))) 3))

  (test-case "Linear ownership, View borrowing, inst-at polymorphism, and Refine through dotted . rest"
    (define prog
      '((define-type Pos (Refine ([x : i32]) (s32> x 0)))
        (define-type NonNeg (Refine ([x : i32]) (s32>= x 0)))

        ;; Owned linear Box and EBox in rest, plus borrowing via view before consumption
        (: borrow-and-consume (-> i32 (Box i32) (EBox i32) i32))
        (define (borrow-and-consume base . rest)
          (define peeked
            (view (rest)
              (match-define (list vb _veb) rest)
              (box-ref vb)))
          (match-define (list b eb) rest)
          (define-values (eb2 v) (take b))
          (debox eb)
          (debox eb2)
          (i32+ base (i32+ peeked v)))

        ;; Polymorphic dotted function with explicit inst-at and apply (literal + general)
        (: poly-rest (∀ ([a : Reg] [b : Copy]) (→ a b i32 (Values a b))))
        (define (poly-rest x . rest)
          (match-define (list y _n) rest)
          (values x y))

        ;; Refinement types preserved through dotted rest
        (: add-refined (-> NonNeg Pos Pos))
        (define (add-refined a . rest)
          (match-define (list b) rest)
          (if (and (s32<= a 1000) (s32<= b 1000))
              (i32+ a b)
              1))

        (: run (-> (Values i32 i32 i32)))
        (define (run)
          (define b1 (put (ebox) 20))
          (define eb1 (ann (ebox) (EBox i32)))
          (define r1 (borrow-and-consume 5 b1 eb1))
          (define b2 (put (ebox) 30))
          (define tail-poly (list #t 99))
          (define-values (b3 flag)
            (apply (inst-at (inst-at poly-rest 0 (Box i32)) 0 Boolean) b2 tail-poly))
          (define-values (eb3 v3) (take b3))
          (debox eb3)
          (define r2 (if flag v3 0))
          (define pos-tail (ann (list 7) (List Pos)))
          (define r3 (i32+ (add-refined 10 3)
                           (i32+ (apply add-refined 10 (list 4))
                                 (apply add-refined 10 pos-tail))))
          ;; r1 = 5+20+20 = 45, r2 = 30, r3 = 13 + 14 + 17 = 44
          (values r1 r2 r3))))

    (check-path-a-and-c! prog `(("run" () ,(eval-ok '(45 30 44))))))

  (test-case "Language tiers: pre-racket/kernel, pre-racket/base, and pre-racket support dotted . rest"
    ;; kernel tier: plain identifier rest + list->values
    (define kernel-prog
      '((: k-sum (→ i32 i32 i32 i32))
        (define (k-sum a . rest)
          (let-values ([(b c) (list->values rest)])
            (i32+ a (i32+ b c))))
        (: k-empty (→ i32 i32))
        (define (k-empty a . rest)
          (let-values ([() (list->values rest)]) a))
        (: k-run (→ i32))
        (define (k-run)
          (i32+ (k-sum 1 2 3) (k-empty 4)))))
    (check-path-a-and-c! kernel-prog `(("k-run" () ,(eval-ok '(10)))) #:tier 'kernel)

    ;; base tier: parameter destructuring + dotted rest + apply
    (define base-prog
      '((struct pt ([x : i32] [y : i32]) #:type-name Pt)
        (: b-sum (→ Pt i32 i32 i32))
        (define (b-sum (pt x y) . rest)
          (match rest
            [(list a b) (i32+ (i32+ x y) (i32+ a b))]))
        (: b-run (→ i32))
        (define (b-run)
          (let ([ts (list 3 4)])
            (i32+ (b-sum (pt 1 2) 3 4)
                  (apply b-sum (pt 1 2) ts))))))
    (check-path-a-and-c! base-prog `(("b-run" () ,(eval-ok '(20)))) #:tier 'base))

  ;; --- Negative tests ---
  (reject "Overlong fixed prefix (k > n) is rejected"
          #rx"too many fixed parameters for signature: expected at most 1, got 2"
          '((: bad (-> i32 i32))
            (define (bad a b . rest) a)))

  (reject "Overlong fixed prefix on zero-input function is rejected"
          #rx"too many fixed parameters for signature: expected at most 0, got 1"
          '((: bad (-> i32))
            (define (bad a . rest) a)))

  (reject "Multi-slot struct counts as 1 logical input, not 2 Wasm slots"
          #rx"too many fixed parameters for signature: expected at most 1, got 2"
          '((struct pair ([x : i32] [y : i32]))
            (: bad (-> pair i32))
            (define (bad a b . rest) 0)))

  (reject "Declared List parameter is not implicitly spliced at direct call site"
          #rx"kept: expected 2 argument\\(s\\), got 4"
          '((: kept (-> i32 (List i32 i32 Boolean) i32))
            (define (kept base . rest)
              (match-define (list (list a b _)) rest)
              (i32+ base (i32+ a b)))
            (: bad (-> i32))
            (define (bad) (kept 10 5 4 #t))))

  (reject "Declared List parameter is not implicitly spliced by apply (literal tail)"
          #rx"kept: expected 2 argument\\(s\\), got 4"
          '((: kept (-> i32 (List i32 i32 Boolean) i32))
            (define (kept base . rest)
              (match-define (list (list a b _)) rest)
              (i32+ base (i32+ a b)))
            (: bad (-> i32))
            (define (bad) (apply kept 10 (list 5 4 #t)))))

  (reject "Declared List parameter is not implicitly spliced by apply (general tail)"
          #rx"kept: expected 2 argument\\(s\\), got 4"
          '((: kept (-> i32 (List i32 i32 Boolean) i32))
            (define (kept base . rest)
              (match-define (list (list a b _)) rest)
              (i32+ base (i32+ a b)))
            (: bad (-> i32))
            (define (bad)
              (define xs (list 5 4 #t))
              (apply kept 10 xs))))

  (reject "Declared empty (List) parameter is not omitted at call site"
          #rx"take-empty: expected 2 argument\\(s\\), got 1"
          '((: take-empty (-> i32 (List) i32))
            (define (take-empty base . rest)
              (match-define (list (list)) rest)
              base)
            (: bad (-> i32))
            (define (bad) (take-empty 7))))

  (reject "Kept old-style List signature binds singleton (List (List ...)), rejecting 3-elem match"
          #rx"list pattern requires 1 element\\(s\\), got 3"
          '((: kept (-> i32 (List i32 i32 Boolean) i32))
            (define (kept base . rest)
              (match-define (list a b flag) rest)
              (if flag (i32+ base (i32+ a b)) base))))

  (reject "Dotted rest does not make arity variable (too many args at call)"
          #rx"f: expected 2 argument\\(s\\), got 3"
          '((: f (-> i32 i32 i32))
            (define (f a . rest)
              (match-define (list b) rest)
              (i32+ a b))
            (: bad (-> i32))
            (define (bad) (f 1 2 3))))

  (reject "Dotted rest does not make arity variable (too few args at call)"
          #rx"f: expected 2 argument\\(s\\), got 1"
          '((: f (-> i32 i32 i32))
            (define (f a . rest)
              (match-define (list b) rest)
              (i32+ a b))
            (: bad (-> i32))
            (define (bad) (f 1))))

  (reject "Linear Box in dotted rest cannot be dropped"
          #rx"unused linear binding: rest"
          '((: bad (-> i32 (Box i32) i32))
            (define (bad a . rest) a)))

  (reject "Linear Box in dotted rest cannot be used twice"
          #rx"binding already consumed: rest"
          '((: use-box (-> (List (Box i32)) i32))
            (define (use-box xs)
              (match-define (list b) xs)
              (define-values (eb v) (take b))
              (debox eb)
              v)
            (: bad (-> i32 (Box i32) i32))
            (define (bad a . rest)
              (i32+ a (i32+ (use-box rest) (use-box rest))))))

  (reject "View projected from dotted rest cannot escape view scope"
          #rx"view: result type cannot contain View"
          '((: bad (-> (Box i32) (View (Box i32))))
            (define (bad . rest)
              (define leaked
                (view (rest)
                  (match-define (list vb) rest)
                  vb))
              (match-define (list b) rest)
              (define-values (eb _v) (take b))
              (debox eb)
              leaked)))

  ;; --- Direct scalar host exports, zero-arg enumeration, and exact evaluator arity ---
  (test-case "Direct scalar host exports with dotted . rest: Path A, Path C (opt-off/on), arity checks, and zero-arg enumeration"
    (define prog
      '((: sum2 (-> i32 i32 i32))
        (define (sum2 . xs)
          (let-values ([(x y) (list->values xs)])
            (i32+ x y)))
        (: sum-prefix (-> i32 i32 i32))
        (define (sum-prefix a . xs)
          (match-define (list b) xs)
          (i32+ a b))
        (: ignore-rest (-> i32 i32 i32))
        (define (ignore-rest . _xs) 99)
        (: zero-dot (-> i32))
        (define (zero-dot . xs)
          (match xs [(list) 42]))
        (: zero-plain (-> i32))
        (define (zero-plain) 7)
        (: non-scalar (-> (List i32 i32) i32))
        (define (non-scalar . xs)
          (match-define (list (list a b)) xs)
          (i32+ a b))
        (: poly-dot (All ([a : Copy]) (-> a i32)))
        (define (poly-dot . _xs) 1)))

    ;; Direct calls with arguments on both Path A and Path C (opt=#f and opt=#t)
    (check-path-a-and-c!
     prog
     `(("sum2" (2 3) ,(eval-ok '(5)))
       ("sum-prefix" (10 25) ,(eval-ok '(35)))
       ("ignore-rest" (7 8) ,(eval-ok '(99)))
       ("zero-dot" () ,(eval-ok '(42)))
       ("zero-plain" () ,(eval-ok '(7)))))

    (define checked (compile-pre-racket-checked (map (λ (d) (datum->syntax #f d)) prog)))

    ;; Zero-arg export enumeration includes truly zero-arg dotted export and excludes multi-arg dotted exports
    (check-equal? (eval-pre-racket-exports checked)
                  `(("zero-dot" . ,(eval-ok '(42)))
                    ("zero-plain" . ,(eval-ok '(7)))))

    ;; Direct host export arity mismatches (too few / too many)
    (define (check-host-arity-error name args expected-n)
      (check-exn
       (λ (e)
         (and (exn:fail:contract? e)
              (regexp-match? #rx"argument count mismatch" (exn-message e))
              (regexp-match? (pregexp (format "expected: ~a" expected-n)) (exn-message e))
              (regexp-match? (pregexp (format "got: ~a" (length args))) (exn-message e))))
       (λ () (eval-pre-racket-export checked name args))
       (format "expected arity error for ~a with ~s" name args)))

    (check-host-arity-error 'sum2 '() 2)
    (check-host-arity-error 'sum2 '(2) 2)
    (check-host-arity-error 'sum2 '(2 3 4) 2)
    (check-host-arity-error 'sum-prefix '() 2)
    (check-host-arity-error 'sum-prefix '(10) 2)
    (check-host-arity-error 'sum-prefix '(10 25 1) 2)
    (check-host-arity-error 'ignore-rest '() 2)
    (check-host-arity-error 'ignore-rest '(7) 2)
    (check-host-arity-error 'ignore-rest '(7 8 9) 2)
    (check-host-arity-error 'zero-dot '(1) 0)

    ;; Non-scalar / polymorphic dotted functions remain ineligible for scalar host export
    (for ([name (in-list '(non-scalar poly-dot))])
      (check-exn
       (λ (e)
         (and (exn:fail:contract? e)
              (regexp-match? #rx"not eligible for scalar host export" (exn-message e))))
       (λ () (eval-pre-racket-export checked name '(1 2)))))

    ;; Verify lowered Wasm export set matches expected scalar exports
    (for ([opt? (in-list '(#f #t))])
      (define wat (compile-datums prog #:opt? opt?))
      (define export-names
        (for/list ([m (in-list (regexp-match* #rx"[(]export \"([^\"]+)\"" wat #:match-select cadr))])
          m))
      (check-equal? export-names '("sum2" "sum-prefix" "ignore-rest" "zero-dot" "zero-plain"))))

  (test-case "Internal Path A call-definition enforces exact declared arity on dotted . rest"
    (define prog
      '((: sum2 (-> i32 i32 i32))
        (define (sum2 . xs)
          (let-values ([(x y) (list->values xs)])
            (i32+ x y)))
        (: ignore-rest (-> i32 i32 i32))
        (define (ignore-rest . _xs) 99)
        (: caller (-> i32))
        (define (caller) (ignore-rest 1 2))))
    (define checked (compile-pre-racket-checked (map (λ (d) (datum->syntax #f d)) prog)))
    ;; Construct synthetic over-arity (3 args) and under-arity (1 arg) calls to 2-arg dotted ignore-rest
    (for ([bad-args (in-list (list (list (expression '(const 1) #f))
                                   (list (expression '(const 1) #f)
                                         (expression '(const 2) #f)
                                         (expression '(const 3) #f))))])
      (define mutated-defs
        (for/list ([d (in-list (checked-module-definitions checked))])
          (if (eq? (definition-name d) 'caller)
              (struct-copy definition d [body (expression `(call ignore-rest ,bad-args) #f)])
              d)))
      (define mutated (struct-copy checked-module checked [definitions mutated-defs]))
      (check-equal? (eval-pre-racket-export mutated 'caller '())
                    (eval-trap 'arity)
                    (format "expected exact-arity trap for ~a arg(s)" (length bad-args))))))
