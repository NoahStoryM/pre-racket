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

(define (compile-source src)
  (define in (open-input-string src))
  (port-count-lines! in)
  (define stx
    (parameterize ([read-accept-reader #t])
      (read-syntax 'slice1-audit-test in)))
  (define ns (make-base-namespace))
  (parameterize ([current-namespace ns]
                 [current-load-relative-directory repo-root])
    (eval stx)))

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
  (define checked (compile-datums-checked forms #:tier tier))
  (define actual-a (eval-pre-racket-exports checked))
  (for ([entry (in-list expected-alist)])
    (match-define (cons fn-name want) entry)
    (check-equal? (cdr (assoc fn-name actual-a)) want
                  (format "Path A mismatch for ~a" fn-name)))
  (when (and wat2wasm wasm-validate wasm-interp)
    (for ([opt? (in-list '(#f #t))])
      (define wat (compile-datums forms #:tier tier #:opt? opt?))
      (define tmp-dir (make-temporary-file "pre-racket-audit-~a" 'directory))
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
  ;; A1: Refine cross-path proof isolation (expr-vals, bool-facts, binder-bool-facts)
  ;; ------------------------------------------------------------------
  (reject "A1: Refine non-overflow fact from x=0 leaf does not leak to fallback leaf"
          #rx"refinement failed"
          '((: f (→ (List i32 Boolean) i32))
            (define (f p)
              (match p
                [(list 0 #t) 0]
                [(list x _) (ann (i32+ x 1) (Refine [r : i32] (= r (+ x 1))))]))))

  (reject "A1: bool-facts and binder-bool-facts do not leak across match leaves"
          #rx"refinement failed"
          '((: f (→ (List i32 Boolean) i32))
            (define (f p)
              (match p
                [(list 0 #t) 0]
                [(list x _)
                 (let ([ok (s32< (i32+ x 1) 10)])
                   (if ok (ann (i32+ x 1) (Refine [r : i32] (< r 10))) 0))]))))

  (test-case "A1: valid path-local Refine and guarded fallback pass Path A and Path C"
    (define prog
      '((: safe-inc (→ (List i32 Boolean) i32))
        (define (safe-inc p)
          (match p
            [(list 0 #t) 0]
            [(list x _)
             (if (s32< x 2147483647)
                 (ann (i32+ x 1) (Refine [r : i32] (= r (+ x 1))))
                 x)]))
        (: run (→ (Values i32 i32 i32)))
        (define (run)
          (values (safe-inc (list 0 #t))
                  (safe-inc (list 0 #f))
                  (safe-inc (list 2147483647 #f))))))
    (check-path-a-and-c! prog `(("run" . ,(eval-ok '(0 1 2147483647))))))

  ;; ------------------------------------------------------------------
  ;; A2: Canonical 32-bit normalization for i32 literal patterns
  ;; ------------------------------------------------------------------
  (test-case "A2: -1 and 4294967295 (and INT32_MIN forms) share one i32 pattern equivalence"
    (define prog
      '((: classify (→ i32 Boolean i32))
        (define (classify x b)
          (match (list x b)
            [(list -1 #t) 1]
            [(list 4294967295 #f) 2]
            [_ 3]))
        (: classify-min (→ i32 Boolean i32))
        (define (classify-min x b)
          (match (list x b)
            [(list -2147483648 #t) 10]
            [(list 2147483648 #f) 20]
            [_ 30]))
        (: refine-unsigned (→ i32 i32))
        (define (refine-unsigned x)
          (match x
            [4294967295 (ann (i32+ x 1) (Refine [r : i32] (= r 0)))]
            [_ 99]))
        (: run (→ (Values i32 i32 i32 i32 i32 i32 i32 i32)))
        (define (run)
          (values (classify -1 #t)
                  (classify -1 #f)
                  (classify 4294967295 #t)
                  (classify 4294967295 #f)
                  (classify 0 #f)
                  (classify-min -2147483648 #f)
                  (classify-min 2147483648 #t)
                  (refine-unsigned -1)))))
    (check-path-a-and-c! prog `(("run" . ,(eval-ok '(1 2 1 2 3 20 10 0))))))

  ;; ------------------------------------------------------------------
  ;; A3: walk-body hygiene (discarded body binder cannot leak or shadow `_`)
  ;; ------------------------------------------------------------------
  (test-case "A3: unbound `_` cannot capture discarded linear expression in multi-expr body"
    (check-exn
     (λ (e) (and (exn:fail:syntax? e) (regexp-match? #rx"unbound variable" (exn-message e))))
     (λ ()
       (compile-source
        (string-append
         "#lang pre-racket\n"
         "(: probe (→ i32))\n"
         "(define (probe)\n"
         "  (ann (ebox) (EBox i32))\n"
         "  (match _ [(list b) (debox b) 9]))\n")))))

  (test-case "A3: unbound `_` cannot capture discarded linear expression in begin"
    (check-exn
     (λ (e) (and (exn:fail:syntax? e) (regexp-match? #rx"unbound variable" (exn-message e))))
     (λ ()
       (compile-source
        (string-append
         "#lang pre-racket\n"
         "(: probe (→ i32))\n"
         "(define (probe)\n"
         "  (begin\n"
         "    (ann (ebox) (EBox i32))\n"
         "    (match _ [(list b) (debox b) 9])))\n")))))

  (test-case "A3: outer `_` binding is preserved across multi-expr body and begin"
    (define prog
      '((: keep-body (→ i32 i32))
        (define (keep-body _)
          1
          2
          _)
        (: keep-begin (→ i32 i32))
        (define (keep-begin _)
          (begin 1 2 _))
        (: run (→ (Values i32 i32)))
        (define (run)
          (values (keep-body 42) (keep-begin 99)))))
    (check-path-a-and-c! prog `(("run" . ,(eval-ok '(42 99))))))

  ;; ------------------------------------------------------------------
  ;; A4: Top-level `_` pattern must not erase linear scrutinee checks
  ;; ------------------------------------------------------------------
  (reject "A4: top-level `_` on already-consumed linear scrutinee is rejected"
          #rx"linear binding already consumed: b"
          '((: probe (→ i32))
            (define (probe)
              (let ([b (ann (ebox) (EBox i32))])
                (begin (debox b) (match b [_ 9]))))))

  (reject "A4: top-level `_` cannot silently drop a live linear scrutinee"
          #rx"unused linear binding"
          '((: probe (→ i32))
            (define (probe)
              (let ([b (ann (ebox) (EBox i32))])
                (match b [_ 9])))))

  (test-case "A4: unrestricted `_` and linear binder match still work across Path A and Path C"
    (define prog
      '((: consume-via-match (→ i32))
        (define (consume-via-match)
          (let ([b (ann (ebox) (EBox i32))])
            (match b [eb (debox eb) 9])))
        (: drop-copy (→ i32 i32))
        (define (drop-copy x)
          (match x [_ 7]))
        (: run (→ (Values i32 i32)))
        (define (run)
          (values (consume-via-match) (drop-copy 123)))))
    (check-path-a-and-c! prog `(("run" . ,(eval-ok '(9 7))))))

  ;; ------------------------------------------------------------------
  ;; A5: Unannotated Dead-tail apply validates flattened static rest prefix
  ;; ------------------------------------------------------------------
  (reject "A5: unannotated dead-tail apply rejects over-arity rest prefix"
          #rx"f: expected 1 argument[(]s[)], got at least 2"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: f (→ (List i32) i32))
            (define (f . xs) 9)
            (: bad (→ i32))
            (define (bad) (apply f #t #t (absurd (stop))))))

  (reject "A5: unannotated dead-tail apply rejects ill-typed rest prefix element"
          #rx"expected i32, got Boolean"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: f (→ (List i32) i32))
            (define (f . xs) 9)
            (: bad (→ i32))
            (define (bad) (apply f #t (absurd (stop))))))

  (reject "A5: unannotated dead-tail apply enforces Copy kind constraint on rest prefix"
          #rx"g: type parameter requires a Copy type, got [(]Box i32[)]"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: g (∀ ([t : Copy]) (→ (List t) i32)))
            (define (g . xs) 9)
            (: bad (→ i32))
            (define (bad) (apply g (put (ebox) 1) (absurd (stop))))))

  (test-case "A5: valid rest prefix with unannotated dead tail preserves context and left-to-right side effects"
    (define prog
      '((: stop (→ 0))
        (define (stop) (stop))
        (: make-tag (→ i32 2))
        (define (make-tag n)
          (if (i32= n 0) (tag 0) (tag 1)))
        (: h (→ (EBox i32) (List 2 i32) i32))
        (define (h eb . xs)
          (debox eb)
          (match xs
            [(list (tag 0) n) n]
            [(list (tag 1) n) (i32+ n 1)]))
        (: dead-rest (→ i32 i32))
        (define (dead-rest x)
          (apply h (ebox) (make-tag x) (absurd (stop))))
        (: live (→ i32))
        (define (live)
          (apply h (ebox) (tag 1) (list 41)))))
    (for ([opt? (in-list '(#f #t))])
      (define wat (compile-datums prog #:opt? opt?))
      (define forms (cdr (call-with-input-string wat read)))
      (define exports
        (for/hash ([f (in-list forms)]
                   #:when (match f [`(export ,_ (func ,_)) #t] [_ #f]))
          (match-define `(export ,name (func ,sym)) f)
          (values name sym)))
      (define user-fn-syms
        (for/list ([f (in-list forms)]
                   #:when (match f
                            [`(func ,sym ,_ ...)
                             (not (regexp-match? #rx"^[$](?:alloc|free)-[0-9]+$" (symbol->string sym)))]
                            [_ #f]))
          (cadr f)))
      (define stop-sym (list-ref user-fn-syms 0))
      (define make-tag-sym (list-ref user-fn-syms 1))
      (define dead-sym (hash-ref exports "dead-rest"))
      (define dead-fn
        (for/first ([f (in-list forms)]
                    #:when (match f [`(func ,sym ,_ ...) (eq? sym dead-sym)] [_ #f]))
          f))
      (check-not-false dead-fn (format "dead-rest function not found (opt?=~a)" opt?))
      (define calls
        (let loop ([node dead-fn] [acc '()])
          (match node
            [`(call ,target) (cons target acc)]
            [(cons a d) (loop d (loop a acc))]
            [_ acc])))
      (check-equal? (reverse calls) (list '$alloc-4 make-tag-sym stop-sym)
                    (format "dead-rest must execute prefix calls left-to-right before stop (opt?=~a)" opt?)))
    (check-path-a-and-c! prog `(("live" . ,(eval-ok '(42))))))

  ;; ------------------------------------------------------------------
  ;; A6: Annotated Dead scrutinee runs 0-arm and match+ arity checks
  ;; ------------------------------------------------------------------
  (reject "A6: base match on annotated Dead sum rejects 0-arm clause"
          #rx"match clause targets uninhabited 0 arm"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: bad (→ i32))
            (define (bad)
              (match (ann (absurd (stop)) (⊕ 0 i32))
                [(variant 0 z) 3]))))

  (reject "A6: kernel match on annotated Dead sum rejects 0-arm clause"
          #rx"match clause targets uninhabited 0 arm"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: bad (→ i32))
            (define (bad)
              (match (ann (match (stop)) (⊕ 0 i32))
                [(variant 0 z) 3])))
          #:tier 'kernel)

  (reject "A6: match+ on annotated Dead sum rejects active branch count mismatch"
          #rx"match[+] on [(]⊕ 0 i32[)] requires 1 active branch[(]es[)], got 2"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: bad (→ i32))
            (define (bad)
              (match+ (ann (absurd (stop)) (⊕ 0 i32))
                [_ 1]
                [_ 2]))))

  (reject "A6: match on annotated Dead 0 rejects non-empty branches"
          #rx"match on uninhabited type 0 requires 0 branches"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: bad (→ i32))
            (define (bad)
              (match (ann (absurd (stop)) 0)
                [_ 1]))))

  (test-case "A6: bare unshaped Dead and well-typed annotated Dead compile cleanly"
    (define prog
      '((: stop (→ 0))
        (define (stop) (stop))
        (: bare-match (→ i32 i32))
        (define (bare-match _x) (match (absurd (stop)) [_ 1]))
        (: bare-match-plus (→ i32 i32))
        (define (bare-match-plus _x) (match+ (absurd (stop))))
        (: ann-match (→ i32 i32))
        (define (ann-match _x)
          (match (ann (absurd (stop)) (⊕ 0 i32))
            [(variant 1 n) n]))
        (: ann-match-plus (→ i32 i32))
        (define (ann-match-plus _x)
          (match+ (ann (absurd (stop)) (⊕ 0 i32))
            [n n]))
        (: live (→ i32))
        (define (live) 5)))
    (check-path-a-and-c! prog `(("live" . ,(eval-ok '(5)))))
    (define kernel-prog
      '((: stop (→ 0))
        (define (stop) (stop))
        (: ann-kernel (→ i32 i32))
        (define (ann-kernel _x)
          (match (ann (match (stop)) (⊕ 0 i32))
            [(variant 1 n) n]))
        (: live (→ i32))
        (define (live) 6)))
    (check-path-a-and-c! kernel-prog `(("live" . ,(eval-ok '(6)))) #:tier 'kernel))

  (test-case "A6: unreachable arms on annotated Dead scrutinee do not leak type constraints into live code"
    (define prog
      '((: stop (→ 0))
        (define (stop) (stop))
        (: f (→ Boolean i32))
        (define (f c)
          (let ([b (ebox)])
            (if c
                (match+ (ann (absurd (stop)) (⊕ i32))
                  [_ (let-values ([(e _v) (take (put b #t))])
                       (begin (debox e) 0))])
                (let-values ([(e v) (take (put b 7))])
                  (begin (debox e) v)))))
        (: probe (→ i32))
        (define (probe) (f #f))))
    (check-path-a-and-c! prog `(("probe" . ,(eval-ok '(7)))))
    (define kernel-prog
      '((: stop (→ 0))
        (define (stop) (stop))
        (: f (→ Boolean i32))
        (define (f c)
          (let-values ([(b) (ebox)])
            (if c
                (match (ann (match (stop)) (⊕ i32))
                  [(variant 0 _x)
                   (let-values ([(e _v) (take (put b #t))])
                     (let-values ([(u) (debox e)]) 0))])
                (let-values ([(e v) (take (put b 7))])
                  (let-values ([(u) (debox e)]) v)))))
        (: probe (→ i32))
        (define (probe) (f #f))))
    (check-path-a-and-c! kernel-prog `(("probe" . ,(eval-ok '(7)))) #:tier 'kernel))

  ;; ------------------------------------------------------------------
  ;; PR 2 regressions: single-pass apply refinement & prefix propagation
  ;; ------------------------------------------------------------------
  (test-case "PR2: general apply proves expected result refinement inside synthesized binder scope"
    (define prog
      '((: f (→ (List (Refine [n : i32] (= n 2))) (Refine [r : i32] (= r 3))))
        (define (f xs) (apply i32+ 1 xs))
        (: probe (→ i32))
        (define (probe) (f (list 2)))))
    (check-path-a-and-c! prog `(("probe" . ,(eval-ok '(3))))))

  (test-case "PR2: earlier prefix arg specializes subsequent prefix arg on unannotated Dead-tail apply"
    (define prog
      '((: stop (→ 0))
        (define (stop) (stop))
        (: f (∀ ([t : Copy]) (→ t (⊕ t Boolean) i32 i32)))
        (define (f _a _b i) i)
        (: g (→ i32 i32))
        (define (g _x) (apply f 4 (variant 0 5) (absurd (stop))))
        (: live (→ i32))
        (define (live) (f 4 (ann (variant 0 5) (⊕ i32 Boolean)) 11))))
    (check-path-a-and-c! prog `(("live" . ,(eval-ok '(11))))))

  (reject "PR2: annotated Dead-tail apply still enforces live prefix refinement check"
          #rx"refinement failed"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: f (→ (Refine [n : i32] (> n 0)) i32 i32))
            (define (f _x y) y)
            (: g (→ i32))
            (define (g) (apply f -1 (ann (absurd (stop)) (List i32)))))))
