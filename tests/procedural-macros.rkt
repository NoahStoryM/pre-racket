#lang racket/base

(require racket/file
         racket/path
         racket/port
         racket/runtime-path
         racket/string
         racket/system
         rackunit
         "../main.rkt"
         "../eval.rkt"
         (only-in "support.rkt" compile-datums-checked require-or-find-wabt))

(define-runtime-path repo-root "..")

(define (run-tool tool . args)
  (define out (open-output-string))
  (define ok?
    (parameterize ([current-output-port out] [current-error-port out])
      (apply system* tool args)))
  (define output (get-output-string out))
  (unless ok?
    (fail-check (format "~a failed: ~a" tool output)))
  output)

(define (run-wat-with-wabt wat)
  (define-values (wat2wasm wasm-validate wasm-interp)
    (require-or-find-wabt "tests/procedural-macros.rkt"))
  (and wat2wasm wasm-interp
       (let ([dir (make-temporary-file "pre-racket-proc-macro-~a" 'directory)])
         (dynamic-wind
           void
           (λ ()
             (define wat-path (build-path dir "program.wat"))
             (define wasm-path (build-path dir "program.wasm"))
             (display-to-file wat wat-path)
             (run-tool wat2wasm wat-path "-o" wasm-path)
             (when wasm-validate (run-tool wasm-validate wasm-path))
             (run-tool wasm-interp "-V" "200000" "--run-all-exports" wasm-path))
           (λ () (delete-directory/files dir))))))

(define (read-source-forms source [source-name 'proc-macro-test])
  (define in (open-input-string source))
  (port-count-lines! in)
  (define first-line (string-trim (read-line in)))
  (define tier
    (cond
      [(equal? first-line "#lang pre-racket/base") 'base]
      [(equal? first-line "#lang pre-racket") 'main]
      [(equal? first-line "#lang pre-racket/kernel") 'kernel]
      [else (raise-argument-error 'read-source-forms "pre-racket #lang header" first-line)]))
  (values tier (port->list (λ (p) (read-syntax source-name p)) in)))

(define (compile-source source #:opt? [opt? #t] [source-name 'proc-macro-test])
  (define-values (tier forms) (read-source-forms source source-name))
  (compile-pre-racket forms #:tier tier #:opt? opt?))

(define (eval-source source export-name [args '()] [source-name 'proc-macro-test])
  (define-values (tier forms) (read-source-forms source source-name))
  (eval-pre-racket-export (compile-pre-racket-checked forms #:tier tier) export-name args))

;; Evaluate a real #lang module file through Racket's actual module reader & expander.
(define (eval-lang-file source [filename "slice_a_test.rkt"])
  (define dir (make-temporary-file "pre-racket-lang-file-~a" 'directory))
  (define links-path (make-temporary-file "pre-racket-links-~a.rktd"))
  (dynamic-wind
    void
    (λ ()
      (define src-path (build-path dir filename))
      (display-to-file source src-path #:exists 'truncate)
      (write-to-file (list (list "pre-racket" (path->string (simplify-path repo-root))))
                     links-path #:exists 'truncate)
      (parameterize ([current-library-collection-links
                      (cons links-path (current-library-collection-links))]
                     [current-namespace (make-base-namespace)]
                     [read-accept-reader #t])
        (dynamic-require src-path 'wat)))
    (λ ()
      (delete-file links-path)
      (delete-directory/files dir))))

(module+ test
  (test-case "Slice A centerpiece: procedural define-syntax with syntax-parse in #lang pre-racket/base and #lang pre-racket matches hand-written linear Box flow on both if branches"
    (define body-template
      #<<BODY
(define-syntax (branch-update-box stx)
  (define-syntax-class branch-clause
    #:description "update branch clause [val-id expr]"
    (pattern [val:id rhs:expr]))
  (syntax-parse stx
    [(_ b-expr:expr cond-expr:expr then-br:branch-clause else-br:branch-clause)
     #'(let-values ([(eb cur) (take b-expr)])
         (if cond-expr
             (let ([then-br.val cur])
               (put eb then-br.rhs))
             (let ([else-br.val cur])
               (put eb else-br.rhs))))]))

;; Phase-1 Racket computation using racket/base `map` to construct PreRacket syntax.
(define-syntax (sum-shifted stx)
  (syntax-parse stx
    [(_ delta:expr (x:expr ...+))
     (define terms
       (map (λ (t) #`(i32+ #,t delta))
            (syntax->list #'(x ...))))
     (for/fold ([acc (car terms)]) ([t (in-list (cdr terms))])
       #`(i32+ #,acc #,t))]))

(: macro-update (-> i32 Boolean i32))
(define (macro-update init flag)
  (let ([b (put (ebox) init)])
    (let ([b2 (branch-update-box b flag
                [v (i32+ v 10)]
                [v (i32* v 3)])])
      (let*-values ([(eb out) (take b2)])
        (debox eb)
        out))))

;; Hand-written explicit linear resource-flow counterpart for direct comparison.
(: hand-update (-> i32 Boolean i32))
(define (hand-update init flag)
  (let ([b (put (ebox) init)])
    (let-values ([(eb cur) (take b)])
      (let ([b2 (if flag
                    (put eb (i32+ cur 10))
                    (put eb (i32* cur 3)))])
        (let*-values ([(eb2 out) (take b2)])
          (debox eb2)
          out)))))

;; Hygiene test: caller binds `eb` and `cur` (same names introduced inside branch-update-box).
(: hygiene-both-branches (-> Boolean i32))
(define (hygiene-both-branches flag)
  (let* ([eb (put (ebox) 7)]
         [cur 100])
    (let ([updated (branch-update-box eb flag
                     [v (i32+ v cur)]
                     [v (i32- cur v)])])
      (let*-values ([(done out) (take updated)])
        (debox done)
        out))))

(: macro-update-i32 (-> i32 i32 i32))
(define (macro-update-i32 init flag) (macro-update init (i32!= flag 0)))

(: hand-update-i32 (-> i32 i32 i32))
(define (hand-update-i32 init flag) (hand-update init (i32!= flag 0)))

(: run-macro-true (-> i32))
(define (run-macro-true) (macro-update 8 #t))

(: run-hand-true (-> i32))
(define (run-hand-true) (hand-update 8 #t))

(: run-macro-false (-> i32))
(define (run-macro-false) (macro-update 8 #f))

(: run-hand-false (-> i32))
(define (run-hand-false) (hand-update 8 #f))

(: run-hygiene-true (-> i32))
(define (run-hygiene-true) (hygiene-both-branches #t))

(: run-hygiene-false (-> i32))
(define (run-hygiene-false) (hygiene-both-branches #f))

(: run-phase1-map (-> i32))
(define (run-phase1-map) (sum-shifted 2 (10 20 30)))
BODY
      )
    (for ([lang-hdr (in-list '("#lang pre-racket/base" "#lang pre-racket"))])
      (define src (string-append lang-hdr "\n" body-template))
      ;; 1. Actual #lang file reader/expander entry point + WABT validation & execution
      (define lang-wat (eval-lang-file src))
      ;; Standalone Wasm: no Racket runtime imports
      (check-false (regexp-match? #rx"\\(import " lang-wat))
      (define lang-out (run-wat-with-wabt lang-wat))
      (when lang-out
        (check-regexp-match #rx"run-macro-true\\(\\) => i32:18" lang-out)
        (check-regexp-match #rx"run-hand-true\\(\\) => i32:18" lang-out)
        (check-regexp-match #rx"run-macro-false\\(\\) => i32:24" lang-out)
        (check-regexp-match #rx"run-hand-false\\(\\) => i32:24" lang-out)
        (check-regexp-match #rx"run-hygiene-true\\(\\) => i32:107" lang-out)
        (check-regexp-match #rx"run-hygiene-false\\(\\) => i32:93" lang-out)
        (check-regexp-match #rx"run-phase1-map\\(\\) => i32:66" lang-out))
      ;; 2. Path A interpreter verification (both branches + hygiene + phase-1 map)
      (check-equal? (eval-source src 'run-macro-true) (eval-ok '(18)))
      (check-equal? (eval-source src 'run-hand-true) (eval-ok '(18)))
      (check-equal? (eval-source src 'run-macro-false) (eval-ok '(24)))
      (check-equal? (eval-source src 'run-hand-false) (eval-ok '(24)))
      (check-equal? (eval-source src 'macro-update-i32 '(8 1)) (eval-ok '(18)))
      (check-equal? (eval-source src 'hand-update-i32 '(8 1)) (eval-ok '(18)))
      (check-equal? (eval-source src 'macro-update-i32 '(8 0)) (eval-ok '(24)))
      (check-equal? (eval-source src 'hand-update-i32 '(8 0)) (eval-ok '(24)))
      (check-equal? (eval-source src 'run-hygiene-true) (eval-ok '(107)))
      (check-equal? (eval-source src 'run-hygiene-false) (eval-ok '(93)))
      (check-equal? (eval-source src 'run-phase1-map) (eval-ok '(66)))
      ;; 3. Strict WABT verification for BOTH opt-off (#f) and opt-on (#t)
      (for ([opt? (in-list '(#f #t))])
        (define wat (compile-source src #:opt? opt?))
        (check-false (regexp-match? #rx"\\(import " wat))
        (define out (run-wat-with-wabt wat))
        (when out
          (check-regexp-match #rx"run-macro-true\\(\\) => i32:18" out)
          (check-regexp-match #rx"run-hand-true\\(\\) => i32:18" out)
          (check-regexp-match #rx"run-macro-false\\(\\) => i32:24" out)
          (check-regexp-match #rx"run-hand-false\\(\\) => i32:24" out)
          (check-regexp-match #rx"run-hygiene-true\\(\\) => i32:107" out)
          (check-regexp-match #rx"run-hygiene-false\\(\\) => i32:93" out)
          (check-regexp-match #rx"run-phase1-map\\(\\) => i32:66" out)))))

  (test-case "Host Racket runtime references are rejected even when PreRacket defines a same-named function or core form"
    ;; 1. Host Racket `map` shifted to phase 0 must NOT resolve to PreRacket `map`
    (check-exn
     (λ (e)
       (and (exn:fail:syntax? e)
            (regexp-match? #rx"host Racket runtime binding map cannot be used in PreRacket code"
                           (exn-message e))))
     (λ ()
       (eval-lang-file
        #<<SOURCE
#lang pre-racket/base
(: map (-> i32 i32))
(define (map x) (i32+ x 1))

(define-syntax (emit-host-map stx)
  (syntax-parse stx
    [(_ e)
     (define host-map (syntax-shift-phase-level #'map -1))
     #`(#,host-map e)]))

(: bad (-> i32 i32))
(define (bad x) (emit-host-map x))
SOURCE
        )))

    ;; 2. Host Racket `if`, `list`, `set!`, `+`, and variable-position host ref all rejected
    (for ([host-sym (in-list '(if list +))])
      (check-exn
       (λ (e)
         (and (exn:fail:syntax? e)
              (regexp-match? (regexp (format "host Racket runtime binding ~a cannot be used in PreRacket code"
                                             (regexp-quote (symbol->string host-sym))))
                             (exn-message e))))
       (λ ()
         (eval-lang-file
          (format
           "#lang pre-racket/base\n(define-syntax (emit-host stx) (syntax-parse stx [(_) (define h (syntax-shift-phase-level #'~a -1)) #`(#,h #t 1 2)]))\n(: bad (-> i32))\n(define (bad) (emit-host))\n"
           host-sym)))))

    ;; 3. Host Racket binding in variable position
    (check-exn
     (λ (e)
       (and (exn:fail:syntax? e)
            (regexp-match? #rx"host Racket runtime binding map cannot be used in PreRacket code"
                           (exn-message e))))
     (λ ()
       (eval-lang-file
        #<<SOURCE
#lang pre-racket/base
(define-syntax (emit-host-var stx)
  (syntax-parse stx
    [(_) (syntax-shift-phase-level #'map -1)]))

(: bad (-> i32 i32))
(define (bad map) (emit-host-var))
SOURCE
        )))

    ;; 4. Non-procedure define-syntax RHS and non-syntax transformer return rejected
    (check-exn
     (λ (e)
       (and (exn:fail:syntax? e)
            (regexp-match? #rx"expected a 1-argument macro transformer procedure" (exn-message e))))
     (λ ()
       (eval-lang-file
        #<<SOURCE
#lang pre-racket/base
(define-syntax not-a-proc 42)
(: f (-> i32))
(define (f) 0)
SOURCE
        )))
    (check-exn
     (λ (e)
       (and (exn:fail:syntax? e)
            (regexp-match? #rx"macro transformer must return a syntax object" (exn-message e))))
     (λ ()
       (eval-lang-file
        #<<SOURCE
#lang pre-racket/base
(define-syntax (bad-ret stx) 42)
(: f (-> i32))
(define (f) (bad-ret))
SOURCE
        ))))

  (test-case "Diagnostic provenance across expansion: malformed set!/binders, syntax-parse classes, nested args, synthesized code, and linear double-consumption"
    (define (check-diag source msg-rx expected-line expected-col #:extra-loc [extra-loc #f] #:exact-count [exact-count #f])
      (check-exn
       (λ (e)
         (and (exn:fail:syntax? e)
              (regexp-match? msg-rx (exn-message e))
              (let ([exprs (exn:fail:syntax-exprs e)])
                (and (pair? exprs)
                     (or (not exact-count) (= (length exprs) exact-count))
                     (= (syntax-line (car exprs)) expected-line)
                     (= (syntax-column (car exprs)) expected-col)
                     (or (not extra-loc)
                         (and (>= (length exprs) 2)
                              (= (syntax-line (cadr exprs)) (car extra-loc))
                              (= (syntax-column (cadr exprs)) (cdr extra-loc))))))))
       (λ () (eval-lang-file source))))

    ;; (1a) Malformed set! target points at the offending non-identifier subform (line 4, col 8)
    (check-diag
     (string-append "#lang pre-racket/base\n"
                    "(: bad (-> i32))\n"
                    "(define (bad)\n"
                    "  (set! 123 456)\n"
                    "  0)\n")
     #rx"set! target must be a local variable identifier" 4 8)

    ;; (1b) Malformed set! arity points at the (set! x) form (line 5, col 4)
    (check-diag
     (string-append "#lang pre-racket/base\n"
                    "(: bad (-> i32))\n"
                    "(define (bad)\n"
                    "  (let ([x 1])\n"
                    "    (set! x)\n"
                    "    x))\n")
     #rx"expected [(]set! id expr[)]" 5 4)

    ;; (1c) Non-identifier binder in let-values points at the offending binder (line 4, col 16)
    (check-diag
     (string-append "#lang pre-racket/base\n"
                    "(: bad (-> i32))\n"
                    "(define (bad)\n"
                    "  (let-values ([(123) 1]) 1))\n")
     #rx"expected binding identifiers" 4 17)

    ;; (2) Procedural syntax-parse macro with syntax-class description highlights offending subform
    (check-diag
     (string-append "#lang pre-racket/base\n"
                    "(define-syntax (my-pair stx)\n"
                    "  (define-syntax-class named-rhs\n"
                    "    #:description \"named binding [id expr]\"\n"
                    "    (pattern [x:id rhs:expr]))\n"
                    "  (syntax-parse stx\n"
                    "    [(_ c:named-rhs) #'(let ([c.x c.rhs]) c.x)]))\n"
                    "(: bad (-> i32))\n"
                    "(define (bad)\n"
                    "  (my-pair [123 456]))\n")
     #rx"named binding" 10 12)

    ;; (3) Nested procedural macro expansion preserves the exact location of a bad macro argument (line 10, col 22)
    (check-diag
     (string-append "#lang pre-racket/base\n"
                    "(define-syntax (inner-add stx)\n"
                    "  (syntax-parse stx\n"
                    "    [(_ a:expr b:expr) #'(i32+ a b)]))\n"
                    "(define-syntax (outer-add stx)\n"
                    "  (syntax-parse stx\n"
                    "    [(_ x:expr y:expr) #'(inner-add x y)]))\n"
                    "(: bad (-> i32 (Box i32) i32))\n"
                    "(define (bad n box-arg)\n"
                    "  (outer-add n box-arg))\n")
     #rx"i32[+] argument 2: expected i32, got [(]Box i32[)]" 10 15)

    ;; (4) Generated invalid code (leaked linear EBox synthesized by macro) points at macro call site (line 8, col 2)
    (check-diag
     (string-append "#lang pre-racket/base\n"
                    "(define-syntax (leak-box stx)\n"
                    "  (syntax-parse stx\n"
                    "    [(_ v:expr)\n"
                    "     #'(let ([leaked (ann (ebox) (EBox i32))]) v)]))\n"
                    "(: bad (-> i32 i32))\n"
                    "(define (bad x)\n"
                    "  (leak-box x))\n")
     #rx"unused linear binding: leaked" 8 2)

    ;; (5a) Macro expanding to two distinguishable uses of the same owned Box:
    ;;      primary = 2nd use (line 9, col 15), related evidence = 1st use (line 9, col 13)
    (check-diag
     (string-append "#lang pre-racket/base\n"
                    "(define-syntax (consume-two stx)\n"
                    "  (syntax-parse stx\n"
                    "    [(_ b1:expr b2:expr)\n"
                    "     #'(let-values ([(eb1 v1) (take b1)])\n"
                    "         (let*-values ([(eb2 v2) (take b2)])\n"
                    "           (debox eb1) (debox eb2) (i32+ v1 v2)))]))\n"
                    "(: bad (-> (Box i32) i32))\n"
                    "(define (bad b)\n"
                    "  (consume-two b b))\n")
     #rx"linear binding already consumed: b" 10 17 #:extra-loc '(10 . 15))

    ;; (5b) Macro synthesizing both uses of the same owned Box from one argument:
    ;;      rejected by linear checker, highlighting the argument/call site
    (check-diag
     (string-append "#lang pre-racket/base\n"
                    "(define-syntax (dup-take stx)\n"
                    "  (syntax-parse stx\n"
                    "    [(_ b:expr)\n"
                    "     #'(let-values ([(eb1 v1) (take b)])\n"
                    "         (let*-values ([(eb2 v2) (take b)])\n"
                    "           (debox eb1) (debox eb2) (i32+ v1 v2)))]))\n"
                    "(: bad (-> (Box i32) i32))\n"
                    "(define (bad my-box)\n"
                    "  (dup-take my-box))\n")
     #rx"linear binding already consumed: my-box" 10 12)

    ;; (5c) Box consumed on two distinct if-branches then used again:
    ;;      must NOT invent a single first-use location (exact-count = 1)
    (check-diag
     (string-append "#lang pre-racket/base\n"
                    "(: bad (-> Boolean (Box i32) i32))\n"
                    "(define (bad flag b)\n"
                    "  (let ([x (if flag\n"
                    "               (let*-values ([(e1 v1) (take b)]) (debox e1) v1)\n"
                    "               (let*-values ([(e2 v2) (take b)]) (debox e2) v2))])\n"
                    "    (let*-values ([(e3 v3) (take b)])\n"
                    "      (debox e3)\n"
                    "      (i32+ x v3))))\n")
     #rx"linear binding already consumed: b" 7 33 #:exact-count 1))

  (test-case "Reproducible compatibility witness: syntax-rules, define-syntax-rule, procedural define-syntax, forward/mutual refs, namespaces, and kernel rejection"
    (define compat-source
      #<<SOURCE
#lang pre-racket/base

;; Forward reference from syntax-rules to a procedural macro defined later
(define-syntax step-and-add
  (syntax-rules (bonus)
    [(_ bonus x) (proc-bump x 10)]
    [(_ other x) (proc-bump x 1)]))

(define-syntax-rule (double-it e)
  (let ([t e]) (i32+ t t)))

;; Procedural macro referencing define-syntax-rule and syntax-rules
(define-syntax (proc-bump stx)
  (syntax-parse stx
    [(_ e:expr k:expr)
     #'(i32+ (double-it e) k)]))

(: run-compat (-> i32))
(define (run-compat)
  ;; Local value bindings keep syntax-head/value namespaces separate
  (let* ([if #t]
         [double-it 5]
         [bonus 99])
    (let* ([a (if if (step-and-add bonus double-it) 0)]
           [b (let ([bonus 0]) (step-and-add bonus 4))])
      ;; a = (2*5 + 1) = 11 because `bonus` is lexically shadowed!
      ;; b = (2*4 + 1) = 9
      ;; Wait: also check unshadowed bonus in a helper below.
      (i32+ a b))))

(: run-unshadowed-bonus (-> i32))
(define (run-unshadowed-bonus)
  (step-and-add bonus 5))
SOURCE
      )
    (define wat (eval-lang-file compat-source))
    (define out (run-wat-with-wabt wat))
    (when out
      (check-regexp-match #rx"run-compat\\(\\) => i32:20" out)
      (check-regexp-match #rx"run-unshadowed-bonus\\(\\) => i32:20" out))
    (check-equal? (eval-source compat-source 'run-compat) (eval-ok '(20)))
    (check-equal? (eval-source compat-source 'run-unshadowed-bonus) (eval-ok '(20)))

    ;; Kernel tier still rejects procedural define-syntax
    (check-exn
     (λ (e)
       (and (exn:fail:syntax? e)
            (regexp-match? #rx"define-syntax is not available in pre-racket/kernel" (exn-message e))))
     (λ ()
       (eval-lang-file
        #<<SOURCE
#lang pre-racket/kernel
(define-syntax (id-mac stx) stx)
(: f (-> i32))
(define (f) 0)
SOURCE
        )))))
