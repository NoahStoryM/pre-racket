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
         (only-in "support.rkt" require-or-find-wabt))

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

(define (wasm-has-import-section? wasm-bytes)
  (define len (bytes-length wasm-bytes))
  (unless (and (>= len 8)
               (bytes=? (subbytes wasm-bytes 0 8) #"\0asm\1\0\0\0"))
    (error 'wasm-has-import-section? "invalid wasm header"))
  (let loop ([i 8])
    (cond
      [(>= i len) #f]
      [else
       (define sec-id (bytes-ref wasm-bytes i))
       (let read-uleb ([j (add1 i)] [shift 0] [size 0])
         (define b (bytes-ref wasm-bytes j))
         (define next-size (bitwise-ior size (arithmetic-shift (bitwise-and b #x7f) shift)))
         (if (zero? (bitwise-and b #x80))
             (or (= sec-id 2)
                 (loop (+ (add1 j) next-size)))
             (read-uleb (add1 j) (+ shift 7) next-size)))])))

(define (output-has-exact-line? text expected-line)
  (and (member expected-line (string-split (string-replace text "\r" "") "\n")) #t))

(define (assemble-wat-with-wabt wat #:run? [run? #t])
  (define-values (wat2wasm wasm-validate wasm-interp)
    (require-or-find-wabt "tests/compile-time-modules.rkt"))
  (if (and wat2wasm (or (not run?) wasm-interp))
      (let ([dir (make-temporary-file "pre-racket-slice-b-wabt-~a" 'directory)])
        (dynamic-wind
          void
          (λ ()
            (define wat-path (build-path dir "program.wat"))
            (define wasm-path (build-path dir "program.wasm"))
            (display-to-file wat wat-path)
            (run-tool wat2wasm wat-path "-o" wasm-path)
            (when wasm-validate (run-tool wasm-validate wasm-path))
            (values (file->bytes wasm-path)
                    (and run?
                         (run-tool wasm-interp "-V" "200000" "--run-all-exports" wasm-path))))
          (λ () (delete-directory/files dir))))
      (values #f #f)))

(define (run-wat-with-wabt wat)
  (define-values (_wasm out) (assemble-wat-with-wabt wat #:run? #t))
  out)

(define (with-two-file-fixture files proc)
  (define dir (make-temporary-file "pre-racket-slice-b-~a" 'directory))
  (define links-path (make-temporary-file "pre-racket-links-~a.rktd"))
  (dynamic-wind
    void
    (λ ()
      (for ([entry (in-list files)])
        (define dest (build-path dir (car entry)))
        (make-parent-directory* dest)
        (display-to-file (cdr entry) dest #:exists 'truncate))
      (write-to-file (list (list "pre-racket" (path->string (simplify-path repo-root))))
                     links-path #:exists 'truncate)
      (proc dir links-path))
    (λ ()
      (delete-file links-path)
      (delete-directory/files dir))))

(define (eval-lang-fixture dir links-path filename)
  (parameterize ([current-library-collection-links
                  (cons links-path (current-library-collection-links))]
                 [current-namespace (make-base-namespace)]
                 [read-accept-reader #t])
    (dynamic-require (build-path dir filename) 'wat)))

(define (read-file-forms path)
  (call-with-input-file path
    (λ (in)
      (port-count-lines! in)
      (define first-line (string-trim (read-line in)))
      (define tier
        (cond
          [(equal? first-line "#lang pre-racket/base") 'base]
          [(equal? first-line "#lang pre-racket") 'main]
          [(equal? first-line "#lang pre-racket/kernel") 'kernel]
          [else (raise-argument-error 'read-file-forms "pre-racket #lang header" first-line)]))
      (values tier (port->list (λ (p) (read-syntax path p)) in)))))

(define helper-source
  #<<HELPER
#lang racket/base
(require syntax/parse)
(provide step parse-box-delta emit-host-step-call)

;; Same spelling as PreRacket runtime function `step`, used at phase 1.
(define (step n) (+ n 10))

;; Cross-file syntax-parse helper: validates a positive integer literal or raises
;; a syntax error pointing at the caller's actual offending argument.
(define (parse-box-delta delta-stx)
  (syntax-parse delta-stx
    [k:exact-positive-integer (syntax-e #'k)]
    [bad
     (raise-syntax-error 'bump-box
                         "expected a positive integer step"
                         #'bad)]))

;; Produces a genuine phase-0 host module binding to helper.rkt's `step`.
(define (emit-host-step-call arg-stx)
  (define host-step (syntax-shift-phase-level (quote-syntax step) -1))
  (unless (list? (identifier-binding host-step 0))
    (error 'helper "expected phase-0 module binding for step"))
  #`(#,host-step #,arg-stx))
HELPER
  )

(module+ test
  (test-case "Slice B centerpiece: two-file phase-1 require with same-spelled helper/target and linear Box macro vs hand-written counterpart"
    (define prog-body
      #<<BODY
(require (for-syntax "helper.rkt"))

(define-syntax (bump-box stx)
  (syntax-parse stx
    [(_ b-expr:expr flag-expr:expr delta:expr)
     (define d (step (parse-box-delta #'delta)))
     #`(let-values ([(eb cur) (take b-expr)])
         (if flag-expr
             (put eb (i32+ cur #,d))
             (put eb (i32- cur #,d))))]))

;; Runtime PreRacket `step` has the same spelling as helper.rkt's phase-1 `step`,
;; and remains completely independent.
(: step (-> i32 i32))
(define (step x) (i32+ x 100))

(: macro-box (-> i32 Boolean i32))
(define (macro-box init flag)
  (let ([b (put (ebox) init)])
    (let ([b2 (bump-box b flag 5)])
      (let*-values ([(eb out) (take b2)])
        (debox eb)
        out))))

;; Hand-written explicit linear resource-flow counterpart.
(: hand-box (-> i32 Boolean i32))
(define (hand-box init flag)
  (let ([b (put (ebox) init)])
    (let-values ([(eb cur) (take b)])
      (let ([b2 (if flag
                    (put eb (i32+ cur 15))
                    (put eb (i32- cur 15)))])
        (let*-values ([(eb2 out) (take b2)])
          (debox eb2)
          out)))))

(: run-step (-> i32))
(define (run-step) (step 4))

(: run-macro-true (-> i32))
(define (run-macro-true) (macro-box 20 #t))

(: run-hand-true (-> i32))
(define (run-hand-true) (hand-box 20 #t))

(: run-macro-false (-> i32))
(define (run-macro-false) (macro-box 20 #f))

(: run-hand-false (-> i32))
(define (run-hand-false) (hand-box 20 #f))
BODY
      )
    (for ([lang-hdr (in-list '("#lang pre-racket/base" "#lang pre-racket"))])
      (with-two-file-fixture
       (list (cons "helper.rkt" helper-source)
             (cons "prog.rkt" (string-append lang-hdr "\n" prog-body)))
       (λ (dir links-path)
         ;; 1. Actual #lang reader & module expander + zero runtime imports + strict WABT
         (define lang-wat (eval-lang-fixture dir links-path "prog.rkt"))
         (check-false (regexp-match? #rx"\\(import " lang-wat))
         (define lang-out (run-wat-with-wabt lang-wat))
         (when lang-out
           (check-regexp-match #rx"run-step\\(\\) => i32:104" lang-out)
           (check-regexp-match #rx"run-macro-true\\(\\) => i32:35" lang-out)
           (check-regexp-match #rx"run-hand-true\\(\\) => i32:35" lang-out)
           (check-regexp-match #rx"run-macro-false\\(\\) => i32:5" lang-out)
           (check-regexp-match #rx"run-hand-false\\(\\) => i32:5" lang-out))
         ;; 2. Path A interpreter & opt=#f/#t WABT via Racket's native load-relative resolution
         (define prog-path (build-path dir "prog.rkt"))
         (define-values (tier forms) (read-file-forms prog-path))
         (parameterize ([current-load-relative-directory dir])
           (define checked (compile-pre-racket-checked forms #:tier tier))
           (check-equal? (eval-pre-racket-export checked 'run-step '()) (eval-ok '(104)))
           (check-equal? (eval-pre-racket-export checked 'run-macro-true '()) (eval-ok '(35)))
           (check-equal? (eval-pre-racket-export checked 'run-hand-true '()) (eval-ok '(35)))
           (check-equal? (eval-pre-racket-export checked 'run-macro-false '()) (eval-ok '(5)))
           (check-equal? (eval-pre-racket-export checked 'run-hand-false '()) (eval-ok '(5)))
           (for ([opt? (in-list '(#f #t))])
             (define wat (compile-pre-racket forms #:tier tier #:opt? opt?))
             (check-false (regexp-match? #rx"\\(import " wat))
             (define out (run-wat-with-wabt wat))
             (when out
               (check-regexp-match #rx"run-step\\(\\) => i32:104" out)
               (check-regexp-match #rx"run-macro-true\\(\\) => i32:35" out)
               (check-regexp-match #rx"run-hand-true\\(\\) => i32:35" out)
               (check-regexp-match #rx"run-macro-false\\(\\) => i32:5" out)
               (check-regexp-match #rx"run-hand-false\\(\\) => i32:5" out))))))))

    ;; Also verify (file "...") phase-1 module path works through Racket's module resolver.
    (with-two-file-fixture
     (list (cons "helper.rkt" helper-source))
     (λ (dir links-path)
       (define helper-abs (path->string (build-path dir "helper.rkt")))
       (display-to-file
        (format (string-append "#lang pre-racket/base\n"
                               "(require (for-syntax (file ~s)))\n"
                               "(define-syntax (m stx) (datum->syntax stx (step 5)))\n"
                               "(: run (-> i32))\n"
                               "(define (run) (m))\n")
                helper-abs)
        (build-path dir "file_path_prog.rkt")
        #:exists 'truncate)
       (define wat (eval-lang-fixture dir links-path "file_path_prog.rkt"))
       (check-false (regexp-match? #rx"\\(import " wat))
       (define out (run-wat-with-wabt wat))
       (when out
         (check-regexp-match #rx"run\\(\\) => i32:15" out)))))

  (test-case "Cross-file host runtime bindings are rejected (never rebound by spelling)"
    ;; 1. PreRacket transformer shifts imported phase-1 `step` to phase 0
    (with-two-file-fixture
     (list (cons "helper.rkt" helper-source)
           (cons "prog.rkt"
                 #<<SOURCE
#lang pre-racket/base
(require (for-syntax "helper.rkt"))
(define-syntax (emit-host-step stx)
  (define h (syntax-shift-phase-level (quote-syntax step) -1))
  (unless (list? (identifier-binding h 0))
    (error 'test "expected phase-0 module binding from helper.rkt"))
  (syntax-parse stx
    [(_ n) #`(#,h n)]))
(: step (-> i32 i32))
(define (step x) (i32+ x 100))
(: run (-> i32))
(define (run) (emit-host-step 4))
SOURCE
                 ))
     (λ (dir links-path)
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"host Racket runtime binding step cannot be used in PreRacket code"
                              (exn-message e))))
        (λ () (eval-lang-fixture dir links-path "prog.rkt")))))

    ;; 2. Helper module itself constructs and returns a genuine phase-0 host binding `step`
    (with-two-file-fixture
     (list (cons "helper.rkt" helper-source)
           (cons "prog.rkt"
                 #<<SOURCE
#lang pre-racket/base
(require (for-syntax "helper.rkt"))
(define-syntax (use-helper-host-step stx)
  (syntax-parse stx
    [(_ n) (emit-host-step-call #'n)]))
(: step (-> i32 i32))
(define (step x) (i32+ x 100))
(: run (-> i32))
(define (run) (use-helper-host-step 4))
SOURCE
                 ))
     (λ (dir links-path)
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"host Racket runtime binding step cannot be used in PreRacket code"
                              (exn-message e))))
        (λ () (eval-lang-fixture dir links-path "prog.rkt"))))))

  (test-case "Wrongly phased imports and kernel require are rejected"
    ;; 1. Phase-0 (require "helper.rkt") rejected with span pointing at the offending clause
    (with-two-file-fixture
     (list (cons "helper.rkt" helper-source)
           (cons "prog.rkt"
                 (string-append "#lang pre-racket/base\n"
                                "(require \"helper.rkt\")\n"
                                "(: run (-> i32))\n"
                                "(define (run) 0)\n")))
     (λ (dir links-path)
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"only supports phase-1 compile-time imports" (exn-message e))
               (let ([exprs (exn:fail:syntax-exprs e)])
                 (and (pair? exprs)
                      (= (syntax-line (car exprs)) 2)
                      (= (syntax-column (car exprs)) 9)))))
        (λ () (eval-lang-fixture dir links-path "prog.rkt")))))

    ;; 2. Phase-shifting subform inside for-syntax rejected
    (with-two-file-fixture
     (list (cons "helper.rkt" helper-source)
           (cons "prog.rkt"
                 (string-append "#lang pre-racket/base\n"
                                "(require (for-syntax (for-meta -1 \"helper.rkt\")))\n"
                                "(: run (-> i32))\n"
                                "(define (run) 0)\n")))
     (λ (dir links-path)
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"only supports phase-1 compile-time imports" (exn-message e))))
        (λ () (eval-lang-fixture dir links-path "prog.rkt")))))

    ;; 3. Helper provides `step` at phase 1 instead of phase 0: importing via (for-syntax ...)
    ;;    places `step` at phase 2, so Racket's real phase system rejects phase-1 use.
    (with-two-file-fixture
     (list (cons "wrong-phase-helper.rkt"
                 #<<HELPER
#lang racket/base
(require (for-syntax racket/base))
(begin-for-syntax (define (step n) (+ n 10)))
(provide (for-syntax step))
HELPER
                 )
           (cons "prog.rkt"
                 #<<SOURCE
#lang pre-racket/base
(require (for-syntax "wrong-phase-helper.rkt"))
(define-syntax (m stx) (datum->syntax stx (step 5)))
(: run (-> i32))
(define (run) (m))
SOURCE
                 ))
     (λ (dir links-path)
       (check-exn
        (λ (e)
          (and (exn:fail? e)
               (regexp-match? #rx"step:" (exn-message e))))
        (λ () (eval-lang-fixture dir links-path "prog.rkt")))))

    ;; 4. Kernel tier still rejects require
    (with-two-file-fixture
     (list (cons "helper.rkt" helper-source)
           (cons "prog.rkt"
                 #<<SOURCE
#lang pre-racket/kernel
(require (for-syntax "helper.rkt"))
(: run (-> i32))
(define (run) 0)
SOURCE
                 ))
     (λ (dir links-path)
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"require is not available in pre-racket/kernel"
                              (exn-message e))))
        (λ () (eval-lang-fixture dir links-path "prog.rkt"))))))

  (test-case "Cross-file diagnostic provenance and linear Box double-consumption rejection"
    ;; 1. Helper's syntax-parse error points directly at the bad argument in prog.rkt
    (with-two-file-fixture
     (list (cons "helper.rkt" helper-source)
           (cons "prog.rkt"
                 (string-append "#lang pre-racket/base\n"
                                "(require (for-syntax \"helper.rkt\"))\n"
                                "(define-syntax (bump-box stx)\n"
                                "  (syntax-parse stx\n"
                                "    [(_ b:expr d:expr)\n"
                                "     (define k (parse-box-delta #'d))\n"
                                "     #`(let-values ([(eb cur) (take b)]) (put eb (i32+ cur #,k)))]))\n"
                                "(: bad (-> (Box i32) (Box i32)))\n"
                                "(define (bad b)\n"
                                "  (bump-box b 0))\n")))
     (λ (dir links-path)
       (define expected-path (build-path dir "prog.rkt"))
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"expected a positive integer step" (exn-message e))
               (let ([exprs (exn:fail:syntax-exprs e)])
                 (and (pair? exprs)
                      (equal? (syntax-source (car exprs)) expected-path)
                      (= (syntax-line (car exprs)) 10)
                      (= (syntax-column (car exprs)) 14)))))
        (λ () (eval-lang-fixture dir links-path "prog.rkt")))))

    ;; 2. Macro using imported helper expands to double-consuming an owned Box:
    ;;    PreRacket's linear checker rejects it with primary/related user source spans.
    (with-two-file-fixture
     (list (cons "helper.rkt" helper-source)
           (cons "prog.rkt"
                 (string-append "#lang pre-racket/base\n"
                                "(require (for-syntax \"helper.rkt\"))\n"
                                "(define-syntax (dup-bump stx)\n"
                                "  (syntax-parse stx\n"
                                "    [(_ b1:expr b2:expr d:expr)\n"
                                "     (define k (step (parse-box-delta #'d)))\n"
                                "     #`(let-values ([(e1 v1) (take b1)])\n"
                                "         (let*-values ([(e2 v2) (take b2)])\n"
                                "           (debox e1) (debox e2) (i32+ (i32+ v1 v2) #,k)))]))\n"
                                "(: bad (-> (Box i32) i32))\n"
                                "(define (bad b)\n"
                                "  (dup-bump b b 5))\n")))
     (λ (dir links-path)
       (define expected-path (build-path dir "prog.rkt"))
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"linear binding already consumed: b" (exn-message e))
               (let ([exprs (exn:fail:syntax-exprs e)])
                 (and (>= (length exprs) 2)
                      (equal? (syntax-source (car exprs)) expected-path)
                      (= (syntax-line (car exprs)) 12)
                      (= (syntax-column (car exprs)) 14)
                      (equal? (syntax-source (cadr exprs)) expected-path)
                      (= (syntax-line (cadr exprs)) 12)
                      (= (syntax-column (cadr exprs)) 12)))))
        (λ () (eval-lang-fixture dir links-path "prog.rkt")))))

  (test-case "Three-file fixture: subdirectory Racket facade re-exports sibling binding via for-syntax"
    (define impl-source
      #<<IMPL
#lang racket/base
(provide compute-offset)
(define (compute-offset base) (+ base 37))
IMPL
      )
    (define facade-source
      #<<FACADE
#lang racket/base
(require "impl.rkt")
(provide compute-offset)
FACADE
      )
    (define prog-source
      #<<PROG
#lang pre-racket/base
(require (for-syntax "sub/facade.rkt"))

(define-syntax (emit-const stx)
  (syntax-parse stx
    [(_ fallback:exact-integer)
     (define v (compute-offset 100))
     #`#,v]))

(: from-reexport (-> i32))
(define (from-reexport)
  (emit-const 7))

(: hand-default (-> i32))
(define (hand-default) 7)
PROG
      )
    ;; Full-line matcher controls: reject wrong prefix/suffix while matching exact export lines.
    (check-false (output-has-exact-line? "other-from-reexport() => i32:137\n"
                                         "from-reexport() => i32:137"))
    (check-false (output-has-exact-line? "x-hand-default() => i32:7\n"
                                         "hand-default() => i32:7"))
    (check-false (output-has-exact-line? "from-reexport() => i32:1370\n"
                                         "from-reexport() => i32:137"))

    ;; Positive control: verify binary Import-section detector catches a real Wasm import.
    (define-values (import-control-wasm _unused)
      (assemble-wat-with-wabt "(module (import \"env\" \"f\" (func)))" #:run? #f))
    (when import-control-wasm
      (check-true (wasm-has-import-section? import-control-wasm)))

    (with-two-file-fixture
     (list (cons "sub/impl.rkt" impl-source)
           (cons "sub/facade.rkt" facade-source)
           (cons "prog.rkt" prog-source))
     (λ (dir links-path)
       ;; 1. Real #lang pre-racket/base reader & module expander
       (define lang-wat (eval-lang-fixture dir links-path "prog.rkt"))
       (define-values (lang-wasm lang-out) (assemble-wat-with-wabt lang-wat))
       (when lang-wasm
         (check-false (wasm-has-import-section? lang-wasm))
         (check-true (output-has-exact-line? lang-out "from-reexport() => i32:137"))
         (check-true (output-has-exact-line? lang-out "hand-default() => i32:7")))

       ;; 2. Compiler API (Path A + opt?=#f/#t WABT + Wasm Import-section check on one binary)
       (define prog-path (build-path dir "prog.rkt"))
       (define-values (tier forms) (read-file-forms prog-path))
       (parameterize ([current-load-relative-directory dir])
         (define checked (compile-pre-racket-checked forms #:tier tier))
         (check-equal? (eval-pre-racket-export checked 'from-reexport '()) (eval-ok '(137)))
         (check-equal? (eval-pre-racket-export checked 'hand-default '()) (eval-ok '(7)))
         (for ([opt? (in-list '(#f #t))])
           (define wat (compile-pre-racket forms #:tier tier #:opt? opt?))
           (define-values (wasm-bytes out) (assemble-wat-with-wabt wat))
           (when wasm-bytes
             (check-false (wasm-has-import-section? wasm-bytes))
             (check-true (output-has-exact-line? out "from-reexport() => i32:137"))
             (check-true (output-has-exact-line? out "hand-default() => i32:7")))))))))
