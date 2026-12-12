#lang racket/base

;; End-to-end regressions for PreRacket's real public entry points
;; (#lang pre-racket* / `racket <file>` CLI and `main.rkt` compiler API)
;; handling minimal two-file relative `(require "lib.rkt")` and `(provide f)`.

(require racket/file
         racket/path
         racket/port
         racket/runtime-path
         racket/string
         racket/system
         rackunit
         "../main.rkt"
         "../private/ast.rkt"
         "../private/check.rkt"
         "../private/wasm-ir.rkt"
         "../private/wasm-opt.rkt"
         "../private/wat.rkt"
         (only-in "support.rkt"
                  wasm-has-import-section?
                  assemble-wat-with-wabt))

(define-runtime-path repo-root "..")
(define-runtime-path wasm-ir-path "../private/wasm-ir.rkt")
(define-runtime-path wasm-opt-path "../private/wasm-opt.rkt")
(define test-base-ns (current-namespace))

(define (output-lines text)
  (filter (λ (s) (not (string=? s "")))
          (string-split (string-replace text "\r" "") "\n")))

(define (with-temp-tree files proc)
  (define dir (make-temporary-file "pre-racket-public-two-file-~a" 'directory))
  (define links-path (make-temporary-file "pre-racket-public-links-~a.rktd"))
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

(define (read-file-forms path)
  (call-with-input-file path
    (λ (in)
      (port-count-lines! in)
      (define first-line (string-trim (read-line in 'any)))
      (define tier
        (cond
          [(equal? first-line "#lang pre-racket/base") 'base]
          [(equal? first-line "#lang pre-racket") 'main]
          [(equal? first-line "#lang pre-racket/kernel") 'kernel]
          [else (raise-argument-error 'read-file-forms "pre-racket #lang header" first-line)]))
      (values tier (port->list (λ (p) (read-syntax path p)) in)))))

;; Run actual `racket <abs-file-path>` directly (invoking `#lang`'s `(module+ main (display result))`)
;; from `cwd` using the already-linked `pre-racket` collection.
(define (run-direct-racket-file cwd links-path abs-file-path)
  (define racket-exe (find-executable-path "racket"))
  (unless racket-exe
    (fail-check "racket executable not found on PATH"))
  (define out (open-output-string))
  (define err (open-output-string))
  (define ok?
    (parameterize ([current-directory cwd]
                   [current-output-port out]
                   [current-error-port err])
      (system* racket-exe "-l" "racket/base" "-e"
               (format "(parameterize ([current-library-collection-links (cons (string->path ~s) (current-library-collection-links))]) (dynamic-require `(submod ,(string->path ~s) main) #f))"
                       (path->string links-path)
                       (path->string abs-file-path)))))
  (unless ok?
    (fail-check (format "CLI `#lang` main execution failed: ~a" (get-output-string err))))
  (get-output-string out))

(define (eval-lang-from-cwd cwd links-path abs-file-path #:opt? [opt? #t])
  (define ns (make-base-namespace))
  (namespace-attach-module test-base-ns wasm-ir-path ns)
  (namespace-attach-module test-base-ns wasm-opt-path ns)
  (parameterize ([current-directory cwd]
                 [current-load-relative-directory #f]
                 [current-library-collection-links
                  (cons links-path (current-library-collection-links))]
                 [current-namespace ns]
                 [current-wasm-opt? opt?]
                 [read-accept-reader #t])
    (define wat (dynamic-require abs-file-path 'wat))
    (define wasm (dynamic-require `(submod ,abs-file-path pre-racket-wasm) 'wasm))
    (values wat wasm)))

(module+ test
  (test-case "End-to-end public #lang/CLI and compiler API from decoy CWD with absolute path (both opt?=#f and opt?=#t)"
    ;; Decoy directory holds same-named lib.rkt (+900), helper.rkt (delta=800), and lib-helper.rkt (+700).
    ;; Real directory holds lib.rkt (+1 via lib-helper.rkt), helper.rkt (syntax/parse, delta=41), and app.rkt.
    ;; Only real files yield main() => i32:42.
    (define decoy-lib-source
      #<<LIB
#lang pre-racket/base
(provide inc)
(: inc (-> i32 i32))
(define (inc x) (i32+ x 900))
LIB
      )
    (define decoy-helper-source
      #<<HELPER
#lang racket/base
(require syntax/parse)
(provide delta parse-base)
(define delta 800)
(define (parse-base stx)
  (syntax-parse stx
    [k:exact-integer (+ (syntax-e #'k) 800)]))
HELPER
      )
    (define decoy-lib-helper-source
      #<<HELPER
#lang racket/base
(provide lib-step)
(define lib-step 700)
HELPER
      )
    (define real-helper-source
      #<<HELPER
#lang racket/base
(require syntax/parse)
(provide delta parse-base)
(define delta 41)
(define (parse-base stx)
  (syntax-parse stx
    [k:exact-integer (syntax-e #'k)]))
HELPER
      )
    (define real-lib-helper-source
      #<<HELPER
#lang racket/base
(provide lib-step)
(define lib-step 1)
HELPER
      )
    (define real-lib-source
      #<<LIB
#lang pre-racket/base
(require (for-syntax "lib-helper.rkt"))
(provide inc)
(define-syntax (add-step stx)
  (syntax-parse stx
    [(_ x:expr) #`(i32+ x #,lib-step)]))
(: secret (-> i32 i32))
(define (secret x) (add-step x))
(: inc (-> i32 i32))
(define (inc x) (secret x))
LIB
      )
    (define real-app-source
      #<<APP
#lang pre-racket/base
(require (for-syntax "helper.rkt"))
(require "lib.rkt")
(define-syntax (base-plus-delta stx)
  (syntax-parse stx
    [(_ k:expr)
     (define n (+ (parse-base #'k) delta))
     #`#,n]))
(: main (-> i32))
(define (main) (inc (base-plus-delta 0)))
APP
      )
    (with-temp-tree
     (list (cons "decoy/lib.rkt" decoy-lib-source)
           (cons "decoy/helper.rkt" decoy-helper-source)
           (cons "decoy/lib-helper.rkt" decoy-lib-helper-source)
           (cons "real/helper.rkt" real-helper-source)
           (cons "real/lib-helper.rkt" real-lib-helper-source)
           (cons "real/lib.rkt" real-lib-source)
           (cons "real/app.rkt" real-app-source))
     (λ (root links-path)
       (define decoy-dir (simplify-path (build-path root "decoy")))
       (define abs-app-path (simplify-path (build-path root "real" "app.rkt")))

       ;; Public path 1a: direct CLI `racket /abs/path/to/real/app.rkt` launched from decoy CWD
       (define direct-cli-wat (run-direct-racket-file decoy-dir links-path abs-app-path))
       (define-values (cli-wasm-bytes cli-out)
         (assemble-wat-with-wabt direct-cli-wat #:suite-label "tests/public-two-file-modules.rkt"))
       (when cli-wasm-bytes
         (check-false (wasm-has-import-section? cli-wasm-bytes))
         (check-equal? (output-lines cli-out) '("main() => i32:42")))

       ;; Public path 1b: real #lang dynamic-require from decoy CWD for both opt?=#f and opt?=#t
       (for ([opt? (in-list '(#f #t))])
         (define-values (lang-wat lang-wasm)
           (eval-lang-from-cwd decoy-dir links-path abs-app-path #:opt? opt?))
         (check-equal? (map wasm-export-name (wasm-module-exports lang-wasm)) '("main"))
         (check-equal? lang-wat (wasm-module->wat lang-wasm))
         (define-values (wasm-bytes out)
           (assemble-wat-with-wabt lang-wat #:suite-label "tests/public-two-file-modules.rkt"))
         (when wasm-bytes
           (check-false (wasm-has-import-section? wasm-bytes))
           (check-equal? (output-lines out) '("main() => i32:42"))))

       ;; Public path 2: main.rkt compiler API from decoy CWD (with current-load-relative-directory #f)
       ;; for both opt?=#f and opt?=#t
       (parameterize ([current-directory decoy-dir]
                      [current-load-relative-directory #f])
         (define-values (tier forms) (read-file-forms abs-app-path))
         (check-not-false (compile-pre-racket-checked forms #:tier tier))
         (for ([opt? (in-list '(#f #t))])
           (define api-wasm (compile-pre-racket-wasm forms #:tier tier #:opt? opt?))
           (check-equal? (map wasm-export-name (wasm-module-exports api-wasm)) '("main"))
           (define api-wat (compile-pre-racket forms #:tier tier #:opt? opt?))
           (check-equal? api-wat (wasm-module->wat api-wasm))
           (define-values (wasm-bytes out)
             (assemble-wat-with-wabt api-wat #:suite-label "tests/public-two-file-modules.rkt"))
           (when wasm-bytes
             (check-false (wasm-has-import-section? wasm-bytes))
             (check-equal? (output-lines out) '("main() => i32:42"))))))))

  (test-case "Single-pass macro expansion: entry macro executes exactly once per compilation on both public paths"
    (with-temp-tree
     '()
     (λ (dir links-path)
       (define counter-path (build-path dir "macro-count.txt"))
       (define counter-helper
         (format
          (string-append
           "#lang racket/base\n"
           "(require racket/file)\n"
           "(provide tick-macro!)\n"
           "(define (tick-macro!)\n"
           "  (display-to-file \"x\" ~s #:exists 'append)\n"
           "  41)\n")
          (path->string counter-path)))
       (define lib-source
         #<<LIB
#lang pre-racket/base
(provide inc)
(: inc (-> i32 i32))
(define (inc x) (i32+ x 1))
LIB
         )
       (define app-source
         #<<APP
#lang pre-racket/base
(require (for-syntax "counter.rkt"))
(require "lib.rkt")
(define-syntax (counted-base stx)
  (define n (tick-macro!))
  #`#,n)
(: main (-> i32))
(define (main) (inc (counted-base)))
APP
         )
       (display-to-file counter-helper (build-path dir "counter.rkt") #:exists 'truncate)
       (display-to-file lib-source (build-path dir "lib.rkt") #:exists 'truncate)
       (define app-path (simplify-path (build-path dir "app.rkt")))
       (display-to-file app-source app-path #:exists 'truncate)

       ;; 1. Real #lang path executes macro exactly once
       (define-values (_wat _wasm) (eval-lang-from-cwd dir links-path app-path #:opt? #t))
       (check-equal? (file->string counter-path) "x")

       ;; 2. Compiler API path (opt?=#f and opt?=#t) executes macro exactly once each
       (define-values (tier forms) (read-file-forms app-path))
       (delete-file counter-path)
       (compile-pre-racket forms #:tier tier #:opt? #f)
       (check-equal? (file->string counter-path) "x")
       (delete-file counter-path)
       (compile-pre-racket forms #:tier tier #:opt? #t)
       (check-equal? (file->string counter-path) "x"))))

  (test-case "Host Racket module guard on both public paths: source-located error without loading or executing host file"
    (with-temp-tree
     '()
     (λ (dir links-path)
       (define p0-sentinel (build-path dir "host-p0.txt"))
       (define p1-sentinel (build-path dir "host-p1.txt"))
       (define host-source
         (format
          (string-append
           "#lang racket/base\n"
           "(require (for-syntax racket/base racket/file) racket/file)\n"
           "(begin-for-syntax (display-to-file \"p1\" ~s #:exists 'replace))\n"
           "(display-to-file \"p0\" ~s #:exists 'replace)\n"
           "(provide inc)\n"
           "(define (inc x) (+ x 1))\n")
          (path->string p1-sentinel)
          (path->string p0-sentinel)))
       (define app-source
         #<<APP
#lang pre-racket/base
(require "host.rkt")
(: main (-> i32))
(define (main) (inc 41))
APP
         )
       (display-to-file host-source (build-path dir "host.rkt") #:exists 'truncate)
       (define app-path (simplify-path (build-path dir "app.rkt")))
       (display-to-file app-source app-path #:exists 'truncate)

       (define (host-reject-exn? e)
         (and (exn:fail:syntax? e)
              (regexp-match? #rx"refusing to load host module" (exn-message e))
              (regexp-match? #rx"for-syntax" (exn-message e))
              (pair? (exn:fail:syntax-exprs e))
              (let ([stx (car (exn:fail:syntax-exprs e))])
                (and (equal? (syntax-line stx) 2)
                     (equal? (syntax-column stx) 9)))))

       ;; 1. Real #lang path
       (check-exn host-reject-exn?
                  (λ () (eval-lang-from-cwd dir links-path app-path #:opt? #t)))
       (check-false (file-exists? p0-sentinel))
       (check-false (file-exists? p1-sentinel))

       ;; 2. Compiler API path
       (define-values (tier forms) (read-file-forms app-path))
       (check-exn host-reject-exn?
                  (λ () (compile-pre-racket forms #:tier tier #:opt? #t)))
       (check-false (file-exists? p0-sentinel))
       (check-false (file-exists? p1-sentinel)))))

  (test-case "Public paths enforce library visibility, alias collisions, unsupported forms, centralized checker guards, and preserve single-file features"
    (define lib-source
      #<<LIB
#lang pre-racket/base
(provide step)
(: secret (-> i32 i32))
(define (secret x) (i32+ x 1))
(: step (-> i32 i32))
(define (step x) (secret x))
LIB
      )

    ;; 1. Entry calling unexported `secret` rejected on public #lang
    (with-temp-tree
     (list (cons "lib.rkt" lib-source)
           (cons "app.rkt"
                 #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: main (-> i32))
(define (main) (secret 41))
APP
                 ))
     (λ (dir links-path)
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"unknown function: secret" (exn-message e))))
        (λ () (eval-lang-from-cwd dir links-path (build-path dir "app.rkt"))))))

    ;; 2. Entry re-exporting imported `step` rejected on public #lang
    (with-temp-tree
     (list (cons "lib.rkt" lib-source)
           (cons "app.rkt"
                 #<<APP
#lang pre-racket/base
(require "lib.rkt")
(provide step)
(: main (-> i32))
(define (main) (step 41))
APP
                 ))
     (λ (dir links-path)
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"entry provide refers to undefined local function: step"
                              (exn-message e))))
        (λ () (eval-lang-from-cwd dir links-path (build-path dir "app.rkt"))))))

    ;; 3. Entry type-alias colliding with public import `step` rejected at alias name srcloc on public #lang
    (with-temp-tree
     (list (cons "lib.rkt" lib-source)
           (cons "app.rkt"
                 #<<APP
#lang pre-racket/base
(require "lib.rkt")
(define-type step i32)
(: main (-> step))
(define (main) (step 41))
APP
                 ))
     (λ (dir links-path)
       (define app-path (simplify-path (build-path dir "app.rkt")))
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"type alias step conflicts with imported function" (exn-message e))
               (pair? (exn:fail:syntax-exprs e))
               (let ([stx (car (exn:fail:syntax-exprs e))])
                 (and (equal? (syntax-line stx) 3)
                      (equal? (syntax-column stx) 13)))))
        (λ () (eval-lang-from-cwd dir links-path app-path)))))

    ;; 4. Unsupported require modifier `(only-in "lib.rkt" step)` rejected on public #lang
    (with-temp-tree
     (list (cons "lib.rkt" lib-source)
           (cons "app.rkt"
                 #<<APP
#lang pre-racket/base
(require (only-in "lib.rkt" step))
(: main (-> i32))
(define (main) (step 41))
APP
                 ))
     (λ (dir links-path)
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"only supports phase-1 compile-time imports" (exn-message e))))
        (λ () (eval-lang-from-cwd dir links-path (build-path dir "app.rkt"))))))

    ;; 5. Centralized checker guard: check-module rejects imported schemes colliding with primitive or nominal op
    (define simple-prog
      (parse-module (list (datum->syntax #f '(struct pt ([x : i32]) #:type-name Pt))
                          (datum->syntax #f '(: main (-> i32)))
                          (datum->syntax #f '(define (main) 0)))
                    #:tier 'base))
    (check-exn
     (λ (e)
       (and (exn:fail:syntax? e)
            (regexp-match? #rx"imported function i32\\+ conflicts with a primitive" (exn-message e))))
     (λ () (check-module simple-prog #:tier 'base
                         #:imported-schemes (hasheq 'i32+ '(→ i32 i32)))))
    (check-exn
     (λ (e)
       (and (exn:fail:syntax? e)
            (regexp-match? #rx"imported function pt conflicts with a nominal operation" (exn-message e))))
     (λ () (check-module simple-prog #:tier 'base
                         #:imported-schemes (hasheq 'pt '(→ i32 i32)))))

    ;; 6. Single-file program with struct + Box still compiles cleanly on BOTH public #lang and compiler API
    (define single-struct-source
      #<<SINGLE
#lang pre-racket/base
(struct pt ([x : i32] [y : i32]) #:type-name Pt)
(: main (-> i32))
(define (main)
  (let*-values ([(eb x y) (pt-take (pt-put (ebox) 20 22))])
    (debox eb)
    (i32+ x y)))
SINGLE
      )
    (with-temp-tree
     (list (cons "single.rkt" single-struct-source))
     (λ (dir links-path)
       (define single-path (simplify-path (build-path dir "single.rkt")))
       (define-values (lang-wat _lang-wasm) (eval-lang-from-cwd dir links-path single-path #:opt? #t))
       (define-values (lang-bytes lang-out)
         (assemble-wat-with-wabt lang-wat #:suite-label "tests/public-two-file-modules.rkt"))
       (when lang-bytes
         (check-false (wasm-has-import-section? lang-bytes))
         (check-equal? (output-lines lang-out) '("main() => i32:42")))
       (define-values (tier forms) (read-file-forms single-path))
       (define api-wat (compile-pre-racket forms #:tier tier #:opt? #t))
       (define-values (api-bytes api-out)
         (assemble-wat-with-wabt api-wat #:suite-label "tests/public-two-file-modules.rkt"))
       (when api-bytes
         (check-false (wasm-has-import-section? api-bytes))
         (check-equal? (output-lines api-out) '("main() => i32:42")))))))
