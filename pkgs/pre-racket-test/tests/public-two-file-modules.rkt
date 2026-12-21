#lang racket/base

;; End-to-end regressions for PreRacket's real public entry points
;; (#lang pre-racket* / `racket <file>` CLI and `main.rkt` compiler API)
;; handling direct relative `(require "lib.rkt")` and `(provide f)`.

(require racket/file
         racket/list
         racket/path
         racket/port
         racket/runtime-path
         racket/string
         racket/system
         rackunit
         (only-in setup/dirs find-config-dir)
         pre-racket
         pre-racket/eval
         pre-racket/private/ast
         pre-racket/private/check
         pre-racket/private/wasm-ir
         pre-racket/private/wasm-opt
         pre-racket/wat
         (only-in "support.rkt"
                  wasm-has-import-section?
                  assemble-wat-with-wabt))

(define repo-root (collection-path "pre-racket"))
(define wasm-ir-path (collection-file-path "wasm-ir.rkt" "pre-racket" "private"))
(define wasm-opt-path (collection-file-path "wasm-opt.rkt" "pre-racket" "private"))
(define-runtime-path fixtures-root "..")
(define test-base-ns (current-namespace))

;; The Catalog invokes Racket by path without putting its bin directory on PATH.
;; Resolve the current executable before switching to a fixture directory.
(define racket-exe
  (or (parameterize ([current-directory (find-system-path 'orig-dir)])
        (find-executable-path (find-system-path 'exec-file)))
      (error 'public-two-file-modules "cannot locate the current Racket executable")))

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
(define (run-direct-racket-file/status cwd links-path abs-file-path)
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
  (values ok? (get-output-string out) (get-output-string err)))

(define (run-direct-racket-file cwd links-path abs-file-path)
  (define-values (ok? out err)
    (run-direct-racket-file/status cwd links-path abs-file-path))
  (unless ok?
    (fail-check (format "CLI `#lang` main execution failed: ~a" err)))
  out)

(define (eval-lang-from-cwd cwd links-path abs-file-path)
  (define ns (make-base-namespace))
  (namespace-attach-module test-base-ns wasm-ir-path ns)
  (namespace-attach-module test-base-ns wasm-opt-path ns)
  (parameterize ([current-directory cwd]
                 [current-load-relative-directory #f]
                 [current-library-collection-links
                  (cons links-path (current-library-collection-links))]
                 [current-namespace ns]
                 [read-accept-reader #t])
    (define wat (dynamic-require abs-file-path 'wat))
    (define wasm (dynamic-require `(submod ,abs-file-path pre-racket-wasm) 'wasm))
    (values wat wasm)))

(define (run-with-pltcollects cwd collects-dir exe . args)
  (define argv
    (if (equal? exe "raco")
        (append '("-l" "raco/main" "-N" "raco" "--") args)
        args))
  (define env (environment-variables-copy (current-environment-variables)))
  (define prev-collects (environment-variables-ref env #"PLTCOLLECTS"))
  (define new-collects
    (bytes-append (path->bytes collects-dir)
                  #":"
                  (or prev-collects #"")))
  (environment-variables-set! env #"PLTCOLLECTS" new-collects)
  ;; These fixtures inspect and invalidate their local compiled/*.zo and
  ;; *.dep files. An empty first root expands to the default local root,
  ;; before the Catalog cache, which remains available for reads.
  (define compiled-roots (environment-variables-ref env #"PLTCOMPILEDROOTS"))
  (when compiled-roots
    (environment-variables-set!
     env #"PLTCOMPILEDROOTS"
     (bytes-append (if (eq? (system-type 'os) 'windows) #";" #":")
                   compiled-roots)))
  (define out (open-output-string))
  (define err (open-output-string))
  (define ok?
    (parameterize ([current-directory cwd]
                   [current-environment-variables env]
                   [current-output-port out]
                   [current-error-port err])
      (apply system* racket-exe argv)))
  (unless ok?
    (fail-check (format "~a ~a failed: ~a" exe args (get-output-string err))))
  (get-output-string out))

(module+ test
  ;; This integration suite launches many fresh compiler subprocesses.
  ;; Cold Racket CS 9.3 replays can take over seven minutes.
  (module config info
    (define timeout 600))

  ;; Fail at the source file/line responsible, with no output Wasm on the CLI.
  (define (check-public-source-error files entry-name blamed-name line reason
                                     #:column [column #f]
                                     #:cli-line [cli-line line]
                                     #:cli-column [cli-column column]
                                     #:cli-reason [cli-reason reason])
    (with-temp-tree
     files
     (lambda (dir links)
       (define app (build-path dir entry-name))
       (define blamed (build-path dir blamed-name))
       (define-values (ok? out err) (run-direct-racket-file/status dir links app))
       (check-false ok?)
       (check-equal? out "")
       (check-regexp-match cli-reason err)
       (check-regexp-match
        (regexp (format "~a:~a:~a" (regexp-quote blamed-name) cli-line
                        (if cli-column (format "~a:" cli-column) "")))
        err)
       (define-values (tier forms) (read-file-forms app))
       (check-exn
        (lambda (e)
          (and (exn:fail:syntax? e)
               (regexp-match? reason (exn-message e))
               (pair? (exn:fail:syntax-exprs e))
               (let ([blame (car (exn:fail:syntax-exprs e))])
                 (and (equal? (syntax-source blame) blamed)
                      (equal? (syntax-line blame) line)
                      (or (not column) (equal? (syntax-column blame) column))))))
        (lambda () (compile-pre-racket-wasm forms #:tier tier))))))

  (define leaf-source
    #<<LEAF
#lang pre-racket/base
(provide base-one)
(: base-one (-> i32))
(define (base-one) 1)
LEAF
    )

  (define mid-source
    #<<MID
#lang pre-racket/base
(require "leaf.rkt")
(provide inc)
(: inc (-> i32 i32))
(define (inc x) (i32+ x (base-one)))
MID
    )

  (define transitive-app
    #<<APP
#lang pre-racket/base
(require "mid.rkt")
(: main (-> i32))
(define (main) (inc 41))
APP
    )

  (define cycle-source
    #<<CYCLE
#lang pre-racket/base
(require "self.rkt")
(: main (-> i32))
(define (main) 42)
CYCLE
    )

  (define bad-call-lib
    #<<LIB
#lang pre-racket/base
(provide inc)
(: inc (-> i32 i32))
(define (inc x) (i32+ x 1))
LIB
    )

  (define bad-call-app
    #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: main (-> i32))
(define (main)
  (inc #t))
APP
    )

  (test-case "Entry #lang scans requires before provides; the API partitions in source order"
    (define body "(provide f)\n(provide f)\n(require \"\")\n")
    (check-public-source-error
     (list (cons "app.rkt" (string-append "#lang pre-racket\n" body)))
     "app.rkt" "app.rkt" 3 #rx"duplicate provide identifier: f" #:column 9
     #:cli-line 4 #:cli-reason #rx"phase-0 require only accepts a relative file path")
    (check-public-source-error
     (list (cons "app.rkt" (string-append "#lang pre-racket/kernel\n" body)))
     "app.rkt" "app.rkt" 3 #rx"duplicate provide identifier: f" #:column 9
     #:cli-line 4 #:cli-column 0 #:cli-reason #rx"require is not available in pre-racket/kernel"))

  (test-case "Only entry #lang validates a malformed for-syntax before the next path"
    (define mixed "#lang pre-racket/base\n(require (for-syntax) \"\")\n")
    (check-public-source-error
     (list (cons "app.rkt" mixed))
     "app.rkt" "app.rkt" 2 #rx"phase-0 require only accepts a relative file path" #:column 22
     #:cli-column 9 #:cli-reason #rx"only supports phase-1 compile-time imports")
    (check-public-source-error
     (list (cons "app.rkt" transitive-app) (cons "mid.rkt" mixed))
     "app.rkt" "mid.rkt" 2 #rx"transitive phase-0 imports are out of scope" #:column 22))

  (test-case "Public paths reject phase-0 self-import and transitive imports at the require site"
    (check-public-source-error
     (list (cons "self.rkt" cycle-source))
     "self.rkt" "self.rkt" 2 #rx"self-import cycle is out of scope")
    (check-public-source-error
     (list (cons "app.rkt" transitive-app) (cons "mid.rkt" mid-source) (cons "leaf.rkt" leaf-source))
     "app.rkt" "mid.rkt" 2 #rx"transitive phase-0 imports are out of scope"))

  (test-case "Public paths point an imported-call type error to the entry source"
    (check-public-source-error
     (list (cons "app.rkt" bad-call-app) (cons "lib.rkt" bad-call-lib))
     "app.rkt" "app.rkt" 5 #rx"expected.*i32"))

  ;; Keep these cases on the real entry points before retiring the experiment
  ;; harness. Every expected result comes from the fixture, not the other API.
  (define (check-public-cross-file-witness app-source [lib-source #f] [extra-files '()])
    (with-temp-tree
     (append (list (cons "app.rkt" app-source))
             (if lib-source (list (cons "lib.rkt" lib-source)) '())
             extra-files)
     (lambda (dir links)
       (define app-path (build-path dir "app.rkt"))
       (define-values (tier forms) (read-file-forms app-path))
       (define (check-wat wat)
         (define-values (bytes result)
           (assemble-wat-with-wabt wat #:suite-label "tests/public-two-file-modules.rkt"))
         (when bytes
           (check-false (wasm-has-import-section? bytes))
           (check-equal? (output-lines result) '("main() => i32:42"))))
       (define cli-wat (run-direct-racket-file dir links app-path))
       (check-wat cli-wat)
       (for ([opt? (in-list '(#f #t))])
         (define wasm (compile-pre-racket-wasm forms #:tier tier #:opt? opt?))
         (define wat (wasm-module->wat wasm))
         (check-equal? (map wasm-export-name (wasm-module-exports wasm)) '("main"))
         ;; wasm-interp skips exports that need arguments. Compare the full
         ;; output against the API's checked export table, with default opts.
         (when opt? (check-equal? cli-wat wat))
         (check-wat wat)))))

  (test-case "define/match discovers forward names before checking linked bodies"
    (check-public-cross-file-witness
     #<<DECLARATION-APP
#lang pre-racket
(require "lib.rkt")
(provide main)
(define-syntax-rule (bump e) (let ([tmp 1]) (i32+ tmp e)))
(: main (-> i32))
(define (main) (left 2))
(: left (-> i32 i32))
(|define/match| (left tmp)
  [(0) (i32+ (seed 0) (bump tmp))]
  [(n) (right (i32- n 1))])
(: right (-> i32 i32))
(define/match (right tmp)
  [(0) (seed 0)]
  [(n) (left (i32- tmp 1))])
DECLARATION-APP
     #<<DECLARATION-LIB
#lang pre-racket/base
(provide seed)
(: seed (-> i32 i32))
(define/match (seed x) [(a) (i32+ a 41)])
DECLARATION-LIB
     )
    (check-public-source-error
     (list (cons "app.rkt" "#lang pre-racket\n(require \"lib.rkt\")\n")
           (cons "lib.rkt" "#lang pre-racket/base\n(provide f)\n(: f (-> i32 i32))\n(define/match (f (list x)) [(x) x])"))
     "app.rkt" "lib.rkt" 4 #rx"define/match parameters must be plain identifiers" #:column 17))

  (test-case "Batch Path A runs only zero-argument entry exports, like wasm-interp"
    (define (library name n)
      (format (string-append "#lang pre-racket/base\n(provide ~a)\n"
                             "(: secret (-> i32))\n(define (secret) ~a)\n"
                             "(: ~a (-> i32))\n(define (~a) (secret))\n")
              name n name name))
    ;; A legal entry name can also look exactly like a linker-generated ID.
    (define (check-entry requires body explicit?)
      (define entry
        (string-append "#lang pre-racket\n" requires "\n"
                       (if explicit? "(provide main echo)\n" "")
                       "(: lib__0__secret (-> i32))\n(define (lib__0__secret) 7)\n"
                       "(: echo (-> i32 i32))\n(define (echo x) x)\n"
                       "(: main (-> i32))\n(define (main) " body ")\n"))
      (with-temp-tree
       (list (cons "app.rkt" entry)
             (cons "a.rkt" (library 'answer 40))
             (cons "b.rkt" (library 'extra 2)))
       (lambda (dir links)
         (define app (build-path dir "app.rkt"))
         (define-values (tier forms) (read-file-forms app))
         (define checked (compile-pre-racket-checked forms #:tier tier))
         ;; Named evaluation can still inspect private entry definitions.
         (check-equal? (eval-pre-racket-export checked 'lib__0__secret) (eval-ok '(7)))
         (check-equal? (eval-pre-racket-export checked 'main) (eval-ok '(42)))
         (check-equal? (eval-pre-racket-exports checked)
                       (if explicit?
                           (list (cons "main" (eval-ok '(42))))
                           (list (cons "lib__0__secret" (eval-ok '(7))) (cons "main" (eval-ok '(42))))))
         (define cli-wat (run-direct-racket-file dir links app))
         (for ([opt? '(#f #t)])
           (define wasm (compile-pre-racket-wasm forms #:tier tier #:opt? opt?))
           (define wat (wasm-module->wat wasm))
           (check-equal? (parameterize ([current-wasm-opt? opt?]) (emit-wat checked)) wat)
           (check-equal? (map wasm-export-name (wasm-module-exports wasm))
                         (if explicit? '("echo" "main") '("lib__0__secret" "echo" "main")))
           (when opt? (check-equal? cli-wat wat))
           (define-values (bytes result)
             (assemble-wat-with-wabt wat #:suite-label "batch-entry-exports"))
           (when bytes
             (check-false (wasm-has-import-section? bytes))
             (check-equal? (output-lines result)
                           (if explicit?
                               '("main() => i32:42")
                               '("lib__0__secret() => i32:7" "main() => i32:42"))))))))
    (check-entry "" "42" #f)
    (check-entry "" "42" #t)
    (check-entry "(require \"a.rkt\")" "(i32+ (answer) 2)" #t)
    (check-entry "(require \"a.rkt\" \"b.rkt\")" "(i32+ (answer) (extra))" #f))

  (test-case "README three-file Quickstart runs through the CLI and Path A"
    (define example "examples/module-quickstart/app.rkt")
    (define-values (tier forms) (read-file-forms (build-path fixtures-root example)))
    (define expected (list (cons "main" (eval-ok '(42)))))
    (check-equal? (eval-pre-racket-exports (compile-pre-racket-checked forms #:tier tier))
                  expected)
    (define wasm (compile-pre-racket-wasm forms #:tier tier))
    (check-equal? (map wasm-export-name (wasm-module-exports wasm)) '("main"))
    (with-temp-tree
     '()
     (lambda (dir _links)
       (make-file-or-directory-link (simplify-path repo-root) (build-path dir "pre-racket"))
       ;; Run the packaged quickstart from its fixture root.
       (define wat (run-with-pltcollects fixtures-root dir "racket" example))
       (check-equal? wat (wasm-module->wat wasm))
       (define-values (bytes result)
         (assemble-wat-with-wabt wat #:suite-label "module-quickstart"))
       (when bytes
         (check-false (wasm-has-import-section? bytes))
         (check-equal? (output-lines result) '("main() => i32:42"))))))

  (test-case "sensor example uses the exact owned Box boundary and keeps the alias private"
    (define app (build-path fixtures-root "examples" "module-sensor" "app.rkt"))
    (define-values (tier forms) (read-file-forms app))
    (check-equal? (eval-pre-racket-exports (compile-pre-racket-checked forms #:tier tier))
                  (list (cons "sensor-demo" (eval-ok '(0 1200 3300)))))
    (for ([opt? (in-list '(#f #t))])
      (define wasm (compile-pre-racket-wasm forms #:tier tier #:opt? opt?))
      (check-equal? (map wasm-export-name (wasm-module-exports wasm)) '("sensor-demo"))
      (define-values (bytes result)
        (assemble-wat-with-wabt (wasm-module->wat wasm) #:suite-label "module-sensor"))
      (when bytes
        (check-false (wasm-has-import-section? bytes))
        (check-equal? (output-lines result) '("sensor-demo() => i32:0, i32:1200, i32:3300")))))

  (test-case "a private refinement cannot widen the exact owned Box import boundary"
    (check-public-source-error
     (list
      (cons "app.rkt"
            (string-append "#lang pre-racket/base\n"
                           "(require \"reading.rkt\")\n"
                           "(: main (→ i32))\n"
                           "(define (main) 0)\n"))
      (cons "reading.rkt"
            (string-append "#lang pre-racket/base\n"
                           "(provide narrowed)\n"
                           "(define-type Valid (Refine ([x : i32]) (s32>= x 0)))\n"
                           "(: narrowed (→ (Box Valid) (Box Valid)))\n"
                           "(define (narrowed owner) owner)\n")))
     "app.rkt" "reading.rkt" 2 #rx"linking only allows monomorphic i32 exports"))

  (test-case "TLV example links two direct libraries for consuming and View decoders"
    (define example-dir (build-path fixtures-root "examples" "module-tlv"))
    (define exports '("check-ok" "check-truncated" "check-empty" "check-tag-only" "check-ok-view"))
    (with-temp-tree
     (for/list ([name (in-list '("app.rkt" "payload.rkt" "accounting.rkt"))])
       (cons name (file->string (build-path example-dir name))))
     (lambda (dir links)
       (define app (build-path dir "app.rkt"))
       (define-values (tier forms) (read-file-forms app))
       (define cli-wat (run-direct-racket-file dir links app))
       (for ([opt? (in-list '(#f #t))])
         (define wasm (compile-pre-racket-wasm forms #:tier tier #:opt? opt?))
         (define wat (wasm-module->wat wasm))
         (check-equal? (map wasm-export-name (wasm-module-exports wasm)) exports)
         (when opt? (check-equal? wat cli-wat))
         (define-values (bytes result)
           (assemble-wat-with-wabt wat #:suite-label "module-tlv"))
         (when bytes
           (check-false (wasm-has-import-section? bytes))
           (check-equal? (output-lines result)
                         (map (lambda (name) (string-append name "() => i32:1"))
                              exports)))))))

  (define sibling-left
    #<<LIB
#lang pre-racket/base
(provide inc)
(: secret (-> i32 i32))
(define (secret x) (i32+ x 1))
(: twice (-> i32 i32))
(define (twice x) (secret x))
(: inc (-> i32 i32))
(define (inc x) (twice x))
LIB
    )
  (define sibling-right
    #<<LIB
#lang pre-racket
(provide twice)
(: secret (-> i32 i32))
(define (secret x) (i32+ x x))
(: twice (-> i32 i32))
(define (twice x) (secret x))
LIB
    )
  (define (sibling-app reqs [body "(twice (inc 20))"])
    (format "#lang pre-racket\n~a\n(provide main)\n(: main (-> i32))\n(define (main) ~a)\n"
            reqs body))

  (test-case "Direct libraries preserve private/private and private/public identity in either order"
    (for ([reqs (in-list '("(require \"lib.rkt\")\n(require \"other.rkt\")"
                           "(require \"other.rkt\" \"lib.rkt\")"))])
      (check-public-cross-file-witness (sibling-app reqs) sibling-left
                                      (list (cons "other.rkt" sibling-right)))))

  (test-case "Duplicate public names and normalized paths blame the later require operand"
    (check-public-source-error
     (list (cons "app.rkt" (sibling-app "(require \"a.rkt\")\n(require \"b.rkt\")" "42"))
           (cons "a.rkt" sibling-left) (cons "b.rkt" bad-call-lib))
     "app.rkt" "app.rkt" 3 #rx"duplicate imported function inc.*a[.]rkt.*b[.]rkt" #:column 9)
    (check-public-source-error
     (list (cons "app.rkt" (sibling-app "(require \"a.rkt\" \"./a.rkt\")" "42"))
           (cons "a.rkt" sibling-left))
     "app.rkt" "app.rkt" 2 #rx"duplicate phase-0 import" #:column 17))

  (test-case "Siblings neither see each other nor leak private helpers to the entry"
    (define reqs "(require \"a.rkt\" \"b.rkt\")")
    (check-public-source-error
     (list (cons "app.rkt" (sibling-app reqs "42"))
           (cons "a.rkt" sibling-left)
           (cons "b.rkt" (string-replace sibling-right "(secret x))" "(inc x))")))
     "app.rkt" "b.rkt" 6 #rx"unknown function: inc")
    (check-public-source-error
     (list (cons "app.rkt" (sibling-app reqs "(secret 41)"))
           (cons "a.rkt" sibling-left) (cons "b.rkt" sibling-right))
     "app.rkt" "app.rkt" 5 #rx"unknown function: secret"))

  (define single-file-source
    #<<SINGLE
#lang pre-racket/base
(provide main)
(: tick.1 (-> i32 i32))
(define (tick.1 x) (i32+ x 42))
(: main (-> i32))
(define (main)
  (let ([tick 1])
    (let tick : i32 ([n : i32 tick])
      (if (i32= n 0) 7 (tick.1 0)))))
SINGLE
    )

  (define tick-lib-source
    #<<LIB
#lang pre-racket/base
(provide tick.1)
(: tick.1 (-> i32 i32))
(define (tick.1 x) (i32+ x 42))
LIB
    )

  (define tick-app-source
    #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: main (-> i32))
(define (main)
  (let ([tick 1])
    (let tick : i32 ([n : i32 tick])
      (if (i32= n 0) 7 (tick.1 0)))))
APP
    )

  (define loop-lib-source
    #<<LIB
#lang pre-racket/base
(provide tick.1)
(: tick.1 (-> i32 i32))
(define (tick.1 x) (i32+ x 39))
LIB
    )

  (define loop-app-source
    #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: main (-> i32))
(define (main)
  (let ([tick 3])
    (let tick : i32 ([n : i32 tick] [acc : i32 0])
      (if (i32= n 0)
          (tick.1 acc)
          (tick (i32- n 1) (i32+ acc 1))))))
APP
    )

  (define walker-lib-source
    #<<LIB
#lang pre-racket/base
(provide inc)
(: inc (-> i32 i32))
(define (inc x) (i32+ x 1))
LIB
    )

  (define match-plus-app
    #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: main (-> i32))
(define (main)
  (match+ (ann (variant 0 (inc 40)) (⊕ i32 i32))
    [x (inc x)]
    [_ 0]))
APP
    )

  (define for-fold-app
    #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: main (-> i32))
(define (main)
  (for/fold ([acc (inc 35)]) ([i (in-range 3)])
    (i32+ (inc acc) i)))
APP
    )

  (define for-vec-app
    #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: main (-> i32))
(define (main)
  (let ([v (for/vector #:length 1 ([i (in-range 1)]) (inc 41))])
    (let*-values ([(v2 x) (vector-pop v 1)])
      (drop-empty-vector v2)
      x)))
APP
    )

  (test-case "Public paths preserve named-let hygiene with a library tick.1"
    (check-public-cross-file-witness single-file-source)
    (check-public-cross-file-witness tick-app-source tick-lib-source)
    (check-public-cross-file-witness loop-app-source loop-lib-source))

  (test-case "Public paths link calls inside match+, for/fold, and for/vector"
    (check-public-cross-file-witness match-plus-app walker-lib-source)
    (check-public-cross-file-witness for-fold-app walker-lib-source)
    (check-public-cross-file-witness for-vec-app walker-lib-source))

  (define collision-lib
    #<<LIB
#lang pre-racket/base
(provide inc)
(: helper (-> i32 i32))
(define (helper x) (i32+ x 1))
(: inc (-> i32 i32))
(define (inc x) (helper x))
LIB
    )

  (define same-name-app
    #<<APP
#lang pre-racket/base
(require "lib.rkt")
(provide main)
(: helper (-> i32 i32))
(define (helper x) (i32+ x 100))
(: main (-> i32))
;; Subtraction makes simultaneous cross-binding change the result, too.
(define (main) (i32- (inc 41) (i32- (helper 0) 100)))
APP
    )

  (define export-collision-app
    #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: inc (-> i32 i32))
(define (inc x) (i32+ x 99))
(: main (-> i32))
(define (main) (inc 1))
APP
    )

  (define private-lib
    #<<LIB
#lang pre-racket/base
(provide inc)
(: secret (-> i32 i32))
(define (secret x) (i32+ x 1))
(: inc (-> i32 i32))
(define (inc x) (secret x))
LIB
    )

  (define generated-private-call
    #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: main (-> i32))
(define (main) (lib__0__secret 41))
APP
    )

  (define generated-public-call
    #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: main (-> i32))
(define (main) (lib__1__inc 41))
APP
    )

  (define alias-lib
    #<<LIB
#lang pre-racket/base
(provide step)
(: step (-> i32 i32))
(define (step x) (i32+ x 1))
LIB
    )

  (define plain-alias-app
    #<<APP
#lang pre-racket/base
(require "lib.rkt")
(define-type step i32)
(: main (-> step))
(define (main) (step 41))
APP
    )

  (define param-alias-app
    #<<APP
#lang pre-racket/base
(require "lib.rkt")
(define-type (step a) a)
(: main (-> (step i32)))
(define (main) (step 41))
APP
    )

  (define private-step-lib
    #<<LIB
#lang pre-racket/base
(provide run)
(: step (-> i32 i32))
(define (step x) (i32+ x 1))
(: run (-> i32 i32))
(define (run x) (step x))
LIB
    )

  (define private-step-app
    #<<APP
#lang pre-racket/base
(require "lib.rkt")
(define-type step i32)
(: main (-> step))
(define (main) (run 41))
APP
    )

  (define single-alias-collision
    #<<SINGLE
#lang pre-racket/base
(define-type step i32)
(: step (-> i32 i32))
(define (step x) (i32+ x 1))
(: main (-> step))
(define (main) (step 41))
SINGLE
    )

  (test-case "Public module linking preserves private bindings and rejects public shadowing"
    (check-public-cross-file-witness same-name-app collision-lib)
    (check-public-source-error
     (list (cons "app.rkt" export-collision-app) (cons "lib.rkt" collision-lib))
     "app.rkt" "app.rkt" 4 #rx"imported function inc conflicts with local definition"))

  (test-case "Source calls cannot resolve generated linker names"
    (for ([source (in-list (list generated-private-call generated-public-call))]
          [reason (in-list (list #rx"unknown function: lib__0__secret"
                                 #rx"unknown function: lib__1__inc"))])
      (check-public-source-error
       (list (cons "app.rkt" source) (cons "lib.rkt" private-lib))
       "app.rkt" "app.rkt" 4 reason)))

  (test-case "Public imports and local type aliases cannot collide"
    (for ([source (in-list (list plain-alias-app param-alias-app))]
          [col (in-list '(13 14))])
      (check-public-source-error
       (list (cons "app.rkt" source) (cons "lib.rkt" alias-lib))
       "app.rkt" "app.rkt" 3 #rx"type alias step conflicts with imported function"
       #:column col))
    (check-public-cross-file-witness private-step-app private-step-lib)
    (check-public-source-error
     (list (cons "app.rkt" single-alias-collision))
     "app.rkt" "app.rkt" 4 #rx"function name conflicts with a type alias"))

  (define nested-helper
    #<<HELPER
#lang racket/base
(provide delta)
(define delta 1)
HELPER
    )

  (define nested-lib
    #<<LIB
#lang pre-racket/base
(require (for-syntax "macro-helper.rkt"))
(provide inc)
(define-syntax (add-delta stx)
  (syntax-parse stx
    [(_ x:expr) #`(i32+ x #,delta)]))
(: inc (-> i32 i32))
(define (inc x) (add-delta x))
LIB
    )

  (define nested-app
    #<<APP
#lang pre-racket/base
(require "sub/lib.rkt")
(: main (-> i32))
(define (main) (inc 41))
APP
    )

  (define wrap-lib-source
    #<<WRAPLIB
#lang pre-racket/base
(provide wrap)
(: wrap (-> i32 i32))
(define (wrap x) (i32+ x 1))
WRAPLIB
    )

  (define entry-nom-app
    #<<NOMAPP
#lang pre-racket/base
(require "wrap-lib.rkt")
(struct wrap ([v : i32]) #:type-name Wrap)
(: main (-> i32))
(define (main) (wrap 41))
NOMAPP
    )

  (test-case "Public paths resolve a nested library's for-syntax helper at the library"
    (with-temp-tree
     (list (cons "app.rkt" nested-app)
           (cons "sub/lib.rkt" nested-lib)
           (cons "sub/macro-helper.rkt" nested-helper))
     (lambda (dir links)
       (define app (build-path dir "app.rkt"))
       (define-values (tier forms) (read-file-forms app))
       (define wat (run-direct-racket-file dir links app))
       (define wasm (compile-pre-racket-wasm forms #:tier tier))
       (check-equal? (map wasm-export-name (wasm-module-exports wasm)) '("main"))
       (check-equal? wat (wasm-module->wat wasm))
       (define-values (bytes result)
         (assemble-wat-with-wabt wat #:suite-label "tests/public-two-file-modules.rkt"))
       (when bytes
         (check-false (wasm-has-import-section? bytes))
         (check-equal? (output-lines result) '("main() => i32:42"))))))

  (test-case "Public paths allow entry-local structs without exposing their types"
    (define local-struct-app
      #<<APP
#lang pre-racket
(require "lib.rkt")
(provide main)
(struct packet ([version : i32] [payload : i32]) #:type-name Packet)
(: unpack (-> Packet i32))
(define (unpack p)
  (let-values ([(version payload) (packet->values p)])
    (inc (i32+ version payload))))
(: main (-> i32))
(define (main) (unpack (packet 1 40)))
APP
      )
    (define local-result-export
      #<<APP
#lang pre-racket
(require "lib.rkt")
(provide make-packet)
(struct packet ([v : i32]) #:type-name Packet)
(: make-packet (-> i32 Packet))
(define (make-packet n) (packet (inc n)))
APP
      )
    (define nominal-library
      #<<LIB
#lang pre-racket/base
(provide inc)
(struct hidden ([v : i32]) #:type-name Hidden)
(: inc (-> i32 i32))
(define (inc n) (i32+ n 1))
LIB
      )
    (check-public-cross-file-witness local-struct-app collision-lib)
    (check-public-source-error
     (list (cons "app.rkt" entry-nom-app) (cons "wrap-lib.rkt" wrap-lib-source))
     "app.rkt" "app.rkt" 3 #rx"imported function wrap conflicts with a nominal operation")
    (check-public-source-error
     (list (cons "app.rkt" local-result-export) (cons "lib.rkt" collision-lib))
     "app.rkt" "app.rkt" 3 #rx"entry exported function make-packet must have a monomorphic i32 signature")
    (check-public-source-error
     (list (cons "app.rkt" local-struct-app) (cons "lib.rkt" nominal-library))
     "app.rkt" "lib.rkt" 3 #rx"library nominal/struct declarations are out of scope"))

  (test-case "Imported function conflicts blame the owning nominal declaration"
    (for ([second (in-list '("(struct wrap ([v : i32]) #:type-name Wrapped)"
                            "(struct later ([v : i32]) #:type-name wrap)"))]
          [reason (in-list '(#rx"imported function wrap conflicts with a nominal operation"
                            #rx"imported function wrap conflicts with a nominal type"))])
      (define app
        (string-append
         "#lang pre-racket/base\n(require \"wrap-lib.rkt\")\n"
         "(struct earlier ([v : i32]) #:type-name Earlier)\n"
         second "\n(: main (-> i32))\n(define (main) 42)\n"))
      (check-public-source-error
       (list (cons "app.rkt" app) (cons "wrap-lib.rkt" wrap-lib-source))
       "app.rkt" "app.rkt" 4 reason #:column 0)))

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

       ;; Public path 1b: real #lang dynamic-require from decoy CWD
       (define-values (lang-wat lang-wasm)
         (eval-lang-from-cwd decoy-dir links-path abs-app-path))
       (check-equal? (map wasm-export-name (wasm-module-exports lang-wasm)) '("main"))
       (check-equal? lang-wat (wasm-module->wat lang-wasm))
       (define-values (lang-wasm-bytes lang-out)
         (assemble-wat-with-wabt lang-wat #:suite-label "tests/public-two-file-modules.rkt"))
       (when lang-wasm-bytes
         (check-false (wasm-has-import-section? lang-wasm-bytes))
         (check-equal? (output-lines lang-out) '("main() => i32:42")))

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
       (define-values (_wat _wasm) (eval-lang-from-cwd dir links-path app-path))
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
                  (λ () (eval-lang-from-cwd dir links-path app-path)))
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
       (define-values (lang-wat _lang-wasm) (eval-lang-from-cwd dir links-path single-path))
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
         (check-equal? (output-lines api-out) '("main() => i32:42"))))))

  (test-case "Two-file compiler API honors #:opt? and current-wasm-opt?: distinct WAT structure, identical execution"
    ;; Library exports a self-tail-recursive i32 function `sum-to`.
    ;; opt?=#t optimizes self-tail-recursion into `(loop $tail ... (br $tail))`;
    ;; opt?=#f preserves the recursive `(call $lib__0__sum-to)` with no `(loop ...)`.
    (define lib-source
      #<<LIB
#lang pre-racket/base
(provide sum-to)
(: sum-to (-> i32 i32 i32))
(define (sum-to n acc)
  (if (i32= n 0)
      acc
      (sum-to (i32- n 1) (i32+ acc n))))
LIB
      )
    (define app-source
      #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: main (-> i32))
(define (main) (sum-to 6 21))
APP
      )
    (with-temp-tree
     (list (cons "lib.rkt" lib-source)
           (cons "app.rkt" app-source))
     (λ (dir _links-path)
       (define app-path (simplify-path (build-path dir "app.rkt")))
       (define-values (tier forms) (read-file-forms app-path))

       (define opt-wasm (compile-pre-racket-wasm forms #:tier tier #:opt? #t))
       (define unopt-wasm (compile-pre-racket-wasm forms #:tier tier #:opt? #f))
       (define param-unopt-wasm
         (parameterize ([current-wasm-opt? #f])
           (compile-pre-racket-wasm forms #:tier tier)))

       (define opt-wat (compile-pre-racket forms #:tier tier #:opt? #t))
       (define unopt-wat (compile-pre-racket forms #:tier tier #:opt? #f))
       (define param-unopt-wat
         (parameterize ([current-wasm-opt? #f])
           (compile-pre-racket forms #:tier tier)))

       (check-equal? (map wasm-export-name (wasm-module-exports opt-wasm)) '("main"))
       (check-equal? (map wasm-export-name (wasm-module-exports unopt-wasm)) '("main"))
       (check-equal? opt-wat (wasm-module->wat opt-wasm))
       (check-equal? unopt-wat (wasm-module->wat unopt-wasm))
       (check-equal? param-unopt-wat unopt-wat)
       (check-equal? (wasm-module->wat param-unopt-wasm) unopt-wat)

       ;; Structural proof that #:opt? #f actually disables optimization
       (check-not-equal? opt-wat unopt-wat)
       (check-regexp-match #px"\\(loop\\b" opt-wat)
       (check-regexp-match #rx"\\(br \\$tail\\)" opt-wat)
       (check-false (regexp-match? #px"\\(loop\\b" unopt-wat))
       (check-regexp-match #rx"\\(call \\$lib__0__sum-to\\)" unopt-wat)

       ;; Both Wasm artifacts validate without imports and compute main() => i32:42
       (for ([wat (in-list (list unopt-wat opt-wat))])
         (define-values (wasm-bytes out)
           (assemble-wat-with-wabt wat #:suite-label "tests/public-two-file-modules.rkt"))
         (when wasm-bytes
           (check-false (wasm-has-import-section? wasm-bytes))
           (check-equal? (output-lines out) '("main() => i32:42")))))))

  (test-case "Real raco make incremental recompilation: reuse when unmodified, rebuild on lib.rkt and lib for-syntax helper edits"
    (define helper-v1
      #<<HELPER
#lang racket/base
(provide lib-step)
(call-with-output-file "helper-init.log" #:exists 'append
  (lambda (out) (displayln "initialized" out)))
(define lib-step 0)
HELPER
      )
    (define helper-v2
      #<<HELPER
#lang racket/base
(provide lib-step)
(define lib-step 1)
HELPER
      )
    (define lib-v1
      #<<LIB
#lang pre-racket/base
(require (for-syntax "lib-helper.rkt"))
(provide inc)
(define-syntax (add-step stx)
  (syntax-parse stx
    [(_ x:expr) #`(i32+ x #,lib-step)]))
(: inc (-> i32 i32))
(define (inc x) (i32+ (add-step x) 1))
LIB
      )
    (define lib-v2
      #<<LIB
#lang pre-racket/base
(require (for-syntax "lib-helper.rkt"))
(provide inc)
(define-syntax (add-step stx)
  (syntax-parse stx
    [(_ x:expr) #`(i32+ x #,lib-step)]))
(: inc (-> i32 i32))
(define (inc x) (i32+ (add-step x) 2))
LIB
      )
    (define app-source
      #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: main (-> i32))
(define (main) (inc 41))
APP
      )
    (with-temp-tree
     (list (cons "proj/lib-helper.rkt" helper-v1)
           (cons "proj/lib.rkt" lib-v1)
           (cons "proj/app.rkt" app-source))
     (λ (root _links-path)
       (define collects-dir (build-path root "collects"))
       (make-directory* collects-dir)
       (make-file-or-directory-link (simplify-path repo-root)
                                    (build-path collects-dir "pre-racket"))
       (define proj-dir (build-path root "proj"))
       (define app-zo (build-path proj-dir "compiled" "app_rkt.zo"))
       (define app-dep (build-path proj-dir "compiled" "app_rkt.dep"))

       (define (run-compiled-app-and-check expected-line)
         (define wat (run-with-pltcollects proj-dir collects-dir "racket" "app.rkt"))
         (define-values (wasm-bytes out)
           (assemble-wat-with-wabt wat #:suite-label "tests/public-two-file-modules.rkt"))
         (when wasm-bytes
           (check-false (wasm-has-import-section? wasm-bytes))
           (check-equal? (output-lines out) (list expected-line))))

       ;; A dependency record must not require the helper again in the entry module.
       (run-compiled-app-and-check "main() => i32:42")
       (check-equal? (file->lines (build-path proj-dir "helper-init.log"))
                     '("initialized"))

       ;; 1. Initial `raco make app.rkt` builds compiled/app_rkt.zo + .dep and runs to 42
       (run-with-pltcollects proj-dir collects-dir "raco" "make" "app.rkt")
       (check-true (file-exists? app-zo))
       (check-true (file-exists? app-dep))
       (define dep-text (file->string app-dep))
       (check-regexp-match #rx"lib\\.rkt" dep-text)
       (check-regexp-match #rx"lib-helper\\.rkt" dep-text)
       (run-compiled-app-and-check "main() => i32:42")

       ;; 2. Unmodified control: `raco make -v app.rkt` reuses compiled/app_rkt.zo
       (define zo-mtime-before (file-or-directory-modify-seconds app-zo))
       (define reuse-out (run-with-pltcollects proj-dir collects-dir "raco" "make" "-v" "app.rkt"))
       (check-regexp-match #rx"already up-to-date" reuse-out)
       (check-equal? (file-or-directory-modify-seconds app-zo) zo-mtime-before)
       (run-compiled-app-and-check "main() => i32:42")

       ;; Racket's external file dependencies use whole-second mtimes.
       ;; For cache behavior, make each observed source edit strictly newer.
       (define (replace-after-build source path)
         (let wait ()
           (when (<= (current-seconds) (file-or-directory-modify-seconds app-zo))
             (sleep 0.05)
             (wait)))
         (display-to-file source path #:exists 'truncate))
       ;; 3. Edit direct runtime library (+1 -> +2), keep compiled/ cache -> 43
       (replace-after-build lib-v2 (build-path proj-dir "lib.rkt"))
       (run-with-pltcollects proj-dir collects-dir "raco" "make" "app.rkt")
       (run-compiled-app-and-check "main() => i32:43")

       ;; 4. Edit library's relative for-syntax helper (lib-step 0 -> 1), keep compiled/ cache -> 44
       (replace-after-build helper-v2 (build-path proj-dir "lib-helper.rkt"))
       (run-with-pltcollects proj-dir collects-dir "raco" "make" "app.rkt")
       (run-compiled-app-and-check "main() => i32:44")

       ;; Both calls share this Racket process, not a cached helper instance.
       (define-values (tier forms) (read-file-forms (build-path proj-dir "app.rkt")))
       (define (check-api expected)
         (for ([opt? '(#f #t)])
           (define wat (compile-pre-racket forms #:tier tier #:opt? opt?))
           (define-values (bytes out)
             (assemble-wat-with-wabt wat #:suite-label "tests/public-two-file-modules.rkt"))
           (when bytes (check-equal? (output-lines out) (list expected)))))
       (check-api "main() => i32:44")
       (define helper-v3 (regexp-replace #rx"lib-step 1" helper-v2 "lib-step 2"))
       (define helper-path (build-path proj-dir "lib-helper.rkt"))
       (replace-after-build helper-v3 helper-path)
       (check-api "main() => i32:45"))))

  (test-case "Three direct libraries rebuild independently when same-named helpers change"
    (define libraries '(("a" add-a 1) ("b" add-b 10) ("c" add-c 31)))
    (define (helper-source delta)
      (format "#lang racket/base\n(provide delta)\n(define delta ~a)\n" delta))
    (define (library-source name)
      (format (string-append
               "#lang pre-racket/base\n"
               "(require (for-syntax \"helper.rkt\"))\n"
               "(provide ~a)\n"
               "(define-syntax (step stx)\n"
               "  (syntax-parse stx [(_ x:expr) #`(i32+ x #,delta)]))\n"
               "(: ~a (-> i32 i32))\n(define (~a x) (step x))\n")
              name name name))
    (define app-source
      (sibling-app "(require \"a/lib.rkt\" \"b/lib.rkt\")\n(require \"c/lib.rkt\")"
                   "(add-c (add-b (add-a 0)))"))
    (with-temp-tree
     (cons (cons "app.rkt" app-source)
           (append-map
            (lambda (spec)
              (define dir (car spec))
              (list (cons (string-append dir "/helper.rkt") (helper-source (caddr spec)))
                    (cons (string-append dir "/lib.rkt") (library-source (cadr spec)))))
            libraries))
     (lambda (root links)
       (define collects-dir (build-path root "collects"))
       (make-directory* collects-dir)
       (make-file-or-directory-link (simplify-path repo-root)
                                    (build-path collects-dir "pre-racket"))
       (define app (build-path root "app.rkt"))
       (define app-zo (build-path root "compiled" "app_rkt.zo"))
       (define (check-wat wat expected)
         (define-values (bytes out) (assemble-wat-with-wabt wat #:suite-label "direct-library-cache"))
         (when bytes
           (check-false (wasm-has-import-section? bytes))
           (check-equal? (output-lines out) (list (format "main() => i32:~a" expected)))))
       (define (check-cached expected)
         (check-wat (run-with-pltcollects root collects-dir "racket" "app.rkt") expected))
       (run-with-pltcollects root collects-dir "raco" "make" "app.rkt")
       (define initial-wat (run-with-pltcollects root collects-dir "racket" "app.rkt"))
       (check-wat initial-wat 42)
       (define-values (tier forms) (read-file-forms app))
       (for ([opt? '(#f #t)])
         (define wasm (compile-pre-racket-wasm forms #:tier tier #:opt? opt?))
         (define wat (wasm-module->wat wasm))
         (check-equal? (map wasm-export-name (wasm-module-exports wasm)) '("main"))
         (when opt? (check-equal? wat initial-wat))
         (check-wat wat 42))
       (define unchanged (file-or-directory-modify-seconds app-zo))
       (check-regexp-match #rx"already up-to-date"
                           (run-with-pltcollects root collects-dir "raco" "make" "-v" "app.rkt"))
       (check-equal? (file-or-directory-modify-seconds app-zo) unchanged)
       (check-cached 42)
       (for ([dir (in-list '("a" "b" "c"))]
             [new-delta (in-list '(5 16 38))]
             [expected (in-list '(46 52 59))])
         ;; External dependencies use whole-second mtimes.
         (define built-at (file-or-directory-modify-seconds app-zo))
         (let wait ()
           (when (<= (current-seconds) built-at)
             (sleep 0.05)
             (wait)))
         (display-to-file (helper-source new-delta) (build-path root dir "helper.rkt") #:exists 'truncate)
         (run-with-pltcollects root collects-dir "raco" "make" "app.rkt")
         (check-true (> (file-or-directory-modify-seconds app-zo) built-at))
         (check-cached expected)))))

  (test-case "Only the compiler is preloaded, not helpers under the installation pkgs-dir"
    (define app
      #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: main (-> i32))
(define (main) (inc 41))
APP
      )
    (with-temp-tree
     (list (cons "app.rkt" app))
     (lambda (root _links-path)
       (define collects (build-path root "collects"))
       (make-directory* collects)
       (make-file-or-directory-link (simplify-path repo-root) (build-path collects "pre-racket"))
       ;; Override only pkgs-dir for the child process. Never edit the installation.
       (define cfg (find-config-dir))
       (define config (and cfg (build-path cfg "config.rktd")))
       (define pkgs (build-path root "pkgs"))
       (define helper (build-path pkgs "custom" "installed-helper.rkt"))
       (make-parent-directory* helper)
       (write-to-file
        (hash-set (if (and config (file-exists? config)) (file->value config) #hash())
                  'pkgs-dir (path->string pkgs))
        (build-path root "config.rktd"))
       (check-equal?
        (run-with-pltcollects root collects "racket" "-G" root "-l" "racket/base" "-l" "setup/dirs"
                              "-e" "(display (find-pkgs-dir))")
        (path->string (simplify-path pkgs)))
       (display-to-file
        (format #<<LIB
#lang pre-racket/base
(require (for-syntax (file ~s)))
(provide inc)
(define-syntax (add-step stx)
  (syntax-parse stx [(_ x:expr) #`(i32+ x #,step)]))
(: inc (-> i32 i32))
(define (inc x) (add-step x))
LIB
                (path->string helper))
        (build-path root "lib.rkt"))
       (define (build step expected)
         (display-to-file (format "#lang racket/base\n(provide step)\n(define step ~a)\n" step)
                          helper #:exists 'truncate)
         (run-with-pltcollects root collects "racket" "-G" root "-l" "raco/main" "-N" "raco"
                               "--" "make" "app.rkt")
         (define dep (file->string (build-path root "compiled" "app_rkt.dep")))
         (check-regexp-match #rx"installed-helper\\.rkt" dep)
         ;; Guard the cold path structurally rather than imposing a wall-clock threshold.
         (check-false (regexp-match? #rx"\\(ext [^)]*private[^)]*(check|lower)\\.rkt" dep))
         (define wat (run-with-pltcollects root collects "racket" "-G" root "app.rkt"))
         (define-values (bytes out)
           (assemble-wat-with-wabt wat #:suite-label "tests/public-two-file-modules.rkt"))
         (when bytes (check-equal? (output-lines out) (list expected))))
       (build 1 "main() => i32:42")
       (define entry-zo (build-path root "compiled" "app_rkt.zo"))
       (let wait ()
         (when (<= (current-seconds) (file-or-directory-modify-seconds entry-zo))
           (sleep 0.05)
           (wait)))
       (build 5 "main() => i32:46"))))

  (test-case "Rebuilding the entry ignores a stale precompiled host helper"
    (define app
      #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: main (-> i32))
(define (main) (inc 41))
APP
      )
    (define lib
      #<<LIB
#lang pre-racket/base
(require (for-syntax "helper.rkt"))
(provide inc)
(define-syntax (add-step stx)
  (syntax-parse stx [(_ x:expr) #`(i32+ x #,step)]))
(: inc (-> i32 i32))
(define (inc x) (add-step x))
LIB
      )
    (define helper
      #<<HELPER
#lang racket/base
(require (for-syntax racket/base "leaf.rkt"))
(provide step)
(define-syntax (compile-step stx) (datum->syntax stx leaf))
(define step (compile-step))
HELPER
      )
    (with-temp-tree
     (list (cons "proj/app.rkt" app)
           (cons "proj/lib.rkt" lib)
           (cons "proj/helper.rkt" helper)
           (cons "proj/leaf.rkt" "#lang racket/base\n(provide leaf)\n(define leaf 1)\n"))
     (lambda (root _links-path)
       (define collects-dir (build-path root "collects"))
       (make-directory* collects-dir)
       (make-file-or-directory-link (simplify-path repo-root)
                                    (build-path collects-dir "pre-racket"))
       (define proj (build-path root "proj"))
       (define helper-zo (build-path proj "compiled" "helper_rkt.zo"))
       (define entry-zo (build-path proj "compiled" "app_rkt.zo"))
       (define (check-result wat expected)
         (define-values (bytes out)
           (assemble-wat-with-wabt wat #:suite-label "tests/public-two-file-modules.rkt"))
         (when bytes (check-equal? (output-lines out) (list expected))))
       (run-with-pltcollects proj collects-dir "raco" "make" "helper.rkt")
       (define old-helper-zo (file->bytes helper-zo))
       (run-with-pltcollects proj collects-dir "raco" "make" "app.rkt")
       (check-result (run-with-pltcollects proj collects-dir "racket" "app.rkt") "main() => i32:42")
       (let wait ()
         (when (<= (current-seconds) (file-or-directory-modify-seconds entry-zo))
           (sleep 0.05)
           (wait)))
       (display-to-file "#lang racket/base\n(provide leaf)\n(define leaf 2)\n"
                        (build-path proj "leaf.rkt") #:exists 'truncate)
       (run-with-pltcollects proj collects-dir "raco" "make" "app.rkt")
       (check-result (run-with-pltcollects proj collects-dir "racket" "app.rkt") "main() => i32:43")
       (check-equal? (file->bytes helper-zo) old-helper-zo)
       (define-values (tier forms) (read-file-forms (build-path proj "app.rkt")))
       (for ([opt? '(#f #t)])
         (check-result (compile-pre-racket forms #:tier tier #:opt? opt?) "main() => i32:43")))))

  (test-case "Replacing a bytecode-only helper invalidates the entry"
    (define app
      #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: main (-> i32))
(define (main) (inc 41))
APP
      )
    (define lib
      #<<LIB
#lang pre-racket/base
(require (for-syntax "helper.rkt"))
(provide inc)
(define-syntax (add-step stx)
  (syntax-parse stx [(_ x:expr) #`(i32+ x #,step)]))
(: inc (-> i32 i32))
(define (inc x) (add-step x))
LIB
      )
    (with-temp-tree
     (list (cons "proj/app.rkt" app) (cons "proj/lib.rkt" lib))
     (lambda (root _links-path)
       (define collects-dir (build-path root "collects"))
       (make-directory* collects-dir)
       (make-file-or-directory-link (simplify-path repo-root)
                                    (build-path collects-dir "pre-racket"))
       (define proj (build-path root "proj"))
       (define helper-source (build-path proj "helper.rkt"))
       (define entry-zo (build-path proj "compiled" "app_rkt.zo"))
       (define (install-helper step)
         (display-to-file (format "#lang racket/base\n(provide step)\n(define step ~a)\n" step)
                          helper-source #:exists 'truncate)
         (run-with-pltcollects proj collects-dir "raco" "make" "helper.rkt")
         (delete-file helper-source)
         (check-true (file-exists? (build-path proj "compiled" "helper_rkt.zo"))))
       (define (check-entry expected)
         (check-false (file-exists? helper-source))
         (run-with-pltcollects proj collects-dir "raco" "make" "app.rkt")
         (define wat (run-with-pltcollects proj collects-dir "racket" "app.rkt"))
         (define-values (bytes out)
           (assemble-wat-with-wabt wat #:suite-label "tests/public-two-file-modules.rkt"))
         (when bytes (check-equal? (output-lines out) (list expected))))
       (install-helper 1)
       (check-entry "main() => i32:42")
       (let wait ()
         (when (<= (current-seconds) (file-or-directory-modify-seconds entry-zo))
           (sleep 0.05)
           (wait)))
       (install-helper 5)
       (check-entry "main() => i32:46")))))
