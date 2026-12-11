#lang racket/base

(require racket/file
         racket/path
         racket/port
         racket/string
         racket/system
         rackunit
         "../private/exp-two-file-link.rkt"
         "../private/wasm-ir.rkt"
         "../private/wat.rkt"
         (only-in "support.rkt" require-or-find-wabt))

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

(define (output-lines text)
  (filter (λ (s) (not (string=? s "")))
          (string-split (string-replace text "\r" "") "\n")))

;; Assemble once with wat2wasm + wasm-validate and optionally execute that exact
;; validated .wasm binary with wasm-interp.
(define (assemble-wat-with-wabt wat #:run? [run? #t])
  (define-values (wat2wasm wasm-validate wasm-interp)
    (require-or-find-wabt "tests/exp-two-file-link.rkt"))
  (if (and wat2wasm (or (not run?) wasm-interp))
      (let ([dir (make-temporary-file "pre-racket-exp-link-wabt-~a" 'directory)])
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

(define (with-temp-files files proc)
  (define dir (make-temporary-file "pre-racket-exp-link-~a" 'directory))
  (dynamic-wind
    void
    (λ ()
      (for ([entry (in-list files)])
        (define dest (build-path dir (car entry)))
        (make-parent-directory* dest)
        (display-to-file (cdr entry) dest #:exists 'truncate))
      (proc dir))
    (λ () (delete-directory/files dir))))

(module+ test
  (test-case "Two relative PreRacket files: monomorphic i32 call -> main() => i32:42, single validated Wasm, zero imports, no accidental exports"
    ;; Positive control: verify binary Import-section detector catches a real Wasm import.
    (define-values (import-control-wasm _unused)
      (assemble-wat-with-wabt "(module (import \"env\" \"f\" (func)))" #:run? #f))
    (when import-control-wasm
      (check-true (wasm-has-import-section? import-control-wasm)))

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
(require "lib.rkt")
(: main (-> i32))
(define (main) (inc 41))
APP
      )
    (with-temp-files
     (list (cons "lib.rkt" lib-source)
           (cons "app.rkt" app-source))
     (λ (dir)
       (define app-path (build-path dir "app.rkt"))
       (for ([opt? (in-list '(#f #t))])
         (define wasm-mod (compile-exp-two-file-wasm app-path #:opt? opt?))
         ;; Only entry's `main` is exported; library `inc` is NOT accidentally exported.
         (check-equal? (map wasm-export-name (wasm-module-exports wasm-mod)) '("main"))
         (define wat (wasm-module->wat wasm-mod))
         ;; Deterministic Wasm names across repeated compilations.
         (check-equal? wat (compile-exp-two-file-wat app-path #:opt? opt?))
         (define-values (wasm-bytes out) (assemble-wat-with-wabt wat))
         (when wasm-bytes
           (check-false (wasm-has-import-section? wasm-bytes))
           (check-equal? (output-lines out) '("main() => i32:42")))))))

  (test-case "Racket code still transforms only via for-syntax inside linked PreRacket files"
    (define macro-helper-source
      #<<HELPER
#lang racket/base
(provide delta)
(define delta 1)
HELPER
      )
    (define lib-source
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
    (define app-source
      #<<APP
#lang pre-racket/base
(require "sub/lib.rkt")
(: main (-> i32))
(define (main) (inc 41))
APP
      )
    (with-temp-files
     (list (cons "sub/macro-helper.rkt" macro-helper-source)
           (cons "sub/lib.rkt" lib-source)
           (cons "app.rkt" app-source))
     (λ (dir)
       (define wasm-mod (compile-exp-two-file-wasm (build-path dir "app.rkt") #:opt? #t))
       (check-equal? (map wasm-export-name (wasm-module-exports wasm-mod)) '("main"))
       (define-values (wasm-bytes out) (assemble-wat-with-wabt (wasm-module->wat wasm-mod)))
       (when wasm-bytes
         (check-false (wasm-has-import-section? wasm-bytes))
         (check-equal? (output-lines out) '("main() => i32:42"))))))

  (test-case "Collision control: same internal helper name in library and entry preserves binding identity and exports"
    ;; Library defines unexported `helper` (+1) called by exported `inc`.
    ;; Entry defines its own `helper` (+100) and calls both `inc` and its own `helper`.
    ;; If binding identities collided, `main` would NOT return 42.
    (define lib-source
      #<<LIB
#lang pre-racket/base
(provide inc)
(: helper (-> i32 i32))
(define (helper x) (i32+ x 1))
(: inc (-> i32 i32))
(define (inc x) (helper x))
LIB
      )
    (define app-source
      #<<APP
#lang pre-racket/base
(require "lib.rkt")
(provide main)
(: helper (-> i32 i32))
(define (helper x) (i32+ x 100))
(: main (-> i32))
(define (main) (i32+ (inc 41) (i32- (helper 0) 100)))
APP
      )
    (with-temp-files
     (list (cons "lib.rkt" lib-source)
           (cons "app.rkt" app-source))
     (λ (dir)
       (define wasm-mod (compile-exp-two-file-wasm (build-path dir "app.rkt") #:opt? #t))
       ;; Strictly `main` exported; neither lib's `inc`/`helper` nor entry's unprovided `helper`.
       (check-equal? (map wasm-export-name (wasm-module-exports wasm-mod)) '("main"))
       (define-values (wasm-bytes out) (assemble-wat-with-wabt (wasm-module->wat wasm-mod)))
       (when wasm-bytes
         (check-false (wasm-has-import-section? wasm-bytes))
         (check-equal? (output-lines out) '("main() => i32:42")))))

    ;; Exported library name colliding with an entry top-level definition is rejected.
    (define collide-app-source
      #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: inc (-> i32 i32))
(define (inc x) (i32+ x 99))
(: main (-> i32))
(define (main) (inc 1))
APP
      )
    (with-temp-files
     (list (cons "lib.rkt" lib-source)
           (cons "app.rkt" collide-app-source))
     (λ (dir)
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"imported function inc conflicts with local definition"
                              (exn-message e))))
        (λ () (compile-exp-two-file-wasm (build-path dir "app.rkt")))))))

  (test-case "Hygiene regression: named-let alpha-renaming cannot capture a visible imported function name (tick.1)"
    ;; Single-file control: `tick.1` is defined in the same file, so `named-let tick`
    ;; avoids `tick.1` and `(tick.1 0)` returns 42 (not 7).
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
    (with-temp-files
     (list (cons "single.rkt" single-file-source))
     (λ (dir)
       (define single-path (build-path dir "single.rkt"))
       (for ([opt? (in-list '(#f #t))])
         (define wasm-mod (compile-exp-two-file-wasm single-path #:opt? opt?))
         (check-equal? (map wasm-export-name (wasm-module-exports wasm-mod)) '("main"))
         (define-values (wasm-bytes out) (assemble-wat-with-wabt (wasm-module->wat wasm-mod)))
         (when wasm-bytes
           (check-false (wasm-has-import-section? wasm-bytes))
           (check-equal? (output-lines out) '("main() => i32:42"))))))

    ;; Two-file regression: `tick.1` is imported via relative require; visible
    ;; imports participate in entry α-renaming so `(tick.1 0)` still returns 42.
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
    (with-temp-files
     (list (cons "lib.rkt" tick-lib-source)
           (cons "app.rkt" tick-app-source))
     (λ (dir)
       (define app-path (build-path dir "app.rkt"))
       (for ([opt? (in-list '(#f #t))])
         (define wasm-mod (compile-exp-two-file-wasm app-path #:opt? opt?))
         (check-equal? (map wasm-export-name (wasm-module-exports wasm-mod)) '("main"))
         (define wat (wasm-module->wat wasm-mod))
         (check-equal? wat (compile-exp-two-file-wat app-path #:opt? opt?))
         (define-values (wasm-bytes out) (assemble-wat-with-wabt wat))
         (when wasm-bytes
           (check-false (wasm-has-import-section? wasm-bytes))
           (check-equal? (output-lines out) '("main() => i32:42")))))))

    ;; Real recursing local named-let loop alongside an imported `tick.1` call:
    ;; verifies local loop recursion still targets the loop while `(tick.1 acc)`
    ;; calls the imported library function (3 + 39 = 42).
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
    (with-temp-files
     (list (cons "lib.rkt" loop-lib-source)
           (cons "app.rkt" loop-app-source))
     (λ (dir)
       (define app-path (build-path dir "app.rkt"))
       (for ([opt? (in-list '(#f #t))])
         (define wasm-mod (compile-exp-two-file-wasm app-path #:opt? opt?))
         (check-equal? (map wasm-export-name (wasm-module-exports wasm-mod)) '("main"))
         (define-values (wasm-bytes out) (assemble-wat-with-wabt (wasm-module->wat wasm-mod)))
         (when wasm-bytes
           (check-false (wasm-has-import-section? wasm-bytes))
           (check-equal? (output-lines out) '("main() => i32:42")))))))

  (test-case "Unexported-function control: entry cannot call or re-export private library function"
    (define lib-source
      #<<LIB
#lang pre-racket/base
(provide inc)
(: secret (-> i32 i32))
(define (secret x) (i32+ x 1))
(: inc (-> i32 i32))
(define (inc x) (secret x))
LIB
      )
    (define call-secret-app
      #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: main (-> i32))
(define (main) (secret 41))
APP
      )
    (with-temp-files
     (list (cons "lib.rkt" lib-source)
           (cons "app.rkt" call-secret-app))
     (λ (dir)
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"unknown function: secret" (exn-message e))))
        (λ () (compile-exp-two-file-wasm (build-path dir "app.rkt"))))))

    ;; Negative regression: an unresolved source call using the generated internal
    ;; spelling (e.g. `lib__0__secret` or `lib__1__inc`) must NOT match the merged
    ;; uninterned library binding.
    (define call-mangled-secret-app
      #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: main (-> i32))
(define (main) (lib__0__secret 41))
APP
      )
    (with-temp-files
     (list (cons "lib.rkt" lib-source)
           (cons "app.rkt" call-mangled-secret-app))
     (λ (dir)
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"unknown function: lib__0__secret" (exn-message e))))
        (λ () (compile-exp-two-file-wasm (build-path dir "app.rkt"))))))

    (define call-mangled-inc-app
      #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: main (-> i32))
(define (main) (lib__1__inc 41))
APP
      )
    (with-temp-files
     (list (cons "lib.rkt" lib-source)
           (cons "app.rkt" call-mangled-inc-app))
     (λ (dir)
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"unknown function: lib__1__inc" (exn-message e))))
        (λ () (compile-exp-two-file-wasm (build-path dir "app.rkt"))))))

    (define reexport-app
      #<<APP
#lang pre-racket/base
(require "lib.rkt")
(provide inc)
(: main (-> i32))
(define (main) (inc 41))
APP
      )
    (with-temp-files
     (list (cons "lib.rkt" lib-source)
           (cons "app.rkt" reexport-app))
     (λ (dir)
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"entry provide refers to undefined local function: inc"
                              (exn-message e))))
        (λ () (compile-exp-two-file-wasm (build-path dir "app.rkt")))))))

  (test-case "Host Racket module guard: phase-0 import fails WITHOUT loading or executing host module"
    (with-temp-files
     '()
     (λ (dir)
       (define p0-sentinel (build-path dir "host-phase0-ran.txt"))
       (define p1-sentinel (build-path dir "host-phase1-ran.txt"))
       (define host-source
         (format
          (string-append
           "#lang racket/base\n"
           "(require (for-syntax racket/base racket/file) racket/file)\n"
           "(begin-for-syntax\n"
           "  (display-to-file \"p1\" ~s #:exists 'replace))\n"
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
       (display-to-file app-source (build-path dir "app.rkt") #:exists 'truncate)
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"refusing to load host module" (exn-message e))
               (regexp-match? #rx"for-syntax" (exn-message e))))
        (λ () (compile-exp-two-file-wasm (build-path dir "app.rkt"))))
       ;; Neither phase-0 nor phase-1 code of host.rkt may have executed.
       (check-false (file-exists? p0-sentinel))
       (check-false (file-exists? p1-sentinel)))))

  (test-case "AST walker regression: cross-file i32 calls inside match+, for/fold, and for/vector"
    (define lib-source
      #<<LIB
#lang pre-racket/base
(provide inc)
(: inc (-> i32 i32))
(define (inc x) (i32+ x 1))
LIB
      )
    ;; 1. match+ with cross-file i32 calls in scrutinee and variant-arm body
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
    (with-temp-files
     (list (cons "lib.rkt" lib-source)
           (cons "app.rkt" match-plus-app))
     (λ (dir)
       (define wasm-mod (compile-exp-two-file-wasm (build-path dir "app.rkt") #:opt? #t))
       (check-equal? (map wasm-export-name (wasm-module-exports wasm-mod)) '("main"))
       (define-values (wasm-bytes out) (assemble-wat-with-wabt (wasm-module->wat wasm-mod)))
       (when wasm-bytes
         (check-false (wasm-has-import-section? wasm-bytes))
         (check-equal? (output-lines out) '("main() => i32:42")))))

    ;; 2. for/fold with cross-file i32 calls in accumulator init and body (plus 1-arg in-range)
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
    (with-temp-files
     (list (cons "lib.rkt" lib-source)
           (cons "app.rkt" for-fold-app))
     (λ (dir)
       (define wasm-mod (compile-exp-two-file-wasm (build-path dir "app.rkt") #:opt? #t))
       (check-equal? (map wasm-export-name (wasm-module-exports wasm-mod)) '("main"))
       (define-values (wasm-bytes out) (assemble-wat-with-wabt (wasm-module->wat wasm-mod)))
       (when wasm-bytes
         (check-false (wasm-has-import-section? wasm-bytes))
         (check-equal? (output-lines out) '("main() => i32:42")))))

    ;; 3. for/vector with cross-file i32 call in body (plus 1-arg in-range)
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
    (with-temp-files
     (list (cons "lib.rkt" lib-source)
           (cons "app.rkt" for-vec-app))
     (λ (dir)
       (define wasm-mod (compile-exp-two-file-wasm (build-path dir "app.rkt") #:opt? #t))
       (check-equal? (map wasm-export-name (wasm-module-exports wasm-mod)) '("main"))
       (define-values (wasm-bytes out) (assemble-wat-with-wabt (wasm-module->wat wasm-mod)))
       (when wasm-bytes
         (check-false (wasm-has-import-section? wasm-bytes))
         (check-equal? (output-lines out) '("main() => i32:42"))))))

  (test-case "Scope guards: transitive graphs, self-cycles, and non-i32 library exports are rejected"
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
    (define app-source
      #<<APP
#lang pre-racket/base
(require "mid.rkt")
(: main (-> i32))
(define (main) (inc 41))
APP
      )
    (with-temp-files
     (list (cons "leaf.rkt" leaf-source)
           (cons "mid.rkt" mid-source)
           (cons "app.rkt" app-source))
     (λ (dir)
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"transitive phase-0 imports are out of scope"
                              (exn-message e))))
        (λ () (compile-exp-two-file-wasm (build-path dir "app.rkt"))))))

    (define cycle-source
      #<<CYCLE
#lang pre-racket/base
(require "self.rkt")
(: main (-> i32))
(define (main) 42)
CYCLE
      )
    (with-temp-files
     (list (cons "self.rkt" cycle-source))
     (λ (dir)
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"self-import cycle is out of scope" (exn-message e))))
        (λ () (compile-exp-two-file-wasm (build-path dir "self.rkt"))))))

    (define box-lib-source
      #<<BOXLIB
#lang pre-racket/base
(provide unbox-i32)
(: unbox-i32 (-> (Box i32) i32))
(define (unbox-i32 b)
  (let*-values ([(eb v) (take b)])
    (debox eb)
    v))
BOXLIB
      )
    (define box-app-source
      #<<BOXAPP
#lang pre-racket/base
(require "box-lib.rkt")
(: main (-> i32))
(define (main) (unbox-i32 (put (ebox) 42)))
BOXAPP
      )
    (with-temp-files
     (list (cons "box-lib.rkt" box-lib-source)
           (cons "app.rkt" box-app-source))
     (λ (dir)
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"monomorphic i32 exports from library" (exn-message e))))
        (λ () (compile-exp-two-file-wasm (build-path dir "app.rkt"))))))

    ;; Entry nominal/struct declaration is rejected symmetrically (cannot be shadowed by scalar import).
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
    (with-temp-files
     (list (cons "wrap-lib.rkt" wrap-lib-source)
           (cons "app.rkt" entry-nom-app))
     (λ (dir)
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"entry nominal/struct declarations are out of scope"
                              (exn-message e))))
        (λ () (compile-exp-two-file-wasm (build-path dir "app.rkt")))))))

  (test-case "Explicit imported checking: type mismatch on imported call reports entry source location"
    (define lib-source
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
    (with-temp-files
     (list (cons "lib.rkt" lib-source)
           (cons "app.rkt" bad-call-app))
     (λ (dir)
       (define app-path (build-path dir "app.rkt"))
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (pair? (exn:fail:syntax-exprs e))
               (let ([stx (car (exn:fail:syntax-exprs e))])
                 (and (equal? (syntax-source stx) app-path)
                      (equal? (syntax-line stx) 5)))))
        (λ () (compile-exp-two-file-wasm app-path)))))

  (test-case "Type-alias / imported-function collision: public imports reject plain & parameterized entry aliases; private lib names do not; single-file still rejects"
    (define step-lib-source
      #<<LIB
#lang pre-racket/base
(provide step)
(: step (-> i32 i32))
(define (step x) (i32+ x 1))
LIB
      )
    ;; 1. Plain entry type alias colliding with public import `step` is rejected at alias name srcloc.
    (define plain-alias-app
      #<<APP
#lang pre-racket/base
(require "lib.rkt")
(define-type step i32)
(: main (-> step))
(define (main) (step 41))
APP
      )
    (with-temp-files
     (list (cons "lib.rkt" step-lib-source)
           (cons "app.rkt" plain-alias-app))
     (λ (dir)
       (define app-path (build-path dir "app.rkt"))
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"type alias step conflicts with imported function" (exn-message e))
               (pair? (exn:fail:syntax-exprs e))
               (let ([stx (car (exn:fail:syntax-exprs e))])
                 (and (equal? (syntax-source stx) app-path)
                      (equal? (syntax-line stx) 3)
                      (equal? (syntax-column stx) 13)))))
        (λ () (compile-exp-two-file-wasm app-path)))))

    ;; 2. Parameterized entry type alias colliding with public import `step` is rejected at alias name srcloc.
    (define param-alias-app
      #<<APP
#lang pre-racket/base
(require "lib.rkt")
(define-type (step a) a)
(: main (-> (step i32)))
(define (main) (step 41))
APP
      )
    (with-temp-files
     (list (cons "lib.rkt" step-lib-source)
           (cons "app.rkt" param-alias-app))
     (λ (dir)
       (define app-path (build-path dir "app.rkt"))
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"type alias step conflicts with imported function" (exn-message e))
               (pair? (exn:fail:syntax-exprs e))
               (let ([stx (car (exn:fail:syntax-exprs e))])
                 (and (equal? (syntax-source stx) app-path)
                      (equal? (syntax-line stx) 3)
                      (equal? (syntax-column stx) 14)))))
        (λ () (compile-exp-two-file-wasm app-path)))))

    ;; 3. Control: library provides `run` and keeps `step` private -> entry `(define-type step i32)`
    ;; succeeds, returns 42, zero Wasm imports, only `main` exported.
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
    (with-temp-files
     (list (cons "lib.rkt" private-step-lib)
           (cons "app.rkt" private-step-app))
     (λ (dir)
       (define app-path (build-path dir "app.rkt"))
       (for ([opt? (in-list '(#f #t))])
         (define wasm-mod (compile-exp-two-file-wasm app-path #:opt? opt?))
         (check-equal? (map wasm-export-name (wasm-module-exports wasm-mod)) '("main"))
         (define-values (wasm-bytes out) (assemble-wat-with-wabt (wasm-module->wat wasm-mod)))
         (when wasm-bytes
           (check-false (wasm-has-import-section? wasm-bytes))
           (check-equal? (output-lines out) '("main() => i32:42"))))))

    ;; 4. Single-file control: existing function/type-alias collision rule still rejects.
    (define single-collision-source
      #<<SINGLE
#lang pre-racket/base
(define-type step i32)
(: step (-> i32 i32))
(define (step x) (i32+ x 1))
(: main (-> step))
(define (main) (step 41))
SINGLE
      )
    (with-temp-files
     (list (cons "single.rkt" single-collision-source))
     (λ (dir)
       (check-exn
        (λ (e)
          (and (exn:fail:syntax? e)
               (regexp-match? #rx"function name conflicts with a type alias" (exn-message e))))
        (λ () (compile-exp-two-file-wasm (build-path dir "single.rkt"))))))))
