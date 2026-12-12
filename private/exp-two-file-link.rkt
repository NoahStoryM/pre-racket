#lang racket/base

;; Isolated, experimental vertical prototype for whole-program linking of two
;; relative PreRacket source files (entry -> one library) into a single
;; self-contained Wasm module with zero runtime imports.
;; Delegates core linking mechanics to `private/link-core.rkt`.

(require racket/path
         racket/runtime-path
         syntax/strip-context
         (only-in syntax/parse)
         "ast.rkt"
         "check.rkt"
         "link-core.rkt"
         "structs.rkt"
         "wasm-opt.rkt"
         "wat.rkt"
         (only-in "language.rkt")
         (only-in (submod "language.rkt" expand-lang))
         (only-in (submod "language.rkt" expand-kernel-lang))
         (only-in (submod "language.rkt" expand-base-lang))
         (only-in (submod "language.rkt" expand-with-imports-lang))
         (only-in (submod "language.rkt" expand-kernel-with-imports-lang))
         (only-in (submod "language.rkt" expand-base-with-imports-lang))
         (only-in "../kernel.rkt")
         (only-in "../base.rkt"))

(provide (struct-out imported-binding)
         compile-exp-two-file-checked
         compile-exp-two-file-wasm
         compile-exp-two-file-wat)

(define-runtime-path language-path "language.rkt")
(define-runtime-path kernel-path "../kernel.rkt")
(define-runtime-path base-path "../base.rkt")
(define-runtime-path wasm-ir-path "wasm-ir.rkt")
(define-runtime-path wasm-opt-path "wasm-opt.rkt")

(define base-namespace (current-namespace))

(define expand-namespace
  (let ([ns (make-base-empty-namespace)])
    (namespace-attach-module base-namespace 'racket/base ns)
    (namespace-attach-module base-namespace 'syntax/parse ns)
    (namespace-attach-module base-namespace wasm-ir-path ns)
    (namespace-attach-module base-namespace wasm-opt-path ns)
    (namespace-attach-module base-namespace language-path ns)
    (namespace-attach-module base-namespace `(submod ,language-path expand-lang) ns)
    (namespace-attach-module base-namespace `(submod ,language-path expand-kernel-lang) ns)
    (namespace-attach-module base-namespace `(submod ,language-path expand-base-lang) ns)
    (namespace-attach-module base-namespace `(submod ,language-path expand-with-imports-lang) ns)
    (namespace-attach-module base-namespace `(submod ,language-path expand-kernel-with-imports-lang) ns)
    (namespace-attach-module base-namespace `(submod ,language-path expand-base-with-imports-lang) ns)
    (namespace-attach-module base-namespace kernel-path ns)
    (namespace-attach-module base-namespace base-path ns)
    ns))

(define (tier-expand-lang tier #:with-imports? [with-imports? #f])
  (case tier
    [(kernel)
     `(submod (file ,(path->string language-path))
              ,(if with-imports? 'expand-kernel-with-imports-lang 'expand-kernel-lang))]
    [(base)
     `(submod (file ,(path->string language-path))
              ,(if with-imports? 'expand-base-with-imports-lang 'expand-base-lang))]
    [(main)
     `(submod (file ,(path->string language-path))
              ,(if with-imports? 'expand-with-imports-lang 'expand-lang))]
    [else (raise-argument-error 'compile-exp-two-file "(or/c 'kernel 'base 'main)" tier)]))

(define (expand-pre-racket-forms forms tier source-dir #:imported-names [imported-names '()])
  (parameterize ([current-namespace expand-namespace]
                 [current-load-relative-directory source-dir])
    (define mod-name (gensym 'pre-racket-exp-mod))
    (define stripped (map strip-context forms))
    (define body-stx
      (if (null? imported-names)
          stripped
          (cons (datum->syntax #f imported-names) stripped)))
    (define lang (tier-expand-lang tier #:with-imports? (not (null? imported-names))))
    (eval (datum->syntax #f (list* #'module mod-name lang body-stx)))
    (dynamic-require `',mod-name 'expanded-forms)))

(define (compile-exp-two-file-checked entry-path-in)
  (define entry-path (simplify-path (path->complete-path entry-path-in)))
  (define entry-dir (or (path-only entry-path) (current-directory)))
  (define-values (entry-tier entry-raw-forms)
    (read-pre-racket-source-file entry-path #f #:who 'pre-racket-exp-link))
  (define-values (phase0-reqs entry-provided-ids entry-body-forms)
    (partition-module-forms entry-raw-forms entry-tier 'entry #:who 'pre-racket-exp-link))

  (define (prepare-entry imported-names)
    (define entry-expanded
      (expand-pre-racket-forms entry-body-forms entry-tier entry-dir
                               #:imported-names imported-names))
    (for ([f (in-list entry-expanded)] #:when (nominal-declaration? f))
      (raise-syntax-error
       'pre-racket-exp-link
       "entry nominal/struct declarations are out of scope in the experimental monomorphic i32 prototype"
       f))
    (parse-module entry-expanded #:tier entry-tier #:imported-names imported-names))

  (cond
    [(null? phase0-reqs)
     (define entry-prog (prepare-entry '()))
     (define entry-export-name-set
       (validate-entry-exports (program-definitions entry-prog)
                               entry-provided-ids
                               #:who 'pre-racket-exp-link))
     (values (check-module entry-prog #:tier entry-tier) entry-export-name-set)]
    [else
     (define-values (lib-path lib-defs lib-provided-records imported-names)
       (prepare-library-imports (car phase0-reqs) entry-path entry-dir
                                expand-pre-racket-forms
                                #:who 'pre-racket-exp-link))
     (define entry-prog (prepare-entry imported-names))
     (link-entry-with-library entry-prog entry-tier entry-provided-ids
                              lib-path lib-defs lib-provided-records imported-names
                              #:who 'pre-racket-exp-link)]))

(define (compile-exp-two-file-wasm entry-path #:opt? [opt? (current-wasm-opt?)])
  (define-values (checked allowed-exports) (compile-exp-two-file-checked entry-path))
  (lower-linked-wasm checked allowed-exports #:opt? opt?))

(define (compile-exp-two-file-wat entry-path #:opt? [opt? (current-wasm-opt?)])
  (wasm-module->wat (compile-exp-two-file-wasm entry-path #:opt? opt?)))
