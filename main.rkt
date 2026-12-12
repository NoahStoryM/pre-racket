#lang racket/base

(require racket/runtime-path
         syntax/strip-context
         (only-in syntax/parse)
         "private/ast.rkt"
         "private/check.rkt"
         "private/link-core.rkt"
         "private/lower.rkt"
         "private/structs.rkt"
         "private/wasm-opt.rkt"
         "private/wat.rkt"
         (only-in "private/language.rkt")
         (only-in (submod "private/language.rkt" expand-lang))
         (only-in (submod "private/language.rkt" expand-kernel-lang))
         (only-in (submod "private/language.rkt" expand-base-lang))
         (only-in (submod "private/language.rkt" expand-with-imports-lang))
         (only-in (submod "private/language.rkt" expand-kernel-with-imports-lang))
         (only-in (submod "private/language.rkt" expand-base-with-imports-lang))
         (only-in "kernel.rkt")
         (only-in "base.rkt")
         (only-in "private/wasm-ir.rkt"))

(provide compile-pre-racket compile-pre-racket-wasm compile-pre-racket-checked)

(define-runtime-path language-path "private/language.rkt")
(define-runtime-path kernel-path "kernel.rkt")
(define-runtime-path base-path "base.rkt")
(define-runtime-path wasm-ir-path "private/wasm-ir.rkt")
(define-runtime-path wasm-opt-path "private/wasm-opt.rkt")

(define base-namespace (current-namespace))

(define compile-namespace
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

(define (tier-lang tier)
  (case tier
    [(kernel) `(file ,(path->string kernel-path))]
    [(base) `(file ,(path->string base-path))]
    [(main) `(file ,(path->string language-path))]
    [else (raise-argument-error 'pre-racket "(or/c 'kernel 'base 'main)" tier)]))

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
    [else (raise-argument-error 'pre-racket "(or/c 'kernel 'base 'main)" tier)]))

(define (eval-pre-racket-module forms [lang (tier-lang 'main)])
  (define mod-name (gensym 'pre-racket-program))
  (define stripped (map strip-context forms))
  (eval (datum->syntax #f (list* #'module mod-name lang stripped)))
  mod-name)

(define (expand-forms-in-dir forms tier source-dir #:imported-names [imported-names '()])
  (parameterize ([current-namespace compile-namespace]
                 [current-load-relative-directory source-dir])
    (define mod-name (gensym 'pre-racket-program))
    (define stripped (map strip-context forms))
    (define body-stx
      (if (null? imported-names)
          stripped
          (cons (datum->syntax #f imported-names) stripped)))
    (define lang (tier-expand-lang tier #:with-imports? (not (null? imported-names))))
    (eval (datum->syntax #f (list* #'module mod-name lang body-stx)))
    (dynamic-require `',mod-name 'expanded-forms)))

(define (resolve-load-dir forms)
  (or (source-dir-from-syntax forms) (current-load-relative-directory)))

;; Expand, parse, check, and (when a phase-0 relative import is present) link
;; PreRacket source forms in a single macro-expansion pass without invoking Wasm
;; lowering or WAT serialization. Returns `(values checked allowed-exports-or-#f)`.
(define (compile-pre-racket-checked+exports forms #:tier [tier 'main])
  (define load-dir (resolve-load-dir forms))
  (define-values (phase0-reqs entry-provided-ids entry-body-forms)
    (partition-module-forms forms tier 'entry #:who 'pre-racket))
  (cond
    [(null? phase0-reqs)
     (define expanded (expand-forms-in-dir entry-body-forms tier load-dir))
     (define parsed (parse-module expanded #:tier tier))
     (define allowed-exports
       (if (null? entry-provided-ids)
           #f
           (validate-entry-exports (program-definitions parsed) entry-provided-ids #:who 'pre-racket)))
     (values (check-module parsed #:tier tier) allowed-exports)]
    [else
     (define req-stx (car phase0-reqs))
     (define entry-path (or (source-path-from-syntax req-stx) (source-path-from-syntax forms)))
     (define entry-dir (or load-dir (current-directory)))
     (define-values (lib-path lib-defs lib-provided-records imported-names)
       (prepare-library-imports req-stx entry-path entry-dir
                                expand-forms-in-dir
                                #:who 'pre-racket))
     (define entry-expanded
       (expand-forms-in-dir entry-body-forms tier entry-dir
                            #:imported-names imported-names))
     (for ([f (in-list entry-expanded)] #:when (nominal-declaration? f))
       (raise-syntax-error
        'pre-racket
        "entry nominal/struct declarations are out of scope in the two-file monomorphic i32 slice"
        f))
     (define entry-prog
       (parse-module entry-expanded #:tier tier #:imported-names imported-names))
     (link-entry-with-library entry-prog tier entry-provided-ids
                              lib-path lib-defs lib-provided-records imported-names
                              #:who 'pre-racket)]))

;; Compile a list of PreRacket source forms represented by syntax objects through
;; the same hygienic macro expander and compiler pipeline as #lang pre-racket.
(define (compile-pre-racket forms #:tier [tier 'main] #:opt? [opt? (current-wasm-opt?)])
  (if opt?
      (parameterize ([current-namespace compile-namespace]
                     [current-load-relative-directory (resolve-load-dir forms)])
        (define mod-name (eval-pre-racket-module forms (tier-lang tier)))
        (dynamic-require `',mod-name 'wat))
      (wasm-module->wat (compile-pre-racket-wasm forms #:tier tier #:opt? #f))))

;; Lower a list of PreRacket source forms through the same #lang pre-racket front-end
;; pipeline and return the structured wasm-module IR directly.
(define (compile-pre-racket-wasm forms #:tier [tier 'main] #:opt? [opt? (current-wasm-opt?)])
  (if opt?
      (parameterize ([current-namespace compile-namespace]
                     [current-load-relative-directory (resolve-load-dir forms)])
        (define mod-name (eval-pre-racket-module forms (tier-lang tier)))
        (dynamic-require `(submod ',mod-name pre-racket-wasm) 'wasm))
      (let-values ([(checked allowed-exports) (compile-pre-racket-checked+exports forms #:tier tier)])
        (if allowed-exports
            (lower-linked-wasm checked allowed-exports #:opt? #f)
            (lower-to-wasm checked #:opt? #f)))))

;; Expand, parse, and check a list of PreRacket source forms through the exact same
;; #lang pre-racket front-end pipeline without invoking Wasm lowering or WAT serialization.
(define (compile-pre-racket-checked forms #:tier [tier 'main])
  (define-values (checked _allowed-exports)
    (compile-pre-racket-checked+exports forms #:tier tier))
  checked)
