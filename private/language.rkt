#lang racket/base

(module prelude-lang racket/base
  (require (for-syntax racket/base "expand.rkt"))
  (provide #%module-begin define-syntax provide
           (for-syntax (all-from-out racket/base)
                       pre-racket-rule
                       pre-racket-literal)))

;; Define prelude macros in a module with NO phase-0 racket/base bindings so that
;; core-form identifiers emitted by prelude templates (if, begin, let-values, values,
;; list, ...) carry no host Racket runtime binding.
(module prelude (submod ".." prelude-lang)
  (define-syntax else (pre-racket-literal 'else))

  (define-syntax let
    (pre-racket-rule
     (syntax-rules (:)
       [(_ ([id rhs]) body1 body ...)
        (let-values ([(id) rhs]) (begin body1 body ...))]
       [(_ ([id : ty rhs]) body1 body ...)
        (let-values ([(id) (ann rhs ty)]) (begin body1 body ...))]
       [(_ name #:forall (n-spec ...) : ret-type (bind-spec ...) body1 body ...)
        (named-let name (n-spec ...) (bind-spec ...) : ret-type body1 body ...)]
       [(_ name : ret-type (bind-spec ...) body1 body ...)
        (named-let name () (bind-spec ...) : ret-type body1 body ...)])))

  (define-syntax let*
    (pre-racket-rule
     (syntax-rules (:)
       [(_ () body1 body ...)
        (begin body1 body ...)]
       [(_ ([id : ty rhs] rest ...) body1 body ...)
        (let-values ([(id) (ann rhs ty)])
          (let* (rest ...) body1 body ...))]
       [(_ ([id rhs] rest ...) body1 body ...)
        (let-values ([(id) rhs])
          (let* (rest ...) body1 body ...))])))

  (define-syntax let*-values
    (pre-racket-rule
     (syntax-rules (:)
       [(_ () body1 body ...)
        (begin body1 body ...)]
       [(_ ([formal : ty rhs] rest ...) body1 body ...)
        (let-values ([formal (ann rhs ty)])
          (let*-values (rest ...) body1 body ...))]
       [(_ ([formal rhs] rest ...) body1 body ...)
        (let-values ([formal rhs])
          (let*-values (rest ...) body1 body ...))])))

  (define-syntax absurd
    (pre-racket-rule
     (syntax-rules ()
       [(_ e) (match e)])))

  (define-syntax tag
    (pre-racket-rule
     (syntax-rules ()
       [(_ n) (variant n (list))])))

  (define-syntax match/values
    (pre-racket-rule
     (syntax-rules ()
       [(_ expr [pat-spec body1 body ...] ...)
        (let-values ([tmp expr])
          (match tmp [(list . pat-spec) body1 body ...] ...))])))

  (define-syntax match*
    (pre-racket-rule
     (syntax-rules ()
       [(_ (e ...) clause ...)
        (match/values (values e ...) clause ...)])))

  ;; Private declaration transformer, not an expression rule. Keep the
  ;; generated match* at the declaration's location, not this template's.
  (define-syntax (define/match stx)
    (syntax-case stx ()
      [(_ (name param ...) clause ...)
       (identifier? #'name)
       (begin
         (for ([p (in-list (syntax->list #'(param ...)))])
           (unless (identifier? p)
             (raise-syntax-error 'pre-racket "define/match parameters must be plain identifiers" p)))
         (with-syntax ([body (syntax/loc stx (match* (param ...) clause ...))])
           (syntax/loc stx (define (name param ...) body))))]
      [_ (raise-syntax-error 'pre-racket "expected (define/match (name arg ...) clause ...+)" stx)]))

  (define-syntax match-let*
    (pre-racket-rule
     (syntax-rules ()
       [(_ () body1 body ...)
        (begin body1 body ...)]
       [(_ ([pat rhs] rest ...) body1 body ...)
        (match rhs
          [pat (match-let* (rest ...) body1 body ...)])])))

  (define-syntax match-let*-values
    (pre-racket-rule
     (syntax-rules ()
       [(_ () body1 body ...)
        (begin body1 body ...)]
       [(_ ([pat-spec rhs] rest ...) body1 body ...)
        (match/values rhs
          [pat-spec (match-let*-values (rest ...) body1 body ...)])])))

  (define-syntax cond
    (pre-racket-rule
     (syntax-rules (else)
       [(_ [else body1 body ...])
        (begin body1 body ...)]
       [(_ [test body1 body ...] rest ...)
        (if test (begin body1 body ...) (cond rest ...))])))

  (define-syntax and
    (pre-racket-rule
     (syntax-rules ()
       [(_) #t]
       [(_ e) (ann e Boolean)]
       [(_ e1 e2 ...) (if e1 (and e2 ...) #f)])))

  (define-syntax or
    (pre-racket-rule
     (syntax-rules ()
       [(_) #f]
       [(_ e) (ann e Boolean)]
       [(_ e1 e2 ...) (if e1 #t (or e2 ...))])))

  (provide define/match let let* let*-values absurd tag match* match/values
           match-let* match-let*-values cond else and or))

(require (only-in racket/base
                  [begin rkt:begin]
                  [require rkt:require]
                  [for-syntax rkt:for-syntax]
                  [file rkt:file])
         (rename-in (submod "." prelude) [define/match surface:define/match])
         "wasm-ir.rkt"
         (for-syntax racket/base
                     compiler/cm-accomplice
                     racket/match
                     racket/path
                     syntax/parse
                     syntax/strip-context
                     "ast.rkt"
                     "check.rkt"
                     "expand.rkt"
                     "link-core.rkt"
                     "lower.rkt"
                     "types.rkt"
                     "wasm-ir.rkt"
                     "wasm-opt.rkt"
                     "wat.rkt"))

(provide (rename-out [pre-racket-module-begin #%module-begin])
         kernel-module-begin
         base-module-begin
         let let* let*-values absurd tag match* match/values match-let* match-let*-values cond else and or
         (for-syntax (all-from-out racket/base)
                     (all-from-out syntax/parse)))

(define-for-syntax (wasm-module->expr mod)
  (match-define (wasm-module memory globals functions exports) mod)
  #`(wasm-module
     #,(if memory
           (let ()
             (match-define (wasm-memory min-pages max-pages) memory)
             #`(wasm-memory '#,min-pages '#,max-pages))
           #'#f)
     (list #,@(for/list ([g (in-list globals)])
                (match-define (wasm-global id mutable? type init) g)
                #`(wasm-global '#,id '#,mutable? '#,type '#,init)))
     (list #,@(for/list ([f (in-list functions)])
                (match-define (wasm-func id params results locals body) f)
                #`(wasm-func '#,id '#,params '#,results '#,locals '#,body)))
     (list #,@(for/list ([e (in-list exports)])
                (match-define (wasm-export name kind id) e)
                #`(wasm-export '#,name '#,kind '#,id)))))

(define-for-syntax self-language-path
  (resolved-module-path-name
   (module-path-index-resolve
    (variable-reference->module-path-index (#%variable-reference)))))

(define-for-syntax (expand-library-forms forms tier lib-dir)
  (define submod-name
    (case tier
      [(kernel) 'expand-kernel-lang]
      [(base) 'expand-base-lang]
      [(main) 'expand-lang]))
  (define lang-spec `(submod (file ,(path->string self-language-path)) ,submod-name))
  (define dependencies (make-hash))
  (define expanded
    (parameterize ([current-namespace (make-base-namespace)]
                   [current-load-relative-directory lib-dir]
                   [current-module-declare-name #f]
                   [current-module-declare-source #f])
      ;; Visit only our fixed expansion language with Racket's normal loader.
      ;; Otherwise the helper hook recompiles the compiler itself from source.
      ;; Keep the namespace fresh and all user forms inside the hook: even an
      ;; installed package can supply a mutable for-syntax dependency.
      (dynamic-require lang-spec (void))
      (call-with-source-module-loads
       (lambda ()
         (define mod-name (gensym 'pre-racket-lib-mod))
         (define stripped (map strip-context forms))
         (eval (datum->syntax #f (list* #'module mod-name lang-spec stripped)))
         (dynamic-require `',mod-name 'expanded-forms))
       (lambda (path) (hash-set! dependencies path #t)))))
  (values expanded (hash-keys dependencies)))

(define-for-syntax (parse-provide-ids forms)
  (define provided-ids '())
  (define seen-provided '())
  (define rest-forms '())
  (for ([f (in-list forms)])
    (syntax-parse f
      #:datum-literals (provide)
      [(provide id ...)
       (define ids (syntax->list #'(id ...)))
       (when (null? ids)
         (raise-syntax-error 'pre-racket "provide requires at least one identifier" f))
       (for ([id (in-list ids)])
         (unless (identifier? id)
           (raise-syntax-error 'pre-racket "provide expects bare function identifiers" id))
         (when (ormap (λ (prev) (bound-identifier=? prev id)) seen-provided)
           (raise-syntax-error 'pre-racket
                               (format "duplicate provide identifier: ~a" (syntax-e id))
                               id))
         (set! seen-provided (cons id seen-provided))
         (set! provided-ids (cons id provided-ids)))]
      [_ (set! rest-forms (cons f rest-forms))]))
  (values (reverse provided-ids) (reverse rest-forms)))

(define-for-syntax (parse-pre-racket-module-forms stx [tier 'main])
  (cond
    [(eq? tier 'kernel)
     (syntax-parse stx
       [(_ form ...)
        (define raw-forms (syntax->list #'(form ...)))
        (for ([f (in-list raw-forms)])
          (syntax-parse f
            #:datum-literals (require define-syntax define-syntax-rule syntax-rules)
            [(require . _)
             (raise-syntax-error 'pre-racket
                                 "require is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                                 f)]
            [(define-syntax . _)
             (raise-syntax-error 'pre-racket
                                 "define-syntax is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                                 f)]
            [(define-syntax-rule . _)
             (raise-syntax-error 'pre-racket
                                 "define-syntax-rule is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                                 f)]
            [(syntax-rules . _)
             (raise-syntax-error 'pre-racket
                                 "syntax-rules is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                                 f)]
            [_ (void)]))
        (define-values (provided-ids forms) (parse-provide-ids raw-forms))
        (values '() '() provided-ids '() forms)])]
    [else
     (define-syntax-class phase1-mod-path
       #:description "phase-1 module path (string, module path identifier, or (file path))"
       #:datum-literals (file)
       (pattern p:str #:with spec #'p)
       (pattern p:id #:with spec #'p)
       (pattern (file p:str)
         #:with spec (datum->syntax #'p (list #'rkt:file #'p) this-syntax this-syntax)))
     (define-syntax-class phase1-require-clause
       #:description "phase-1 compile-time import clause (for-syntax module-path ...+)"
       #:datum-literals (for-syntax)
       (pattern (for-syntax mod:phase1-mod-path ...+)
         #:with (spec ...) #'(mod.spec ...)))
     (define-syntax-class macro-def
       #:description "top-level macro definition"
       #:datum-literals (define-syntax define-syntax-rule)
       (pattern (define-syntax name:id transformer:expr)
         #:with rhs #'transformer)
       (pattern (define-syntax (name:id stx-arg:id) body:expr ...+)
         #:with rhs #'(lambda (stx-arg) body ...))
       (pattern (define-syntax-rule (name:id . pat) template)
         #:with rhs #'(syntax-rules () [(_ . pat) template])))
     (syntax-parse stx
       [(_ form ...)
        (define req-specs '())
        (define phase0-reqs '())
        (define macros '())
        (define raw-body '())
        (for ([f (in-list (syntax->list #'(form ...)))])
          (syntax-parse f
            #:datum-literals (require define-syntax define-syntax-rule)
            [(require clause ...)
             (define clauses (syntax->list #'(clause ...)))
             (when (null? clauses)
               (raise-syntax-error 'pre-racket "empty require form" f))
             (for ([c (in-list clauses)])
               (syntax-parse c
                 [c*:phase1-require-clause
                  (for ([sp (in-list (syntax->list #'(c*.spec ...)))])
                    (set! req-specs (cons sp req-specs)))]
                 [p:str
                  (define p-str (syntax-e #'p))
                  (when (or (string=? p-str "") (not (relative-path? (string->path p-str))))
                    (raise-syntax-error 'pre-racket
                                        "phase-0 require only accepts a relative file path string"
                                        c))
                  (set! phase0-reqs (cons #'p phase0-reqs))]
                 [_
                  (raise-syntax-error
                   'pre-racket
                   "require in PreRacket only supports phase-1 compile-time imports via (require (for-syntax module-path ...+)) or a relative PreRacket file path string"
                   c)]))]
            [m:macro-def
             (when (reserved-name? (syntax-e #'m.name))
               (raise-syntax-error 'pre-racket
                                   (format "reserved macro name: ~a" (syntax-e #'m.name))
                                   #'m.name))
             (set! macros (cons (cons #'m.name #'m.rhs) macros))]
            [(define-syntax . _)
             (raise-syntax-error 'pre-racket
                                 "expected (define-syntax name transformer-expr) or (define-syntax (name stx) body ...+)"
                                 f)]
            [(define-syntax-rule . _)
             (raise-syntax-error 'pre-racket
                                 "expected (define-syntax-rule (name pattern ...) template)"
                                 f)]
            [_ (set! raw-body (cons f raw-body))]))
        (define ordered-phase0 (reverse phase0-reqs))
        (when (> (length ordered-phase0) 1)
          (raise-syntax-error 'pre-racket
                              "PreRacket currently supports at most one phase-0 PreRacket import"
                              (cadr ordered-phase0)))
        (define-values (provided-ids body-forms) (parse-provide-ids (reverse raw-body)))
        (values (reverse req-specs)
                ordered-phase0
                provided-ids
                (reverse macros)
                body-forms)])]))

(define-for-syntax declaration-transformers
  (hasheq 'define/match #'surface:define/match))

;; One closed declaration step before collecting names. The source head
;; selects a private binding, never a user-supplied transformer.
(define-for-syntax (expand-module forms #:tier tier #:imported-names [imports '()])
  (define declarations
    (for/list ([form (in-list forms)])
      (syntax-parse form
        [(head:id . _)
         #:do [(define id (hash-ref declaration-transformers (syntax-e #'head) #f))]
         #:when id
         (when (eq? tier 'kernel)
           (raise-syntax-error 'pre-racket
                               (format "~a is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                                       (syntax-e #'head))
                               form))
         (syntax-local-apply-transformer (syntax-local-value id) id 'module #f form)]
        [_ form])))
  (expand-core-module declarations #:tier tier #:imported-names imports))

(define-syntax (pre-racket-compile-module stx)
  (syntax-parse stx
    [(_ tier:id wat-id (phase0-req ...) (prov-id ...) form ...)
     (define tier-sym (syntax-e #'tier))
     (define phase0-reqs (syntax->list #'(phase0-req ...)))
     (define prov-ids (syntax->list #'(prov-id ...)))
     (define lib-for-syntax-paths '())
     (define lowered
       (cond
         [(and (null? phase0-reqs) (null? prov-ids))
          (define expanded (expand-module (syntax->list #'(form ...)) #:tier tier-sym))
          (define parsed (parse-module expanded #:tier tier-sym))
          (define checked (check-module parsed #:tier tier-sym))
          (lower-to-wasm checked)]
         [(null? phase0-reqs)
          (define expanded (expand-module (syntax->list #'(form ...)) #:tier tier-sym))
          (define parsed (parse-module expanded #:tier tier-sym))
          (define checked (check-module parsed #:tier tier-sym))
          (define allowed-exports
            (validate-entry-exports (program-definitions parsed) prov-ids #:who 'pre-racket))
          (lower-linked-wasm checked allowed-exports)]
         [else
          (define req-stx (car phase0-reqs))
          (define entry-path (source-path-from-syntax req-stx))
          (define entry-dir
            (or (source-dir-from-syntax req-stx)
                (current-load-relative-directory)
                (current-directory)))
          (define (expand-lib-and-record-deps lib-forms lib-tier lib-dir)
            (define-values (expanded dep-paths)
              (expand-library-forms lib-forms lib-tier lib-dir))
            (set! lib-for-syntax-paths dep-paths)
            expanded)
          (define-values (lib-path lib-defs lib-provided-records imported-names)
            (prepare-library-imports req-stx entry-path entry-dir
                                     expand-lib-and-record-deps
                                     #:who 'pre-racket))
          (define entry-expanded
            (expand-module (syntax->list #'(form ...))
                           #:tier tier-sym
                           #:imported-names imported-names))
          (define-values (merged-checked entry-export-name-set)
            (link-expanded-entry-with-library entry-expanded tier-sym prov-ids
                                     lib-path lib-defs lib-provided-records imported-names
                                     #:who 'pre-racket))
          (lower-linked-wasm merged-checked entry-export-name-set)]))
     (define wat-str (wasm-module->wat lowered))
     (for ([p (in-list lib-for-syntax-paths)])
       (register-external-file p))
     #`(rkt:begin
         (define result '#,wat-str)
         (provide (rename-out [result wat-id]))
         (module+ pre-racket-wasm
           (define wasm #,(wasm-module->expr lowered))
           (provide wasm))
         (module+ main (display result)))]))

(define-syntax (pre-racket-expand-only-module stx)
  (syntax-parse stx
    [(_ tier:id (imp:id ...) form ...)
     (define tier-sym (syntax-e #'tier))
     (define imported-names (map syntax-e (syntax->list #'(imp ...))))
     (define expanded
       (expand-module (syntax->list #'(form ...))
                      #:tier tier-sym
                      #:imported-names imported-names))
     #`(rkt:begin
         (define expanded-forms (list #,@(for/list ([f (in-list expanded)])
                                           #`(quote-syntax #,f))))
         (provide expanded-forms))]))

(define-for-syntax (emit-tier-module-begin stx tier make-tail)
  (define-values (req-specs phase0-reqs provided-ids macros forms)
    (parse-pre-racket-module-forms stx tier))
  (with-syntax ([(req-spec ...) req-specs]
                [((macro . rhs) ...) macros]
                [tail (make-tail (datum->syntax stx tier) phase0-reqs provided-ids forms)])
    #'(#%plain-module-begin
       (rkt:require (rkt:for-syntax req-spec)) ...
       (define-syntax macro (make-pre-racket-rule 'macro rhs (quote-syntax macro))) ...
       tail)))

(define-for-syntax (make-tier-module-begin stx tier)
  (emit-tier-module-begin
   stx tier
   (λ (tier-id phase0-reqs provided-ids forms)
     #`(pre-racket-compile-module #,tier-id #,(datum->syntax stx 'wat)
                                  (#,@phase0-reqs) (#,@provided-ids) #,@forms))))

(define-for-syntax (make-tier-expand-module-begin stx tier [imported-ids '()])
  (emit-tier-module-begin
   stx tier
   (λ (tier-id _phase0-reqs _provided-ids forms)
     #`(pre-racket-expand-only-module #,tier-id (#,@imported-ids) #,@forms))))

(define-for-syntax (make-tier-expand-with-imports-module-begin stx tier)
  (syntax-parse stx
    [(mb (imp:id ...) form ...)
     (make-tier-expand-module-begin
      (datum->syntax stx (cons #'mb (syntax->list #'(form ...))) stx stx)
      tier
      (syntax->list #'(imp ...)))]))

(define-syntax (kernel-module-begin stx) (make-tier-module-begin stx 'kernel))
(define-syntax (base-module-begin stx) (make-tier-module-begin stx 'base))
(define-syntax (pre-racket-module-begin stx) (make-tier-module-begin stx 'main))

(define-syntax (kernel-expand-module-begin stx) (make-tier-expand-module-begin stx 'kernel))
(define-syntax (base-expand-module-begin stx) (make-tier-expand-module-begin stx 'base))
(define-syntax (pre-racket-expand-module-begin stx) (make-tier-expand-module-begin stx 'main))

(define-syntax (kernel-expand-with-imports-module-begin stx)
  (make-tier-expand-with-imports-module-begin stx 'kernel))
(define-syntax (base-expand-with-imports-module-begin stx)
  (make-tier-expand-with-imports-module-begin stx 'base))
(define-syntax (pre-racket-expand-with-imports-module-begin stx)
  (make-tier-expand-with-imports-module-begin stx 'main))

;; Front-end-only module languages sharing the exact same prelude macros, phase-1
;; bindings, and define-syntax expansion as #lang pre-racket/kernel, pre-racket/base, and pre-racket.
(module+ expand-kernel-lang
  (provide (rename-out [kernel-expand-module-begin #%module-begin])))

(module+ expand-base-lang
  (require (for-syntax racket/base syntax/parse))
  (provide (rename-out [base-expand-module-begin #%module-begin])
           let let* let*-values absurd tag match* match/values match-let* match-let*-values cond else and or
           (for-syntax (all-from-out racket/base)
                       (all-from-out syntax/parse))))

(module+ expand-lang
  (require (for-syntax racket/base syntax/parse))
  (provide (rename-out [pre-racket-expand-module-begin #%module-begin])
           let let* let*-values absurd tag match* match/values match-let* match-let*-values cond else and or
           (for-syntax (all-from-out racket/base)
                       (all-from-out syntax/parse))))

(module+ expand-kernel-with-imports-lang
  (provide (rename-out [kernel-expand-with-imports-module-begin #%module-begin])))

(module+ expand-base-with-imports-lang
  (require (for-syntax racket/base syntax/parse))
  (provide (rename-out [base-expand-with-imports-module-begin #%module-begin])
           let let* let*-values absurd tag match* match/values match-let* match-let*-values cond else and or
           (for-syntax (all-from-out racket/base)
                       (all-from-out syntax/parse))))

(module+ expand-with-imports-lang
  (require (for-syntax racket/base syntax/parse))
  (provide (rename-out [pre-racket-expand-with-imports-module-begin #%module-begin])
           let let* let*-values absurd tag match* match/values match-let* match-let*-values cond else and or
           (for-syntax (all-from-out racket/base)
                       (all-from-out syntax/parse))))
