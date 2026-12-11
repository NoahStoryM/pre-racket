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

  (provide let let* let*-values absurd tag match* match/values
           match-let* match-let*-values cond else and or))

(require (only-in racket/base
                  [begin rkt:begin]
                  [require rkt:require]
                  [for-syntax rkt:for-syntax]
                  [file rkt:file])
         (submod "." prelude)
         "wasm-ir.rkt"
         (for-syntax racket/base
                     racket/match
                     syntax/parse
                     "ast.rkt"
                     "check.rkt"
                     "expand.rkt"
                     "lower.rkt"
                     "types.rkt"
                     "wasm-ir.rkt"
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

(define-for-syntax (parse-pre-racket-module-forms stx [tier 'main])
  (cond
    [(eq? tier 'kernel)
     (syntax-parse stx
       [(_ form ...)
        (define forms (syntax->list #'(form ...)))
        (for ([f (in-list forms)])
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
        (values '() '() forms)])]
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
     (define-syntax-class phase1-require
       #:description "top-level phase-1 compile-time require"
       #:datum-literals (require)
       (pattern (require clause:phase1-require-clause ...+)
         #:with (spec ...) #'(clause.spec ... ...)))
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
       [(_ (~alt r:phase1-require m:macro-def form) ...)
        (for ([f (in-list (syntax->list #'(form ...)))])
          (syntax-parse f
            #:datum-literals (require define-syntax define-syntax-rule)
            [(require bad-clause ...)
             (define bad-list (syntax->list #'(bad-clause ...)))
             (define site
               (or (for/first ([c (in-list bad-list)]
                               #:unless (syntax-parse c
                                          [c*:phase1-require-clause #t]
                                          [_ #f]))
                     c)
                   f))
             (raise-syntax-error 'pre-racket
                                 "require in PreRacket only supports phase-1 compile-time imports via (require (for-syntax module-path ...+))"
                                 site)]
            [(define-syntax . _)
             (raise-syntax-error 'pre-racket
                                 "expected (define-syntax name transformer-expr) or (define-syntax (name stx) body ...+)"
                                 f)]
            [(define-syntax-rule . _)
             (raise-syntax-error 'pre-racket
                                 "expected (define-syntax-rule (name pattern ...) template)"
                                 f)]
            [_ (void)]))
        (define entries (syntax->list #'((m.name . m.rhs) ...)))
        (for ([entry (in-list entries)])
          (define m (car (syntax-e entry)))
          (when (reserved-name? (syntax-e m))
            (raise-syntax-error 'pre-racket (format "reserved macro name: ~a" (syntax-e m)) m)))
        (values (syntax->list #'(r.spec ... ...))
                entries
                (syntax->list #'(form ...)))])]))

(define-syntax (pre-racket-compile-module stx)
  (syntax-parse stx
    [(_ tier:id wat-id form ...)
     (define tier-sym (syntax-e #'tier))
     (define expanded (expand-module (syntax->list #'(form ...)) #:tier tier-sym))
     (define parsed (parse-module expanded #:tier tier-sym))
     (define checked (check-module parsed #:tier tier-sym))
     (define lowered (lower-to-wasm checked))
     (define wat-str (wasm-module->wat lowered))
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
  (define-values (req-specs macros forms) (parse-pre-racket-module-forms stx tier))
  (with-syntax ([(req-spec ...) req-specs]
                [((macro . rhs) ...) macros]
                [tail (make-tail (datum->syntax stx tier) forms)])
    #'(#%plain-module-begin
       (rkt:require (rkt:for-syntax req-spec)) ...
       (define-syntax macro (make-pre-racket-rule 'macro rhs (quote-syntax macro))) ...
       tail)))

(define-for-syntax (make-tier-module-begin stx tier)
  (emit-tier-module-begin
   stx tier
   (λ (tier-id forms)
     #`(pre-racket-compile-module #,tier-id #,(datum->syntax stx 'wat) #,@forms))))

(define-for-syntax (make-tier-expand-module-begin stx tier [imported-ids '()])
  (emit-tier-module-begin
   stx tier
   (λ (tier-id forms)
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
