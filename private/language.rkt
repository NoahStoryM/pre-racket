#lang racket/base

(require (only-in racket/base [begin rkt:begin])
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
         (for-syntax ... _))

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
            #:datum-literals (define-syntax define-syntax-rule syntax-rules)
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
        (values '() forms)])]
    [else
     (syntax-parse stx
       #:datum-literals (define-syntax define-syntax-rule syntax-rules)
       [(_ (~alt (define-syntax macro:id (syntax-rules . rules))
                 (define-syntax-rule (rule-macro:id . rule-pat) rule-template)
                 form) ...)
        (for ([f (in-list (syntax->list #'(form ...)))])
          (syntax-parse f
            #:datum-literals (define-syntax define-syntax-rule)
            [(define-syntax . _)
             (raise-syntax-error 'pre-racket
                                 "expected (define-syntax name (syntax-rules (literal ...) clause ...))"
                                 f)]
            [(define-syntax-rule . _)
             (raise-syntax-error 'pre-racket
                                 "expected (define-syntax-rule (name pattern ...) template)"
                                 f)]
            [_ (void)]))
        (define rule-entries
          (for/list ([m (in-list (syntax->list #'(rule-macro ...)))]
                     [pat (in-list (syntax->list #'(rule-pat ...)))]
                     [tmpl (in-list (syntax->list #'(rule-template ...)))])
            (define wc (datum->syntax m '_))
            (datum->syntax m (list m '() (list (cons wc pat) tmpl)))))
        (define all-entries (append (syntax->list #'((macro . rules) ...)) rule-entries))
        (for ([entry (in-list all-entries)])
          (define m (car (syntax-e entry)))
          (when (reserved-name? (syntax-e m))
            (raise-syntax-error 'pre-racket (format "reserved macro name: ~a" (syntax-e m)) m)))
        (values all-entries (syntax->list #'(form ...)))])]))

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
    [(_ tier:id form ...)
     (define tier-sym (syntax-e #'tier))
     (define expanded (expand-module (syntax->list #'(form ...)) #:tier tier-sym))
     #`(rkt:begin
         (define expanded-forms (list #,@(for/list ([f (in-list expanded)])
                                           #`(quote-syntax #,f))))
         (provide expanded-forms))]))

(define-for-syntax (make-tier-module-begin stx tier)
  (define-values (macros forms) (parse-pre-racket-module-forms stx tier))
  (with-syntax ([tier-id (datum->syntax stx tier)]
                [wat-id (datum->syntax stx 'wat)]
                [((macro . rules) ...) macros]
                [(form ...) forms])
    #'(#%plain-module-begin
       (define-syntax macro (pre-racket-rule (syntax-rules . rules))) ...
       (pre-racket-compile-module tier-id wat-id form ...))))

(define-for-syntax (make-tier-expand-module-begin stx tier)
  (define-values (macros forms) (parse-pre-racket-module-forms stx tier))
  (with-syntax ([tier-id (datum->syntax stx tier)]
                [((macro . rules) ...) macros]
                [(form ...) forms])
    #'(#%plain-module-begin
       (define-syntax macro (pre-racket-rule (syntax-rules . rules))) ...
       (pre-racket-expand-only-module tier-id form ...))))

(define-syntax (kernel-module-begin stx) (make-tier-module-begin stx 'kernel))
(define-syntax (base-module-begin stx) (make-tier-module-begin stx 'base))
(define-syntax (pre-racket-module-begin stx) (make-tier-module-begin stx 'main))

(define-syntax (kernel-expand-module-begin stx) (make-tier-expand-module-begin stx 'kernel))
(define-syntax (base-expand-module-begin stx) (make-tier-expand-module-begin stx 'base))
(define-syntax (pre-racket-expand-module-begin stx) (make-tier-expand-module-begin stx 'main))

;; Front-end-only module languages sharing the exact same prelude macros and
;; define-syntax/syntax-rules expansion as #lang pre-racket/kernel, pre-racket/base, and pre-racket.
(module+ expand-kernel-lang
  (provide (rename-out [kernel-expand-module-begin #%module-begin])))

(module+ expand-base-lang
  (provide (rename-out [base-expand-module-begin #%module-begin])
           let let* let*-values absurd tag match* match/values match-let* match-let*-values cond else and or
           (for-syntax ... _)))

(module+ expand-lang
  (provide (rename-out [pre-racket-expand-module-begin #%module-begin])
           let let* let*-values absurd tag match* match/values match-let* match-let*-values cond else and or
           (for-syntax ... _)))
