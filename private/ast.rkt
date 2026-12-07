#lang racket/base

(require racket/list
         racket/match
         racket/set
         "types.rkt"
         "structs.rkt")

(provide parse-module
         (struct-out program)
         (struct-out definition)
         (struct-out binding)
         (struct-out variant-arm)
         (struct-out struct-pattern)
         (struct-out raw-inst-arg)
         pattern-binders
         (struct-out expression))

(struct definition (name params scheme body source) #:transparent)
(struct binding (name source) #:transparent)
(struct raw-inst-arg (stx type-bindings nominals aliases) #:transparent)
(struct expression (form source) #:transparent)

(struct program (definitions operations) #:transparent)
(struct variant-arm (tag binders body source) #:transparent)
(struct struct-pattern (ctor patterns source) #:transparent)

(define (pattern-binders pats)
  (append-map (λ (pat)
                (match pat
                  [(? binding?) (list pat)]
                  [(struct-pattern _ sub-pats _) (pattern-binders sub-pats)]))
              pats))

(define (parse-pattern pat-stx)
  (cond
    [(identifier? pat-stx) (binding (syntax-e pat-stx) pat-stx)]
    [(syntax->list pat-stx)
     => (λ (parts)
          (match parts
            [(cons (? identifier? ctor) sub-pats)
             (struct-pattern (syntax-e ctor) (map parse-pattern sub-pats) pat-stx)]
            [_ (raise-syntax-error 'pre-racket "expected a pattern identifier or (ctor pattern ...)" pat-stx)]))]
    [else
     (raise-syntax-error 'pre-racket "expected a pattern identifier or (ctor pattern ...)" pat-stx)]))

(define (parse-binders names source)
  (unless (andmap identifier? names)
    (raise-syntax-error 'pre-racket "expected binding identifiers" source))
  (define symbols (map syntax-e names))
  (define duplicate (check-duplicates symbols))
  (when duplicate
    (raise-syntax-error 'pre-racket (format "duplicate binding: ~a" duplicate) source))
  (map binding symbols names))

(define (extend-scope scope bindings)
  (for/fold ([scope scope]) ([binder (in-list bindings)])
    (hash-set scope (binding-name binder) binder)))

(define (parse-values-binding clause scope type-bindings nominals aliases parse-body)
  (match (syntax->list clause)
    [`(,pattern ,rhs)
     (define names (syntax->list pattern))
     (unless names
       (raise-syntax-error 'pre-racket "expected (id ...)" pattern))
     (define bindings (parse-binders names pattern))
     (expression `(let-values ,bindings ,(parse-expression rhs scope type-bindings nominals aliases)
                              ,(parse-body (extend-scope scope bindings)))
                 clause)]
    [_ (raise-syntax-error 'pre-racket "expected [(id ...) expression]" clause)]))

(define (parse-variant-arm source scope type-bindings nominals aliases [tagged? #t])
  (match (syntax->list source)
    [(list pattern body)
     (define parts (syntax->list pattern))
     (unless parts
       (raise-syntax-error 'pre-racket (if tagged? "expected (tag pattern)" "expected (pattern ...)") pattern))
     (define-values (tag fields)
       (cond
         [tagged?
          (when (null? parts)
            (raise-syntax-error 'pre-racket "expected (tag pattern)" pattern))
          (define tag-stx (car parts))
          (define tag (syntax-e tag-stx))
          (unless (exact-nonnegative-integer? tag)
            (raise-syntax-error 'pre-racket "match/values-at tag must be a non-negative integer literal" tag-stx))
          (unless (= (length (cdr parts)) 1)
            (raise-syntax-error 'pre-racket "expected (tag pattern)" pattern))
          (values tag (cdr parts))]
         [else (values #f parts)]))
     (define pats (map parse-pattern fields))
     (define leaves (pattern-binders pats))
     (define dup (check-duplicates (map binding-name leaves)))
     (when dup
       (raise-syntax-error 'pre-racket (format "duplicate binding: ~a" dup) pattern))
     (variant-arm tag pats
                  (parse-expression body (extend-scope scope leaves) type-bindings nominals aliases) source)]
    [_ (raise-syntax-error 'pre-racket
                           (if tagged? "expected [(tag field ...) body]" "expected [(pattern ...) body]")
                           source)]))

(define (inst-at-form? stx)
  (match (syntax->list stx)
    [(cons (? identifier? head) _) (eq? (syntax-e head) 'inst-at)]
    [_ #f]))

(define (parse-inst-head head-stx type-bindings nominals aliases)
  (match (syntax->list head-stx)
    [(list (? identifier? kw) inner k-stx type-stx) #:when (eq? (syntax-e kw) 'inst-at)
     (define idx (syntax-e k-stx))
     (unless (exact-nonnegative-integer? idx)
       (raise-syntax-error 'pre-racket "inst-at requires a non-negative integer literal index" k-stx))
     (define raw-arg (raw-inst-arg type-stx type-bindings nominals aliases))
     (define-values (callee prev-insts)
       (cond
         [(identifier? inner)
          (define sym (syntax-e inner))
          (when (memq sym reserved-forms)
            (raise-syntax-error 'pre-racket (format "inst-at: cannot instantiate reserved form ~a" sym) inner))
          (values sym '())]
         [(inst-at-form? inner)
          (parse-inst-head inner type-bindings nominals aliases)]
         [else
          (raise-syntax-error 'pre-racket "expected (inst-at callee k Type)" head-stx)]))
     (values callee (append prev-insts (list (list idx raw-arg head-stx))))]
    [_ (raise-syntax-error 'pre-racket "expected (inst-at callee k Type)" head-stx)]))

(define (parse-expression source scope type-bindings nominals aliases)
  (define datum (syntax-e source))
  (define (subexpression sub) (parse-expression sub scope type-bindings nominals aliases))
  (match (or (syntax->list source) datum)
    [(? exact-integer? n)
     (unless (<= (- (expt 2 31)) n (sub1 (expt 2 32)))
       (raise-syntax-error 'pre-racket "integer literal out of i32 range" source))
     (expression `(const ,n) source)]
    [(? boolean? b)
     (expression `(bool ,b) source)]
    [(? symbol? name)
     (define binder
       (hash-ref scope name
                 (λ () (raise-syntax-error 'pre-racket "unbound variable" source))))
     (expression `(var ,binder) source)]
    [`(,head ,parts ...) #:when (eq? (syntax-e head) 'let-values)
     (match parts
       [(list (app syntax->list (list clause)) body)
        (parse-values-binding clause scope type-bindings nominals aliases
                              (λ (body-scope) (parse-expression body body-scope type-bindings nominals aliases)))]
       [_ (raise-syntax-error 'pre-racket
                              "let-values requires exactly one binding and one body expression; use let*-values or begin for sequences"
                              source)])]
    [`(,head ,test ,yes ,no) #:when (eq? (syntax-e head) 'if)
     (expression `(if ,(subexpression test) ,(subexpression yes) ,(subexpression no))
                 source)]
    [`(,head ,parts ...) #:when (eq? (syntax-e head) 'values-at)
     (match parts
       [(list tag-stx arg)
        (define tag (syntax-e tag-stx))
        (unless (exact-nonnegative-integer? tag)
          (raise-syntax-error 'pre-racket "values-at requires a non-negative integer literal tag" tag-stx))
        (expression `(values-at ,tag ,(subexpression arg)) source)]
       [_ (raise-syntax-error 'pre-racket "expected (values-at k expr)" source)])]
    [`(,head ,parts ...) #:when (eq? (syntax-e head) 'match/values)
     (when (eq? (current-pre-racket-tier) 'kernel)
       (raise-syntax-error 'pre-racket
                           "match/values is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                           source))
     (match parts
       [(cons scrutinee arms)
        (expression `(match/values ,(subexpression scrutinee)
                                   ,(for/list ([arm (in-list arms)])
                                      (parse-variant-arm arm scope type-bindings nominals aliases #f)))
                    source)]
       [_ (raise-syntax-error 'pre-racket "expected (match/values expr [(pattern ...) body ...+] ...)"
                              source)])]
    [`(,head ,parts ...) #:when (eq? (syntax-e head) 'match/values-at)
     (match parts
       [(cons scrutinee arms)
        (expression `(match/values-at ,(subexpression scrutinee)
                                      ,(for/list ([arm (in-list arms)])
                                         (parse-variant-arm arm scope type-bindings nominals aliases #t)))
                    source)]
       [_ (raise-syntax-error 'pre-racket "expected (match/values-at expr [(tag field ...) body ...+] ...)"
                              source)])]
    [`(,head ,_ ...) #:when (eq? (syntax-e head) 'inst-at)
     (raise-syntax-error 'pre-racket "inst-at is only allowed in call-head position" source)]
    [`(,head ,value ,type) #:when (eq? (syntax-e head) 'ann)
     (expression `(ann ,(subexpression value)
                       ,(parameterize ([current-refine-var-scope scope])
                          (normalize-value-type type type-bindings nominals aliases)))
                 source)]
    [`(,head ,parts ...) #:when (eq? (syntax-e head) 'view)
     (match parts
       [(list raw-specs body)
        (define specs (syntax->list raw-specs))
        (unless (and specs (pair? specs))
          (raise-syntax-error 'pre-racket "expected (view (id ...+) body ...+)" source))
        (define seen-outers (mutable-seteq))
        (define seen-inners (mutable-seteq))
        (define frozen-pairs
          (for/list ([spec (in-list specs)])
            (define-values (in-stx out-stx)
              (match (or (syntax->list spec) spec)
                [(list (? identifier? in-id) (? identifier? out-id)) (values in-id out-id)]
                [(? identifier? id) (values id id)]
                [_ (raise-syntax-error 'pre-racket "expected variable identifier in view" spec)]))
            (define out-sym (syntax-e out-stx))
            (define outer-binder
              (hash-ref scope out-sym
                        (λ () (raise-syntax-error 'pre-racket "unbound variable" out-stx))))
            (when (set-member? seen-outers outer-binder)
              (raise-syntax-error 'pre-racket (format "duplicate binding in view: ~a" out-sym) out-stx))
            (set-add! seen-outers outer-binder)
            (define in-sym (syntax-e in-stx))
            (when (set-member? seen-inners in-sym)
              (raise-syntax-error 'pre-racket (format "duplicate binding in view: ~a" in-sym) in-stx))
            (set-add! seen-inners in-sym)
            (cons (binding in-sym in-stx) outer-binder)))
        (define body-scope (extend-scope scope (map car frozen-pairs)))
        (expression `(view ,frozen-pairs
                           ,(parse-expression body body-scope type-bindings nominals aliases))
                    source)]
       [_ (raise-syntax-error 'pre-racket "expected (view (id ...+) body ...+)" source)])]
    [`(,head ,args ...) #:when (eq? (syntax-e head) 'values)
     (expression `(values ,(map subexpression args)) source)]
    [`(,head ,args ...) #:when (eq? (syntax-e head) 'vector)
     (expression `(vector ,(map subexpression args)) source)]
    [`(,head ,args ...) #:when (eq? (syntax-e head) 'vector->values)
     (match args
       [(list arg) (expression `(vector->values ,(subexpression arg)) source)]
       [_ (raise-syntax-error 'pre-racket
                              (format "vector->values: expected 1 argument(s), got ~a" (length args))
                              source)])]
    [`(,head-form ,args ...) #:when (inst-at-form? head-form)
     (define-values (callee insts) (parse-inst-head head-form type-bindings nominals aliases))
     (expression `(inst-call ,callee ,insts ,(map subexpression args)) source)]
    [`(,(? identifier? head) ,args ...)
     #:when (not (memq (syntax-e head) reserved-forms))
     (expression `(call ,(syntax-e head) ,(map subexpression args)) source)]
    [_ (raise-syntax-error 'pre-racket "invalid expression" source)]))

(define (parse-module forms #:tier [tier (current-pre-racket-tier)])
  (parameterize ([current-pre-racket-tier tier])
  (define aliases (parse-type-aliases forms #:tier tier))
  (define-values (nominals operations) (parse-nominals forms aliases #:tier tier))
  (define signatures (make-hasheq))
  (define names (make-hasheq))
  (define declarations '())
  (define pending
    (for/fold ([pending '()])
              ([source (in-list forms)]
               #:unless (or (nominal-declaration? source) (type-alias-declaration? source)))
      (match (syntax->list source)
        [`(,head ,(? identifier? name) ,type) #:when (eq? (syntax-e head) ':)
         (define symbol (syntax-e name))
         (when (hash-has-key? signatures symbol)
           (raise-syntax-error 'pre-racket "duplicate function signature" name))
         (hash-set! signatures symbol (normalize-scheme type nominals aliases))
         (set! declarations (cons name declarations))
         pending]
        [`(,head ,header ,body) #:when (eq? (syntax-e head) 'define)
         (match (syntax->list header)
           [`(,(? identifier? name) ,params ...)
            (define symbol (syntax-e name))
            (when (hash-has-key? names symbol)
              (raise-syntax-error 'pre-racket "duplicate function definition" name))
            (when (memq symbol reserved-forms)
              (raise-syntax-error 'pre-racket "reserved function name" name))
            (when (hash-has-key? operations symbol)
              (raise-syntax-error 'pre-racket "function name conflicts with a nominal operation" name))
            (when (hash-has-key? nominals symbol)
              (raise-syntax-error 'pre-racket "function name conflicts with a nominal type" name))
            (when (hash-has-key? aliases symbol)
              (raise-syntax-error 'pre-racket "function name conflicts with a type alias" name))
            (hash-set! names symbol #t)
            (cons (list name params body source) pending)]
           [_ (raise-syntax-error 'pre-racket "expected (define (name arg ...) body)" source)])]
        [_ (raise-syntax-error 'pre-racket "expected a function signature or definition" source)])))
  (for ([name (in-list (reverse declarations))])
    (unless (hash-has-key? names (syntax-e name))
      (raise-syntax-error 'pre-racket "signature has no function definition" name)))
  (define definitions
    (for/list ([entry (in-list (reverse pending))])
      (match-define (list name params body source) entry)
      (define symbol (syntax-e name))
      (define scheme
        (hash-ref signatures symbol
                  (λ () (raise-syntax-error 'pre-racket "function requires a signature" name))))
      (define bindings (parse-binders params source))
      (define-values (type-bindings arrow) (scheme-parts scheme))
      (define-values (inputs _) (signature-parts arrow))
      (unless (= (length bindings) (length inputs))
        (raise-syntax-error 'pre-racket "parameter count does not match signature" source))
      (definition symbol bindings scheme
        (parse-expression body (extend-scope (hasheq) bindings) type-bindings nominals aliases)
        source)))
  (program definitions operations)))
