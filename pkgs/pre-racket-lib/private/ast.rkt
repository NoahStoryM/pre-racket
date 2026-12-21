#lang racket/base

(require racket/list
         racket/match
         racket/set
         (only-in "refine.rkt" s32-decode)
         "types.rkt"
         "structs.rkt")

(provide parse-module
         (struct-out program)
         (struct-out definition)
         (struct-out binding)
         (struct-out loop-binding)
         (struct-out variant-arm)
         (struct-out wildcard-pattern)
         (struct-out lit-pattern)
         (struct-out seq-range)
         (struct-out seq-in-vector)
         (struct-out seq-expr)
         (struct-out variant-pattern)
         (struct-out list-pattern)
         (struct-out struct-pattern)
         (struct-out raw-inst-arg)
         pattern-binders
         (struct-out expression))

(struct definition (name params rest-param scheme body source) #:transparent)
(struct binding (name source) #:transparent)
(struct loop-binding (name source) #:transparent)
(struct raw-inst-arg (stx type-bindings nominals aliases) #:transparent)
(struct expression (form source) #:transparent)

(struct program (definitions operations) #:transparent)
(struct variant-arm (tag binders body source) #:transparent)
(struct wildcard-pattern (source) #:transparent)
(struct lit-pattern (value source) #:transparent)
(struct seq-range (start end step source) #:transparent)
(struct seq-in-vector (vec start stop source) #:transparent)
(struct seq-expr (expr source) #:transparent)
(struct variant-pattern (tag pat source) #:transparent)
(struct list-pattern (pats rest source) #:transparent)
(struct struct-pattern (ctor patterns source) #:transparent)

(define (parse-improper-syntax-list stx)
  (let loop ([s stx] [acc '()])
    (cond
      [(null? s) (values (reverse acc) #f)]
      [(pair? s) (loop (cdr s) (cons (car s) acc))]
      [(syntax? s)
       (define d (syntax-e s))
       (cond
         [(null? d) (values (reverse acc) #f)]
         [(pair? d) (loop (cdr d) (cons (car d) acc))]
         [else (values (reverse acc) s)])]
      [else (values (reverse acc) #f)])))

(define (pattern-binders pats)
  (append-map (λ (pat)
                (match pat
                  [(? binding?) (list pat)]
                  [(wildcard-pattern _) '()]
                  [(lit-pattern _ _) '()]
                  [(variant-pattern _ sub _) (pattern-binders (list sub))]
                  [(list-pattern sub-pats rest _)
                   (append (pattern-binders sub-pats)
                           (if rest (pattern-binders (list rest)) '()))]
                  [(struct-pattern _ sub-pats _) (pattern-binders sub-pats)]))
              pats))

(define (parse-pattern pat-stx)
  (define d (syntax-e pat-stx))
  (cond
    [(and (identifier? pat-stx) (eq? (syntax-e pat-stx) '_))
     (wildcard-pattern pat-stx)]
    [(identifier? pat-stx) (binding (syntax-e pat-stx) pat-stx)]
    [(exact-integer? d)
     (unless (<= (- (expt 2 31)) d (sub1 (expt 2 32)))
       (raise-syntax-error 'pre-racket "integer literal out of i32 range" pat-stx))
     (lit-pattern (s32-decode d) pat-stx)]
    [(boolean? d)
     (lit-pattern d pat-stx)]
    [(pair? d)
     (define head (car d))
     (unless (identifier? head)
       (raise-syntax-error 'pre-racket
                           "expected a pattern identifier, literal, _, (variant k pat), (tag k), (list pat ...), or (ctor pat ...)"
                           pat-stx))
     (define hsym (syntax-e head))
     (cond
       [(eq? hsym 'variant)
        (match (syntax->list pat-stx)
          [(list _ k-stx sub-pat)
           (define tag (syntax-e k-stx))
           (unless (exact-nonnegative-integer? tag)
             (raise-syntax-error 'pre-racket "variant pattern tag must be a non-negative integer literal" k-stx))
           (variant-pattern tag (parse-pattern sub-pat) pat-stx)]
          [_ (raise-syntax-error 'pre-racket "expected (variant k pattern)" pat-stx)])]
       [(eq? hsym 'tag)
        (match (syntax->list pat-stx)
          [(list _ k-stx)
           (define tag (syntax-e k-stx))
           (unless (exact-nonnegative-integer? tag)
             (raise-syntax-error 'pre-racket "tag pattern requires a non-negative integer literal" k-stx))
           (variant-pattern tag (list-pattern '() #f pat-stx) pat-stx)]
          [_ (raise-syntax-error 'pre-racket "expected (tag k)" pat-stx)])]
       [(eq? hsym 'list)
        (define-values (fixed-pats rest-pat) (parse-improper-syntax-list (cdr d)))
        (list-pattern (map parse-pattern fixed-pats)
                      (and rest-pat (parse-pattern rest-pat))
                      pat-stx)]
       [else
        (define parts (syntax->list pat-stx))
        (unless parts
          (raise-syntax-error 'pre-racket "expected a proper list for struct pattern (ctor pattern ...)" pat-stx))
        (struct-pattern hsym (map parse-pattern (cdr parts)) pat-stx)])]
    [else
     (raise-syntax-error 'pre-racket
                         "expected a pattern identifier, literal, _, (variant k pat), (tag k), (list pat ...), or (ctor pat ...)"
                         pat-stx)]))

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
     (define-values (fixed-raw rest-raw)
       (cond
         [(identifier? pattern) (values '() pattern)]
         [else
          (define-values (fps rp) (parse-improper-syntax-list pattern))
          (when (and rp (null? fps))
            (raise-syntax-error 'pre-racket "expected (id ...), (id ...+ . rest), or id" pattern))
          (values fps rp)]))
     (define all-raw (if rest-raw (append fixed-raw (list rest-raw)) fixed-raw))
     (define all-bindings (parse-binders all-raw pattern))
     (define-values (bindings rest-binder)
       (if rest-raw
           (values (take all-bindings (length fixed-raw)) (last all-bindings))
           (values all-bindings #f)))
     (expression `(let-values ,bindings ,rest-binder
                              ,(parse-expression rhs scope type-bindings nominals aliases)
                              ,(parse-body (extend-scope scope all-bindings)))
                 clause)]
    [_ (raise-syntax-error 'pre-racket "expected [(id ...) expression]" clause)]))

(define (parse-match-arm source scope type-bindings nominals aliases #:kernel? [kernel? #f])
  (match (syntax->list source)
    [(list pat-stx body)
     (when kernel?
       (match (syntax->list pat-stx)
         [(list (? identifier? head) k-stx (? identifier? id-stx))
          #:when (and (eq? (syntax-e head) 'variant)
                      (exact-nonnegative-integer? (syntax-e k-stx))
                      (not (eq? (syntax-e id-stx) '_)))
          (void)]
         [_
          (raise-syntax-error 'pre-racket
                              "in pre-racket/kernel, match clauses must be [(variant k id) body ...]"
                              pat-stx)]))
     (define pat (parse-pattern pat-stx))
     (define leaves (pattern-binders (list pat)))
     (define dup (check-duplicates (map binding-name leaves)))
     (when dup
       (raise-syntax-error 'pre-racket (format "duplicate binding: ~a" dup) pat-stx))
     (variant-arm #f (list pat)
                  (parse-expression body (extend-scope scope leaves) type-bindings nominals aliases)
                  source)]
    [_ (raise-syntax-error 'pre-racket "expected [pattern body]" source)]))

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

(define current-parse-operations (make-parameter (hasheq)))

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
     (when (loop-binding? binder)
       (raise-syntax-error 'pre-racket
                           (format "named-let loop ~a cannot be used as a value; call it in tail position"
                                   (loop-binding-name binder))
                           source))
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
    [`(,head ,parts ...) #:when (eq? (syntax-e head) 'variant)
     (match parts
       [(list tag-stx arg)
        (define tag (syntax-e tag-stx))
        (unless (exact-nonnegative-integer? tag)
          (raise-syntax-error 'pre-racket "variant requires a non-negative integer literal tag" tag-stx))
        (expression `(variant ,tag ,(subexpression arg)) source)]
       [_ (raise-syntax-error 'pre-racket "expected (variant k expr)" source)])]
    [`(,head ,parts ...) #:when (eq? (syntax-e head) 'match)
     (match parts
       [(cons scrutinee arms)
        (define kernel? (eq? (current-pre-racket-tier) 'kernel))
        (expression `(match ,(subexpression scrutinee)
                            ,(for/list ([arm (in-list arms)])
                               (parse-match-arm arm scope type-bindings nominals aliases #:kernel? kernel?)))
                    source)]
       [_ (raise-syntax-error 'pre-racket "expected (match expr [pattern body ...+] ...)"
                              source)])]
    [`(,head ,parts ...) #:when (eq? (syntax-e head) 'match+)
     (when (eq? (current-pre-racket-tier) 'kernel)
       (raise-syntax-error 'pre-racket
                           "match+ is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                           source))
     (match parts
       [(cons scrutinee arms)
        (expression `(match+ ,(subexpression scrutinee)
                             ,(for/list ([arm (in-list arms)])
                                (parse-match-arm arm scope type-bindings nominals aliases #:kernel? #f)))
                    source)]
       [_ (raise-syntax-error 'pre-racket "expected (match+ expr [pattern body ...+] ...)"
                              source)])]
    [`(,head ,parts ...) #:when (eq? (syntax-e head) 'apply)
     (when (eq? (current-pre-racket-tier) 'kernel)
       (raise-syntax-error 'pre-racket
                           "apply is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                           source))
     (match parts
       [(list fn-stx arg-stxs ... last-stx)
        (define-values (callee insts)
          (cond
            [(identifier? fn-stx)
             (define sym (syntax-e fn-stx))
             (when (and (memq sym reserved-forms) (not (eq? sym 'append)))
               (raise-syntax-error 'pre-racket (format "apply: cannot call reserved form ~a" sym) fn-stx))
             (values sym '())]
            [(inst-at-form? fn-stx)
             (parse-inst-head fn-stx type-bindings nominals aliases)]
            [else
             (raise-syntax-error 'pre-racket "apply requires a function name or (inst-at ...)" fn-stx)]))
        (expression `(apply ,callee ,insts ,(map subexpression arg-stxs) ,(subexpression last-stx)) source)]
       [_ (raise-syntax-error 'pre-racket "expected (apply f arg ... xs)" source)])]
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
    [`(,head ,args ...) #:when (eq? (syntax-e head) 'list)
     (expression `(list ,(map subexpression args)) source)]
    [`(,head ,args ...) #:when (eq? (syntax-e head) 'list->values)
     (match args
       [(list arg) (expression `(list->values ,(subexpression arg)) source)]
       [_ (raise-syntax-error 'pre-racket
                              (format "list->values: expected 1 argument(s), got ~a" (length args))
                              source)])]
    [`(,head ,args ...) #:when (memq (syntax-e head) list-op-names)
     (define op-sym (syntax-e head))
     (cond
       [(eq? op-sym 'cons)
        (match args
          [(list x xs) (expression `(list-cons ,(subexpression x) ,(subexpression xs)) source)]
          [_ (raise-syntax-error 'pre-racket
                                 (format "cons: expected 2 argument(s), got ~a" (length args))
                                 source)])]
       [(eq? op-sym 'split-at)
        (match args
          [(list xs k-stx)
           (define k-val (syntax-e k-stx))
           (unless (exact-nonnegative-integer? k-val)
             (raise-syntax-error 'pre-racket
                                 "split-at: second argument must be a compile-time non-negative integer constant"
                                 k-stx))
           (expression `(list-split-at ,(subexpression xs) ,k-val) source)]
          [_ (raise-syntax-error 'pre-racket
                                 (format "split-at: expected 2 argument(s), got ~a" (length args))
                                 source)])]
       [(eq? op-sym 'append)
        (expression `(list-append ,(map subexpression args)) source)]
       [(eq? op-sym 'append*)
        (when (null? args)
          (raise-syntax-error 'pre-racket
                              "append*: expected at least 1 argument(s), got 0"
                              source))
        (expression `(list-append* ,(map subexpression args)) source)]
       [(eq? op-sym 'flatten)
        (match args
          [(list x) (expression `(list-flatten ,(subexpression x)) source)]
          [_ (raise-syntax-error 'pre-racket
                                 (format "flatten: expected 1 argument(s), got ~a" (length args))
                                 source)])]
       [else
        (match args
          [(list x) (expression `(list-cxr ,op-sym ,(subexpression x)) source)]
          [_ (raise-syntax-error 'pre-racket
                                 (format "~a: expected 1 argument(s), got ~a" op-sym (length args))
                                 source)])])]
    [`(,head-form ,args ...) #:when (inst-at-form? head-form)
     (define-values (callee insts) (parse-inst-head head-form type-bindings nominals aliases))
     (expression `(inst-call ,callee ,insts ,(map subexpression args)) source)]
    [`(,head ,parts ...) #:when (eq? (syntax-e head) 'named-let)
     (match parts
       [(list name-stx raw-nats raw-binds colon-stx ret-stx body-stx)
        #:when (and (identifier? name-stx) (eq? (syntax-e colon-stx) ':))
        (define nat-names
          (for/list ([ns (in-list (or (syntax->list raw-nats) '()))])
            (match (syntax->list ns)
              [(list (? identifier? nid) (? identifier? c) domain)
               #:when (and (eq? (syntax-e c) ':) (eq? (normalize-erased-domain domain aliases nominals) 'Nat))
               (syntax-e nid)]
              [_ (raise-syntax-error 'pre-racket "expected [n : Index] in named-let" ns)])))
        (define nat-type-bindings
          (append (for/list ([n (in-list nat-names)]) `(,n : Nat)) type-bindings))
        (define bind-items
          (for/list ([bs (in-list (or (syntax->list raw-binds) '()))])
            (match (syntax->list bs)
              [(list (? identifier? xid) (? identifier? c) ty-stx init-stx)
               #:when (eq? (syntax-e c) ':)
               (define ty
                 (parameterize ([current-refine-var-scope scope])
                   (normalize-value-type ty-stx nat-type-bindings nominals aliases)))
               (when (zero-factor? ty)
                 (raise-syntax-error 'pre-racket
                                     (format "named-let state parameter cannot have uninhabited type ~s" (type-datum ty))
                                     ty-stx))
               (list (binding (syntax-e xid) xid) ty (subexpression init-stx))]
              [_ (raise-syntax-error 'pre-racket "expected [x : Type init] in named-let" bs)])))
        (define param-binders (map car bind-items))
        (define param-types (map cadr bind-items))
        (define inits (map caddr bind-items))
        (define ret-type
          (parameterize ([current-refine-var-scope scope])
            (normalize-channel-type ret-stx nat-type-bindings nominals aliases)))
        (define lb (loop-binding (syntax-e name-stx) name-stx))
        (define body-scope
          (for/fold ([sc (hash-set scope (loop-binding-name lb) lb)])
                    ([b (in-list param-binders)])
            (hash-set sc (binding-name b) b)))
        (define body-expr (parse-expression body-stx body-scope nat-type-bindings nominals aliases))
        (expression `(named-let ,lb ,nat-names ,param-binders ,param-types ,inits ,ret-type ,body-expr) source)]
       [_ (raise-syntax-error 'pre-racket
                              "expected (named-let name ([n : Index] ...) ([x : Type init] ...) : ReturnType body ...+)"
                              source)])]
    [`(,head ,parts ...) #:when (eq? (syntax-e head) 'set!)
     (match parts
       [(list (? identifier? target) rhs)
        (define binder
          (hash-ref scope (syntax-e target)
                    (λ () (raise-syntax-error 'pre-racket
                                              (format "set! target must be a local lexical variable: ~a" (syntax-e target))
                                              target))))
        (when (loop-binding? binder)
          (raise-syntax-error 'pre-racket
                              (format "cannot set! named-let loop name ~a" (loop-binding-name binder))
                              target))
        (expression `(set! ,binder ,(subexpression rhs)) source)]
       [_ (raise-syntax-error 'pre-racket "expected (set! id expr)" source)])]
    [`(,head ,parts ...)
     #:when (let ([sym (syntax-e head)])
              (or (memq sym
                        '(put! take! swap! box-set! debox! drop-empty-vector!
                          vector-push! vector-pop! vector-swap! vector-set!))
                  (let ([op (hash-ref (current-parse-operations) sym #f)])
                    (nominal-bang-operation? op))))
     (define op-sym (syntax-e head))
     (match parts
       [(cons (? identifier? target) rest-args)
        (define binder
          (hash-ref scope (syntax-e target)
                    (λ () (raise-syntax-error 'pre-racket
                                              (format "~a: first argument must be a local lexical variable: ~a"
                                                      op-sym (syntax-e target))
                                              target))))
        (when (loop-binding? binder)
          (raise-syntax-error 'pre-racket
                              (format "~a: cannot mutate named-let loop name ~a"
                                      op-sym (loop-binding-name binder))
                              target))
        (expression `(bang-op ,op-sym ,binder ,(map subexpression rest-args)) source)]
       [_ (raise-syntax-error 'pre-racket
                              (format "~a: first argument must be a local variable identifier" op-sym)
                              source)])]
    [`(,head ,parts ...)
     #:when (memq (syntax-e head) '(for/fold for/foldr for/vector))
     (define fh (syntax-e head))
     (define (parse-seq-spec seq-stx)
       (match (syntax->list seq-stx)
         [`(,sh ,e1) #:when (eq? (syntax-e sh) 'in-range)
          (seq-range #f (subexpression e1) #f seq-stx)]
         [`(,sh ,e1 ,e2) #:when (eq? (syntax-e sh) 'in-range)
          (seq-range (subexpression e1) (subexpression e2) #f seq-stx)]
         [`(,sh ,e1 ,e2 ,e3) #:when (eq? (syntax-e sh) 'in-range)
          (seq-range (subexpression e1) (subexpression e2) (subexpression e3) seq-stx)]
         [`(,sh ,v) #:when (eq? (syntax-e sh) 'in-vector)
          (seq-in-vector (subexpression v) #f #f seq-stx)]
         [`(,sh ,v ,e1 ,e2) #:when (eq? (syntax-e sh) 'in-vector)
          (seq-in-vector (subexpression v) (subexpression e1) (subexpression e2) seq-stx)]
         [_ (seq-expr (subexpression seq-stx) seq-stx)]))
     (define (parse-seq-list seqs-stx)
       (for/list ([cl (in-list (syntax->list seqs-stx))])
         (match-define (list pat-stx seq-stx) (syntax->list cl))
         (cons (parse-pattern pat-stx) (parse-seq-spec seq-stx))))
     (define (extend-scope-with-pats pats sc)
       (for/fold ([s sc]) ([b (in-list (pattern-binders pats))])
         (hash-set s (binding-name b) b)))
     (cond
       [(eq? fh 'for/vector)
        (match parts
          [(list kw len-stx seqs-stx body-stx)
           #:when (eq? (syntax-e kw) '#:length)
           (define len-expr (subexpression len-stx))
           (define seq-clauses (parse-seq-list seqs-stx))
           (define body-scope (extend-scope-with-pats (map car seq-clauses) scope))
           (define body-expr (parse-expression body-stx body-scope type-bindings nominals aliases))
           (expression `(for-vector ,len-expr ,seq-clauses ,body-expr) source)]
          [(list seqs-stx body-stx)
           (define seq-clauses (parse-seq-list seqs-stx))
           (define body-scope (extend-scope-with-pats (map car seq-clauses) scope))
           (define body-expr (parse-expression body-stx body-scope type-bindings nominals aliases))
           (expression `(for-vector #f ,seq-clauses ,body-expr) source)]
          [_ (raise-syntax-error 'pre-racket "invalid for/vector form" source)])]
       [else
        (define dir (if (eq? fh 'for/fold) 'fold 'foldr))
        (define (build-fold accs-stx len-stx seqs-stx body-stx)
          (define acc-clauses
            (for/list ([cl (in-list (syntax->list accs-stx))])
              (match-define (list pat-stx init-stx) (syntax->list cl))
              (cons (parse-pattern pat-stx) (subexpression init-stx))))
          (define len-expr (and len-stx (subexpression len-stx)))
          (define seq-clauses (parse-seq-list seqs-stx))
          (define body-scope
            (extend-scope-with-pats (append (map car acc-clauses) (map car seq-clauses)) scope))
          (define body-expr (parse-expression body-stx body-scope type-bindings nominals aliases))
          (expression `(for-fold ,dir ,acc-clauses ,len-expr ,seq-clauses ,body-expr) source))
        (match parts
          [(list accs-stx kw len-stx seqs-stx body-stx)
           #:when (eq? (syntax-e kw) '#:length)
           (build-fold accs-stx len-stx seqs-stx body-stx)]
          [(list accs-stx seqs-stx body-stx)
           (build-fold accs-stx #f seqs-stx body-stx)]
          [_ (raise-syntax-error 'pre-racket (format "invalid ~a form" fh) source)])])]
    [`(,(? identifier? head) ,args ...)
     #:when (loop-binding? (hash-ref scope (syntax-e head) #f))
     (define lb (hash-ref scope (syntax-e head)))
     (expression `(loop-call ,lb ,(map subexpression args)) source)]
    [`(,(? identifier? head) ,args ...)
     #:when (not (memq (syntax-e head) reserved-forms))
     (expression `(call ,(syntax-e head) ,(map subexpression args)) source)]
    [_ (raise-syntax-error 'pre-racket "invalid expression" source)]))

(define (parse-module forms
                      #:tier [tier (current-pre-racket-tier)]
                      #:imported-names [imported-names '()])
  (parameterize ([current-pre-racket-tier tier])
  (define aliases (parse-type-aliases forms #:tier tier))
  (define imported-set (for/seteq ([s (in-list imported-names)]) s))
  (unless (set-empty? imported-set)
    (for ([source (in-list forms)] #:when (type-alias-declaration? source))
      (define header (cadr (syntax->list source)))
      (define name-stx (if (identifier? header) header (car (syntax->list header))))
      (define sym (syntax-e name-stx))
      (when (set-member? imported-set sym)
        (raise-syntax-error 'pre-racket
                            (format "type alias ~a conflicts with imported function" sym)
                            name-stx))))
  (define nominal-sources (and (not (set-empty? imported-set)) (make-hasheq)))
  (define-values (nominals operations)
    (parse-nominals forms aliases #:tier tier #:sources nominal-sources))
  (when nominal-sources
    (for ([sym (in-list imported-names)])
      (define source (hash-ref nominal-sources sym #f))
      (when (hash-has-key? operations sym)
        (raise-syntax-error 'pre-racket
                            (format "imported function ~a conflicts with a nominal operation" sym)
                            source))
      (when (hash-has-key? nominals sym)
        (raise-syntax-error 'pre-racket
                            (format "imported function ~a conflicts with a nominal type" sym)
                            source))))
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
         (define hdr-d (syntax-e header))
         (match hdr-d
           [(cons (? identifier? name) formals-stx)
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
            (define-values (params rest-param) (parse-improper-syntax-list formals-stx))
            (cons (list name params rest-param body source) pending)]
           [_ (raise-syntax-error 'pre-racket "expected (define (name arg ...) body)" source)])]
        [_ (raise-syntax-error 'pre-racket "expected a function signature or definition" source)])))
  (for ([name (in-list (reverse declarations))])
    (unless (hash-has-key? names (syntax-e name))
      (raise-syntax-error 'pre-racket "signature has no function definition" name)))
  (define definitions
    (for/list ([entry (in-list (reverse pending))])
      (match-define (list name params rest-param body source) entry)
      (define symbol (syntax-e name))
      (define scheme
        (hash-ref signatures symbol
                  (λ () (raise-syntax-error 'pre-racket "function requires a signature" name))))
      (define all-raw (if rest-param (append params (list rest-param)) params))
      (define all-bindings (parse-binders all-raw source))
      (define-values (bindings rest-binding)
        (if rest-param
            (values (take all-bindings (length params)) (last all-bindings))
            (values all-bindings #f)))
      (define-values (type-bindings arrow) (scheme-parts scheme))
      (define-values (inputs _) (signature-parts arrow))
      (if rest-binding
          (unless (<= (length bindings) (length inputs))
            (raise-syntax-error 'pre-racket
                                (format "too many fixed parameters for signature: expected at most ~a, got ~a"
                                        (length inputs) (length bindings))
                                source))
          (unless (= (length bindings) (length inputs))
            (raise-syntax-error 'pre-racket "parameter count does not match signature" source)))
      (definition symbol bindings rest-binding scheme
        (parameterize ([current-parse-operations operations])
          (parse-expression body (extend-scope (hasheq) all-bindings) type-bindings nominals aliases))
        source)))
  (program definitions operations)))
