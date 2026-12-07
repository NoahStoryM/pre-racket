#lang racket/base

(require racket/list
         racket/match
         syntax/parse
         "types.rkt")

(provide (struct-out pre-racket-rule)
         expand-module)

;; Only prelude and user rules registered by the module front end are transformers here.
(struct pre-racket-rule (transform))

(define (collect-top-level-names forms)
  (define names (make-hasheq))
  (for ([form (in-list forms)])
    (match (syntax->datum form)
      [`(define (,(? symbol? name) ,_ ...) ,_ ...) (hash-set! names name #t)]
      [`(define-type ,(? symbol? name) ,_) (hash-set! names name #t)]
      [`(define-type (,(? symbol? name) ,_ ...) ,_) (hash-set! names name #t)]
      [`(struct ,_ ... ,(? symbol? ctor) (,_ ...)) (hash-set! names ctor #t)]
      [`(struct ,_ ... ,(? symbol? ctor) (,_ ...) #:type-name ,(? symbol? type-name))
       (hash-set! names ctor #t)
       (hash-set! names type-name #t)]
      [_ (void)]))
  names)

(define (inst-at-head? stx)
  (syntax-parse stx
    #:datum-literals (inst-at)
    [(inst-at . _) #t]
    [_ #f]))

(define (collect-sig-erased-ids forms)
  (define table (make-hasheq))
  (for ([form (in-list forms)])
    (syntax-parse form
      [((~datum :) name:id scheme)
       (define erased '())
       (let loop ([s #'scheme])
         (syntax-parse s
           [((~or (~datum ∀) (~datum All)) (binder ...) body)
            (for ([b (in-list (syntax->list #'(binder ...)))])
              (syntax-parse b
                [(n:id (~datum :) (~datum Nat))
                 (set! erased (cons (cons 'nat #'n) erased))]
                [(p:id (~datum :) (~datum Prov))
                 (set! erased (cons (cons 'prov #'p) erased))]
                [_ (void)]))
            (loop #'body)]
           [_ (void)]))
       (hash-set! table (syntax-e #'name) (reverse erased))]
      [_ (void)]))
  table)

(define (expand-definition def top-level-names sig-erased-ids tier)
  ;; Keep the actual source of each pattern argument through substitution.
  ;; A form constructed by a template inherits the nearest invoking site.
  (define source-key (gensym 'source))
  (define (mark-source stx)
    (define datum (syntax-e stx))
    (define marked
      (if (pair? datum)
          (datum->syntax stx
                         (let loop ([p datum])
                           (cond
                             [(pair? p) (cons (mark-source (car p)) (loop (cdr p)))]
                             [(null? p) '()]
                             [(syntax? p) (mark-source p)]
                             [else p]))
                         stx stx)
          stx))
    (syntax-property marked source-key stx))
  (define def-erased-ids
    (match (syntax->datum def)
      [`(define (,(? symbol? fn) ,_ ...) ,_ ...) (hash-ref sig-erased-ids fn '())]
      [_ '()]))
  (define def-nat-name-set
    (for/hasheq ([entry (in-list def-erased-ids)] #:when (eq? (car entry) 'nat))
      (values (syntax-e (cdr entry)) #t)))
  (define def-prov-name-set
    (for/hasheq ([entry (in-list def-erased-ids)] #:when (eq? (car entry) 'prov))
      (values (syntax-e (cdr entry)) #t)))
  (define used (make-hasheq))
  ;; Preserve any module-level pre-racket-rule shadowed by a local value or Nat/Prov binding so
  ;; value/Nat/Prov names and syntax-head names stay in separate namespaces.
  (define shadowed-rules (make-hasheq))
  (define shadowed-nat-rules (make-hasheq))
  (define (binding id ctx)
    (syntax-local-value id (λ () #f) ctx))
  (define (head-rule id ctx)
    (define found (binding id ctx))
    (cond
      [(pre-racket-rule? found) found]
      [(symbol? found) (hash-ref shadowed-rules found #f)]
      [(and (pair? found) (memq (car found) '(nat prov)))
       (hash-ref shadowed-nat-rules (cdr found) #f)]
      [else #f]))
  (define (fresh-name! base)
    (let loop ([i 0])
      (define candidate (if (zero? i) base (string->symbol (format "~a.~a" base i))))
      (cond
        [(or (hash-has-key? used candidate)
             (reserved-name? candidate)
             (hash-has-key? def-nat-name-set candidate)
             (hash-has-key? def-prov-name-set candidate)
             (hash-has-key? top-level-names candidate))
         (loop (add1 i))]
        [else
         (hash-set! used candidate #t)
         candidate])))
  (define nat-ctx (syntax-local-make-definition-context))
  (define seen-nats '())
  (for ([entry (in-list def-erased-ids)])
    (define tag (car entry))
    (define eid (cdr entry))
    (define esym (syntax-e eid))
    (define rule (head-rule eid nat-ctx))
    (when rule (hash-set! shadowed-nat-rules esym rule))
    (define eid-in (internal-definition-context-add-scopes nat-ctx eid))
    (define binder (syntax-local-identifier-as-binding eid-in nat-ctx))
    (unless (ormap (λ (prev) (bound-identifier=? prev binder)) seen-nats)
      (set! seen-nats (cons binder seen-nats))
      (syntax-local-bind-syntaxes (list binder)
                                  #`(cons (quote #,tag) (quote #,esym))
                                  nat-ctx)))
  ;; A lexical binding's transformer-phase value is its α-renamed symbol.
  ;; Racket resolves scopes both for these lookups and for syntax-rules literals.
  (define (bind-group! ids ctx [call #f])
    (define seen '())
    (for/list ([id (in-list ids)])
      (unless (identifier? id)
        (raise-syntax-error 'pre-racket "expected binding identifiers" (or (syntax-property id source-key) call id)))
      (define binder (syntax-local-identifier-as-binding id ctx))
      (when (ormap (λ (prev) (bound-identifier=? prev binder)) seen)
        (raise-syntax-error 'pre-racket (format "duplicate binding: ~a" (syntax-e id))
                            (or (syntax-property id source-key) call id)))
      (set! seen (cons binder seen))
      (define rule (head-rule id ctx))
      (define name (fresh-name! (syntax-e binder)))
      (when rule (hash-set! shadowed-rules name rule))
      (syntax-local-bind-syntaxes (list binder) #`(quote #,name) ctx)
      (datum->syntax id name (or (syntax-property id source-key) call id))))
  (define (reference id ctx [call #f])
    (define site (or (syntax-property id source-key) call id))
    (define name (binding id ctx))
    (unless (symbol? name) (raise-syntax-error 'pre-racket "unbound variable" site))
    (datum->syntax id name site))
  (define (walk-inst-at form ctx call)
    (define site (or (syntax-property form source-key) call form))
    (syntax-parse form
      #:datum-literals (inst-at)
      [(inst-at callee k type)
       (define idx (syntax-e #'k))
       (unless (exact-nonnegative-integer? idx)
         (raise-syntax-error 'pre-racket "inst-at requires a non-negative integer literal index"
                             (or (syntax-property #'k source-key) call #'k)))
       (define callee*
         (cond
           [(identifier? #'callee) #'callee]
           [(inst-at-head? #'callee) (walk-inst-at #'callee ctx call)]
           [else (raise-syntax-error 'pre-racket "expected (inst-at callee k Type)" site)]))
       (define k* (datum->syntax #'k idx (or (syntax-property #'k source-key) call #'k)))
       (datum->syntax form (list #'inst-at callee* k* (rewrite-refine-type #'type ctx call)) site)]
      [_ (raise-syntax-error 'pre-racket "expected (inst-at callee k Type)" site)]))
  ;; Hygienically introduce the Refine binder in a child definition context and
  ;; resolve value-position identifiers by syntax identity, keeping operator heads intact.
  (define (rewrite-refine-type type-stx ctx [call #f])
    (define site (or (syntax-property type-stx source-key) call type-stx))
    (define (rewrite-pred p-stx pred-ctx)
      (define psite (or (syntax-property p-stx source-key) call p-stx))
      (cond
        [(identifier? p-stx)
         (define renamed (binding p-stx pred-ctx))
         (match renamed
           [(? symbol?) (datum->syntax p-stx renamed psite)]
           [(cons 'nat nat-sym) (datum->syntax p-stx nat-sym psite)]
           [_
            (raise-syntax-error 'pre-racket
                                (format "Refine predicate: unbound variable ~a" (syntax-e p-stx))
                                psite)])]
        [(syntax->list p-stx)
         => (λ (parts)
              (match parts
                [(cons head args)
                 (datum->syntax p-stx
                                (cons head (map (λ (sub) (rewrite-pred sub pred-ctx)) args))
                                psite)]
                ['() p-stx]))]
        [else p-stx]))
    (cond
      [(syntax->list type-stx)
       => (λ (parts)
            (match parts
              [(list (? identifier? kw) bspec pred)
               #:when (eq? (syntax-e kw) 'Refine)
               (match (syntax->list bspec)
                 [(list (? identifier? x-stx) colon ty)
                  #:when (not (reserved-name? (syntax-e x-stx)))
                  (define refine-ctx (syntax-local-make-definition-context ctx))
                  (define x-in (internal-definition-context-add-scopes refine-ctx x-stx))
                  (define pred-in (internal-definition-context-add-scopes refine-ctx pred))
                  (define x-renamed (car (bind-group! (list x-in) refine-ctx call)))
                  (define bspec*
                    (datum->syntax bspec
                                   (list x-renamed colon ty)
                                   (or (syntax-property bspec source-key) call bspec)))
                  (datum->syntax type-stx
                                 (list kw bspec* (rewrite-pred pred-in refine-ctx))
                                 site)]
                 [_ type-stx])]
              [_
               (datum->syntax type-stx
                              (map (λ (sub) (rewrite-refine-type sub ctx call)) parts)
                              site)]))]
      [(and (identifier? type-stx)
            (hash-has-key? def-nat-name-set (syntax-e type-stx)))
       (match (binding type-stx nat-ctx)
         [(cons 'nat nat-sym) (datum->syntax type-stx nat-sym site)]
         [_ (syntax-property (datum->syntax type-stx (syntax-e type-stx) site)
                             unbound-nat-key #t)])]
      [(and (identifier? type-stx)
            (hash-has-key? def-prov-name-set (syntax-e type-stx)))
       (match (binding type-stx nat-ctx)
         [(cons 'prov prov-sym) (datum->syntax type-stx prov-sym site)]
         [_ (syntax-property (datum->syntax type-stx (syntax-e type-stx) site)
                             unbound-prov-key #t)])]
      [else type-stx]))
  ;; Multi-expression bodies require Void intermediate expressions in PR 1 (erased via void->values).
  (define (walk-body bodies ctx call)
    (match bodies
      [(list last) (walk last ctx call)]
      [(cons first rest)
       (define site (or (syntax-property first source-key) call first))
       (datum->syntax first
                      (list #'let-values
                            (list (list '() (datum->syntax first (list #'void->values (walk first ctx call)) site)))
                            (walk-body rest ctx call))
                      site)]))
  (define (expand-pattern-arm pats-raw bodies ctx call)
    (define arm-ctx (syntax-local-make-definition-context ctx))
    (define leaf-ids '())
    (define (collect-leaves! pat)
      (define pat-site (or (syntax-property pat source-key) call pat))
      (cond
        [(identifier? pat)
         (define leaf (internal-definition-context-add-scopes arm-ctx pat))
         (set! leaf-ids (cons leaf leaf-ids))]
        [(syntax->list pat)
         => (λ (parts)
              (match parts
                [(cons (? identifier?) sub-pats)
                 (for ([sp (in-list sub-pats)]) (collect-leaves! sp))]
                [_ (raise-syntax-error 'pre-racket "expected a pattern identifier or (ctor pattern ...)"
                                       pat-site)]))]
        [else
         (raise-syntax-error 'pre-racket "expected a pattern identifier or (ctor pattern ...)"
                             pat-site)]))
    (for ([p (in-list pats-raw)]) (collect-leaves! p))
    (define renamed-leaves (bind-group! (reverse leaf-ids) arm-ctx call))
    (define remaining-renamed renamed-leaves)
    (define (rebuild-pat pat)
      (define pat-site (or (syntax-property pat source-key) call pat))
      (cond
        [(identifier? pat)
         (begin0 (car remaining-renamed)
           (set! remaining-renamed (cdr remaining-renamed)))]
        [else
         (define parts (syntax->list pat))
         (define ctor (car parts))
         (define ctor* (datum->syntax ctor (syntax-e ctor)
                                      (or (syntax-property ctor source-key) call ctor)))
         (datum->syntax pat (cons ctor* (map rebuild-pat (cdr parts))) pat-site)]))
    (define pats* (map rebuild-pat pats-raw))
    (define bodies-in
      (map (λ (b) (internal-definition-context-add-scopes arm-ctx b)) bodies))
    (values pats* (walk-body bodies-in arm-ctx call)))
  (define (walk form ctx [call #f])
    (define site (or (syntax-property form source-key) call form))
    (define (rebuild items) (datum->syntax form items site))
    (define (sub x) (walk x ctx call))
    (syntax-parse form
      [x:id (reference #'x ctx call)]
      [n #:when (exact-integer? (syntax-e #'n))
       (datum->syntax form (syntax-e form) site)]
      [b #:when (boolean? (syntax-e #'b))
       (datum->syntax form (syntax-e form) site)]
      [(head:id . args)
       (define rule (head-rule #'head ctx))
       (cond
         [rule
          (walk (syntax-local-apply-transformer (pre-racket-rule-transform rule) #'head
                                                'expression ctx form)
                ctx site)]
         [else
          (syntax-parse form
            #:datum-literals (let-values values vector vector->values if cond ann match match-let* match-let*-values values-at match/values match/values-at inst-at view
                               begin let let* let*-values absurd and or define-syntax define-syntax-rule syntax-rules)
            [(kw:id . _)
             #:when (and (eq? tier 'kernel)
                         (memq (syntax-e #'kw)
                               '(begin let let* let*-values absurd match match-let* match-let*-values match/values cond and or define-syntax define-syntax-rule syntax-rules)))
             (raise-syntax-error 'pre-racket
                                 (format "~a is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                                         (syntax-e #'kw))
                                 site)]
            [(let-values parts ...)
             (syntax-parse #'(parts ...)
               [(([(x ...) rhs]) body)
                (define rhs* (sub #'rhs))
                (define child (syntax-local-make-definition-context ctx))
                (define xs (map (λ (x) (internal-definition-context-add-scopes child x))
                                (syntax->list #'(x ...))))
                (define body-stx (internal-definition-context-add-scopes child #'body))
                (define xs* (bind-group! xs child call))
                (rebuild (list #'let-values (list (list xs* rhs*)) (walk body-stx child call)))]
               [(([pattern rhs]) body)
                (raise-syntax-error 'pre-racket "expected (id ...)"
                                    (or (syntax-property #'pattern source-key) call #'pattern))]
               [_ (raise-syntax-error 'pre-racket
                                      "let-values requires exactly one binding and one body expression; use let*-values or begin for sequences"
                                      site)])]
            [(values arg ...)
             (rebuild (cons #'values (map sub (syntax->list #'(arg ...)))))]
            [(vector arg ...)
             (rebuild (cons #'vector (map sub (syntax->list #'(arg ...)))))]
            [(vector->values arg)
             (rebuild (list #'vector->values (sub #'arg)))]
            [(vector->values arg ...)
             (raise-syntax-error 'pre-racket
                                 (format "vector->values: expected 1 argument(s), got ~a"
                                         (length (syntax->list #'(arg ...))))
                                 site)]
            [(if test yes no)
             (rebuild (list #'if (sub #'test) (sub #'yes) (sub #'no)))]
            [(ann value type)
             (rebuild (list #'ann (sub #'value) (rewrite-refine-type #'type ctx call)))]
            [(view parts ...)
             (syntax-parse #'(parts ...)
               [((x ...) body ...)
                (define xs-raw (syntax->list #'(x ...)))
                (when (null? xs-raw)
                  (raise-syntax-error 'pre-racket "view requires at least one variable to freeze" site))
                (define bodies (syntax->list #'(body ...)))
                (when (null? bodies)
                  (raise-syntax-error 'pre-racket "view requires at least one body expression" site))
                ;; Resolve all x ... simultaneously in the outer scope by binding identity.
                (define outer-refs
                  (for/list ([x (in-list xs-raw)])
                    (unless (identifier? x)
                      (raise-syntax-error 'pre-racket "expected binding identifiers"
                                          (or (syntax-property x source-key) call x)))
                    (reference x ctx call)))
                (define dup (check-duplicates (map syntax-e outer-refs)))
                (when dup
                  (raise-syntax-error 'pre-racket (format "duplicate binding in view: ~a" dup) site))
                (define child (syntax-local-make-definition-context ctx))
                (define xs-in (map (λ (x) (internal-definition-context-add-scopes child x)) xs-raw))
                (define inner-ids (bind-group! xs-in child call))
                (define bodies-in (map (λ (b) (internal-definition-context-add-scopes child b)) bodies))
                (define pairs
                  (for/list ([in-id (in-list inner-ids)] [out-id (in-list outer-refs)])
                    (datum->syntax in-id (list in-id out-id) (or (syntax-property in-id source-key) site))))
                (rebuild (list #'view pairs (walk-body bodies-in child call)))]
               [_ (raise-syntax-error 'pre-racket "expected (view (id ...+) body ...+)" site)])]
            [(inst-at . _)
             (raise-syntax-error 'pre-racket "inst-at is only allowed in call-head position" site)]
            [(values-at parts ...)
             (syntax-parse #'(parts ...)
               [(k arg)
                (define tag (syntax-e #'k))
                (unless (exact-nonnegative-integer? tag)
                  (raise-syntax-error 'pre-racket "values-at requires a non-negative integer literal tag"
                                      (or (syntax-property #'k source-key) call #'k)))
                (rebuild (list #'values-at
                               (datum->syntax #'k tag (or (syntax-property #'k source-key) call #'k))
                               (sub #'arg)))]
               [_ (raise-syntax-error 'pre-racket "expected (values-at k expr)" site)])]
            [(match/values parts ...)
             (syntax-parse #'(parts ...)
               [(scrutinee arm ...)
                (define scrutinee* (sub #'scrutinee))
                (define arms*
                  (for/list ([arm (in-list (syntax->list #'(arm ...)))])
                    (define arm-site (or (syntax-property arm source-key) call arm))
                    (syntax-parse arm
                      [((field ...) body ...)
                       (define bodies (syntax->list #'(body ...)))
                       (when (null? bodies)
                         (raise-syntax-error 'pre-racket "match/values branch requires at least one body expression" arm-site))
                       (define-values (pats* body*)
                         (expand-pattern-arm (syntax->list #'(field ...)) bodies ctx call))
                       (datum->syntax arm
                                      (list (datum->syntax arm pats* arm-site) body*)
                                      arm-site)]
                      [(pattern body ...)
                       (raise-syntax-error 'pre-racket "expected (pattern ...)"
                                           (or (syntax-property #'pattern source-key) call #'pattern))]
                      [_ (raise-syntax-error 'pre-racket "expected [(pattern ...) body ...+]" arm-site)])))
                (rebuild (list* #'match/values scrutinee* arms*))]
               [_ (raise-syntax-error 'pre-racket "expected (match/values expr [(pattern ...) body ...+] ...)"
                                      site)])]
            [(match/values-at parts ...)
             (syntax-parse #'(parts ...)
               [(scrutinee arm ...)
                (define scrutinee* (sub #'scrutinee))
                (define arms*
                  (for/list ([arm (in-list (syntax->list #'(arm ...)))])
                    (define arm-site (or (syntax-property arm source-key) call arm))
                    (syntax-parse arm
                      [((k field) body ...)
                       (define tag (syntax-e #'k))
                       (unless (exact-nonnegative-integer? tag)
                         (raise-syntax-error 'pre-racket "match/values-at tag must be a non-negative integer literal"
                                             (or (syntax-property #'k source-key) call #'k)))
                       (define bodies (syntax->list #'(body ...)))
                       (when (null? bodies)
                         (raise-syntax-error 'pre-racket "match/values-at branch requires at least one body expression" arm-site))
                       (define-values (pats* body*)
                         (expand-pattern-arm (list #'field) bodies ctx call))
                       (define k* (datum->syntax #'k tag (or (syntax-property #'k source-key) call #'k)))
                       (datum->syntax arm
                                      (list (datum->syntax #'k (cons k* pats*) arm-site) body*)
                                      arm-site)]
                      [((k _ ...) body ...)
                       #:when (not (exact-nonnegative-integer? (syntax-e #'k)))
                       (raise-syntax-error 'pre-racket "match/values-at tag must be a non-negative integer literal"
                                           (or (syntax-property #'k source-key) call #'k))]
                      [(pattern body ...)
                       (raise-syntax-error 'pre-racket "expected (tag pattern)"
                                           (or (syntax-property #'pattern source-key) call #'pattern))]
                      [_ (raise-syntax-error 'pre-racket "expected [(tag pattern) body ...+]" arm-site)])))
                (rebuild (list* #'match/values-at scrutinee* arms*))]
               [_ (raise-syntax-error 'pre-racket "expected (match/values-at expr [(tag pattern) body ...+] ...)"
                                      site)])]
            [(_ arg ...)
             (rebuild (cons #'head (map sub (syntax->list #'(arg ...)))))]
            [_ (raise-syntax-error 'pre-racket "invalid expression" site)])])]
      [(head-form arg ...) #:when (inst-at-head? #'head-form)
       (rebuild (cons (walk-inst-at #'head-form ctx call) (map sub (syntax->list #'(arg ...)))))]
      [_ (raise-syntax-error 'pre-racket "invalid expression" site)]))
  (define ctx (syntax-local-make-definition-context nat-ctx))
  (syntax-parse (internal-definition-context-add-scopes
                 ctx
                 (internal-definition-context-add-scopes nat-ctx (mark-source def)))
    [((~datum define) (name:id param ...) body ...+)
     (define params* (bind-group! (syntax->list #'(param ...)) ctx))
     (datum->syntax def
                    (list #'define (datum->syntax #'name (cons #'name params*) def)
                          (walk-body (syntax->list #'(body ...)) ctx #f))
                    def)]
    [_ def]))

(define (expand-module forms #:tier [tier (current-pre-racket-tier)])
  (define top-level-names (collect-top-level-names forms))
  (define sig-erased-ids (collect-sig-erased-ids forms))
  (for/list ([form (in-list forms)])
    (syntax-parse form
      [((~datum define) . _) (expand-definition form top-level-names sig-erased-ids tier)]
      [_ form])))
