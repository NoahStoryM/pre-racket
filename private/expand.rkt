#lang racket/base

(require racket/list
         racket/match
         syntax/parse
         "structs.rkt"
         "types.rkt")

(provide (struct-out pre-racket-rule)
         make-pre-racket-rule
         (struct-out pre-racket-literal)
         expand-module)

;; Only prelude and user rules registered by the module front end are transformers here.
(struct pre-racket-rule (transform))
(struct pre-racket-literal (name))

(define (make-pre-racket-rule name proc [src #f])
  (unless (and (procedure? proc) (procedure-arity-includes? proc 1))
    (raise-syntax-error 'pre-racket
                        (format "define-syntax ~a: expected a 1-argument macro transformer procedure, got ~s"
                                name proc)
                        src))
  (pre-racket-rule proc))

(define (pre-racket-binding-value? v)
  (or (symbol? v)
      (and (pair? v) (memq (car v) '(nat prov loop)))
      (pre-racket-rule? v)
      (pre-racket-literal? v)))

(define (safe-syntax-local-value id ctx)
  (with-handlers ([exn:fail:syntax? (λ (_) #f)])
    (syntax-local-value id (λ () #f) ctx)))

(define (host-racket-binding? id [ctx #f])
  (define b (identifier-binding id 0))
  (cond
    [(list? b)
     (not (pre-racket-binding-value? (safe-syntax-local-value id ctx)))]
    [(eq? b 'lexical)
     (not (and ctx (pre-racket-binding-value? (safe-syntax-local-value id ctx))))]
    [else #f]))

(define (check-not-host-racket-binding! id site [ctx #f])
  (when (and (identifier? id) (host-racket-binding? id ctx))
    (raise-syntax-error 'pre-racket
                        (format "host Racket runtime binding ~a cannot be used in PreRacket code"
                                (syntax-e id))
                        site)))

(define (apply-pre-racket-rule rule head-id ctx form site)
  (define expanded
    (syntax-local-apply-transformer (pre-racket-rule-transform rule)
                                    head-id 'expression ctx form))
  (unless (syntax? expanded)
    (raise-syntax-error 'pre-racket
                        (format "~a: macro transformer must return a syntax object, got ~s"
                                (syntax-e head-id) expanded)
                        site))
  expanded)

(define (collect-top-level-names forms)
  (define names (make-hasheq))
  (for ([form (in-list forms)])
    (match (syntax->datum form)
      [`(define (,(? symbol? name) . ,_) ,_ ...) (hash-set! names name #t)]
      [`(define/match (,(? symbol? name) . ,_) ,_ ...) (hash-set! names name #t)]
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

(define (collect-struct-bang-ops forms tier)
  (cond
    [(ormap nominal-declaration? forms)
     ;; Declarations themselves are not macro-expanded. Use the same nominal
     ;; registry as the parser so aliases and Copy/kind checks cannot drift.
     (define aliases (parse-type-aliases forms #:tier tier))
     (define-values (_nominals ops) (parse-nominals forms aliases #:tier tier))
     (for/hasheq ([(name op) (in-hash ops)] #:when (nominal-bang-operation? op))
       (define-values (_ arrow) (scheme-parts (nominal-operation-scheme op)))
       (define-values (inputs _outputs) (signature-parts arrow))
       (values name (length inputs)))]
    [else (hasheq)]))

(define (expand-definition def top-level-names sig-erased-ids struct-bang-ops tier)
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
      [`(define (,(? symbol? fn) . ,_) ,_ ...) (hash-ref sig-erased-ids fn '())]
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
    (safe-syntax-local-value id ctx))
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
    (check-not-host-racket-binding! id site ctx)
    (define name (binding id ctx))
    (when (and (pair? name) (eq? (car name) 'loop))
      (raise-syntax-error 'pre-racket
                          (format "named-let loop ~a cannot be used as a value; call it in tail position"
                                  (syntax-e id))
                          site))
    (unless (symbol? name) (raise-syntax-error 'pre-racket "unbound variable" site))
    (datum->syntax id name site))
  (define (walk-inst-at form ctx call)
    (define site (or (syntax-property form source-key) call form))
    (syntax-parse form
      [(kw:id callee k type)
       #:when (eq? (syntax-e #'kw) 'inst-at)
       (check-not-host-racket-binding! #'kw (or (syntax-property #'kw source-key) call #'kw) ctx)
       (define idx (syntax-e #'k))
       (unless (exact-nonnegative-integer? idx)
         (raise-syntax-error 'pre-racket "inst-at requires a non-negative integer literal index"
                             (or (syntax-property #'k source-key) call #'k)))
       (define callee*
         (cond
           [(identifier? #'callee)
            (check-not-host-racket-binding! #'callee (or (syntax-property #'callee source-key) call #'callee) ctx)
            (when (match (binding #'callee ctx) [(cons 'loop _) #t] [_ #f])
              (raise-syntax-error 'pre-racket
                                  (format "named-let loop ~a cannot be explicitly instantiated with inst-at; call it directly in tail position"
                                          (syntax-e #'callee))
                                  (or (syntax-property #'callee source-key) call #'callee)))
            #'callee]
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
                 (check-not-host-racket-binding! head (or (syntax-property head source-key) call head) pred-ctx)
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
            (match (binding type-stx ctx)
              [(cons 'nat nat-sym) nat-sym]
              [_ #f]))
       => (λ (nat-sym) (datum->syntax type-stx nat-sym site))]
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

  (define (parse-let-values-formals formals-stx call)
    (define-values (fixed-raw rest-raw)
      (cond
        [(identifier? formals-stx) (values '() formals-stx)]
        [else
         (define-values (fps rp) (parse-improper-syntax-list formals-stx))
         (when (and rp (null? fps))
           (raise-syntax-error 'pre-racket "expected (id ...), (id ...+ . rest), or id"
                               (or (syntax-property formals-stx source-key) call formals-stx)))
         (values fps rp)]))
    (for ([id (in-list (if rest-raw (append fixed-raw (list rest-raw)) fixed-raw))])
      (unless (identifier? id)
        (raise-syntax-error 'pre-racket "expected binding identifiers"
                            (or (syntax-property id source-key) call id))))
    (values fixed-raw rest-raw))

  (define (rebuild-let-values-formals fixed-raw rest-raw all*)
    (cond
      [(and (null? fixed-raw) rest-raw) (car all*)]
      [rest-raw
       (let loop ([xs all*])
         (if (null? (cddr xs))
             (cons (car xs) (cadr xs))
             (cons (car xs) (loop (cdr xs)))))]
      [else all*]))

  (define (check-body-duplicates! ids seen call)
    (for ([id (in-list ids)])
      (when (ormap (λ (prev) (bound-identifier=? prev id)) seen)
        (raise-syntax-error 'pre-racket
                            (format "duplicate definition in body: ~a" (syntax-e id))
                            (or (syntax-property id source-key) call id)))))

  ;; Sequential body expansion: supports internal `define`, `define-values`, and
  ;; `match-define` (let*-style: RHS evaluates in the prior scope, new names are
  ;; visible only to subsequent forms, duplicates in the same body are rejected),
  ;; while ordinary intermediate expressions desugar via a hygienic fresh discarded
  ;; rest binder that keeps user lexical scope (including outer `_`) untouched.
  (define (scope-pending child pending-annots)
    (for/list ([entry (in-list pending-annots)])
      (list (internal-definition-context-add-scopes child (car entry))
            (internal-definition-context-add-scopes child (cadr entry))
            (caddr entry))))
  (define (find-pending id pending-annots)
    (ormap (λ (entry) (and (bound-identifier=? (car entry) id) entry)) pending-annots))
  (define (remove-pending id pending-annots)
    (filter (λ (entry) (not (bound-identifier=? (car entry) id))) pending-annots))
  (define (check-no-pending! pending-annots)
    (unless (null? pending-annots)
      (define oldest (car (reverse pending-annots)))
      (define ann-id (car oldest))
      (define ann-site (caddr oldest))
      (raise-syntax-error 'pre-racket
                          (format "dangling internal type annotation (: ~a ...); no matching (define ~a expr) in body"
                                  (syntax-e ann-id) (syntax-e ann-id))
                          ann-site)))
  (define (walk-body bodies ctx call [seen '()] [pending-annots '()])
    (match bodies
      [(cons first rest)
       (define site (or (syntax-property first source-key) call first))
       (define head-macro
         (syntax-parse first
           [(h:id . _)
            (define r (head-rule #'h ctx))
            (and r (cons #'h r))]
           [_ #f]))
       (define (local-def-head? sym)
         (syntax-parse first
           [(h:id . _) (and (not (host-racket-binding? #'h ctx)) (eq? (syntax-e #'h) sym))]
           [_ #f]))
       (cond
         [head-macro
          (define expanded
            (apply-pre-racket-rule (cdr head-macro) (car head-macro) ctx first site))
          (walk-body (cons expanded rest) ctx site seen pending-annots)]
         [(local-def-head? ':)
          (when (eq? tier 'kernel)
            (raise-syntax-error 'pre-racket
                                "internal (: id Type) annotations are not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                                site))
          (syntax-parse first
            [(_ ann-id:id ty)
             (when (find-pending #'ann-id pending-annots)
               (raise-syntax-error 'pre-racket
                                   (format "duplicate internal type annotation for ~a"
                                           (syntax-e #'ann-id))
                                   site))
             (when (null? rest)
               (raise-syntax-error 'pre-racket
                                   (format "dangling internal type annotation (: ~a ...); no matching (define ~a expr) in body"
                                           (syntax-e #'ann-id) (syntax-e #'ann-id))
                                   site))
             (walk-body rest ctx call seen (cons (list #'ann-id #'ty site) pending-annots))]
            [_ (raise-syntax-error 'pre-racket "expected (: id Type)" site)])]
         [(local-def-head? 'define)
          (syntax-parse first
            #:datum-literals (:)
            [(_ (fn:id . _) _ ...)
             (raise-syntax-error 'pre-racket
                                 "local function definitions are not supported; define top-level functions instead"
                                 site)]
            [(_ id:id : ty rhs)
             (when (eq? tier 'kernel)
               (raise-syntax-error 'pre-racket
                                   "inline (define id : Type expr) annotations are not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                                   site))
             (when (find-pending #'id pending-annots)
               (raise-syntax-error 'pre-racket
                                   (format "duplicate type annotation for ~a; cannot combine (: ~a ...) with (define ~a : ...)"
                                           (syntax-e #'id) (syntax-e #'id) (syntax-e #'id))
                                   site))
             (when (null? rest)
               (raise-syntax-error 'pre-racket
                                   "body cannot end with a definition; a final expression is required"
                                   site))
             (check-body-duplicates! (list #'id) seen call)
             (define ann-rhs
               (datum->syntax first
                              (list (datum->syntax first 'ann site) #'rhs #'ty)
                              site))
             (define rhs* (walk ann-rhs ctx call))
             (define child (syntax-local-make-definition-context ctx))
             (define id-in (internal-definition-context-add-scopes child #'id))
             (define seen-in (map (λ (s) (internal-definition-context-add-scopes child s)) seen))
             (define rest-in (map (λ (b) (internal-definition-context-add-scopes child b)) rest))
             (define pending-in (scope-pending child pending-annots))
             (define id* (car (bind-group! (list id-in) child call)))
             (define seen* (cons id-in seen-in))
             (datum->syntax first
                            (list #'let-values
                                  (list (list (list id*) rhs*))
                                  (walk-body rest-in child call seen* pending-in))
                            site)]
            [(_ id:id rhs)
             (when (null? rest)
               (raise-syntax-error 'pre-racket
                                   "body cannot end with a definition; a final expression is required"
                                   site))
             (check-body-duplicates! (list #'id) seen call)
             (define pending-entry (find-pending #'id pending-annots))
             (define rhs-to-walk
               (if pending-entry
                   (datum->syntax first
                                  (list (datum->syntax first 'ann site) #'rhs (cadr pending-entry))
                                  site)
                   #'rhs))
             (define rhs* (walk rhs-to-walk ctx call))
             (define remaining-pending
               (if pending-entry (remove-pending #'id pending-annots) pending-annots))
             (define child (syntax-local-make-definition-context ctx))
             (define id-in (internal-definition-context-add-scopes child #'id))
             (define seen-in (map (λ (s) (internal-definition-context-add-scopes child s)) seen))
             (define rest-in (map (λ (b) (internal-definition-context-add-scopes child b)) rest))
             (define pending-in (scope-pending child remaining-pending))
             (define id* (car (bind-group! (list id-in) child call)))
             (define seen* (cons id-in seen-in))
             (datum->syntax first
                            (list #'let-values
                                  (list (list (list id*) rhs*))
                                  (walk-body rest-in child call seen* pending-in))
                            site)]
            [_ (raise-syntax-error 'pre-racket "expected (define id expr) or (define id : Type expr)" site)])]
         [(local-def-head? 'define-values)
          (syntax-parse first
            #:datum-literals (:)
            [(_ formals : ty rhs)
             (when (eq? tier 'kernel)
               (raise-syntax-error 'pre-racket
                                   "inline (define-values formals : Type expr) annotations are not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                                   site))
             (when (null? rest)
               (raise-syntax-error 'pre-racket
                                   "body cannot end with a definition; a final expression is required"
                                   site))
             (define-values (fixed-raw rest-raw) (parse-let-values-formals #'formals call))
             (define all-raw (if rest-raw (append fixed-raw (list rest-raw)) fixed-raw))
             (check-body-duplicates! all-raw seen call)
             (define ann-rhs
               (datum->syntax first
                              (list (datum->syntax first 'ann site) #'rhs #'ty)
                              site))
             (define rhs* (walk ann-rhs ctx call))
             (define child (syntax-local-make-definition-context ctx))
             (define all-in (map (λ (x) (internal-definition-context-add-scopes child x)) all-raw))
             (define seen-in (map (λ (s) (internal-definition-context-add-scopes child s)) seen))
             (define rest-in (map (λ (b) (internal-definition-context-add-scopes child b)) rest))
             (define pending-in (scope-pending child pending-annots))
             (define all* (bind-group! all-in child call))
             (define pat* (rebuild-let-values-formals fixed-raw rest-raw all*))
             (define seen* (append all-in seen-in))
             (datum->syntax first
                            (list #'let-values
                                  (list (list pat* rhs*))
                                  (walk-body rest-in child call seen* pending-in))
                            site)]
            [(_ formals rhs)
             (when (null? rest)
               (raise-syntax-error 'pre-racket
                                   "body cannot end with a definition; a final expression is required"
                                   site))
             (define-values (fixed-raw rest-raw) (parse-let-values-formals #'formals call))
             (define all-raw (if rest-raw (append fixed-raw (list rest-raw)) fixed-raw))
             (check-body-duplicates! all-raw seen call)
             (define rhs* (walk #'rhs ctx call))
             (define child (syntax-local-make-definition-context ctx))
             (define all-in (map (λ (x) (internal-definition-context-add-scopes child x)) all-raw))
             (define seen-in (map (λ (s) (internal-definition-context-add-scopes child s)) seen))
             (define rest-in (map (λ (b) (internal-definition-context-add-scopes child b)) rest))
             (define pending-in (scope-pending child pending-annots))
             (define all* (bind-group! all-in child call))
             (define pat* (rebuild-let-values-formals fixed-raw rest-raw all*))
             (define seen* (append all-in seen-in))
             (datum->syntax first
                            (list #'let-values
                                  (list (list pat* rhs*))
                                  (walk-body rest-in child call seen* pending-in))
                            site)]
            [_ (raise-syntax-error 'pre-racket "expected (define-values formals expr) or (define-values formals : Type expr)" site)])]
         [(local-def-head? 'match-define)
          (when (eq? tier 'kernel)
            (raise-syntax-error 'pre-racket
                                "match-define is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                                site))
          (syntax-parse first
            [(_ pat rhs)
             (when (null? rest)
               (raise-syntax-error 'pre-racket
                                   "body cannot end with a definition; a final expression is required"
                                   site))
             (define rhs* (walk #'rhs ctx call))
             (define-values (pats* body*)
               (expand-pattern-arm (list #'pat) rest ctx call #:seen seen #:add-to-seen? #t #:pending-annots pending-annots))
             (datum->syntax first
                            (list #'match rhs* (datum->syntax first (list (car pats*) body*) site))
                            site)]
            [_ (raise-syntax-error 'pre-racket "expected (match-define pattern expr)" site)])]
         [(null? rest)
          (check-no-pending! pending-annots)
          (walk first ctx call)]
         [else
          (define first* (walk first ctx call))
          (define discard* (datum->syntax #f (fresh-name! '_) site))
          (datum->syntax first
                         (list #'let-values
                               (list (list discard* first*))
                               (walk-body rest ctx call seen pending-annots))
                         site)])]))
  (define (expand-pattern-arm pats-raw bodies ctx call #:seen [seen '()] #:add-to-seen? [add-to-seen? #f] #:pending-annots [pending-annots '()])
    (define arm-ctx (syntax-local-make-definition-context ctx))
    (define leaf-ids '())
    (define (normalize-tag-pat pat)
      (define pat-site (or (syntax-property pat source-key) call pat))
      (match (syntax->list pat)
        [(list (? identifier? head) k-stx) #:when (eq? (syntax-e head) 'tag)
         (check-not-host-racket-binding! head (or (syntax-property head source-key) call head) ctx)
         (define k (syntax-e k-stx))
         (unless (exact-nonnegative-integer? k)
           (raise-syntax-error 'pre-racket "tag pattern requires a non-negative integer literal"
                               (or (syntax-property k-stx source-key) call k-stx)))
         (datum->syntax pat
                        (list (datum->syntax head 'variant pat-site)
                              (datum->syntax k-stx k (or (syntax-property k-stx source-key) call k-stx))
                              (datum->syntax pat (list (datum->syntax head 'list pat-site)) pat-site))
                        pat-site)]
        [(list (? identifier? head) _ ...) #:when (eq? (syntax-e head) 'tag)
         (check-not-host-racket-binding! head (or (syntax-property head source-key) call head) ctx)
         (raise-syntax-error 'pre-racket "expected (tag k)" pat-site)]
        [_ pat]))
    (define (collect-leaves! raw-pat)
      (define pat (normalize-tag-pat raw-pat))
      (define pat-site (or (syntax-property pat source-key) call pat))
      (define d (syntax-e pat))
      (cond
        [(and (identifier? pat) (eq? (syntax-e pat) '_))
         (check-not-host-racket-binding! pat pat-site ctx)
         (void)]
        [(identifier? pat)
         (define leaf (internal-definition-context-add-scopes arm-ctx pat))
         (set! leaf-ids (cons leaf leaf-ids))]
        [(or (exact-integer? d) (boolean? d)) (void)]
        [(pair? d)
         (define head (car d))
         (unless (identifier? head)
           (raise-syntax-error 'pre-racket "expected a pattern identifier, literal, _, (variant k pat), (tag k), (list pat ...), or (ctor pat ...)"
                               pat-site))
         (check-not-host-racket-binding! head (or (syntax-property head source-key) call head) ctx)
         (define hsym (syntax-e head))
         (cond
           [(eq? hsym 'variant)
            (match (syntax->list pat)
              [(list _ k-stx sub-pat)
               (unless (exact-nonnegative-integer? (syntax-e k-stx))
                 (raise-syntax-error 'pre-racket "variant pattern tag must be a non-negative integer literal"
                                     (or (syntax-property k-stx source-key) call k-stx)))
               (collect-leaves! sub-pat)]
              [_ (raise-syntax-error 'pre-racket "expected (variant k pattern)" pat-site)])]
           [(eq? hsym 'list)
            (define-values (fixed-pats rest-pat) (parse-improper-syntax-list (cdr d)))
            (for ([sp (in-list fixed-pats)]) (collect-leaves! sp))
            (when rest-pat (collect-leaves! rest-pat))]
           [else
            (define parts (syntax->list pat))
            (unless parts
              (raise-syntax-error 'pre-racket "expected a proper list for struct pattern (ctor pattern ...)" pat-site))
            (for ([sp (in-list (cdr parts))]) (collect-leaves! sp))])]
        [else
         (raise-syntax-error 'pre-racket "expected a pattern identifier, literal, _, (variant k pat), (tag k), (list pat ...), or (ctor pat ...)"
                             pat-site)]))
    (define norm-pats (map normalize-tag-pat pats-raw))
    (for ([p (in-list norm-pats)]) (collect-leaves! p))
    (define leaves-in (reverse leaf-ids))
    (define seen-in (map (λ (s) (internal-definition-context-add-scopes arm-ctx s)) seen))
    (when add-to-seen?
      (check-body-duplicates! leaves-in seen-in call))
    (define renamed-leaves (bind-group! leaves-in arm-ctx call))
    (define remaining-renamed renamed-leaves)
    (define (rebuild-pat raw-pat)
      (define pat (normalize-tag-pat raw-pat))
      (define pat-site (or (syntax-property pat source-key) call pat))
      (define d (syntax-e pat))
      (cond
        [(and (identifier? pat) (eq? (syntax-e pat) '_))
         (datum->syntax pat '_ pat-site)]
        [(identifier? pat)
         (begin0 (car remaining-renamed)
           (set! remaining-renamed (cdr remaining-renamed)))]
        [(or (exact-integer? d) (boolean? d))
         (datum->syntax pat d pat-site)]
        [else
         (define head (car d))
         (define hsym (syntax-e head))
         (define head* (datum->syntax head hsym (or (syntax-property head source-key) call head)))
         (cond
           [(eq? hsym 'variant)
            (define parts (syntax->list pat))
            (define k-stx (cadr parts))
            (define k* (datum->syntax k-stx (syntax-e k-stx) (or (syntax-property k-stx source-key) call k-stx)))
            (datum->syntax pat (list head* k* (rebuild-pat (caddr parts))) pat-site)]
           [(eq? hsym 'list)
            (define-values (fixed-pats rest-pat) (parse-improper-syntax-list (cdr d)))
            (define fixed* (map rebuild-pat fixed-pats))
            (define tail* (if rest-pat (rebuild-pat rest-pat) '()))
            (datum->syntax pat
                           (cons head* (let loop ([xs fixed*])
                                         (if (null? xs) tail* (cons (car xs) (loop (cdr xs))))))
                           pat-site)]
           [else
            (define parts (syntax->list pat))
            (datum->syntax pat (cons head* (map rebuild-pat (cdr parts))) pat-site)])]))
    (define pats* (map rebuild-pat norm-pats))
    (define bodies-in
      (map (λ (b) (internal-definition-context-add-scopes arm-ctx b)) bodies))
    (define next-seen (if add-to-seen? (append leaves-in seen-in) '()))
    (define pending-in (scope-pending arm-ctx pending-annots))
    (values pats* (walk-body bodies-in arm-ctx call next-seen pending-in)))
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
          (walk (apply-pre-racket-rule rule #'head ctx form site)
                ctx site)]
         [else
          (check-not-host-racket-binding! #'head (or (syntax-property #'head source-key) site) ctx)
          (syntax-parse form
            #:datum-literals (let-values values list list->values if cond ann match match+ match* match-let* match-let*-values variant tag match/values apply inst-at view named-let set! set!-values
                              for/fold for/foldr for/vector in-range in-vector
                              put! take! swap! box-set! debox! drop-empty-vector! vector-push! vector-pop! vector-swap! vector-set!
                              begin let let* let*-values absurd and or : define define-values match-define define-syntax define-syntax-rule syntax-rules)
            [(kw:id . _)
             #:when (and (eq? tier 'kernel)
                         (or (memq (syntax-e #'kw)
                                   '(begin let let* let*-values absurd tag match+ match* match-let* match-let*-values match/values match-define apply cond and or define-syntax define-syntax-rule syntax-rules
                                     set!-values
                                     put! take! swap! box-set! debox! drop-empty-vector! vector-push! vector-pop! vector-swap! vector-set!
                                     for/fold for/foldr for/vector in-range in-vector))
                             (memq (syntax-e #'kw) list-op-names)
                             (hash-has-key? struct-bang-ops (syntax-e #'kw))))
             (raise-syntax-error 'pre-racket
                                 (format "~a is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                                         (syntax-e #'kw))
                                 site)]
            [(begin body ...+)
             (walk-body (syntax->list #'(body ...)) ctx call)]
            [(begin)
             (raise-syntax-error 'pre-racket "begin: bad syntax; requires at least one body expression" site)]
            [(define (fn:id . _) _ ...)
             (raise-syntax-error 'pre-racket
                                 "local function definitions are not supported; define top-level functions instead"
                                 site)]
            [(: . _)
             (if (eq? tier 'kernel)
                 (raise-syntax-error 'pre-racket
                                     "internal (: id Type) annotations are not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                                     site)
                 (raise-syntax-error 'pre-racket
                                     "internal (: id Type) is only allowed before (define id expr) in a body"
                                     site))]
            [(define . _)
             (raise-syntax-error 'pre-racket
                                 "define is only allowed as an internal definition followed by a body expression"
                                 site)]
            [(define-values . _)
             (raise-syntax-error 'pre-racket
                                 "define-values is only allowed as an internal definition followed by a body expression"
                                 site)]
            [(match-define . _)
             (raise-syntax-error 'pre-racket
                                 "match-define is only allowed as an internal definition followed by a body expression"
                                 site)]
            [(let-values parts ...)
             (syntax-parse #'(parts ...)
               [(([pat rhs]) body)
                (define rhs* (sub #'rhs))
                (define child (syntax-local-make-definition-context ctx))
                (define-values (fixed-raw rest-raw)
                  (cond
                    [(identifier? #'pat) (values '() #'pat)]
                    [else
                     (define-values (fps rp) (parse-improper-syntax-list #'pat))
                     (when (and rp (null? fps))
                       (raise-syntax-error 'pre-racket "expected (id ...), (id ...+ . rest), or id"
                                           (or (syntax-property #'pat source-key) call #'pat)))
                     (values fps rp)]))
                (for ([id (in-list (if rest-raw (append fixed-raw (list rest-raw)) fixed-raw))])
                  (unless (identifier? id)
                    (raise-syntax-error 'pre-racket "expected binding identifiers"
                                        (or (syntax-property id source-key) call id))))
                (define all-in
                  (map (λ (x) (internal-definition-context-add-scopes child x))
                       (if rest-raw (append fixed-raw (list rest-raw)) fixed-raw)))
                (define body-stx (internal-definition-context-add-scopes child #'body))
                (define all* (bind-group! all-in child call))
                (define pat*
                  (cond
                    [(and (null? fixed-raw) rest-raw) (car all*)]
                    [rest-raw
                     (let loop ([xs all*])
                       (if (null? (cddr xs))
                           (cons (car xs) (cadr xs))
                           (cons (car xs) (loop (cdr xs)))))]
                    [else all*]))
                (rebuild (list #'let-values (list (list pat* rhs*)) (walk body-stx child call)))]
               [_ (raise-syntax-error 'pre-racket
                                      "let-values requires exactly one binding and one body expression; use let*-values or begin for sequences"
                                      site)])]
            [(values arg ...)
             (rebuild (cons #'values (map sub (syntax->list #'(arg ...)))))]
            [(list arg ...)
             (rebuild (cons #'list (map sub (syntax->list #'(arg ...)))))]
            [(list->values arg)
             (rebuild (list #'list->values (sub #'arg)))]
            [(list->values arg ...)
             (raise-syntax-error 'pre-racket
                                 (format "list->values: expected 1 argument(s), got ~a"
                                         (length (syntax->list #'(arg ...))))
                                 site)]
            [(op:id arg ...)
             #:when (memq (syntax-e #'op) list-op-names)
             (define op-sym (syntax-e #'op))
             (define raw-args (syntax->list #'(arg ...)))
             (cond
               [(eq? op-sym 'cons)
                (unless (= (length raw-args) 2)
                  (raise-syntax-error 'pre-racket
                                      (format "cons: expected 2 argument(s), got ~a" (length raw-args))
                                      site))
                (rebuild (list #'op (sub (car raw-args)) (sub (cadr raw-args))))]
               [(eq? op-sym 'split-at)
                (unless (= (length raw-args) 2)
                  (raise-syntax-error 'pre-racket
                                      (format "split-at: expected 2 argument(s), got ~a" (length raw-args))
                                      site))
                (rebuild (list #'op (sub (car raw-args)) (sub (cadr raw-args))))]
               [(eq? op-sym 'append)
                (rebuild (cons #'op (map sub raw-args)))]
               [(eq? op-sym 'append*)
                (when (null? raw-args)
                  (raise-syntax-error 'pre-racket
                                      "append*: expected at least 1 argument(s), got 0"
                                      site))
                (rebuild (cons #'op (map sub raw-args)))]
               [else
                ;; flatten and c[ad]{1,4}r all take 1 argument
                (unless (= (length raw-args) 1)
                  (raise-syntax-error 'pre-racket
                                      (format "~a: expected 1 argument(s), got ~a" op-sym (length raw-args))
                                      site))
                (rebuild (list #'op (sub (car raw-args))))])]
            [(apply fn arg ...+)
             (define fn*
               (cond
                 [(identifier? #'fn)
                  (check-not-host-racket-binding! #'fn (or (syntax-property #'fn source-key) call #'fn) ctx)
                  (when (match (binding #'fn ctx) [(cons 'loop _) #t] [_ #f])
                    (raise-syntax-error 'pre-racket
                                        (format "named-let loop ~a cannot be called via apply; call it directly in tail position"
                                                (syntax-e #'fn))
                                        (or (syntax-property #'fn source-key) call #'fn)))
                  #'fn]
                 [(inst-at-head? #'fn) (walk-inst-at #'fn ctx call)]
                 [else (raise-syntax-error 'pre-racket "apply requires a function name or (inst-at ...)"
                                           (or (syntax-property #'fn source-key) call #'fn))]))
             (rebuild (list* #'apply fn* (map sub (syntax->list #'(arg ...)))))]
            [(apply . _)
             (raise-syntax-error 'pre-racket "expected (apply f arg ... xs)" site)]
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
            [(variant parts ...)
             (syntax-parse #'(parts ...)
               [(k arg)
                (define tag (syntax-e #'k))
                (unless (exact-nonnegative-integer? tag)
                  (raise-syntax-error 'pre-racket "variant requires a non-negative integer literal tag"
                                      (or (syntax-property #'k source-key) call #'k)))
                (rebuild (list #'variant
                               (datum->syntax #'k tag (or (syntax-property #'k source-key) call #'k))
                               (sub #'arg)))]
               [_ (raise-syntax-error 'pre-racket "expected (variant k expr)" site)])]
            [(match parts ...)
             (syntax-parse #'(parts ...)
               [(scrutinee arm ...)
                (define scrutinee* (sub #'scrutinee))
                (define arms*
                  (for/list ([arm (in-list (syntax->list #'(arm ...)))])
                    (define arm-site (or (syntax-property arm source-key) call arm))
                    (syntax-parse arm
                      [(pat body ...)
                       (define bodies (syntax->list #'(body ...)))
                       (when (null? bodies)
                         (raise-syntax-error 'pre-racket "match branch requires at least one body expression" arm-site))
                       (when (eq? tier 'kernel)
                         (syntax-parse #'pat
                           #:datum-literals (variant)
                           [(variant k:nat id:id)
                            #:when (not (eq? (syntax-e #'id) '_))
                            (void)]
                           [_
                            (raise-syntax-error 'pre-racket
                                                "in pre-racket/kernel, match clauses must be [(variant k id) body ...]"
                                                (or (syntax-property #'pat source-key) call #'pat))]))
                       (define-values (pats* body*)
                         (expand-pattern-arm (list #'pat) bodies ctx call))
                       (datum->syntax arm (list (car pats*) body*) arm-site)]
                      [_ (raise-syntax-error 'pre-racket "expected [pattern body ...+]" arm-site)])))
                (rebuild (list* #'match scrutinee* arms*))]
               [_ (raise-syntax-error 'pre-racket "expected (match expr [pattern body ...+] ...)"
                                      site)])]
            [(match+ parts ...)
             (syntax-parse #'(parts ...)
               [(scrutinee arm ...)
                (define scrutinee* (sub #'scrutinee))
                (define arms*
                  (for/list ([arm (in-list (syntax->list #'(arm ...)))])
                    (define arm-site (or (syntax-property arm source-key) call arm))
                    (syntax-parse arm
                      [(pat body ...)
                       (define bodies (syntax->list #'(body ...)))
                       (when (null? bodies)
                         (raise-syntax-error 'pre-racket "match+ branch requires at least one body expression" arm-site))
                       (define-values (pats* body*)
                         (expand-pattern-arm (list #'pat) bodies ctx call))
                       (datum->syntax arm (list (car pats*) body*) arm-site)]
                      [_ (raise-syntax-error 'pre-racket "expected [pattern body ...+]" arm-site)])))
                (rebuild (list* #'match+ scrutinee* arms*))]
               [_ (raise-syntax-error 'pre-racket "expected (match+ expr [pattern body ...+] ...)"
                                      site)])]
            [(named-let parts ...)
             (syntax-parse #'(parts ...)
               [(name:id (nat-spec ...) (bind-spec ...) (~datum :) ret-type body ...+)
                (when (or (reserved-name? (syntax-e #'name)) (eq? (syntax-e #'name) '_))
                  (raise-syntax-error 'pre-racket
                                      (format "invalid named-let loop name: ~a" (syntax-e #'name))
                                      (or (syntax-property #'name source-key) call #'name)))
                (define nat-specs
                  (for/list ([ns (in-list (syntax->list #'(nat-spec ...)))])
                    (define nsite (or (syntax-property ns source-key) call ns))
                    (syntax-parse ns
                      [(nid:id (~datum :) (~datum Nat)) #'nid]
                      [_ (raise-syntax-error 'pre-racket "expected [n : Nat] in named-let" nsite)])))
                (define bind-specs
                  (for/list ([bs (in-list (syntax->list #'(bind-spec ...)))])
                    (define bsite (or (syntax-property bs source-key) call bs))
                    (syntax-parse bs
                      [(xid:id (~datum :) ty init) (list #'xid #'ty #'init bsite)]
                      [_ (raise-syntax-error 'pre-racket "expected [x : Type init] in named-let" bsite)])))
                ;; Evaluate init expressions in outer scope left-to-right before loop binders exist.
                (define inits* (for/list ([bs (in-list bind-specs)]) (sub (caddr bs))))
                ;; Introduce local Nat parameters in a child context.
                (define nat-child (syntax-local-make-definition-context ctx))
                (define seen-nats '())
                (define nat-specs*
                  (for/list ([nid (in-list nat-specs)])
                    (define nid-in (internal-definition-context-add-scopes nat-child nid))
                    (define nbinder (syntax-local-identifier-as-binding nid-in nat-child))
                    (when (ormap (λ (prev) (bound-identifier=? prev nbinder)) seen-nats)
                      (raise-syntax-error 'pre-racket
                                          (format "duplicate Nat parameter in named-let: ~a" (syntax-e nid))
                                          (or (syntax-property nid source-key) call nid)))
                    (set! seen-nats (cons nbinder seen-nats))
                    (define nsym (fresh-name! (syntax-e nid)))
                    (syntax-local-bind-syntaxes (list nbinder) #`(quote (nat . #,nsym)) nat-child)
                    (define nid* (datum->syntax nid nsym (or (syntax-property nid source-key) call nid)))
                    (datum->syntax nid (list nid* #': #'Nat) (or (syntax-property nid source-key) call nid))))
                ;; Rewrite parameter types and return type in nat-child (seeing local Nat params + outer vars).
                (define param-types*
                  (for/list ([bs (in-list bind-specs)])
                    (define ty-in (internal-definition-context-add-scopes nat-child (cadr bs)))
                    (rewrite-refine-type ty-in nat-child call)))
                (define ret-type*
                  (rewrite-refine-type (internal-definition-context-add-scopes nat-child #'ret-type)
                                       nat-child call))
                ;; Bind loop name and loop state variables in body-ctx (child of nat-child).
                (define body-ctx (syntax-local-make-definition-context nat-child))
                (define name-in (internal-definition-context-add-scopes body-ctx #'name))
                (define name-binder (syntax-local-identifier-as-binding name-in body-ctx))
                (define loop-sym (fresh-name! (syntax-e #'name)))
                (syntax-local-bind-syntaxes (list name-binder) #`(quote (loop . #,loop-sym)) body-ctx)
                (define name* (datum->syntax #'name loop-sym (or (syntax-property #'name source-key) call #'name)))
                (define param-raw-in
                  (for/list ([bs (in-list bind-specs)])
                    (define xid (car bs))
                    (define xid-in (internal-definition-context-add-scopes body-ctx xid))
                    (when (bound-identifier=? (syntax-local-identifier-as-binding xid-in body-ctx) name-binder)
                      (raise-syntax-error 'pre-racket
                                          (format "named-let parameter ~a cannot shadow loop name" (syntax-e xid))
                                          (or (syntax-property xid source-key) call xid)))
                    xid-in))
                (define param-ids* (bind-group! param-raw-in body-ctx call))
                (define binds*
                  (for/list ([pid* (in-list param-ids*)]
                             [ty* (in-list param-types*)]
                             [init* (in-list inits*)]
                             [bs (in-list bind-specs)])
                    (datum->syntax (car bs) (list pid* #': ty* init*) (cadddr bs))))
                (define bodies-in
                  (map (λ (b) (internal-definition-context-add-scopes body-ctx b))
                       (syntax->list #'(body ...))))
                (rebuild (list #'named-let name* nat-specs* binds* #': ret-type*
                               (walk-body bodies-in body-ctx call)))]
               [_ (raise-syntax-error 'pre-racket
                                      "expected (named-let name ([n : Nat] ...) ([x : Type init] ...) : ReturnType body ...+)"
                                      site)])]
            [(set! target rhs)
             (unless (identifier? #'target)
               (raise-syntax-error 'pre-racket "set! target must be a local variable identifier"
                                   (or (syntax-property #'target source-key) call #'target)))
             (define tsite (or (syntax-property #'target source-key) call #'target))
             (check-not-host-racket-binding! #'target tsite ctx)
             (when (or (reserved-name? (syntax-e #'target)) (eq? (syntax-e #'target) '_))
               (raise-syntax-error 'pre-racket
                                   (format "set! target must be a local variable identifier, got ~a" (syntax-e #'target))
                                   tsite))
             (define tb (binding #'target ctx))
             (when (and (pair? tb) (eq? (car tb) 'loop))
               (raise-syntax-error 'pre-racket
                                   (format "cannot set! named-let loop name ~a" (syntax-e #'target))
                                   tsite))
             (unless (symbol? tb)
               (raise-syntax-error 'pre-racket
                                   (format "set! target must be a local lexical variable: ~a" (syntax-e #'target))
                                   tsite))
             (define target* (datum->syntax #'target tb tsite))
             (rebuild (list #'set! target* (sub #'rhs)))]
            [(set! . _)
             (raise-syntax-error 'pre-racket "expected (set! id expr)" site)]
            [(set!-values targets rhs)
             (define target-list (syntax->list #'targets))
             (unless target-list
               (raise-syntax-error 'pre-racket "expected (set!-values (id ...) expr)" site))
             (define seen (make-hasheq))
             (define target-entries
               (for/list ([target (in-list target-list)])
                 (define tsite (or (syntax-property target source-key) call target))
                 (unless (identifier? target)
                   (raise-syntax-error 'pre-racket "set!-values target must be a local variable identifier" tsite))
                 (check-not-host-racket-binding! target tsite ctx)
                 (when (or (reserved-name? (syntax-e target)) (eq? (syntax-e target) '_))
                   (raise-syntax-error 'pre-racket
                                       (format "set!-values target must be a local variable identifier, got ~a"
                                               (syntax-e target))
                                       tsite))
                 (define tb (binding target ctx))
                 (when (and (pair? tb) (eq? (car tb) 'loop))
                   (raise-syntax-error 'pre-racket
                                       (format "cannot set!-values named-let loop name ~a" (syntax-e target))
                                       tsite))
                 (unless (symbol? tb)
                   (raise-syntax-error 'pre-racket
                                       (format "set!-values target must be a local lexical variable: ~a"
                                               (syntax-e target))
                                       tsite))
                 (when (hash-has-key? seen tb)
                   (raise-syntax-error 'pre-racket
                                       (format "duplicate target in set!-values: ~a" (syntax-e target))
                                       tsite))
                 (hash-set! seen tb #t)
                 (cons (datum->syntax target tb tsite) tsite)))
             (define rhs* (sub #'rhs))
             (define void-expr (datum->syntax form (list (datum->syntax form 'void site)) site))
             (define tmps
               (for/list ([entry (in-list target-entries)])
                 (datum->syntax form (gensym 'sv) (cdr entry))))
             (define body-expr
               (for/fold ([acc void-expr])
                         ([entry (in-list (reverse target-entries))]
                          [tmp (in-list (reverse tmps))])
                 (define tsite (cdr entry))
                 (define set-expr (datum->syntax form (list (datum->syntax form 'set! tsite) (car entry) tmp) tsite))
                 (define v2v-expr (datum->syntax form (list (datum->syntax form 'void->values tsite) set-expr) tsite))
                 (datum->syntax form
                                (list (datum->syntax form 'let-values site)
                                      (list (list '() v2v-expr))
                                      acc)
                                site)))
             (rebuild (list (datum->syntax form 'let-values site)
                            (list (list tmps rhs*))
                            body-expr))]
            [(set!-values . _)
             (raise-syntax-error 'pre-racket "expected (set!-values (id ...) expr)" site)]
            [(in-range . _)
             (raise-syntax-error 'pre-racket
                                 "in-range can only be used as a sequence clause in for/fold, for/foldr, or for/vector"
                                 site)]
            [(in-vector . _)
             (raise-syntax-error 'pre-racket
                                 "in-vector can only be used as a sequence clause in for/fold, for/foldr, or for/vector"
                                 site)]
            [(for-head:id parts ...)
             #:when (memq (syntax-e #'for-head) '(for/fold for/foldr for/vector))
             (define fh (syntax-e #'for-head))
             (define (walk-seq-clause seq-stx)
               (define ssite (or (syntax-property seq-stx source-key) call seq-stx))
               (syntax-parse seq-stx
                 [(h:id . _)
                  (check-not-host-racket-binding! #'h (or (syntax-property #'h source-key) ssite) ctx)]
                 [_ (void)])
               (syntax-parse seq-stx
                 #:datum-literals (in-range in-vector)
                 [(in-range e1)
                  (datum->syntax seq-stx (list #'in-range (sub #'e1)) ssite)]
                 [(in-range e1 e2)
                  (datum->syntax seq-stx (list #'in-range (sub #'e1) (sub #'e2)) ssite)]
                 [(in-range e1 e2 e3)
                  (datum->syntax seq-stx (list #'in-range (sub #'e1) (sub #'e2) (sub #'e3)) ssite)]
                 [(in-range . _)
                  (raise-syntax-error 'pre-racket "expected (in-range end), (in-range start end), or (in-range start end step)" ssite)]
                 [(in-vector v)
                  (datum->syntax seq-stx (list #'in-vector (sub #'v)) ssite)]
                 [(in-vector v e1 e2)
                  (datum->syntax seq-stx (list #'in-vector (sub #'v) (sub #'e1) (sub #'e2)) ssite)]
                 [(in-vector . _)
                  (raise-syntax-error 'pre-racket "expected (in-vector vec) or (in-vector vec start stop)" ssite)]
                 [_ (sub seq-stx)]))
             (define (parse-seq-clauses seqs-stx)
               (define seq-list (syntax->list seqs-stx))
               (when (or (not seq-list) (null? seq-list))
                 (raise-syntax-error 'pre-racket (format "~a requires at least one [pat seq] clause" fh) site))
               (for/list ([cl (in-list seq-list)])
                 (define csite (or (syntax-property cl source-key) call cl))
                 (syntax-parse cl
                   [(pat seq-expr) (list #'pat (walk-seq-clause #'seq-expr) cl csite)]
                   [_ (raise-syntax-error 'pre-racket (format "expected [pat seq] clause in ~a" fh) csite)])))
             (cond
               [(eq? fh 'for/vector)
                (syntax-parse #'(parts ...)
                  [(#:length len-e seqs body1 body ...)
                   (define len* (sub #'len-e))
                   (define seq-infos (parse-seq-clauses #'seqs))
                   (define-values (pats* body*)
                     (expand-pattern-arm (map car seq-infos) (syntax->list #'(body1 body ...)) ctx call))
                   (define seqs*
                     (for/list ([info (in-list seq-infos)] [pat* (in-list pats*)])
                       (datum->syntax (caddr info) (list pat* (cadr info)) (cadddr info))))
                   (rebuild (list #'for-head '#:length len* seqs* body*))]
                  [(seqs body1 body ...)
                   #:when (not (keyword? (syntax-e #'seqs)))
                   (define seq-infos (parse-seq-clauses #'seqs))
                   (define-values (pats* body*)
                     (expand-pattern-arm (map car seq-infos) (syntax->list #'(body1 body ...)) ctx call))
                   (define seqs*
                     (for/list ([info (in-list seq-infos)] [pat* (in-list pats*)])
                       (datum->syntax (caddr info) (list pat* (cadr info)) (cadddr info))))
                   (rebuild (list #'for-head seqs* body*))]
                  [_ (raise-syntax-error 'pre-racket
                                         "expected (for/vector [#:length cap] ([pat seq] ...+) body ...+)"
                                         site)])]
               [else
                (define (expand-fold accs-stx len-stx seqs-stx bodies-list)
                  (define acc-list (syntax->list accs-stx))
                  (unless acc-list
                    (raise-syntax-error 'pre-racket (format "expected accumulator list ([pat init] ...) in ~a" fh) site))
                  (define acc-infos
                    (for/list ([cl (in-list acc-list)])
                      (define csite (or (syntax-property cl source-key) call cl))
                      (syntax-parse cl
                        #:datum-literals (:)
                        [(acc-id:id : ty init-e)
                         (define ann-init
                           (datum->syntax cl
                                          (list (datum->syntax cl 'ann csite) #'init-e #'ty)
                                          csite))
                         (list #'acc-id (sub ann-init) cl csite)]
                        [(pat init-e) (list #'pat (sub #'init-e) cl csite)]
                        [_ (raise-syntax-error 'pre-racket (format "expected [pat init] accumulator clause in ~a" fh) csite)])))
                  (define len* (and len-stx (sub len-stx)))
                  (define seq-infos (parse-seq-clauses seqs-stx))
                  (define all-raw-pats (append (map car acc-infos) (map car seq-infos)))
                  (define-values (all-pats* body*)
                    (expand-pattern-arm all-raw-pats bodies-list ctx call))
                  (define k (length acc-infos))
                  (define acc-pats* (take all-pats* k))
                  (define seq-pats* (drop all-pats* k))
                  (define accs*
                    (for/list ([info (in-list acc-infos)] [pat* (in-list acc-pats*)])
                      (datum->syntax (caddr info) (list pat* (cadr info)) (cadddr info))))
                  (define seqs*
                    (for/list ([info (in-list seq-infos)] [pat* (in-list seq-pats*)])
                      (datum->syntax (caddr info) (list pat* (cadr info)) (cadddr info))))
                  (if len*
                      (rebuild (list #'for-head accs* '#:length len* seqs* body*))
                      (rebuild (list #'for-head accs* seqs* body*))))
                (syntax-parse #'(parts ...)
                  [(accs #:length len-e seqs body1 body ...)
                   (expand-fold #'accs #'len-e #'seqs (syntax->list #'(body1 body ...)))]
                  [(accs seqs body1 body ...)
                   #:when (not (keyword? (syntax-e #'seqs)))
                   (expand-fold #'accs #f #'seqs (syntax->list #'(body1 body ...)))]
                  [_ (raise-syntax-error 'pre-racket
                                         (format "expected (~a ([acc-pat init] ...) [#:length len] ([seq-pat seq] ...+) body ...+)" fh)
                                         site)])])]
            [(op:id parts ...)
             #:when (or (memq (syntax-e #'op)
                              '(put! take! swap! box-set! debox! drop-empty-vector!
                                vector-push! vector-pop! vector-swap! vector-set!))
                        (hash-has-key? struct-bang-ops (syntax-e #'op)))
             (define op-sym (syntax-e #'op))
             (define expected-arity
               (hash-ref struct-bang-ops op-sym
                         (λ ()
                           (case op-sym
                             [(take! debox! drop-empty-vector!) 1]
                             [(put! swap! box-set! vector-pop!) 2]
                             [(vector-push! vector-swap! vector-set!) 3]))))
             (define arg-list (syntax->list #'(parts ...)))
             (unless (= (length arg-list) expected-arity)
               (raise-syntax-error 'pre-racket
                                   (format "~a: expected ~a argument(s), got ~a"
                                           op-sym expected-arity (length arg-list))
                                   site))
             (define target (car arg-list))
             (define tsite (or (syntax-property target source-key) call target))
             (unless (identifier? target)
               (raise-syntax-error 'pre-racket
                                   (format "~a: first argument must be a local variable identifier" op-sym)
                                   tsite))
             (check-not-host-racket-binding! target tsite ctx)
             (when (or (reserved-name? (syntax-e target)) (eq? (syntax-e target) '_))
               (raise-syntax-error 'pre-racket
                                   (format "~a: first argument must be a local variable identifier, got ~a"
                                           op-sym (syntax-e target))
                                   tsite))
             (define tb (binding target ctx))
             (when (and (pair? tb) (eq? (car tb) 'loop))
               (raise-syntax-error 'pre-racket
                                   (format "~a: cannot mutate named-let loop name ~a" op-sym (syntax-e target))
                                   tsite))
             (unless (symbol? tb)
               (raise-syntax-error 'pre-racket
                                   (format "~a: first argument must be a local lexical variable: ~a"
                                           op-sym (syntax-e target))
                                   tsite))
             (define target* (datum->syntax target tb tsite))
             (rebuild (list* #'op target* (map sub (cdr arg-list))))]
            [(_ arg ...)
             (define head-b (binding #'head ctx))
             (define head*
               (match head-b
                 [(cons 'loop loop-sym)
                  (datum->syntax #'head loop-sym (or (syntax-property #'head source-key) call #'head))]
                 [_ #'head]))
             (rebuild (cons head* (map sub (syntax->list #'(arg ...)))))]
            [_ (raise-syntax-error 'pre-racket "invalid expression" site)])])]
      [(head-form arg ...) #:when (inst-at-head? #'head-form)
       (rebuild (cons (walk-inst-at #'head-form ctx call) (map sub (syntax->list #'(arg ...)))))]
      [_ (raise-syntax-error 'pre-racket "invalid expression" site)]))
  (define ctx (syntax-local-make-definition-context nat-ctx))
  (syntax-parse (internal-definition-context-add-scopes
                 ctx
                 (internal-definition-context-add-scopes nat-ctx (mark-source def)))
    [((~datum define) (name:id . formals) body ...+)
     (define-values (raw-params raw-rest) (parse-improper-syntax-list #'formals))
     (define all-raw (if raw-rest (append raw-params (list raw-rest)) raw-params))
     (define has-pattern? (not (andmap identifier? all-raw)))
     (when (and has-pattern? (eq? tier 'kernel))
       (raise-syntax-error 'pre-racket
                           "parameter destructuring in define is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                           def))
     (define destructure-clauses '())
     (define formal-ids
       (for/list ([p (in-list all-raw)])
         (if (identifier? p)
             p
             (let ([tmp (internal-definition-context-add-scopes
                         ctx (datum->syntax #'name (gensym 'arg) p))])
               (set! destructure-clauses (cons (list p tmp) destructure-clauses))
               tmp))))
     (define bound-ids (bind-group! formal-ids ctx))
     (define-values (params* rest*)
       (if raw-rest
           (values (take bound-ids (length raw-params)) (last bound-ids))
           (values bound-ids #f)))
     (define header*
       (datum->syntax #'name
                      (cons #'name
                            (if rest*
                                (let loop ([xs params*])
                                  (if (null? xs) rest* (cons (car xs) (loop (cdr xs)))))
                                params*))
                      def))
     (define bodies (syntax->list #'(body ...)))
     (define body-expr
       (if (null? destructure-clauses)
           (walk-body bodies ctx #f)
           (let ([wrapped (datum->syntax
                           def
                           (list* (datum->syntax def 'match-let* def)
                                  (datum->syntax def (reverse destructure-clauses) def)
                                  bodies)
                           def)])
             (walk wrapped ctx #f))))
     (datum->syntax def (list #'define header* body-expr) def)]
    [_ def]))

(define (desugar-define/match forms tier)
  (for/list ([form (in-list forms)])
    (syntax-parse form
      [((~datum define/match) (name:id param ...) clause ...)
       (when (eq? tier 'kernel)
         (raise-syntax-error 'pre-racket
                             "define/match is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                             form))
       (define params (syntax->list #'(param ...)))
       (for ([p (in-list params)])
         (unless (identifier? p)
           (raise-syntax-error 'pre-racket "define/match parameters must be plain identifiers" p)))
       (datum->syntax form
                      (list (datum->syntax form 'define form)
                            (datum->syntax form (cons #'name params) form)
                            (datum->syntax form
                                           (list* (datum->syntax form 'match* form)
                                                  (datum->syntax form params form)
                                                  (syntax->list #'(clause ...)))
                                           form))
                      form)]
      [((~datum define/match) . _)
       (when (eq? tier 'kernel)
         (raise-syntax-error 'pre-racket
                             "define/match is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                             form))
       (raise-syntax-error 'pre-racket "expected (define/match (name arg ...) clause ...+)" form)]
      [_ form])))

(define (expand-module forms #:tier [tier (current-pre-racket-tier)])
  (define forms* (desugar-define/match forms tier))
  (define top-level-names (collect-top-level-names forms*))
  (define sig-erased-ids (collect-sig-erased-ids forms*))
  (define struct-bang-ops (collect-struct-bang-ops forms* tier))
  (for/list ([form (in-list forms*)])
    (syntax-parse form
      [((~datum define) . _) (expand-definition form top-level-names sig-erased-ids struct-bang-ops tier)]
      [_ form])))
