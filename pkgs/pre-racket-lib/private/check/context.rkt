#lang racket/base

(require racket/list
         racket/match
         racket/set
         "../ast.rkt"
         "../structs.rkt"
         "../refine.rkt"
         "../types.rkt")

(provide (struct-out checked-module)
         (struct-out check-result)
         live-result
         dead-result
         result-live?
         result-dead?
         result-has-shape?
         types->check-result
         (struct-out rpat-wild)
         (struct-out rpat-bind)
         (struct-out rpat-lit)
         (struct-out rpat-variant)
         (struct-out rpat-list)
         (struct-out rpat-struct)
         (struct-out loop-info)
         (struct-out checked-loop-type)
         (struct-out bstate-live)
         (struct-out bstate-consumed)
         (struct-out bstate-acquired)
         (struct-out check-ctx)
         make-check-ctx
         ctx-infer
         fresh-unknown!
         fresh-nat-unknown!
         fresh-prov-unknown!
         add-expression!
         add-instance!
         add-vector-cap!
         add-fallback!
         add-view-exit!
         add-set-writability-check!
         add-copy-check!
         current-gamma
         gamma-with-extra
         state-ref
         state-set!
         state-remove!
         fresh-version
         definitely-linear-type?
         resolve-nat
         nat-unresolved?
         nat-occurs?
         resolve-refine-pred
         refine-pred-unresolved?
         resolve-prov
         prov-unresolved?
         prov-occurs?
         prov-contains-split-id?
         type-contains-split-id?
         gamma-add-slice-bounds
         gamma-add-binder
         gamma-add-binders
         value-refinement-fact
         subst-refine-pred-bindings
         walk
         resolve
         walk-norm
         unresolved?
         occurs?
         dead-expr?
         sum-arm-count
         sum-arm-type
         sum-arm-uninhabited?
         sum-active-count
         sum-active-tags
         record-synth-expr!
         rewrite-dead-match!
         lookup-struct-pack-ctor
         flatten-and-conjuncts
         wrap-branch-moves!
         wrap-with-locals!
         subst-type-bindings
         clone-pattern
         clone-expr
         nat-only-lin?
         split-at-expr?
         copy-expr-metadata!)

(struct checked-module (definitions operations results dead resolved-matches vector-sizes) #:transparent)

;; Unified expression checking result:
;; - (check-result #f types): live return with known channel shape `types`
;; - (check-result #t types): non-returning (Dead) with known annotated shape `types`
;; - (check-result #t #f):    non-returning (Dead) with unknown shape (bare bottom)
(struct check-result (dead? types) #:transparent)

(define (live-result types) (check-result #f types))
(define (dead-result [types #f]) (check-result #t types))
(define (result-live? r) (not (check-result-dead? r)))
(define (result-dead? r) (check-result-dead? r))
(define (result-has-shape? r) (list? (check-result-types r)))
(define (types->check-result raw)
  (if (eq? raw 'dead) (dead-result) (live-result raw)))

;; Resolved/validated match patterns produced by `resolve-pattern!` and consumed
;; by `compile-matrix` without duplicating constructor, projection, or arity checks.
(struct rpat-wild (source) #:transparent)
(struct rpat-bind (binder type source) #:transparent)
(struct rpat-lit (val source) #:transparent)
(struct rpat-variant (tag subpat arm-type source) #:transparent)
(struct rpat-list (subpats rest-pat elem-types source) #:transparent)
(struct rpat-struct (ctor unpack-name viewing? subpats field-types source) #:transparent)

;; Active named-let descriptor for strict tail-position back-edge checking.
(struct loop-info (binder nat-names param-types-template body-ret-types ret-types-template) #:transparent)

;; Flow-sensitive lexical binder state inside check-types:
;; - (bstate-live version type): live value version (binding?) with current type
;; - (bstate-consumed):          consumed linear binder (unreadable, rebindable via set!)
;; - (bstate-acquired):          temporarily acquired by an in-place ! op while checking remaining args
(struct bstate-live (version type) #:transparent)
(struct bstate-consumed (last-ver last-ty) #:transparent)
(struct bstate-acquired () #:transparent)

;; Marker used only by generated for-loop annotations whose term references
;; were already resolved by the checker (not by the surface parser).
(struct checked-loop-type (type) #:transparent)

;; Explicit per-definition checker state threaded through all check submodules.
(struct check-ctx
  (schemes
   operations
   results
   dead
   resolved-matches
   vector-sizes
   rewritten
   current-rigid-types
   links
   nat-links
   nat-origins
   prov-links
   prov-origins
   var-seqs
   nat-seq
   var-seq
   current-split-kappa
   expressions
   instances
   vector-caps
   fallbacks
   view-exits
   current-frozen
   current-tail-loop
   current-loop-inaccessible
   current-deferred-refines
   current-loop-immutable
   state-cell
   extra-gamma-cell
   set-writability-checks
   copy-checks
   version-owners
   loop-param-types
   expr-vals
   bool-facts
   binder-bool-facts
   infer-proc)
  #:mutable #:transparent)

(define (make-check-ctx schemes operations results dead resolved-matches vector-sizes rigid-types)
  (check-ctx schemes
             operations
             results
             dead
             resolved-matches
             vector-sizes
             (make-hasheq)
             (make-parameter rigid-types)
             (make-hasheq)
             (make-hasheq)
             (make-hasheq)
             (make-hasheq)
             (make-hasheq)
             (make-hasheq)
             0
             0
             (make-parameter #f)
             '()
             '()
             '()
             '()
             '()
             (make-parameter (seteq))
             (make-parameter #f)
             (make-parameter (seteq))
             (make-parameter #f)
             (make-parameter (seteq))
             (box (hasheq))
             (box '())
             '()
             '()
             (make-hasheq)
             (make-hasheq)
             (make-hasheq)
             (make-hasheq)
             (make-hasheq)
             #f))

(define (ctx-infer ctx expr env [expected #f] [reachable? #t] [gamma-in '()])
  ((check-ctx-infer-proc ctx) expr env expected reachable? gamma-in))

(define (fresh-unknown! ctx)
  (define u (unknown))
  (define seq (add1 (check-ctx-var-seq ctx)))
  (set-check-ctx-var-seq! ctx seq)
  (hash-set! (check-ctx-var-seqs ctx) u seq)
  u)

(define (fresh-nat-unknown! ctx gamma reachable?)
  (define nu (nat-unknown))
  (define seq (add1 (check-ctx-nat-seq ctx)))
  (set-check-ctx-nat-seq! ctx seq)
  (hash-set! (check-ctx-nat-origins ctx) nu (list (current-gamma ctx gamma) reachable? seq))
  nu)

(define (fresh-prov-unknown! ctx reachable?)
  (define pu (prov-unknown))
  (define seq (add1 (check-ctx-var-seq ctx)))
  (set-check-ctx-var-seq! ctx seq)
  (hash-set! (check-ctx-var-seqs ctx) pu seq)
  (hash-set! (check-ctx-prov-origins ctx) pu (list reachable? seq))
  pu)

(define (add-expression! ctx e)
  (set-check-ctx-expressions! ctx (cons e (check-ctx-expressions ctx))))

(define (add-instance! ctx inst)
  (set-check-ctx-instances! ctx (cons inst (check-ctx-instances ctx))))

(define (add-vector-cap! ctx cap)
  (set-check-ctx-vector-caps! ctx (cons cap (check-ctx-vector-caps ctx))))

(define (add-fallback! ctx fb)
  (set-check-ctx-fallbacks! ctx (cons fb (check-ctx-fallbacks ctx))))

(define (add-view-exit! ctx ve)
  (set-check-ctx-view-exits! ctx (cons ve (check-ctx-view-exits ctx))))

(define (add-set-writability-check! ctx chk)
  (set-check-ctx-set-writability-checks! ctx (cons chk (check-ctx-set-writability-checks ctx))))

(define (add-copy-check! ctx chk)
  (set-check-ctx-copy-checks! ctx (cons chk (check-ctx-copy-checks ctx))))

(define (current-gamma ctx gamma)
  (gamma-with-extra gamma (unbox (check-ctx-extra-gamma-cell ctx))))

(define (gamma-with-extra gamma extra)
  (if (null? extra)
      gamma
      (for/fold ([g gamma]) ([p (in-list extra)])
        (if (memq p g) g (cons p g)))))

(define (state-ref ctx b)
  (hash-ref (unbox (check-ctx-state-cell ctx)) b #f))

(define (state-set! ctx b bs)
  (define cell (check-ctx-state-cell ctx))
  (set-box! cell (hash-set (unbox cell) b bs)))

(define (state-remove! ctx b)
  (define cell (check-ctx-state-cell ctx))
  (set-box! cell (hash-remove (unbox cell) b)))

(define (fresh-version ctx b src)
  (define v (binding (binding-name b) src))
  (define vo (check-ctx-version-owners ctx))
  (hash-set! vo v (hash-ref vo b b))
  v)

(define (definitely-linear-type? ctx type [seen '()])
  (match (walk-norm ctx type)
    [(or `(Box ,_) `(EBox ,_) `(Slice ,_ ,_ ,_ ,_) (rigid _ 'Type) (rigid _ 'Word)) #t]
    [`(View ,_) #f]
    [(or 'i32 'Boolean (? refine-type?) (? exact-nonnegative-integer?) (rigid _ 'Copy) (? unknown?)) #f]
    [`(List ,parts ...) (ormap (λ (p) (definitely-linear-type? ctx p seen)) parts)]
    [`(⊕ ,arms ...) (ormap (λ (a) (definitely-linear-type? ctx a seen)) arms)]
    [`(,(? nominal-struct-head? head) ,args ...)
     (and (not (member type seen))
          (ormap (λ (f) (definitely-linear-type? ctx f (cons type seen)))
                 (nominal-instantiated-fields head args)))]
    [_ #f]))

(define (resolve-nat ctx expr)
  (define nat-links (check-ctx-nat-links ctx))
  (for/fold ([acc (lin-const (lin-expr-const expr))]) ([(v k) (in-hash (lin-expr-terms expr))])
    (define repl
      (if (nat-unknown? v)
          (let ([linked (hash-ref nat-links v #f)])
            (if linked (resolve-nat ctx linked) (lin-var v)))
          (lin-var v)))
    (lin-add acc (lin-scale k repl))))

(define (nat-unresolved? ctx expr)
  (for/or ([v (in-hash-keys (lin-expr-terms (resolve-nat ctx expr)))])
    (nat-unknown? v)))

(define (nat-occurs? ctx var expr)
  (hash-has-key? (lin-expr-terms (resolve-nat ctx expr)) var))

(define (resolve-refine-pred ctx pred)
  (let loop ([p pred])
    (match p
      [(refine-idx expr) (refine-idx (resolve-nat ctx expr))]
      [(cons a d) (cons (loop a) (loop d))]
      [_ p])))

(define (refine-pred-unresolved? ctx pred)
  (let loop ([p pred])
    (match p
      [(refine-idx expr) (nat-unresolved? ctx expr)]
      [(cons a d) (or (loop a) (loop d))]
      [_ #f])))

(define (resolve-prov ctx p)
  (define prov-links (check-ctx-prov-links ctx))
  (match p
    [(? prov-unknown?)
     (define linked (hash-ref prov-links p #f))
     (if linked (resolve-prov ctx linked) p)]
    [(prov-left id parent) (prov-left id (resolve-prov ctx parent))]
    [(prov-right id parent) (prov-right id (resolve-prov ctx parent))]
    [_ p]))

(define (prov-unresolved? ctx p)
  (match (resolve-prov ctx p)
    [(? prov-unknown?) #t]
    [(prov-left _ parent) (prov-unresolved? ctx parent)]
    [(prov-right _ parent) (prov-unresolved? ctx parent)]
    [_ #f]))

(define (prov-occurs? ctx u p)
  (match (resolve-prov ctx p)
    [(? prov-unknown? v) (eq? u v)]
    [(prov-left _ parent) (prov-occurs? ctx u parent)]
    [(prov-right _ parent) (prov-occurs? ctx u parent)]
    [_ #f]))

(define (prov-contains-split-id? p kappa)
  (match p
    [(prov-left id parent) (or (if kappa (eq? id kappa) #t) (prov-contains-split-id? parent kappa))]
    [(prov-right id parent) (or (if kappa (eq? id kappa) #t) (prov-contains-split-id? parent kappa))]
    [_ #f]))

(define (type-contains-split-id? type kappa)
  (match type
    [(? prov-expr?) (prov-contains-split-id? type kappa)]
    [`(Slice ,p ,a ,_ ,_)
     (or (prov-contains-split-id? p kappa) (type-contains-split-id? a kappa))]
    [(? refine-type?) #f]
    [`(,_ ,elems ...) (ormap (λ (e) (type-contains-split-id? e kappa)) elems)]
    [_ #f]))

;; Valid-slice root capacity bound in Gamma: every live (Slice P A f e) certifies
;; f + e <= S32-MAX (from Stage 2a's static root creation bound), without adding a
;; global upper bound for arbitrary Nat variables.
(define (gamma-add-slice-bounds ctx gamma type)
  (let loop ([t (walk-norm ctx type)] [g gamma])
    (match t
      [`(Slice ,_ ,_ ,f ,e)
       (define f* (resolve-nat ctx f))
       (define e* (resolve-nat ctx e))
       (if (or (nat-unresolved? ctx f*) (nat-unresolved? ctx e*))
           g
           (list* (pred-cmp '<= (lin-add f* e*) (lin-const S32-MAX))
                  (pred-cmp '<= f* (lin-const S32-MAX))
                  (pred-cmp '<= e* (lin-const S32-MAX))
                  g))]
      [`(View ,inner) (loop inner g)]
      [`(List ,parts ...) (for/fold ([acc g]) ([p (in-list parts)]) (loop p acc))]
      [`(,(? nominal-struct-head? head) ,args ...)
       (for/fold ([acc g]) ([ft (in-list (nominal-instantiated-fields head args))])
         (loop ft acc))]
      [_ g])))

(define (value-refinement-fact ctx type self)
  (match-define `(Refine ,base ,_ ,pred) (walk-norm ctx type))
  (ast-pred->solver-pred pred #f (and (eq? base 'i32) self) (λ (e) (resolve-nat ctx e))
                        #:truth (and (eq? base 'Boolean) self)
                        #:truth-var
                        (λ (id) (hash-ref! (check-ctx-binder-bool-facts ctx)
                                           id fresh-Boolean-proposition))))

(define (gamma-add-binder ctx gamma binder type)
  (define g1 (gamma-add-slice-bounds ctx gamma type))
  (define normal (walk-norm ctx type))
  (match normal
    [`(Refine i32 ,_ ,_) (cons (value-refinement-fact ctx normal (lin-var binder)) g1)]
    [`(Refine Boolean ,_ ,_)
     (define truth (hash-ref! (check-ctx-binder-bool-facts ctx) binder fresh-Boolean-proposition))
     (cons (value-refinement-fact ctx normal truth) g1)]
    [_ g1]))

(define (gamma-add-binders ctx gamma binders types)
  (for/fold ([g gamma]) ([b (in-list binders)] [t (in-list types)])
    (gamma-add-binder ctx g b t)))

(define (subst-refine-pred-bindings pred subs)
  (let walk-pred ([p pred])
    (match p
      [(refine-var name key) (refine-var name (hash-ref subs key key))]
      [(cons a d) (cons (walk-pred a) (walk-pred d))]
      [_ p])))

(define (walk ctx type)
  (define next (hash-ref (check-ctx-links ctx) type #f))
  (if next (walk ctx next) type))

(define (resolve ctx type)
  (match (walk ctx type)
    [`(Refine ,base ,x ,pred) `(Refine ,base ,x ,(resolve-refine-pred ctx pred))]
    [`(Slice ,p ,a ,f ,e) `(Slice ,(resolve-prov ctx p) ,(resolve ctx a) ,(resolve-nat ctx f) ,(resolve-nat ctx e))]
    [`(View ,inner) (view-project (resolve ctx inner))]
    [`(,constructor ,elements ...) `(,constructor ,@(map (λ (el) (resolve ctx el)) elements))]
    [resolved resolved]))

;; Chase unification links and normalize a leading View once its operand resolves.
(define (walk-norm ctx type)
  (match (walk ctx type)
    [`(Refine ,base ,x ,pred) `(Refine ,base ,x ,(resolve-refine-pred ctx pred))]
    [`(Slice ,p ,a ,f ,e) `(Slice ,(resolve-prov ctx p) ,a ,(resolve-nat ctx f) ,(resolve-nat ctx e))]
    [`(View ,inner) (view-project (resolve ctx inner))]
    [resolved resolved]))

(define (unresolved? ctx type)
  (match type
    [`(Refine ,_ ,_ ,pred) (refine-pred-unresolved? ctx pred)]
    [`(Slice ,p ,a ,f ,e) (or (prov-unresolved? ctx p) (unresolved? ctx a) (nat-unresolved? ctx f) (nat-unresolved? ctx e))]
    [(? unknown?) #t]
    [(? nat-unknown?) #t]
    [(? prov-unknown?) #t]
    [(? prov-expr? p) (prov-unresolved? ctx p)]
    [(? lin-expr? le) (nat-unresolved? ctx le)]
    [`(,_ ,elements ...) (ormap (λ (el) (unresolved? ctx el)) elements)]
    [_ #f]))

(define (occurs? ctx variable type)
  (match (walk ctx type)
    [(? refine-type?) #f]
    [`(Slice ,_ ,a ,_ ,_) (occurs? ctx variable a)]
    [`(,_ ,elements ...) (ormap (λ (element) (occurs? ctx variable element)) elements)]
    [resolved (eq? variable resolved)]))

(define (dead-expr? ctx expr)
  (hash-has-key? (check-ctx-dead ctx) expr))

(define (sum-arm-count t)
  (if (exact-nonnegative-integer? t) t (length (cdr t))))

(define (sum-arm-type t tag)
  (if (exact-nonnegative-integer? t) '(List) (list-ref (cdr t) tag)))

(define (sum-arm-uninhabited? t tag)
  (and (not (exact-nonnegative-integer? t))
       (uninhabited-type? (list-ref (cdr t) tag))))

(define (sum-active-count t)
  (if (exact-nonnegative-integer? t)
      t
      (for/sum ([arm-type (in-list (cdr t))] #:unless (uninhabited-type? arm-type)) 1)))

(define (sum-active-tags t)
  (if (exact-nonnegative-integer? t)
      (build-list t values)
      (for/list ([arm-type (in-list (cdr t))] [tag (in-naturals)]
                 #:unless (uninhabited-type? arm-type))
        tag)))

(define (record-synth-expr! ctx e res [expected #f] [rec-reachable? #t])
  (match-define (check-result is-dead? res-types) res)
  (when is-dead?
    (hash-set! (check-ctx-dead ctx) e #t))
  (hash-set! (check-ctx-results ctx) e (or res-types expected 'dead))
  (when rec-reachable?
    (add-expression! ctx e))
  e)

(define (rewrite-dead-match! ctx expr scrutinee source expected)
  (define kernel-absurd (expression `(match ,scrutinee ()) source))
  (hash-set! (check-ctx-resolved-matches ctx) kernel-absurd '())
  (record-synth-expr! ctx kernel-absurd (dead-result) expected #f)
  (hash-set! (check-ctx-rewritten ctx) expr kernel-absurd)
  (dead-result))

(define (lookup-struct-pack-ctor ctx head)
  (for/first ([(op-name op) (in-hash (check-ctx-operations ctx))]
              #:when (and (eq? (nominal-operation-action op) 'pack)
                          (let*-values ([(_ arrow) (scheme-parts (nominal-operation-scheme op))]
                                        [(_ outs) (signature-parts arrow)])
                            (and (pair? outs) (pair? (car outs)) (eq? (caar outs) head)))))
    op-name))

(define (flatten-and-conjuncts p)
  (match p
    [`(and ,ps ...) (append-map flatten-and-conjuncts ps)]
    [_ (list p)]))

(define (wrap-branch-moves! ctx branch-expr moves)
  (unless (null? moves)
    (define rewritten (check-ctx-rewritten ctx))
    (define existing (hash-ref rewritten branch-expr #f))
    (define inner (or existing branch-expr))
    (hash-set! rewritten branch-expr (expression `(branch-moves ,(reverse moves) ,inner) (expression-source branch-expr)))))

(define (wrap-with-locals! ctx target-expr join-decls)
  (unless (null? join-decls)
    (define rewritten (check-ctx-rewritten ctx))
    (define existing (hash-ref rewritten target-expr #f))
    (define inner (or existing target-expr))
    (hash-set! rewritten target-expr (expression `(with-locals ,join-decls ,inner) (expression-source target-expr)))))

(define (subst-type-bindings t subst)
  (if (hash-empty? subst)
      t
      (let loop ([x t])
        (match x
          [(refine-var name key)
           (define mapped (hash-ref subst key #f))
           (if mapped (refine-var name mapped) x)]
          [(cons a d) (cons (loop a) (loop d))]
          [_ x]))))

(define (clone-pattern pat subst)
  (match pat
    [(? binding? b)
     (define b* (binding (binding-name b) (binding-source b)))
     (values b* (hash-set subst b b*))]
    [(wildcard-pattern s) (values (wildcard-pattern s) subst)]
    [(lit-pattern v s) (values (lit-pattern v s) subst)]
    [(variant-pattern tag sub s)
     (define-values (sub* subst*) (clone-pattern sub subst))
     (values (variant-pattern tag sub* s) subst*)]
    [(list-pattern subs rest s)
     (define-values (subs-rev subst1)
       (for/fold ([acc '()] [st subst]) ([sp (in-list subs)])
         (define-values (sp* st*) (clone-pattern sp st))
         (values (cons sp* acc) st*)))
     (define-values (rest* subst2)
       (if rest (clone-pattern rest subst1) (values #f subst1)))
     (values (list-pattern (reverse subs-rev) rest* s) subst2)]
    [(struct-pattern ctor subs s)
     (define-values (subs-rev subst1)
       (for/fold ([acc '()] [st subst]) ([sp (in-list subs)])
         (define-values (sp* st*) (clone-pattern sp st))
         (values (cons sp* acc) st*)))
     (values (struct-pattern ctor (reverse subs-rev) s) subst1)]))

;; Clone a leaf expression with fresh AST nodes and fresh internal binders so
;; path-derived proof facts (expr-vals, bool-facts, binder-bool-facts) never
;; leak across decision-tree leaves that share a source arm body.
(define (clone-expr expr [subst (hasheq)])
  (match-define (expression form src) expr)
  (define (clone-insts insts)
    (for/list ([inst (in-list insts)])
      (match-define (list idx raw-type inst-src) inst)
      (list idx (subst-type-bindings raw-type subst) inst-src)))
  (define (clone-arms arms)
    (for/list ([arm (in-list arms)])
      (match-define (variant-arm tag pats body arm-src) arm)
      (define-values (pats-rev subst*)
        (for/fold ([acc '()] [st subst]) ([p (in-list pats)])
          (define-values (p* st*) (clone-pattern p st))
          (values (cons p* acc) st*)))
      (variant-arm tag (reverse pats-rev) (clone-expr body subst*) arm-src)))
  (define form*
    (match form
      [(or `(const ,_) `(bool ,_)) form]
      [`(var ,b) `(var ,(hash-ref subst b b))]
      [`(ann ,v ,t) `(ann ,(clone-expr v subst) ,(subst-type-bindings t subst))]
      [`(view ,pairs ,b)
       (define-values (pairs-rev subst*)
         (for/fold ([acc '()] [st subst]) ([p (in-list pairs)])
           (match-define (cons inner outer) p)
           (define inner* (binding (binding-name inner) (binding-source inner)))
           (values (cons (cons inner* (hash-ref subst outer outer)) acc)
                   (hash-set st inner inner*))))
       `(view ,(reverse pairs-rev) ,(clone-expr b subst*))]
      [`(list->values ,a) `(list->values ,(clone-expr a subst))]
      [`(list-cons ,x ,xs) `(list-cons ,(clone-expr x subst) ,(clone-expr xs subst))]
      [`(list-split-at ,xs ,k) `(list-split-at ,(clone-expr xs subst) ,k)]
      [`(list-append ,as) `(list-append ,(map (λ (a) (clone-expr a subst)) as))]
      [`(list-append* ,as) `(list-append* ,(map (λ (a) (clone-expr a subst)) as))]
      [`(list-flatten ,x) `(list-flatten ,(clone-expr x subst))]
      [`(for-vector-element ,body ,allowed)
       `(for-vector-element ,(clone-expr body subst) ,allowed)]
      [`(list-cxr ,op ,x) `(list-cxr ,op ,(clone-expr x subst))]
      [`(variant ,k ,a) `(variant ,k ,(clone-expr a subst))]
      [`(values ,as) `(values ,(map (λ (a) (clone-expr a subst)) as))]
      [`(list ,as) `(list ,(map (λ (a) (clone-expr a subst)) as))]
      [`(call ,c ,as) `(call ,c ,(map (λ (a) (clone-expr a subst)) as))]
      [`(inst-call ,c ,is ,as) `(inst-call ,c ,(clone-insts is) ,(map (λ (a) (clone-expr a subst)) as))]
      [`(apply ,c ,is ,ps ,l)
       `(apply ,c ,(clone-insts is) ,(map (λ (p) (clone-expr p subst)) ps) ,(clone-expr l subst))]
      [`(if ,t ,y ,n) `(if ,(clone-expr t subst) ,(clone-expr y subst) ,(clone-expr n subst))]
      [`(let-values ,bs ,rb ,r ,b)
       (define r* (clone-expr r subst))
       (define-values (bs-rev subst1)
         (for/fold ([acc '()] [st subst]) ([b0 (in-list bs)])
           (define b* (binding (binding-name b0) (binding-source b0)))
           (values (cons b* acc) (hash-set st b0 b*))))
       (define-values (rb* subst2)
         (if rb
             (let ([rb-new (binding (binding-name rb) (binding-source rb))])
               (values rb-new (hash-set subst1 rb rb-new)))
             (values #f subst1)))
       `(let-values ,(reverse bs-rev) ,rb* ,r* ,(clone-expr b subst2))]
      [`(named-let ,lb ,nat-names ,params ,ptypes ,inits ,rtype ,b)
       (define inits* (map (λ (i) (clone-expr i subst)) inits))
       (define ptypes* (map (λ (t) (subst-type-bindings t subst)) ptypes))
       (define rtype* (subst-type-bindings rtype subst))
       (define lb* (loop-binding (loop-binding-name lb) (loop-binding-source lb)))
       (define-values (params-rev subst1)
         (for/fold ([acc '()] [st (hash-set subst lb lb*)]) ([p (in-list params)])
           (define p* (binding (binding-name p) (binding-source p)))
           (values (cons p* acc) (hash-set st p p*))))
       `(named-let ,lb* ,nat-names ,(reverse params-rev) ,ptypes* ,inits* ,rtype* ,(clone-expr b subst1))]
      [`(loop-call ,lb ,args)
       `(loop-call ,(hash-ref subst lb lb) ,(map (λ (a) (clone-expr a subst)) args))]
      [`(set! ,b ,rhs)
       `(set! ,(hash-ref subst b b) ,(clone-expr rhs subst))]
      [`(bang-op ,op ,b ,args)
       `(bang-op ,op ,(hash-ref subst b b) ,(map (λ (a) (clone-expr a subst)) args))]
      [`(for-fold ,dir ,acc-clauses ,len-expr ,seq-clauses ,b)
       (define acc-inits* (map (λ (cl) (clone-expr (cdr cl) subst)) acc-clauses))
       (define len* (and len-expr (clone-expr len-expr subst)))
       (define seqs*
         (for/list ([cl (in-list seq-clauses)])
           (match (cdr cl)
             [(seq-range s e st ssrc)
              (seq-range (and s (clone-expr s subst))
                         (clone-expr e subst)
                         (and st (clone-expr st subst))
                         ssrc)]
             [(seq-in-vector v s e ssrc)
              (seq-in-vector (clone-expr v subst)
                             (and s (clone-expr s subst))
                             (and e (clone-expr e subst))
                             ssrc)]
             [(seq-expr e ssrc)
              (seq-expr (clone-expr e subst) ssrc)])))
       (define-values (acc-pats-rev subst1)
         (for/fold ([acc '()] [st subst]) ([cl (in-list acc-clauses)])
           (define-values (p* st*) (clone-pattern (car cl) st))
           (values (cons p* acc) st*)))
       (define-values (seq-pats-rev subst2)
         (for/fold ([acc '()] [st subst1]) ([cl (in-list seq-clauses)])
           (define-values (p* st*) (clone-pattern (car cl) st))
           (values (cons p* acc) st*)))
       `(for-fold ,dir
                  ,(map cons (reverse acc-pats-rev) acc-inits*)
                  ,len*
                  ,(map cons (reverse seq-pats-rev) seqs*)
                  ,(clone-expr b subst2))]
      [`(for-vector ,len-expr ,seq-clauses ,b)
       (define len* (and len-expr (clone-expr len-expr subst)))
       (define seqs*
         (for/list ([cl (in-list seq-clauses)])
           (match (cdr cl)
             [(seq-range s e st ssrc)
              (seq-range (and s (clone-expr s subst))
                         (clone-expr e subst)
                         (and st (clone-expr st subst))
                         ssrc)]
             [(seq-in-vector v s e ssrc)
              (seq-in-vector (clone-expr v subst)
                             (and s (clone-expr s subst))
                             (and e (clone-expr e subst))
                             ssrc)]
             [(seq-expr e ssrc)
              (seq-expr (clone-expr e subst) ssrc)])))
       (define-values (seq-pats-rev subst1)
         (for/fold ([acc '()] [st subst]) ([cl (in-list seq-clauses)])
           (define-values (p* st*) (clone-pattern (car cl) st))
           (values (cons p* acc) st*)))
       `(for-vector ,len*
                    ,(map cons (reverse seq-pats-rev) seqs*)
                    ,(clone-expr b subst1))]
      [`(match ,s ,arms) `(match ,(clone-expr s subst) ,(clone-arms arms))]
      [`(match+ ,s ,arms) `(match+ ,(clone-expr s subst) ,(clone-arms arms))]))
  (expression form* src))

(define (nat-only-lin? e)
  (for/and ([v (in-hash-keys (lin-expr-terms e))])
    (or (nat-unknown? v)
        (and (rigid? v) (eq? (rigid-kind v) 'Nat)))))

(define (split-at-expr? e)
  (match (expression-form e)
    [`(call vector-split-at ,_) #t]
    [`(inst-call vector-split-at ,_ ,_) #t]
    [_ #f]))

(define (copy-expr-metadata! ctx from to)
  (define results (check-ctx-results ctx))
  (define dead (check-ctx-dead ctx))
  (define resolved-matches (check-ctx-resolved-matches ctx))
  (define vector-sizes (check-ctx-vector-sizes ctx))
  (define loop-param-types (check-ctx-loop-param-types ctx))
  (when (hash-has-key? results from) (hash-set! results to (hash-ref results from)))
  (when (hash-has-key? dead from) (hash-set! dead to (hash-ref dead from)))
  (when (hash-has-key? resolved-matches from)
    (hash-set! resolved-matches to (hash-ref resolved-matches from)))
  (when (hash-has-key? vector-sizes from)
    (hash-set! vector-sizes to (hash-ref vector-sizes from)))
  (when (hash-has-key? loop-param-types from)
    (hash-set! loop-param-types to (hash-ref loop-param-types from)))
  to)
