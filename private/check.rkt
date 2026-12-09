#lang racket/base

(require racket/list
         racket/match
         racket/set
         racket/string
         "ast.rkt"
         "structs.rkt"
         "refine.rkt"
         "types.rkt")

(provide check-module
         (struct-out checked-module))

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

(define fixed-slot-primitives '(put take swap))

(define primitive-types
  (let ([bin-i32  (normalize-scheme #'(→ i32 i32 i32))]
        [cmp-i32  (normalize-scheme #'(→ i32 i32 Boolean))])
    (hasheq 'ebox   (normalize-scheme #'(∀ (t) (→ (EBox t))))
            'debox  (normalize-scheme #'(∀ (t) (→ (EBox t) Void)))
            'put    (normalize-scheme #'(∀ (t) (→ (EBox t) t (Box t))))
            'take   (normalize-scheme #'(∀ (t) (→ (Box t) (Values (EBox t) t))))
            'swap   (normalize-scheme #'(∀ (t) (→ (Box t) t (Values (Box t) t))))
            'peek   (normalize-scheme #'(∀ ([t : Copy]) (→ (Box t) (Values (Box t) t))))
            'box-ref (normalize-scheme #'(∀ (t) (→ (View (Box t)) (View t))))
            'empty-vector (normalize-scheme #'(∀ ([t : Word] [cap : Nat]) (→ (Vectorof t 0 cap))))
            'drop-empty-vector (normalize-scheme #'(∀ ([t : Word] [cap : Nat]) (→ (Vectorof t 0 cap) Void)))
            'vector-push (normalize-scheme #'(∀ ([t : Word] [f : Nat] [e : Nat] [p : Prov])
                                               (→ (Slice p t f (+ e 1))
                                                  (Refine [k : i32] (= k f))
                                                  t
                                                  (Slice p t (+ f 1) e))))
            'vector-pop (normalize-scheme #'(∀ ([t : Word] [f : Nat] [e : Nat] [p : Prov])
                                              (→ (Slice p t (+ f 1) e)
                                                 (Refine [k : i32] (= k (+ f 1)))
                                                 (Values (Slice p t f (+ e 1)) t))))
            'vector-swap (normalize-scheme #'(∀ ([t : Word] [f : Nat] [e : Nat] [p : Prov])
                                               (→ (Slice p t f e)
                                                  (Refine [i : i32] (and (>= i 0) (< i f)))
                                                  t
                                                  (Values (Slice p t f e) t))))
            'vector-ref (normalize-scheme #'(∀ ([t : Word] [f : Nat] [e : Nat] [p : Prov])
                                              (→ (View (Slice p t f e))
                                                 (Refine [i : i32] (and (>= i 0) (< i f)))
                                                 (View t))))
            'vector-split-at (normalize-scheme #'(∀ ([m : Nat] [p : Prov] [t : Word] [f : Nat] [e : Nat])
                                                   (→ (Slice p t f e)
                                                      (Refine [k : i32] (= k m))
                                                      (Values (Slice p t f e) (Slice p t f e)))))
            'vector-append (normalize-scheme #'(∀ ([p : Prov] [t : Word] [f1 : Nat] [e1 : Nat] [f2 : Nat] [e2 : Nat])
                                                 (→ (Slice p t f1 e1)
                                                    (Slice p t f2 e2)
                                                    (Slice p t (+ f1 f2) (+ e1 e2)))))
            'not    (normalize-scheme #'(→ Boolean Boolean))
            'i32+   bin-i32
            'i32-   bin-i32
            'i32*   bin-i32
            'i32and bin-i32
            'i32or  bin-i32
            'i32xor bin-i32
            'i32shl bin-i32
            'i32=   cmp-i32
            'i32!=  cmp-i32
            's32shr bin-i32
            's32<   cmp-i32
            's32<=  cmp-i32
            's32>   cmp-i32
            's32>=  cmp-i32
            'u32shr bin-i32
            'u32<   cmp-i32
            'u32<=  cmp-i32
            'u32>   cmp-i32
            'u32>=  cmp-i32)))

(define (check-module parsed #:tier [tier (current-pre-racket-tier)])
  (parameterize ([current-pre-racket-tier tier])
  (match-define (program definitions operations) parsed)
  (define builtin-schemes
    (for/fold ([schemes primitive-types]) ([(name op) (in-hash operations)])
      (hash-set schemes name (nominal-operation-scheme op))))
  (define schemes
    (for/fold ([schemes builtin-schemes]) ([def (in-list definitions)])
      (define name (definition-name def))
      (when (hash-has-key? primitive-types name)
        (raise-syntax-error 'pre-racket "cannot redefine a primitive" (definition-source def)))
      (hash-set schemes name (definition-scheme def))))
  (define rest-arities
    (for/hasheq ([def (in-list definitions)] #:when (definition-rest-param def))
      (values (definition-name def) (length (definition-params def)))))
  (define results (make-hasheq))
  (define dead (make-hasheq))
  (define resolved-matches (make-hasheq))
  (define vector-sizes (make-hasheq))
  (define checked-defs
    (for/list ([def (in-list definitions)])
      (define-values (inputs def* loop-param-types version-owners)
        (check-types def schemes rest-arities operations results dead resolved-matches vector-sizes))
      (check-linearity def* inputs results resolved-matches loop-param-types version-owners)
      def*))
  (checked-module checked-defs operations results dead resolved-matches vector-sizes)))

(define (check-types def schemes rest-arities operations results dead resolved-matches vector-sizes)
  (match-define (definition name fixed-params rest-param scheme body _) def)
  (define params (if rest-param (append fixed-params (list rest-param)) fixed-params))
  (define rewritten (make-hasheq))
  (define packed-rest-calls (make-hasheq))
  (define-values (type-bindings arrow) (scheme-parts scheme))
  (define rigid-types (for/hasheq ([binding (in-list type-bindings)])
                        (match-define `(,bname : ,kind) binding)
                        (values bname
                                (cond
                                  [(eq? kind 'Nat) (lin-var (rigid bname 'Nat))]
                                  [(eq? kind 'Prov) (rigid bname 'Prov)]
                                  [else (rigid bname kind)]))))
  (define current-rigid-types (make-parameter rigid-types))
  (define links (make-hasheq))
  (define nat-links (make-hasheq))
  (define nat-origins (make-hasheq))
  (define prov-links (make-hasheq))
  (define prov-origins (make-hasheq))
  (define var-seqs (make-hasheq))
  (define nat-seq 0)
  (define var-seq 0)
  (define current-split-kappa (make-parameter #f))

  (define (fresh-unknown!)
    (define u (unknown))
    (set! var-seq (add1 var-seq))
    (hash-set! var-seqs u var-seq)
    u)

  (define (fresh-nat-unknown! gamma reachable?)
    (define nu (nat-unknown))
    (set! nat-seq (add1 nat-seq))
    (hash-set! nat-origins nu (list gamma reachable? nat-seq))
    nu)

  (define (fresh-prov-unknown! reachable?)
    (define pu (prov-unknown))
    (set! var-seq (add1 var-seq))
    (hash-set! var-seqs pu var-seq)
    (hash-set! prov-origins pu (list reachable? var-seq))
    pu)
  (define expressions '())
  (define instances '())
  (define vector-caps '())
  (define fallbacks '())
  (define view-exits '())
  (define current-frozen (make-parameter (seteq)))
  (define current-tail-loop (make-parameter #f))
  (define current-loop-inaccessible (make-parameter (seteq)))
  (define current-deferred-refines (make-parameter #f))
  (define current-loop-immutable (make-parameter (seteq)))
  (define state-cell (box (hasheq)))
  (define extra-gamma-cell (box '()))
  (define set-writability-checks '())
  (define copy-checks '())

  (define (current-gamma gamma)
    (define extra (unbox extra-gamma-cell))
    (if (null? extra)
        gamma
        (for/fold ([g gamma]) ([p (in-list extra)])
          (if (memq p g) g (cons p g)))))

  (define (state-ref b) (hash-ref (unbox state-cell) b #f))
  (define (state-set! b bs) (set-box! state-cell (hash-set (unbox state-cell) b bs)))
  (define (state-remove! b) (set-box! state-cell (hash-remove (unbox state-cell) b)))
  (define version-owners (make-hasheq))
  (define (fresh-version b src)
    (define v (binding (binding-name b) src))
    (hash-set! version-owners v (hash-ref version-owners b b))
    v)

  (define (definitely-linear-type? type [seen '()])
    (match (walk-norm type)
      [(or `(Box ,_) `(EBox ,_) `(Slice ,_ ,_ ,_ ,_) (rigid _ 'Type) (rigid _ 'Word)) #t]
      [`(View ,_) #f]
      [(or 'i32 'Boolean `(Refine ,_ ,_) (? exact-nonnegative-integer?) (rigid _ 'Copy) (? unknown?)) #f]
      [`(List ,parts ...) (ormap (λ (p) (definitely-linear-type? p seen)) parts)]
      [`(⊕ ,arms ...) (ormap (λ (a) (definitely-linear-type? a seen)) arms)]
      [`(,(? nominal-struct-head? head) ,args ...)
       (and (not (member type seen))
            (ormap (λ (f) (definitely-linear-type? f (cons type seen)))
                   (nominal-instantiated-fields head args)))]
      [_ #f]))
  (define loop-param-types (make-hasheq))
  (define expr-vals (make-hasheq))
  (define bool-facts (make-hasheq))
  (define binder-bool-facts (make-hasheq))

  (define (resolve-nat expr)
    (for/fold ([acc (lin-const (lin-expr-const expr))]) ([(v k) (in-hash (lin-expr-terms expr))])
      (define repl
        (if (nat-unknown? v)
            (let ([linked (hash-ref nat-links v #f)])
              (if linked (resolve-nat linked) (lin-var v)))
            (lin-var v)))
      (lin-add acc (lin-scale k repl))))

  (define (nat-unresolved? expr)
    (for/or ([v (in-hash-keys (lin-expr-terms (resolve-nat expr)))])
      (nat-unknown? v)))

  (define (nat-occurs? var expr)
    (hash-has-key? (lin-expr-terms (resolve-nat expr)) var))

  (define (resolve-refine-pred pred)
    (let loop ([p pred])
      (match p
        [(refine-idx expr) (refine-idx (resolve-nat expr))]
        [(cons a d) (cons (loop a) (loop d))]
        [_ p])))

  (define (refine-pred-unresolved? pred)
    (let loop ([p pred])
      (match p
        [(refine-idx expr) (nat-unresolved? expr)]
        [(cons a d) (or (loop a) (loop d))]
        [_ #f])))

  (define (resolve-prov p)
    (match p
      [(? prov-unknown?)
       (define linked (hash-ref prov-links p #f))
       (if linked (resolve-prov linked) p)]
      [(prov-left id parent) (prov-left id (resolve-prov parent))]
      [(prov-right id parent) (prov-right id (resolve-prov parent))]
      [_ p]))

  (define (prov-unresolved? p)
    (match (resolve-prov p)
      [(? prov-unknown?) #t]
      [(prov-left _ parent) (prov-unresolved? parent)]
      [(prov-right _ parent) (prov-unresolved? parent)]
      [_ #f]))

  (define (prov-occurs? u p)
    (match (resolve-prov p)
      [(? prov-unknown? v) (eq? u v)]
      [(prov-left _ parent) (prov-occurs? u parent)]
      [(prov-right _ parent) (prov-occurs? u parent)]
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
      [`(Refine ,_ ,_) #f]
      [`(,_ ,elems ...) (ormap (λ (e) (type-contains-split-id? e kappa)) elems)]
      [_ #f]))

  ;; Deep anti-escape check when exiting a scoped vector-split-at let-values/match-values:
  ;; neither the scope result, expected types, nor any outer unification variable may contain kappa.
  (define (check-no-split-escape! kappa entry-seq result-types expected-types source)
    (when (list? result-types)
      (for ([t (in-list result-types)])
        (define rt (resolve t))
        (when (type-contains-split-id? rt kappa)
          (raise-syntax-error 'pre-racket
                              (format "vector-split-at: slice provenance cannot escape its split scope (found in ~s)"
                                      (type-datum rt))
                              source))))
    (when (list? expected-types)
      (for ([t (in-list expected-types)])
        (define rt (resolve t))
        (when (type-contains-split-id? rt kappa)
          (raise-syntax-error 'pre-racket
                              (format "vector-split-at: slice provenance cannot escape its split scope (found in ~s)"
                                      (type-datum rt))
                              source))))
    (for ([u (in-hash-keys links)])
      (when (<= (hash-ref var-seqs u 0) entry-seq)
        (define rt (resolve u))
        (when (type-contains-split-id? rt kappa)
          (raise-syntax-error 'pre-racket
                              (format "vector-split-at: slice provenance cannot escape into outer type variable (~s)"
                                      (type-datum rt))
                              source))))
    (for ([p (in-hash-keys prov-links)])
      (when (<= (hash-ref var-seqs p 0) entry-seq)
        (define rp (resolve-prov p))
        (when (prov-contains-split-id? rp kappa)
          (raise-syntax-error 'pre-racket
                              (format "vector-split-at: slice provenance cannot escape into outer provenance variable (~s)"
                                      (prov->datum rp))
                              source)))))

  (define (unify-prov! left right source context [reachable? #t])
    (define l (resolve-prov left))
    (define r (resolve-prov right))
    (define (bind-prov! u target)
      (when (prov-occurs? u target)
        (raise-syntax-error 'pre-racket
                            (format "~a: infinite Prov constraint (~s = ~s)"
                                    context (prov->datum l) (prov->datum r))
                            source))
      (define origin (hash-ref prov-origins u #f))
      (define intro-reachable? (if origin (car origin) #t))
      (when (or reachable? (not intro-reachable?))
        (hash-set! prov-links u target)))
    (match* (l r)
      [((prov-root) (prov-root)) (void)]
      [((rigid n1 'Prov) (rigid n2 'Prov)) #:when (eq? l r) (void)]
      [((? prov-unknown? u1) (? prov-unknown? u2))
       #:when (eq? u1 u2)
       (void)]
      [((? prov-unknown? u1) (? prov-unknown? u2))
       (define s1 (hash-ref var-seqs u1 0))
       (define s2 (hash-ref var-seqs u2 0))
       (if (> s1 s2) (bind-prov! u1 u2) (bind-prov! u2 u1))]
      [((? prov-unknown? u) _) (bind-prov! u r)]
      [(_ (? prov-unknown? u)) (bind-prov! u l)]
      [((prov-left id1 p1) (prov-left id2 p2))
       #:when (eq? id1 id2)
       (unify-prov! p1 p2 source context reachable?)]
      [((prov-right id1 p1) (prov-right id2 p2))
       #:when (eq? id1 id2)
       (unify-prov! p1 p2 source context reachable?)]
      [(_ _)
       (unless (not reachable?)
         (raise-syntax-error 'pre-racket
                             (format "~a: slice provenance mismatch: expected ~s, got ~s"
                                     context (prov->datum l) (prov->datum r))
                             source))]))

  ;; Valid-slice root capacity bound in Gamma: every live (Slice P A f e) certifies
  ;; f + e <= S32-MAX (from Stage 2a's static root creation bound), without adding a
  ;; global upper bound for arbitrary Nat variables.
  (define (gamma-add-slice-bounds gamma type)
    (let loop ([t (walk-norm type)] [g gamma])
      (match t
        [`(Slice ,_ ,_ ,f ,e)
         (define f* (resolve-nat f))
         (define e* (resolve-nat e))
         (if (or (nat-unresolved? f*) (nat-unresolved? e*))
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

  (define (gamma-add-binder gamma binder type)
    (define g1 (gamma-add-slice-bounds gamma type))
    (match (walk-norm type)
      [`(Refine ,_ ,pred)
       (cons (ast-pred->solver-pred pred #f (lin-var binder) resolve-nat) g1)]
      [_ g1]))

  (define (gamma-add-binders gamma binders types)
    (for/fold ([g gamma]) ([b (in-list binders)] [t (in-list types)])
      (gamma-add-binder g b t)))

  (define (subst-refine-pred-bindings pred subs)
    (let walk ([p pred])
      (match p
        [(refine-var name key) (refine-var name (hash-ref subs key key))]
        [(cons a d) (cons (walk a) (walk d))]
        [_ p])))

  (define (validate-refine-type! type env source)
    (let loop ([t type])
      (match t
        [`(Refine ,v ,pred)
         (define subs
           (for/hasheq ([b (in-list (refine-pred-bindings pred))])
             (when (set-member? (current-frozen) b)
               (raise-syntax-error 'pre-racket
                                   (format "cannot access frozen binding inside view: ~a" (binding-name b))
                                   source))
             (define-values (ver raw-bt)
               (match (state-ref b)
                 [(bstate-acquired)
                  (raise-syntax-error 'pre-racket
                                      (format "cannot access binding ~a while it is acquired by an in-place ! operation"
                                              (binding-name b))
                                      source)]
                 [(bstate-live cur-ver cur-ty) (values cur-ver cur-ty)]
                 [(bstate-consumed last-ver last-ty) (values last-ver last-ty)]
                 [#f
                  (cond
                    [(hash-has-key? env b) (values b (hash-ref env b))]
                    [(hash-ref version-owners b #f)
                     => (λ (owner)
                          ;; Already-resolved immutable SSA value version of `owner`:
                          ;; preserve its exact SSA identity rather than re-resolving to a newer version.
                          (when (set-member? (current-frozen) owner)
                            (raise-syntax-error 'pre-racket
                                                (format "cannot access frozen binding inside view: ~a"
                                                        (binding-name owner))
                                                source))
                          (values b 'i32))]
                    [else (values b (hash-ref env b))])]))
             (define bt (resolve raw-bt))
             (unless (or (eq? bt 'i32) (refine-type? bt))
               (raise-syntax-error 'pre-racket
                                   (format "Refine predicate variable ~a must have type i32 or Refine, got ~s"
                                           (binding-name b) (type-datum bt))
                                   source))
             (values b ver)))
         `(Refine ,v ,(subst-refine-pred-bindings pred subs))]
        [`(,ctor ,elems ...) `(,ctor ,@(map loop elems))]
        [_ t])))

  (define (walk type)
    (define next (hash-ref links type #f))
    (if next (walk next) type))

  (define (resolve type)
    (match (walk type)
      [`(Refine ,x ,pred) `(Refine ,x ,(resolve-refine-pred pred))]
      [`(Slice ,p ,a ,f ,e) `(Slice ,(resolve-prov p) ,(resolve a) ,(resolve-nat f) ,(resolve-nat e))]
      [`(View ,inner) (view-project (resolve inner))]
      [`(,constructor ,elements ...) `(,constructor ,@(map resolve elements))]
      [resolved resolved]))

  ;; Chase unification links and normalize a leading View once its operand resolves.
  (define (walk-norm type)
    (match (walk type)
      [`(Refine ,x ,pred) `(Refine ,x ,(resolve-refine-pred pred))]
      [`(Slice ,p ,a ,f ,e) `(Slice ,(resolve-prov p) ,a ,(resolve-nat f) ,(resolve-nat e))]
      [`(View ,inner) (view-project (resolve inner))]
      [resolved resolved]))

  (define (unresolved? type)
    (match type
      [`(Refine ,_ ,pred) (refine-pred-unresolved? pred)]
      [`(Slice ,p ,a ,f ,e) (or (prov-unresolved? p) (unresolved? a) (nat-unresolved? f) (nat-unresolved? e))]
      [(? unknown?) #t]
      [(? nat-unknown?) #t]
      [(? prov-unknown?) #t]
      [(? prov-expr? p) (prov-unresolved? p)]
      [(? lin-expr? le) (nat-unresolved? le)]
      [`(,_ ,elements ...) (ormap unresolved? elements)]
      [_ #f]))

  (define (occurs? variable type)
    (match (walk type)
      [`(Refine ,_ ,_) #f]
      [`(Slice ,_ ,a ,_ ,_) (occurs? variable a)]
      [`(,_ ,elements ...) (ormap (λ (element) (occurs? variable element)) elements)]
      [resolved (eq? variable resolved)]))

  (define (lin-syntactically-nonneg? e)
    (and (>= (lin-expr-const e) 0)
         (for/and ([k (in-hash-values (lin-expr-terms e))])
           (>= k 0))))

  ;; Prefer solving the most recently introduced (innermost) nat-unknown so outer
  ;; inference variables are never silently linked to inner branch-local unknowns.
  (define (find-solvable-nat-unknown diff)
    (for/fold ([best #f] [best-seq -1] #:result best) ([(v k) (in-hash (lin-expr-terms diff))])
      (if (and (nat-unknown? v) (or (= k 1) (= k -1)))
          (let* ([origin (hash-ref nat-origins v #f)]
                 [seq (if origin (caddr origin) 0)])
            (if (> seq best-seq)
                (values (cons v k) seq)
                (values best best-seq)))
          (values best best-seq))))

  (define (unify-nat! left right source context [gamma #f] [reachable? #t])
    (define l (resolve-nat left))
    (define r (resolve-nat right))
    (define diff (lin-sub l r))
    (cond
      [(equal? diff (lin-const 0)) (void)]
      [(not reachable?)
       ;; An unreachable branch's constraints are vacuous and must never mutate
       ;; outer live nat-unknowns. Only bind a nat-unknown introduced inside an
       ;; unreachable branch itself.
       (match (find-solvable-nat-unknown diff)
         [(cons u k)
          (define origin (hash-ref nat-origins u #f))
          (define intro-reachable? (if origin (cadr origin) #t))
          (unless intro-reachable?
            (define rest (lin-expr (lin-expr-const diff) (hash-remove (lin-expr-terms diff) u)))
            (define rhs (if (= k 1) (lin-neg rest) rest))
            (unless (nat-occurs? u rhs)
              (hash-set! nat-links u rhs)))]
         [#f (void)])]
      [(find-solvable-nat-unknown diff)
       => (λ (vk)
            (match-define (cons u k) vk)
            (define rest (lin-expr (lin-expr-const diff) (hash-remove (lin-expr-terms diff) u)))
            (define rhs (if (= k 1) (lin-neg rest) rest))
            (define origin (hash-ref nat-origins u #f))
            (define intro-gamma (if origin (car origin) gamma))
            (define intro-reachable? (if origin (cadr origin) reachable?))
            (cond
              [(nat-occurs? u rhs)
               (raise-syntax-error 'pre-racket
                                   (format "~a: infinite Nat index constraint (~s = ~s)"
                                           context (lin-expr->datum l) (lin-expr->datum r))
                                   source)]
              [(lin-syntactically-nonneg? rhs)
               (hash-set! nat-links u rhs)]
              [(or (not intro-reachable?)
                   (and intro-gamma
                        (eq? (refine-prove intro-gamma (pred-cmp '>= rhs (lin-const 0))) 'proved)))
               (hash-set! nat-links u rhs)]
              [else
               (raise-syntax-error 'pre-racket
                                   (format "~a: Nat index mismatch: cannot prove ~s = ~s"
                                           context (lin-expr->datum l) (lin-expr->datum r))
                                   source)]))]
      [(and gamma (eq? (refine-prove gamma (pred-eq l r)) 'proved))
       (void)]
      [else
       (raise-syntax-error 'pre-racket
                           (format "~a: Nat index mismatch: expected ~s, got ~s"
                                   context (lin-expr->datum l) (lin-expr->datum r))
                           source)]))

  (define (unify! expected actual source context [gamma #f] [reachable? #t])
    (define (bind! variable type)
      (when (occurs? variable type)
        (raise-syntax-error 'pre-racket
                            (format "~a: infinite type (occurs check failed in ~s)"
                                    context (type-datum (resolve type)))
                            source))
      (hash-set! links variable type))
    (let unify ([left (walk-norm expected)] [right (walk-norm actual)])
      (match* (left right)
        [(_ _) #:when (or (eq? left right) (and (exact-integer? left) (equal? left right))) (void)]
        [(`(Refine ,_ ,_) `(Refine ,_ ,_)) #:when (refine-alpha-equal? left right) (void)]
        [(`(Slice ,p1 ,a1 ,f1 ,e1) `(Slice ,p2 ,a2 ,f2 ,e2))
         (unify-prov! p1 p2 source context reachable?)
         (unify (walk-norm a1) (walk-norm a2))
         (unify-nat! f1 f2 source context gamma reachable?)
         (unify-nat! e1 e2 source context gamma reachable?)]
        [((? unknown? variable) _) (bind! variable right)]
        [(_ (? unknown? variable)) (bind! variable left)]
        [(`(,constructor ,left-elements ...) `(,other ,right-elements ...))
         #:when (and (eq? constructor other) (= (length left-elements) (length right-elements)))
         (for ([left (in-list left-elements)] [right (in-list right-elements)])
           (unify (walk-norm left) (walk-norm right)))]
        [(_ _)
         (raise-syntax-error
          'pre-racket
          (format "~a: expected ~s, got ~s"
                  context (type-datum (resolve expected)) (type-datum (resolve actual)))
          source)])))

  (define (unify-results! expected actual source context)
    (unless (or (eq? expected 'dead) (eq? actual 'dead))
      (unless (= (length expected) (length actual))
        (raise-syntax-error 'pre-racket
                            (format "~a: expected ~a value(s), got ~a"
                                    context (length expected) (length actual))
                            source))
      (for ([want (in-list expected)] [got (in-list actual)])
        (unify! want got source context))))

  (define (refine-has-unresolved-nat? type [target-nats #f])
    (match (walk-norm type)
      [`(Refine ,_ ,pred)
       (let loop ([p pred])
         (match p
           [(refine-idx idx-expr)
            (define resolved (resolve-nat idx-expr))
            (if target-nats
                (for/or ([v (in-hash-keys (lin-expr-terms resolved))])
                  (and (nat-unknown? v) (set-member? target-nats v)))
                (nat-unresolved? resolved))]
           [(cons a d) (or (loop a) (loop d))]
           [_ #f]))]
      [_ #f]))

  (define (prove-refine-subtype! want g val gamma source context)
    (match-define `(Refine ,_ ,pred) (walk-norm want))
    (define self-lin (or val (lin-var (gensym 'val))))
    (define gamma*
      (match (walk-norm g)
        [`(Refine ,_ ,pred2)
         (cons (ast-pred->solver-pred pred2 #f self-lin resolve-nat) gamma)]
        [_ gamma]))
    (define goal (ast-pred->solver-pred pred #f self-lin resolve-nat))
    (case (refine-prove gamma* goal)
      [(proved) (void)]
      [(refuted)
       (raise-syntax-error 'pre-racket
                           (format "~a: refinement failed (refuted) for ~s"
                                   context (type-datum (resolve want)))
                           source)]
      [(unknown)
       (raise-syntax-error 'pre-racket
                           (format "~a: refinement failed (unknown) for ~s"
                                   context (type-datum (resolve want)))
                           source)]))

  (define (discharge-deferred-refines! deferred-box [edge-live? #t])
    (for ([obl (in-list (reverse (unbox deferred-box)))])
      (match-define (list want g val gamma source context) obl)
      (when (or edge-live? (not (refine-has-unresolved-nat? want)))
        (prove-refine-subtype! want g val gamma source context))))

  (define (check-subtype! want got expr gamma reachable? source context)
    (define w (walk-norm want))
    (define g (walk-norm got))
    (cond
      [(and (eq? w 'i32) (refine-type? g))
       (void)]
      [(and (refine-type? w) (or (eq? g 'i32) (refine-type? g)))
       (when (and reachable? (not (and expr (dead-expr? expr))))
         (define val (and expr (hash-ref expr-vals expr #f)))
         (define deferred (current-deferred-refines))
         (if (and deferred (refine-has-unresolved-nat? w (car deferred)))
             (set-box! (cdr deferred) (cons (list want g val gamma source context) (unbox (cdr deferred))))
             (prove-refine-subtype! want g val gamma source context)))]
      [else
       (unify! want got source context gamma reachable?)]))

  (define (check-subtype-results! expected actual expr gamma reachable? source context)
    (unless (or (eq? expected 'dead) (eq? actual 'dead))
      (unless (= (length expected) (length actual))
        (raise-syntax-error 'pre-racket
                            (format "~a: expected ~a value(s), got ~a"
                                    context (length expected) (length actual))
                            source))
      (define single-expr (and (= (length expected) 1) expr))
      (for ([want (in-list expected)] [got (in-list actual)])
        (check-subtype! want got single-expr gamma reachable? source context))))

  ;; Discharge Refine/i32 subtyping against an expected type inside the local gamma
  ;; (e.g. at branch or let-values exits) before leaving that gamma's scope.
  (define (type-has-vector? type)
    (match (walk-norm type)
      [`(Slice ,_ ,_ ,_ ,_) #t]
      [`(Refine ,_ ,_) #f]
      [`(,_ ,elems ...) (ormap type-has-vector? elems)]
      [_ #f]))

  (define (coerce-expected-results! expected actual expr gamma reachable? source context)
    (if (and (list? expected) (list? actual) (= (length expected) (length actual)))
        (let ([single-expr (and (= (length expected) 1) expr)])
          (for/list ([want (in-list expected)] [got (in-list actual)])
            (define w (walk-norm want))
            (define g (walk-norm got))
            (cond
              [(and (refine-type? w)
                    (or (refine-type? g) (eq? g 'i32)))
               (check-subtype! want got single-expr gamma reachable? source context)
               want]
              [(and (type-has-vector? w) (type-has-vector? g))
               (check-subtype! want got single-expr gamma reachable? source context)
               want]
              [else got])))
        actual))

  (define (collect-hints expected actual)
    (define hints (make-hasheq))
    (when (and (list? expected) (list? actual) (= (length expected) (length actual)))
      (let loop-list ([es expected] [as actual])
        (for ([e (in-list es)] [a (in-list as)])
          (let loop ([left (walk-norm e)] [right (walk-norm a)])
            (match* (left right)
              [(_ _) #:when (or (eq? left right) (and (exact-integer? left) (equal? left right))) (void)]
              [(_ (? unknown? var))
               (unless (or (unknown? left) (hash-has-key? hints var))
                 (hash-set! hints var left))]
              [(`(Refine ,_ ,_) _) (void)]
              [(_ `(Refine ,_ ,_)) (void)]
              [(`(,c1 ,ls ...) `(,c2 ,rs ...))
               #:when (and (eq? c1 c2) (= (length ls) (length rs)))
               (loop-list ls rs)]
              [(_ _) (void)])))))
    hints)

  (define (apply-hints type hints)
    (if (hash-empty? hints)
        type
        (let subst ([t (walk type)])
          (match t
            [`(Refine ,_ ,_) t]
            [`(Slice ,p ,a ,f ,e) `(Slice ,p ,(subst a) ,f ,e)]
            [(? unknown? var) (hash-ref hints var t)]
            [`(View ,inner) (view-project (subst inner))]
            [`(,c ,elems ...) `(,c ,@(map subst elems))]
            [_ t]))))

  ;; Erase top-level scalar refinements from sibling branch hints so a sibling
  ;; arm never imposes its refinement on another arm when no enclosing expected
  ;; type requires it (while preserving sum/box/struct layout hints).
  (define (widen-sibling-hint types)
    (if (list? types)
        (map (λ (t) (if (refine-type? (walk-norm t)) 'i32 t)) types)
        types))

  (define (combine-expected primary fallback)
    (cond
      [(or (not primary) (eq? primary 'dead)) fallback]
      [(or (not fallback) (eq? fallback 'dead)) primary]
      [(= (length primary) (length fallback))
       (map (λ (p f)
              (let combine ([p (walk p)] [f (walk f)])
                (cond
                  [(unknown? p) f]
                  [(refine-type? p) p]
                  [(and (slice-type? p) (slice-type? f))
                   `(Slice ,(cadr p) ,(combine (caddr p) (caddr f)) ,(cadddr p) ,(list-ref p 4))]
                  [(and (pair? p) (pair? f) (eq? (car p) (car f)) (= (length p) (length f)))
                   (cons (car p) (map combine (cdr p) (cdr f)))]
                  [else p])))
            primary fallback)]
      [else primary]))

  (define (collect-fallback-candidates! candidates actual expected)
    (when expected
      (let loop ([a (walk actual)] [e (resolve expected)])
        (match* (a e)
          [(_ _) #:when (eq? a e) (void)]
          [((? unknown? var) _)
           (unless (or (unknown? e) (occurs? var e))
             (cond
               [(not (hash-has-key? candidates var))
                (hash-set! candidates var e)]
               [(equal? (hash-ref candidates var) e)
                (void)]
               [else
                (hash-set! candidates var 'conflict)]))]
          [(`(Refine ,_ ,_) _) (void)]
          [(_ `(Refine ,_ ,_)) (void)]
          [(`(Slice ,_ ,a1 ,_ ,_) `(Slice ,_ ,a2 ,_ ,_)) (loop (walk a1) a2)]
          [(`(,c1 ,as ...) `(,c2 ,es ...))
           #:when (and (eq? c1 c2) (= (length as) (length es)))
           (for ([a (in-list as)] [e (in-list es)])
             (loop (walk a) e))]
          [(_ _) (void)]))))

  (define (merge-branch-types current actual source context)
    (cond
      [(or (not current) (eq? current 'dead)) actual]
      [(eq? actual 'dead) current]
      [else
       (unless (= (length current) (length actual))
         (raise-syntax-error 'pre-racket
                             (format "~a: expected ~a value(s), got ~a"
                                     context (length current) (length actual))
                             source))
       (for/list ([c (in-list current)] [a (in-list actual)])
         (define cw (walk-norm c))
         (define aw (walk-norm a))
         (cond
           [(and (refine-type? cw) (refine-type? aw))
            (if (refine-alpha-equal? cw aw) c 'i32)]
           [(and (refine-type? cw) (eq? aw 'i32)) 'i32]
           [(and (eq? cw 'i32) (refine-type? aw)) 'i32]
           [else
            (unify! c a source context)
            c]))]))

  (define (dead-expr? expr)
    (hash-has-key? dead expr))

  (define (resolve-inst-arg raw-arg kind callee inst-source)
    (match-define (raw-inst-arg type-stx tbindings nominals aliases) raw-arg)
    (cond
      [(eq? kind 'Nat)
       (substitute-nat-expr (normalize-nat-arg type-stx tbindings) (current-rigid-types))]
      [(eq? kind 'Prov)
       (substitute-prov (normalize-prov-arg type-stx tbindings) (current-rigid-types))]
      [else
       (define raw-type (normalize-inst-type type-stx tbindings nominals aliases))
       (when (lin-expr? raw-type)
         (raise-syntax-error 'pre-racket
                             (format "~a: type parameter cannot be instantiated with Nat index ~s"
                                     callee (lin-expr->datum raw-type))
                             inst-source))
       (when (prov-expr? raw-type)
         (raise-syntax-error 'pre-racket
                             (format "~a: type parameter cannot be instantiated with Prov ~s"
                                     callee (prov->datum raw-type))
                             inst-source))
       (substitute-type raw-type (current-rigid-types))]))

  (define (call-signature expr name source reachable? gamma [insts '()] #:register-instances? [register-instances? #t])
    (when (and (eq? (current-pre-racket-tier) 'kernel) (eq? name 'not))
      (raise-syntax-error 'pre-racket
                          (format "~a is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket" name)
                          source))
    (define op (hash-ref operations name #f))
    (when (and op
               (eq? (current-pre-racket-tier) 'kernel)
               (not (memq (nominal-operation-action op) '(pack unpack))))
      (raise-syntax-error 'pre-racket
                          (format "~a is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket" name)
                          source))
    (define scheme
      (hash-ref schemes name
                (λ ()
                  (raise-syntax-error 'pre-racket (format "unknown function: ~a" name) source))))
    (define-values (bindings arrow) (scheme-parts scheme))
    (define-values (remaining explicit-subs)
      (for/fold ([rem bindings] [subs (hasheq)]) ([inst (in-list insts)])
        (match-define (list idx raw-type inst-source) inst)
        (when (null? rem)
          (raise-syntax-error 'pre-racket (format "inst-at: ~a has no remaining type parameters" name) inst-source))
        (unless (< idx (length rem))
          (raise-syntax-error 'pre-racket
                              (format "inst-at: type parameter index ~a out of range for ~a (~a remaining)"
                                      idx name (length rem))
                              inst-source))
        (match-define `(,param-name : ,kind) (list-ref rem idx))
        (define inst-val
          (cond
            [(eq? kind 'Nat)
             (resolve-inst-arg raw-type 'Nat name inst-source)]
            [(eq? kind 'Prov)
             (resolve-inst-arg raw-type 'Prov name inst-source)]
            [else
             (define inst-type (resolve-inst-arg raw-type kind name inst-source))
             (cond
               [(memq name '(ebox debox))
                (unless (type-layout inst-type)
                  (raise-syntax-error 'pre-racket
                                      (format "~a: expected an object with a static layout, got ~s"
                                              name (type-datum inst-type))
                                      inst-source))]
               [(eq? kind 'Copy) (check-copy! name inst-type inst-source)]
               [else
                (unless (word-type? inst-type)
                  (raise-syntax-error 'pre-racket
                                      (format "~a: type parameter requires a Word, got ~s"
                                              name (type-datum inst-type))
                                      inst-source))])
             inst-type]))
        (values (append (take rem idx) (drop rem (add1 idx)))
                (hash-set subs param-name inst-val))))
    (define all-subs
      (for/fold ([subs explicit-subs]) ([binding (in-list remaining)])
        (match-define `(,param-name : ,kind) binding)
        (cond
          [(eq? kind 'Nat)
           (define nu (fresh-nat-unknown! gamma reachable?))
           (when register-instances?
             (set! instances (cons (list expr name source nu 'Nat reachable?) instances)))
           (hash-set subs param-name (lin-var nu))]
          [(eq? kind 'Prov)
           (define pu (fresh-prov-unknown! reachable?))
           (when register-instances?
             (set! instances (cons (list expr name source pu 'Prov reachable?) instances)))
           (hash-set subs param-name pu)]
          [else
           (define variable (fresh-unknown!))
           (when register-instances?
             (set! instances (cons (list expr name source variable kind reachable?) instances)))
           (hash-set subs param-name variable)])))
    (substitute-type arrow all-subs))

  (define (check-stack-payload! callee payload source)
    (define type (resolve payload))
    (when (contains-view? type)
      (raise-syntax-error 'pre-racket
                          (format "~a: cannot store View type ~s in a box"
                                  callee (type-datum type))
                          source))
    (unless (stack-type? type)
      (raise-syntax-error 'pre-racket
                          (format "~a: requires a single-value type (Word, Void, Vector, Struct, or value-level ⊕), got ~s"
                                  callee (type-datum type))
                          source)))

  (define (check-box-ref-payload! payload source)
    (define type (resolve payload))
    (unless (stack-type? type)
      (raise-syntax-error 'pre-racket
                          (format "box-ref: unsupported box payload ~s"
                                  (type-datum type))
                          source)))

  (define (check-peek-payload! type source)
    (unless (and (stack-type? type) (copyable-type? type))
      (raise-syntax-error 'pre-racket
                          (format "peek: type parameter requires a Copy type, got ~s~a" (type-datum type)
                                  (if (and (not (word-type? type)) (not (stack-type? type)) (type-layout type))
                                      "; use a generated structure field operation"
                                      ""))
                          source)))

  (define (check-copy! callee type source)
    (unless (kind-allows? 'Copy type)
      (raise-syntax-error 'pre-racket
                          (format "~a: type parameter requires a Copy type, got ~s" callee (type-datum type))
                          source)))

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

  (define (record-synth-expr! e res [expected #f] [rec-reachable? #t])
    (match-define (check-result is-dead? res-types) res)
    (when is-dead?
      (hash-set! dead e #t))
    (hash-set! results e (or res-types expected 'dead))
    (when rec-reachable?
      (set! expressions (cons e expressions)))
    e)

  (define (rewrite-dead-match! expr scrutinee source expected)
    (define kernel-absurd (expression `(match ,scrutinee ()) source))
    (hash-set! resolved-matches kernel-absurd '())
    (record-synth-expr! kernel-absurd (dead-result) expected #f)
    (hash-set! rewritten expr kernel-absurd)
    (dead-result))

  (define (lookup-struct-pack-ctor head)
    (for/first ([(op-name op) (in-hash operations)]
                #:when (and (eq? (nominal-operation-action op) 'pack)
                            (let*-values ([(_ arrow) (scheme-parts (nominal-operation-scheme op))]
                                          [(_ outs) (signature-parts arrow)])
                              (and (pair? outs) (pair? (car outs)) (eq? (caar outs) head)))))
      op-name))

  (define (flatten-call-inputs callee inputs)
    (define fixed-k (hash-ref rest-arities callee #f))
    (if (and fixed-k (= (length inputs) (add1 fixed-k)))
        (match (walk-norm (list-ref inputs fixed-k))
          [`(List ,rest-elems ...) (append (take inputs fixed-k) rest-elems)]
          [_ inputs])
        inputs))

  (define (flatten-and-conjuncts p)
    (match p
      [`(and ,ps ...) (append-map flatten-and-conjuncts ps)]
      [_ (list p)]))

  (define (join-scalar-types a t cur-gamma)
    (cond
      [(and (refine-type? a) (refine-type? t))
       (match-define `(Refine ,v1 ,p1) a)
       (match-define `(Refine ,_v2 ,p2) t)
       (cond
         [(refine-alpha-equal? a t) a]
         [else
          (define cs1 (flatten-and-conjuncts p1))
          (define cs2 (flatten-and-conjuncts p2))
          (define dummy (binding (gensym 'rjoin) #f))
          (define g1 (cons (ast-pred->solver-pred p1 #f (lin-var dummy) resolve-nat) cur-gamma))
          (define g2 (cons (ast-pred->solver-pred p2 #f (lin-var dummy) resolve-nat) cur-gamma))
          (define keep1
            (for/list ([c (in-list cs1)]
                       #:when (or (member c cs2)
                                  (eq? (refine-prove g2 (ast-pred->solver-pred c #f (lin-var dummy) resolve-nat)) 'proved)))
              c))
          (define keep2
            (for/list ([c (in-list cs2)]
                       #:when (and (not (member c keep1))
                                   (eq? (refine-prove g1 (ast-pred->solver-pred c #f (lin-var dummy) resolve-nat)) 'proved)))
              c))
          (define common (remove-duplicates (append keep1 keep2)))
          (cond
            [(null? common) 'i32]
            [(= (length common) 1) `(Refine ,v1 ,(car common))]
            [else `(Refine ,v1 (and ,@common))])])]
      [else 'i32]))

  ;; Join flow-sensitive post-states across control-flow branches.
  ;; Each entry in `branch-entries` is (list branch-expr dead? post-state post-extra arm-source).
  ;; Returns (values joined-state joined-extra join-decls per-branch-moves-hash).
  (define (join-branch-states! pre-state pre-extra branch-entries source context reachable? gamma)
    (define live-entries (filter (λ (e) (not (cadr e))) branch-entries))
    (cond
      [(null? live-entries)
       (values pre-state pre-extra '() (hasheq))]
      [else
       (define cur-gamma (current-gamma gamma))
       (define moves-by-expr (make-hasheq))
       (define join-decls '())
       (define joined-extra pre-extra)
       (define joined-state
         (for/fold ([st (hasheq)]) ([(b pre-bs) (in-hash pre-state)])
           (define b-states (for/list ([e (in-list live-entries)]) (hash-ref (caddr e) b)))
           (define all-consumed? (andmap bstate-consumed? b-states))
           (define all-acquired? (andmap bstate-acquired? b-states))
           (define all-live? (andmap bstate-live? b-states))
           (cond
             [all-consumed?
              (hash-set st b (car b-states))]
             [all-acquired?
              (hash-set st b (bstate-acquired))]
             [(not all-live?)
              (cond
                [(and (equal? context "if") (= (length live-entries) 2))
                 (define then-st (caddr (car live-entries)))
                 (define else-st (caddr (cadr live-entries)))
                 (define then-only
                   (sort (for/list ([(k _) (in-hash pre-state)]
                                    #:when (and (bstate-consumed? (hash-ref then-st k))
                                                (bstate-live? (hash-ref else-st k))))
                           (binding-name k))
                         symbol<?))
                 (define else-only
                   (sort (for/list ([(k _) (in-hash pre-state)]
                                    #:when (and (bstate-live? (hash-ref then-st k))
                                                (bstate-consumed? (hash-ref else-st k))))
                           (binding-name k))
                         symbol<?))
                 (define (fmt xs)
                   (if (null? xs) "(none)" (string-join (map symbol->string xs) ", ")))
                 (raise-syntax-error 'pre-racket
                                     (format "if branches consume different linear bindings; then only: ~a; else only: ~a"
                                             (fmt then-only) (fmt else-only))
                                     source)]
                [else
                 (raise-syntax-error 'pre-racket
                                     (format "~a: branches disagree on liveness of ~a (live in one branch, consumed in another)"
                                             context (binding-name b))
                                     source)])]
             [else
              (define first-v (bstate-live-version (car b-states)))
              (define same-version? (andmap (λ (bs) (eq? (bstate-live-version bs) first-v)) (cdr b-states)))
              (define unchanged?
                (and same-version?
                     (bstate-live? pre-bs)
                     (eq? (bstate-live-version pre-bs) first-v)))
              (cond
                [unchanged?
                 (hash-set st b (car b-states))]
                [else
                 (define joined-ty
                   (for/fold ([acc (bstate-live-type (car b-states))])
                             ([bs (in-list (cdr b-states))])
                     (define ty (bstate-live-type bs))
                     (define a (walk-norm acc))
                     (define t (walk-norm ty))
                     (cond
                       [(and (or (eq? a 'i32) (refine-type? a))
                             (or (eq? t 'i32) (refine-type? t)))
                        (join-scalar-types a t cur-gamma)]
                       [else
                        (unify! acc ty source
                                (format "~a: incompatible types for ~a across branches" context (binding-name b))
                                cur-gamma reachable?)
                        acc])))
                 (define v-join (fresh-version b source))
                 (set! join-decls (cons (cons v-join joined-ty) join-decls))
                 (for ([e (in-list live-entries)] [bs (in-list b-states)])
                   (define bexpr (car e))
                   (hash-set! moves-by-expr bexpr
                              (cons (cons v-join (bstate-live-version bs))
                                    (hash-ref moves-by-expr bexpr '()))))
                 (set! joined-extra (gamma-add-binder joined-extra v-join joined-ty))
                 (hash-set st b (bstate-live v-join joined-ty))])])))
       (values joined-state joined-extra (reverse join-decls) moves-by-expr)]))

  (define (wrap-branch-moves! branch-expr moves)
    (unless (null? moves)
      (define existing (hash-ref rewritten branch-expr #f))
      (define inner (or existing branch-expr))
      (hash-set! rewritten branch-expr (expression `(branch-moves ,(reverse moves) ,inner) (expression-source branch-expr)))))

  (define (wrap-with-locals! target-expr join-decls)
    (unless (null? join-decls)
      (define existing (hash-ref rewritten target-expr #f))
      (define inner (or existing target-expr))
      (hash-set! rewritten target-expr (expression `(with-locals ,join-decls ,inner) (expression-source target-expr)))))

  (define (infer-kernel-match expr scrutinee scrutinee-res arms env source expected reachable? gamma)
    (define scrutinee-dead? (result-dead? scrutinee-res))
    (define scrutinee-types (check-result-types scrutinee-res))
    (cond
      [(not (result-has-shape? scrutinee-res))
       (hash-set! resolved-matches expr '())
       (dead-result)]
      [(and (= (length scrutinee-types) 1) (unknown? (resolve (car scrutinee-types))))
       (raise-syntax-error 'pre-racket "match: cannot infer scrutinee type; add a type annotation" source)]
      [(and (= (length scrutinee-types) 1) (uninhabited-type? (resolve (car scrutinee-types))))
       (unless (null? arms)
         (raise-syntax-error 'pre-racket "match on uninhabited type 0 requires 0 branches" source))
       (hash-set! resolved-matches expr '())
       (dead-result)]
      [(and (= (length scrutinee-types) 1)
            (let ([t (resolve (car scrutinee-types))])
              (or (match t [`(⊕ ,_ ...) #t] [_ #f])
                  (and (exact-nonnegative-integer? t) (>= t 1)))))
       (define sum-type (resolve (car scrutinee-types)))
       (define count (sum-arm-count sum-type))
       (define seen (mutable-seteqv))
       (define has-else? #f)
       (define resolved-arms
         (for/list ([arm (in-list arms)])
           (match-define (variant-arm pre-tag pats body arm-source) arm)
           (define-values (tag b)
             (if pre-tag
                 (values pre-tag (car pats))
                 (begin
                   (unless (= (length pats) 1)
                     (raise-syntax-error 'pre-racket "expected [(variant k id) body ...]" arm-source))
                   (match (car pats)
                     [(variant-pattern t (? binding? binder) _) (values t binder)]
                     [_ (raise-syntax-error 'pre-racket "in pre-racket/kernel, match clauses must be [(variant k id) body ...]" arm-source)]))))
           (cond
             [(eq? tag 'else)
              (when has-else?
                (raise-syntax-error 'pre-racket "duplicate else match arm" arm-source))
              (set! has-else? #t)
              (variant-arm 'else (list b) body arm-source)]
             [else
              (unless (< tag count)
                (raise-syntax-error 'pre-racket
                                    (format "match tag ~a out of range for ~a-arm sum ~s"
                                            tag count (type-datum sum-type))
                                    arm-source))
              (when (sum-arm-uninhabited? sum-type tag)
                (raise-syntax-error 'pre-racket
                                    (format "match clause targets uninhabited 0 arm (tag ~a)" tag)
                                    arm-source))
              (when (set-member? seen tag)
                (raise-syntax-error 'pre-racket (format "duplicate match tag: ~a" tag) arm-source))
              (set-add! seen tag)
              (variant-arm tag (list b) body arm-source)])))
       (define missing
         (cond
           [has-else? '()]
           [(exact-nonnegative-integer? sum-type)
            (if (= (set-count seen) sum-type)
                '()
                (let loop ([tag 0] [acc '()] [found 0])
                  (cond
                    [(or (= tag sum-type) (= found 8))
                     (define rev (reverse acc))
                     (if (< tag sum-type) (append rev '("...")) rev)]
                    [(set-member? seen tag) (loop (add1 tag) acc found)]
                    [else (loop (add1 tag) (cons (number->string tag) acc) (add1 found))])))]
           [else
            (for/list ([arm-type (in-list (cdr sum-type))] [tag (in-naturals)]
                       #:unless (or (uninhabited-type? arm-type) (set-member? seen tag)))
              (number->string tag))]))
       (unless (null? missing)
         (raise-syntax-error 'pre-racket
                             (format "non-exhaustive match; missing tag(s): ~a" (string-join missing ", "))
                             source))
       (cond
         [scrutinee-dead?
          (hash-set! resolved-matches expr '())
          (dead-result)]
         [else
          (hash-set! resolved-matches expr resolved-arms)
          (define pre-state (unbox state-cell))
          (define pre-extra (unbox extra-gamma-cell))
          (define-values (merged branch-entries-rev)
            (for/fold ([branch-expected #f] [entries '()]) ([arm (in-list resolved-arms)])
              (define arm-tag (variant-arm-tag arm))
              (define arm-type (if (eq? arm-tag 'else) sum-type (sum-arm-type sum-type arm-tag)))
              (define binder (car (variant-arm-binders arm)))
              (define branch-env (hash-set env binder arm-type))
              (define branch-gamma (gamma-add-binder gamma binder arm-type))
              (define arm-body (variant-arm-body arm))
              (define target (combine-expected expected (widen-sibling-hint branch-expected)))
              (set-box! state-cell (hash-set pre-state binder (bstate-live binder arm-type)))
              (set-box! extra-gamma-cell pre-extra)
              (define actual-res (infer arm-body branch-env target reachable? branch-gamma))
              (define post-arm-state (hash-remove (unbox state-cell) binder))
              (define post-arm-extra (unbox extra-gamma-cell))
              (define actual-live
                (if (result-dead? actual-res)
                    'dead
                    (coerce-expected-results! expected (check-result-types actual-res) arm-body
                                              (current-gamma branch-gamma) reachable?
                                              (variant-arm-source arm) "match branch result")))
              (define next-merged
                (merge-branch-types branch-expected actual-live (variant-arm-source arm) "match branch result"))
              (values next-merged
                      (cons (list arm-body (result-dead? actual-res) post-arm-state post-arm-extra (variant-arm-source arm))
                            entries))))
          (define-values (joined-state joined-extra join-decls moves-by-expr)
            (join-branch-states! pre-state pre-extra (reverse branch-entries-rev) source "match" reachable? gamma))
          (set-box! state-cell joined-state)
          (set-box! extra-gamma-cell joined-extra)
          (for ([(bexpr moves) (in-hash moves-by-expr)])
            (wrap-branch-moves! bexpr moves))
          (wrap-with-locals! expr join-decls)
          (if (or (not merged) (eq? merged 'dead))
              (dead-result)
              (live-result merged))])]
      [else
       (if (= (length scrutinee-types) 1)
           (raise-syntax-error 'pre-racket
                               (format "match requires a sum or finite type scrutinee, got ~s"
                                       (type-datum (resolve (car scrutinee-types))))
                               source)
           (raise-syntax-error 'pre-racket
                               (format "match requires a single-value scrutinee, got ~a value(s)"
                                       (length scrutinee-types))
                               source))]))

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

  (define (compile-base-match expr scrutinee scrutinee-res arms env source expected reachable? gamma pre-scrut-state pre-scrut-extra)
    (define scrutinee-types (check-result-types scrutinee-res))
    (cond
      [(not (result-has-shape? scrutinee-res))
       (rewrite-dead-match! expr scrutinee source expected)]
      [(and (= (length scrutinee-types) 1) (unknown? (resolve (car scrutinee-types))))
       (raise-syntax-error 'pre-racket "match: cannot infer scrutinee type; add a type annotation" source)]
      [(not (= (length scrutinee-types) 1))
       (raise-syntax-error 'pre-racket
                           (format "match requires a single-value scrutinee, got ~a value(s)"
                                   (length scrutinee-types))
                           source)]
      [(uninhabited-type? (resolve (car scrutinee-types)))
       (unless (null? arms)
         (raise-syntax-error 'pre-racket "match on uninhabited type 0 requires 0 branches" source))
       (rewrite-dead-match! expr scrutinee source expected)]
      [else
       ;; Phase 1: Validate and resolve every source pattern once (including clauses
       ;; after wildcards), performing constructor lookup, View field projection,
       ;; tag bounds, 0-arm checks, and list arity validation upfront.
       (define (resolve-pattern! pat pat-type fallback-src)
         (define T (resolve pat-type))
         (match pat
           [(wildcard-pattern pat-src) (rpat-wild pat-src)]
           [(? binding? b) (rpat-bind b T (binding-source b))]
           [(variant-pattern tag subpat pat-src)
            (unless (or (match T [`(⊕ ,_ ...) #t] [_ #f])
                        (and (exact-nonnegative-integer? T) (>= T 1)))
              (raise-syntax-error 'pre-racket
                                  (format "expected variant or tag pattern for sum type ~s" (type-datum T))
                                  pat-src))
            (define n (sum-arm-count T))
            (unless (< tag n)
              (raise-syntax-error 'pre-racket
                                  (format "match tag ~a out of range for ~a-arm sum ~s"
                                          tag n (type-datum T))
                                  pat-src))
            (when (sum-arm-uninhabited? T tag)
              (raise-syntax-error 'pre-racket
                                  (format "match clause targets uninhabited 0 arm (tag ~a)" tag)
                                  pat-src))
            (define arm-type (sum-arm-type T tag))
            (rpat-variant tag (resolve-pattern! subpat arm-type pat-src) arm-type pat-src)]
           [(list-pattern subpats rest-pat pat-src)
            (cond
              [(and (unknown? T) (not rest-pat))
               (define elem-vars (for/list ([_ (in-list subpats)]) (fresh-unknown!)))
               (unify! `(List ,@elem-vars) T pat-src "match list pattern")
               (resolve-pattern! pat (resolve T) fallback-src)]
              [else
               (define elems
                 (match T
                   [`(List ,es ...) es]
                   [_ (raise-syntax-error 'pre-racket
                                          (format "expected (list ...) pattern for type ~s" (type-datum T))
                                          pat-src)]))
               (define p (length elems))
               (if rest-pat
                   (unless (>= p (length subpats))
                     (raise-syntax-error 'pre-racket
                                         (format "list pattern requires at least ~a element(s), got ~a"
                                                 (length subpats) p)
                                         pat-src))
                   (unless (= p (length subpats))
                     (raise-syntax-error 'pre-racket
                                         (format "list pattern requires ~a element(s), got ~a"
                                                 p (length subpats))
                                         pat-src)))
               (define subpats*
                 (for/list ([sp (in-list subpats)] [et (in-list elems)])
                   (resolve-pattern! sp et pat-src)))
               (define rest-pat*
                 (and rest-pat
                      (resolve-pattern! rest-pat `(List ,@(drop elems (length subpats))) pat-src)))
               (rpat-list subpats* rest-pat* elems pat-src)])]
           [(struct-pattern ctor subpats pat-src)
            (cond
              [(unknown? T)
               (define op (hash-ref operations ctor #f))
               (unless (and op (eq? (nominal-operation-action op) 'pack))
                 (raise-syntax-error 'pre-racket
                                     (format "match pattern ~a is not a declared struct constructor" ctor)
                                     pat-src))
               (define-values (bindings arrow) (scheme-parts (nominal-operation-scheme op)))
               (define subs
                 (for/hasheq ([b (in-list bindings)])
                   (match-define `(,param-name : ,_kind) b)
                   (values param-name (fresh-unknown!))))
               (define-values (_field-types outs) (signature-parts (substitute-type arrow subs)))
               (unify! (car outs) T pat-src (format "match pattern ~a" ctor))
               (resolve-pattern! pat (resolve T) fallback-src)]
              [else
               (define-values (viewing? head args)
                 (match T
                   [`(View (,(? nominal-struct-head? h) ,as ...)) (values #t h as)]
                   [`(,(? nominal-struct-head? h) ,as ...) (values #f h as)]
                   [(or `(⊕ ,_ ...) (? exact-nonnegative-integer?))
                    (raise-syntax-error 'pre-racket
                                        (format "expected variant or tag pattern for sum type ~s" (type-datum T))
                                        pat-src)]
                   ['Boolean
                    (raise-syntax-error 'pre-racket
                                        "expected boolean literal (#t or #f), _, or variable in Boolean match"
                                        pat-src)]
                   [(? (λ (x) (or (eq? x 'i32) (refine-type? x))))
                    (raise-syntax-error 'pre-racket
                                        "expected integer literal, _, or variable in i32 match"
                                        pat-src)]
                   [_ (raise-syntax-error 'pre-racket
                                          (format "cannot destructure type ~s in match" (type-datum T))
                                          pat-src)]))
               (define raw-fields (nominal-instantiated-fields head args))
               (define field-types (if viewing? (map view-project raw-fields) raw-fields))
               (define expected-ctor (lookup-struct-pack-ctor head))
               (unless (eq? ctor expected-ctor)
                 (raise-syntax-error 'pre-racket
                                     (format "match pattern ~a does not match struct type ~s"
                                             ctor (type-datum T))
                                     pat-src))
               (unless (= (length subpats) (length field-types))
                 (raise-syntax-error 'pre-racket
                                     (format "struct pattern ~a requires ~a field(s), got ~a"
                                             ctor (length field-types) (length subpats))
                                     pat-src))
               (define unpack-name (string->symbol (format "~a->values" expected-ctor)))
               (define subpats*
                 (for/list ([sp (in-list subpats)] [ft (in-list field-types)])
                   (resolve-pattern! sp ft pat-src)))
               (rpat-struct expected-ctor unpack-name viewing? subpats* field-types pat-src)])]
           [(lit-pattern v pat-src)
            (cond
              [(boolean? v)
               (unless (eq? T 'Boolean)
                 (raise-syntax-error 'pre-racket
                                     (format "boolean literal pattern does not match type ~s" (type-datum T))
                                     pat-src))
               (rpat-lit v pat-src)]
              [(exact-integer? v)
               (unless (or (eq? T 'i32) (refine-type? T))
                 (raise-syntax-error 'pre-racket
                                     (format "integer literal pattern does not match type ~s" (type-datum T))
                                     pat-src))
               (rpat-lit v pat-src)]
              [else
               (raise-syntax-error 'pre-racket "unsupported literal pattern" pat-src)])]
           [_ (raise-syntax-error 'pre-racket "unsupported match pattern" fallback-src)]))

       (define initial-scr-type (resolve (car scrutinee-types)))
       (define init-rows
         (for/list ([arm (in-list arms)])
           (match-define (variant-arm _ pats arm-body arm-src) arm)
           (list (list (resolve-pattern! (car pats) initial-scr-type arm-src)) arm-body arm-src)))
       (define scr-type (resolve (car scrutinee-types)))
       ;; Reuse a variable scrutinee directly unless it is linear (or unresolved)
       ;; and the first row is a top-level `_` wildcard, which would otherwise drop
       ;; the scrutinee before check-linearity can enforce use-after-consume and
       ;; non-droppability.
       (define top-wildcard?
         (and (pair? init-rows)
              (rpat-wild? (car (car (car init-rows))))))
       (define existing-var
         (and (or (not top-wildcard?)
                  (and (not (unresolved? scr-type))
                       (unrestricted-type? scr-type)))
              (match (expression-form scrutinee)
                [`(var ,b) b]
                [_ #f])))
       (define scr-var (or existing-var (binding (gensym 'm) source)))
       (define (var-expr b [s source]) (expression `(var ,b) s))
       (define (wrap-bind binder rhs-expr body-expr [s source])
         (expression `(let-values ,(list binder) #f ,rhs-expr ,body-expr) s))

       ;; Phase 2: Compile resolved pattern matrix into pure kernel eliminators,
       ;; cloning each leaf expression to keep path-derived proof facts isolated.
       (define (compile-matrix cols col-types rows)
         (cond
           [(null? rows)
            (raise-syntax-error 'pre-racket "non-exhaustive match" source)]
           [else
            (define first-pats (car (car rows)))
            (define non-leaf-col
              (for/first ([p (in-list first-pats)] [idx (in-naturals)]
                          #:when (not (or (rpat-wild? p) (rpat-bind? p))))
                idx))
            (cond
              [(not non-leaf-col)
               (match-define (list pats arm-body _arm-src) (car rows))
               (define leaf-expr
                 (for/fold ([body arm-body]) ([pat (in-list (reverse pats))] [col (in-list (reverse cols))])
                   (match pat
                     [(rpat-bind b _ _) (wrap-bind b (var-expr col) body)]
                     [_ body])))
               (clone-expr leaf-expr)]
              [else
               (define j non-leaf-col)
               (define x (list-ref cols j))
               (define T (resolve (list-ref col-types j)))
               (define sample-pat (list-ref first-pats j))
               (match sample-pat
                 ;; 1. Sum or Fin n
                 [(rpat-variant _ _ _ _)
                  (define active-count (sum-active-count T))
                  (define-values (explicit-tags explicit-set)
                    (let loop ([rs rows] [seen (seteqv)] [acc '()])
                      (if (null? rs)
                          (values (reverse acc) seen)
                          (match (list-ref (car (car rs)) j)
                            [(rpat-variant k _ _ _)
                             (if (set-member? seen k)
                                 (loop (cdr rs) seen acc)
                                 (loop (cdr rs) (set-add seen k) (cons k acc)))]
                            [_ (loop (cdr rs) seen acc)]))))
                  (define has-default?
                    (for/or ([row (in-list rows)])
                      (define p (list-ref (car row) j))
                      (or (rpat-wild? p) (rpat-bind? p))))
                  (define use-else?
                    (and has-default?
                         (>= active-count 2)
                         (> active-count (length explicit-tags))))
                  (when (and (not use-else?)
                             (not has-default?)
                             (exact-nonnegative-integer? T)
                             (< (length explicit-tags) T))
                    (define missing-tag
                      (for/first ([tag (in-range T)] #:unless (set-member? explicit-set tag))
                        tag))
                    (raise-syntax-error 'pre-racket
                                        (format "non-exhaustive match; missing tag ~a" missing-tag)
                                        source))
                  (define dispatch-tags (if use-else? explicit-tags (sum-active-tags T)))
                  (define explicit-arms
                    (for/list ([tag (in-list dispatch-tags)])
                      (define arm-type (sum-arm-type T tag))
                      (define tmp-k (binding (gensym 'v) source))
                      (define rows-k
                        (for/fold ([acc '()]) ([row (in-list rows)])
                          (match-define (list pats arm-body arm-src) row)
                          (match (list-ref pats j)
                            [(rpat-variant k subpat _ _)
                             (if (= k tag)
                                 (cons (list (list-set pats j subpat) arm-body arm-src) acc)
                                 acc)]
                            [(rpat-wild _)
                             (cons (list (list-set pats j (rpat-wild source)) arm-body arm-src) acc)]
                            [(rpat-bind b _ _)
                             (define rewrapped
                               (expression `(ann ,(expression `(variant ,tag ,(var-expr tmp-k)) source) ,T) source))
                             (cons (list (list-set pats j (rpat-wild source))
                                         (wrap-bind b rewrapped arm-body arm-src)
                                         arm-src)
                                   acc)])))
                      (define rows-k* (reverse rows-k))
                      (when (null? rows-k*)
                        (raise-syntax-error 'pre-racket
                                            (format "non-exhaustive match; missing tag ~a" tag)
                                            source))
                      (define sub-tree
                        (compile-matrix (list-set cols j tmp-k)
                                        (list-set col-types j arm-type)
                                        rows-k*))
                      (variant-arm tag (list tmp-k) sub-tree source)))
                  (define kernel-arms
                    (if use-else?
                        (let ()
                          (define default-binder (binding (gensym 'vd) source))
                          (define default-rows
                            (reverse
                             (for/fold ([acc '()]) ([row (in-list rows)])
                               (match-define (list pats arm-body arm-src) row)
                               (match (list-ref pats j)
                                 [(rpat-wild _)
                                  (cons (list (list-set pats j (rpat-wild source)) arm-body arm-src) acc)]
                                 [(rpat-bind b _ _)
                                  (cons (list (list-set pats j (rpat-wild source))
                                              (wrap-bind b (var-expr default-binder) arm-body arm-src)
                                              arm-src)
                                        acc)]
                                 [_ acc]))))
                          (define default-tree
                            (compile-matrix (list-set cols j default-binder)
                                            (list-set col-types j T)
                                            default-rows))
                          (append explicit-arms (list (variant-arm 'else (list default-binder) default-tree source))))
                        explicit-arms))
                  (expression `(match ,(var-expr x) ,kernel-arms) source)]
                 ;; 2. (List U0 ... Up-1)
                 [(rpat-list _ _ elems _)
                  (define p (length elems))
                  (define tmps (for/list ([_ (in-list elems)]) (binding (gensym 'l) source)))
                  (define cols-before (take cols j))
                  (define cols-after (drop cols (add1 j)))
                  (define types-before (take col-types j))
                  (define types-after (drop col-types (add1 j)))
                  (define extra-rest-col #f)
                  (define extra-rest-type #f)
                  (define extra-rest-start #f)
                  (define rows*
                    (for/list ([row (in-list rows)])
                      (match-define (list pats arm-body arm-src) row)
                      (define pb (take pats j))
                      (define pa (drop pats (add1 j)))
                      (match (list-ref pats j)
                        [(rpat-wild _)
                         (list (append pb (make-list p (rpat-wild source)) pa) arm-body arm-src)]
                        [(rpat-bind b _ _)
                         (define rewrapped (expression `(list ,(map var-expr tmps)) source))
                         (list (append pb (make-list p (rpat-wild source)) pa)
                               (wrap-bind b rewrapped arm-body arm-src)
                               arm-src)]
                        [(rpat-list subpats #f _ _)
                         (list (append pb subpats pa) arm-body arm-src)]
                        [(rpat-list subpats rest-pat _ _)
                         (define m (length subpats))
                         (define tail-tmps (drop tmps m))
                         (define tail-types (drop elems m))
                         (match rest-pat
                           [(rpat-wild _)
                            (list (append pb subpats (make-list (- p m) (rpat-wild source)) pa)
                                  arm-body arm-src)]
                           [(rpat-bind rb _ _)
                            (define rewrapped (expression `(list ,(map var-expr tail-tmps)) source))
                            (list (append pb subpats (make-list (- p m) (rpat-wild source)) pa)
                                  (wrap-bind rb rewrapped arm-body arm-src)
                                  arm-src)]
                           [_
                            (unless extra-rest-col
                              (set! extra-rest-col (binding (gensym 'lr) source))
                              (set! extra-rest-type `(List ,@tail-types))
                              (set! extra-rest-start m))
                            (list (append pb subpats (make-list (- p m) (rpat-wild source)) pa)
                                  arm-body arm-src)])])))
                  (define-values (final-cols final-types final-rows)
                    (if extra-rest-col
                        (let ([rows**
                               (for/list ([orig-row (in-list rows)] [new-row (in-list rows*)])
                                 (define extra-pat
                                   (match (list-ref (car orig-row) j)
                                     [(rpat-list _ (and rp (not (? rpat-wild?)) (not (? rpat-bind?))) _ _) rp]
                                     [_ (rpat-wild source)]))
                                 (list (append (car new-row) (list extra-pat)) (cadr new-row) (caddr new-row)))])
                          (values (append cols-before tmps cols-after (list extra-rest-col))
                                  (append types-before elems types-after (list extra-rest-type))
                                  rows**))
                        (values (append cols-before tmps cols-after)
                                (append types-before elems types-after)
                                rows*)))
                  (define sub-tree (compile-matrix final-cols final-types final-rows))
                  (define wrapped-tree
                    (if extra-rest-col
                        (wrap-bind extra-rest-col
                                   (expression `(list ,(map var-expr (drop tmps extra-rest-start))) source)
                                   sub-tree)
                        sub-tree))
                  (expression `(let-values ,tmps #f
                                 ,(expression `(list->values ,(var-expr x)) source)
                                 ,wrapped-tree)
                              source)]
                 ;; 3. Nominal struct S or (View S)
                 [(rpat-struct expected-ctor unpack-name viewing? _ field-types _)
                  (define p (length field-types))
                  (define tmps (for/list ([_ (in-list field-types)]) (binding (gensym 's) source)))
                  (define cols* (append (take cols j) tmps (drop cols (add1 j))))
                  (define types* (append (take col-types j) field-types (drop col-types (add1 j))))
                  (define rows*
                    (for/list ([row (in-list rows)])
                      (match-define (list pats arm-body arm-src) row)
                      (define pb (take pats j))
                      (define pa (drop pats (add1 j)))
                      (match (list-ref pats j)
                        [(rpat-wild _)
                         (list (append pb (make-list p (rpat-wild source)) pa) arm-body arm-src)]
                        [(rpat-bind b _ _)
                         (define rewrapped
                           (if viewing?
                               (var-expr x)
                               (expression `(call ,expected-ctor ,(map var-expr tmps)) source)))
                         (list (append pb (make-list p (rpat-wild source)) pa)
                               (wrap-bind b rewrapped arm-body arm-src)
                               arm-src)]
                        [(rpat-struct _ _ _ subpats _ _)
                         (list (append pb subpats pa) arm-body arm-src)])))
                  (define sub-tree (compile-matrix cols* types* rows*))
                  (expression `(let-values ,tmps #f
                                 ,(expression `(call ,unpack-name ,(list (var-expr x))) source)
                                 ,sub-tree)
                              source)]
                 ;; 4. Boolean literal
                 [(rpat-lit (? boolean?) _)
                  (define (split-bool b)
                    (for/fold ([acc '()]) ([row (in-list rows)])
                      (match-define (list pats arm-body arm-src) row)
                      (match (list-ref pats j)
                        [(rpat-lit v _)
                         (if (eq? v b)
                             (cons (list (list-set pats j (rpat-wild source)) arm-body arm-src) acc)
                             acc)]
                        [(rpat-wild _)
                         (cons (list (list-set pats j (rpat-wild source)) arm-body arm-src) acc)]
                        [(rpat-bind id _ _)
                         (cons (list (list-set pats j (rpat-wild source))
                                     (wrap-bind id (expression `(bool ,b) source) arm-body arm-src)
                                     arm-src)
                               acc)])))
                  (define true-rows (reverse (split-bool #t)))
                  (define false-rows (reverse (split-bool #f)))
                  (when (null? true-rows)
                    (raise-syntax-error 'pre-racket "non-exhaustive match on Boolean; missing #t" source))
                  (when (null? false-rows)
                    (raise-syntax-error 'pre-racket "non-exhaustive match on Boolean; missing #f" source))
                  (define t-tree (compile-matrix cols col-types true-rows))
                  (define f-tree (compile-matrix cols col-types false-rows))
                  (expression `(if ,(var-expr x) ,t-tree ,f-tree) source)]
                 ;; 5. Canonical i32 literal
                 [(rpat-lit (? exact-integer?) _)
                  (define lits
                    (let loop ([rs rows] [acc '()])
                      (if (null? rs)
                          (reverse acc)
                          (match (list-ref (car (car rs)) j)
                            [(rpat-lit n _)
                             (if (member n acc) (loop (cdr rs) acc) (loop (cdr rs) (cons n acc)))]
                            [_ (loop (cdr rs) acc)]))))
                  (define fallback-rows
                    (for/fold ([acc '()]) ([row (in-list rows)])
                      (match-define (list pats arm-body arm-src) row)
                      (match (list-ref pats j)
                        [(rpat-wild _)
                         (cons (list (list-set pats j (rpat-wild source)) arm-body arm-src) acc)]
                        [(rpat-bind id _ _)
                         (cons (list (list-set pats j (rpat-wild source))
                                     (wrap-bind id (var-expr x) arm-body arm-src)
                                     arm-src)
                               acc)]
                        [_ acc])))
                  (when (null? fallback-rows)
                    (raise-syntax-error 'pre-racket "non-exhaustive match on i32; add a wildcard _ or variable clause" source))
                  (define fallback-tree (compile-matrix cols col-types (reverse fallback-rows)))
                  (for/fold ([else-tree fallback-tree]) ([lit (in-list (reverse lits))])
                    (define lit-rows
                      (for/fold ([acc '()]) ([row (in-list rows)])
                        (match-define (list pats arm-body arm-src) row)
                        (match (list-ref pats j)
                          [(rpat-lit n _)
                           (if (= n lit)
                               (cons (list (list-set pats j (rpat-wild source)) arm-body arm-src) acc)
                               acc)]
                          [(rpat-wild _)
                           (cons (list (list-set pats j (rpat-wild source)) arm-body arm-src) acc)]
                          [(rpat-bind id _ _)
                           (cons (list (list-set pats j (rpat-wild source))
                                       (wrap-bind id (var-expr x) arm-body arm-src)
                                       arm-src)
                                 acc)])))
                    (define then-tree (compile-matrix cols col-types (reverse lit-rows)))
                    (define cond-expr (expression `(call i32= ,(list (var-expr x) (expression `(const ,lit) source))) source))
                    (expression `(if ,cond-expr ,then-tree ,else-tree) source))])])]))

       (define tree (compile-matrix (list scr-var) (list scr-type) init-rows))
       (cond
         [(result-dead? scrutinee-res)
          (rewrite-dead-match! expr scrutinee source expected)]
         [else
          (define full-expr (if existing-var tree (wrap-bind scr-var scrutinee tree source)))
          (set-box! state-cell pre-scrut-state)
          (set-box! extra-gamma-cell pre-scrut-extra)
          (hash-set! rewritten expr full-expr)
          (infer full-expr env expected reachable? gamma)])]))

  ;; Type-directed elaboration of for/fold, for/foldr, and for/vector onto
  ;; named-let + let-values + match + vector-ref/vector-pop/vector-push.
  (define (elaborate-for-loop expr kind dir acc-clauses len-expr seq-clauses body env source expected reachable? gamma)
    (define form-name
      (cond
        [(eq? kind 'for-vector) "for/vector"]
        [(eq? dir 'foldr) "for/foldr"]
        [else "for/fold"]))
    (define pre-state (unbox state-cell))
    (define pre-extra (unbox extra-gamma-cell))
    ;; Allowed refinement term references in the loop's result type: only
    ;; bindings and immutable SSA value versions already established before the loop.
    (define allowed-outer-vers
      (let* ([s (for/seteq ([b (in-hash-keys env)]) b)]
             [s (for/fold ([s s]) ([v (in-hash-keys version-owners)]) (set-add s v))])
        (for/fold ([s s]) ([(b bs) (in-hash pre-state)])
          (match bs
            [(bstate-live v _) (set-add (set-add s b) v)]
            [(bstate-consumed v _) (set-add (set-add s b) v)]
            [_ (set-add s b)]))))
    (define probe-gamma gamma)
    (define any-outer-dead? #f)
    (define outer-lets '())

    (define (var-e b [s source]) (expression `(var ,b) s))
    (define (const-e n [s source]) (expression `(const ,n) s))
    (define (call-e op args [s source]) (expression `(call ,op ,args) s))
    (define (ann-e e ty [s source]) (expression `(ann ,e ,ty) s))
    (define (rvar b) (refine-var (binding-name b) b))
    (define (wrap-pat-bind pat rhs inner [s source])
      (if (binding? pat)
          (expression `(let-values ,(list pat) #f ,rhs ,inner) s)
          (expression `(match ,rhs ,(list (variant-arm #f (list pat) inner s))) s)))
    (define (wrap-outer-lets inner)
      (for/fold ([e inner]) ([pr (in-list outer-lets)])
        (expression `(let-values ,(list (car pr)) #f ,(cdr pr) ,e) (expression-source (cdr pr)))))

    (define (i32-like? t)
      (define r (walk-norm t))
      (or (eq? r 'i32) (refine-type? r)))

    (define (probe-single! rhs-expr name-sym context [want #f])
      (define live? (and reachable? (not any-outer-dead?)))
      (define res
        (parameterize ([current-tail-loop #f])
          (infer rhs-expr env (and want (list want)) live? probe-gamma)))
      (cond
        [(not (result-has-shape? res))
         (set! any-outer-dead? #t)
         (define b (binding name-sym (expression-source rhs-expr)))
         (set! outer-lets (cons (cons b rhs-expr) outer-lets))
         (values b #f #f #t)]
        [(not (= (length (check-result-types res)) 1))
         (raise-syntax-error 'pre-racket
                             (format "~a: expected 1 value, got ~a" context (length (check-result-types res)))
                             (expression-source rhs-expr))]
        [else
         (define ty (resolve (car (check-result-types res))))
         (define val (hash-ref expr-vals rhs-expr #f))
         (define b (binding name-sym (expression-source rhs-expr)))
         (set! outer-lets (cons (cons b rhs-expr) outer-lets))
         (set! probe-gamma (gamma-add-binders (current-gamma probe-gamma) (list b) (list ty)))
         (when val
           (set! probe-gamma (cons (pred-eq (lin-var b) val) probe-gamma)))
         (when (result-dead? res)
           (set! any-outer-dead? #t))
         (values b ty val (result-dead? res))]))

    (define (prove-in-probe! goal err-msg err-src)
      (when (and reachable? (not any-outer-dead?))
        (unless (eq? (refine-prove probe-gamma goal) 'proved)
          (raise-syntax-error 'pre-racket err-msg err-src))))

    ;; Step 1: Probe accumulators (for/fold & for/foldr) left-to-right.
    (define m (length acc-clauses))
    (define acc-wants
      (if (and (eq? kind 'for-fold) (list? expected) (>= (length expected) m))
          (take-right expected m)
          (make-list m #f)))
    (define acc-infos
      (for/list ([cl (in-list acc-clauses)] [want (in-list acc-wants)] [idx (in-naturals 1)])
        (match-define (cons acc-pat init-e) cl)
        (define-values (init-b init-ty _init-val dead?)
          (probe-single! init-e (string->symbol (format "for-acc-init-~a" idx))
                         (format "~a accumulator ~a init" form-name idx) want))
        (define acc-ty
          (cond
            [dead? init-ty]
            [(and want (not (unknown? (walk-norm want)))
                  (i32-like? want) (i32-like? init-ty))
             (walk-norm want)]
            [else init-ty]))
        (list acc-pat init-b acc-ty)))

    ;; Step 2: Probe optional #:length expression.
    (define-values (len-b len-val len-const)
      (if len-expr
          (let ()
            (define-values (lb lty lval ldead?)
              (probe-single! len-expr 'for-len (format "~a #:length" form-name)))
            (unless (or ldead? (i32-like? lty))
              (raise-syntax-error 'pre-racket
                                  (format "~a: #:length must have type i32, got ~s" form-name (type-datum lty))
                                  (expression-source len-expr)))
            (unless ldead?
              (prove-in-probe! (pred-cmp '>= (lin-var lb) (lin-const 0))
                               (format "~a: #:length must be provably >= 0" form-name)
                               (expression-source len-expr)))
            (define lc (and lval (lin-constant? lval)))
            (when (and (eq? kind 'for-vector) (not ldead?) (not (exact-nonnegative-integer? lc)))
              (raise-syntax-error 'pre-racket
                                  "for/vector: #:length must be a compile-time non-negative integer constant"
                                  (expression-source len-expr)))
            (values lb lval lc))
          (values #f #f #f)))

    ;; Step 3: Probe sequence clauses left-to-right.
    ;; Each seq-info is a list tagged by its kind:
    ;; - (list 'range pat start-b end-b step-k start-lin end-lin const-len dyn-len rt-len ssrc)
    ;; - (list 'view-whole pat vec-b p a n-res const-len ssrc)
    ;; - (list 'view-subrange pat vec-b start-b stop-b p a n-res const-len dyn-len rt-len ssrc)
    ;; - (list 'owned-slice pat vec-b p a n-res e-res const-len ssrc)
    (define seq-infos
      (for/list ([cl (in-list seq-clauses)] [idx (in-naturals 1)])
        (match-define (cons seq-pat seq-spec) cl)
        (match seq-spec
          [(seq-range start-e end-e step-e ssrc)
           (cond
             [(not start-e)
              ;; (in-range n)
              (define-values (eb ety eval edead?)
                (probe-single! end-e (string->symbol (format "for-end-~a" idx))
                               (format "~a in-range bound" form-name)))
              (unless (or edead? (i32-like? ety))
                (raise-syntax-error 'pre-racket
                                    (format "in-range: bound must have type i32, got ~s" (type-datum ety))
                                    (expression-source end-e)))
              (unless edead?
                (prove-in-probe! (pred-cmp '>= (lin-var eb) (lin-const 0))
                                 "in-range: upper bound must be provably >= 0"
                                 (expression-source end-e)))
              (define ec (and eval (lin-constant? eval)))
              (define clen (and (exact-nonnegative-integer? ec) ec))
              (define eterm (if (exact-integer? ec) ec (rvar eb)))
              (list 'range seq-pat #f eb 1 (lin-const 0) (lin-var eb) clen (lin-var eb) (var-e eb ssrc) 0 eterm ssrc)]
             [else
              ;; (in-range start end) or (in-range start end step)
              (define-values (sb sty sval sdead?)
                (probe-single! start-e (string->symbol (format "for-start-~a" idx))
                               (format "~a in-range start" form-name)))
              (unless (or sdead? (i32-like? sty))
                (raise-syntax-error 'pre-racket
                                    (format "in-range: start must have type i32, got ~s" (type-datum sty))
                                    (expression-source start-e)))
              (define-values (eb ety eval edead?)
                (probe-single! end-e (string->symbol (format "for-end-~a" idx))
                               (format "~a in-range end" form-name)))
              (unless (or edead? (i32-like? ety))
                (raise-syntax-error 'pre-racket
                                    (format "in-range: end must have type i32, got ~s" (type-datum ety))
                                    (expression-source end-e)))
              (define step-k
                (if step-e
                    (let ()
                      (define-values (_stb stty stval stdead?)
                        (probe-single! step-e (string->symbol (format "for-step-~a" idx))
                                       (format "~a in-range step" form-name)))
                      (unless (or stdead? (i32-like? stty))
                        (raise-syntax-error 'pre-racket
                                            (format "in-range: step must have type i32, got ~s" (type-datum stty))
                                            (expression-source step-e)))
                      (define sk (and stval (lin-constant? stval)))
                      (unless stdead?
                        (when (equal? sk 0)
                          (raise-syntax-error 'pre-racket "in-range: step cannot be 0" (expression-source step-e)))
                        (unless (exact-integer? sk)
                          (raise-syntax-error 'pre-racket
                                              "in-range: step must be a compile-time non-zero integer constant"
                                              (expression-source step-e))))
                      (or sk 1))
                    1))
              (define s-lin (lin-var sb))
              (define e-lin (lin-var eb))
              (define live? (and reachable? (not any-outer-dead?)))
              ;; Overflow-freedom proof for |step| > 1 (vacuously satisfied when range is statically empty)
              (when (and live? (> step-k 1))
                (prove-in-probe! (pred-or (pred-cmp '>= s-lin e-lin)
                                          (pred-cmp '<= e-lin (lin-const (- S32-MAX (sub1 step-k)))))
                                 (format "in-range: cannot prove step ~a increment is overflow-free (need end <= ~a)"
                                         step-k (- S32-MAX (sub1 step-k)))
                                 ssrc))
              (when (and live? (< step-k -1))
                (define min-end (- S32-MIN step-k 1))
                (prove-in-probe! (pred-or (pred-cmp '<= s-lin e-lin)
                                          (pred-cmp '>= e-lin (lin-const min-end)))
                                 (format "in-range: cannot prove step ~a decrement is overflow-free (need end >= ~a)"
                                         step-k min-end)
                                 ssrc))
              (define sc (and sval (lin-constant? sval)))
              (define ec (and eval (lin-constant? eval)))
              (define le-proved? (and live? (eq? (refine-prove probe-gamma (pred-cmp '<= s-lin e-lin)) 'proved)))
              (define ge-proved? (and live? (eq? (refine-prove probe-gamma (pred-cmp '>= s-lin e-lin)) 'proved)))
              (define-values (clen dlen rlen)
                (cond
                  [(= step-k 1)
                   (define c (cond
                               [(and sc ec) (max 0 (- ec sc))]
                               [ge-proved? 0]
                               [else #f]))
                   (define d (cond
                               [le-proved? (lin-sub e-lin s-lin)]
                               [ge-proved? (lin-const 0)]
                               [else #f]))
                   (define r (cond
                               [(and c (<= c S32-MAX)) (const-e c ssrc)]
                               [(and le-proved?
                                     (eq? (refine-prove probe-gamma (pred-cmp '<= (lin-sub e-lin s-lin) (lin-const S32-MAX))) 'proved))
                                (call-e 'i32- (list (var-e eb ssrc) (var-e sb ssrc)) ssrc)]
                               [else #f]))
                   (values c d r)]
                  [(= step-k -1)
                   (define c (cond
                               [(and sc ec) (max 0 (- sc ec))]
                               [le-proved? 0]
                               [else #f]))
                   (define d (cond
                               [ge-proved? (lin-sub s-lin e-lin)]
                               [le-proved? (lin-const 0)]
                               [else #f]))
                   (define r (cond
                               [(and c (<= c S32-MAX)) (const-e c ssrc)]
                               [(and ge-proved?
                                     (eq? (refine-prove probe-gamma (pred-cmp '<= (lin-sub s-lin e-lin) (lin-const S32-MAX))) 'proved))
                                (call-e 'i32- (list (var-e sb ssrc) (var-e eb ssrc)) ssrc)]
                               [else #f]))
                   (values c d r)]
                  [else
                   (when (and live? (eq? kind 'for-fold) (eq? dir 'foldr) (not (and sc ec)))
                     (raise-syntax-error 'pre-racket
                                         "for/foldr: in-range with step != 1 or -1 requires compile-time constant bounds"
                                         ssrc))
                   (if (and sc ec)
                       (let ([cnt (if (> step-k 0)
                                      (if (< sc ec) (+ 1 (quotient (- ec 1 sc) step-k)) 0)
                                      (if (> sc ec) (+ 1 (quotient (- sc 1 ec) (- step-k))) 0))])
                         (values cnt (lin-const cnt) (and (<= cnt S32-MAX) (const-e cnt ssrc))))
                       (values #f #f #f))]))
              (define sterm (if (exact-integer? sc) sc (rvar sb)))
              (define eterm (if (exact-integer? ec) ec (rvar eb)))
              (list 'range seq-pat sb eb step-k s-lin e-lin clen dlen rlen sterm eterm ssrc)])]
          [(seq-in-vector vec-e start-e stop-e ssrc)
           (define-values (vb vty _vval vdead?)
             (probe-single! vec-e (string->symbol (format "for-vec-~a" idx))
                            (format "~a in-vector target" form-name)))
           (cond
             [(not start-e)
              (cond
                [vdead? (list 'dead seq-pat ssrc)]
                [else
                 (match (resolve vty)
                   [`(View (Slice ,p ,a ,n ,_e))
                    (define n-res (resolve-nat n))
                    (list 'view-whole seq-pat vb p a n-res (lin-constant? n-res) ssrc)]
                   [`(Slice ,p ,a ,n ,e)
                    (if (and (eq? kind 'for-fold) (eq? dir 'foldr))
                        (let ([n-res (resolve-nat n)] [e-res (resolve-nat e)])
                          (list 'owned-slice seq-pat vb p a n-res e-res (lin-constant? n-res) ssrc))
                        (raise-syntax-error 'pre-racket
                                            (format "~a cannot consume an owned vector/slice; ~a"
                                                    form-name
                                                    (if (eq? kind 'for-vector)
                                                        "wrap it in (view (v) ...) for read-only iteration"
                                                        "use for/foldr to consume elements right-to-left or wrap in (view (v) ...) for read-only iteration"))
                                            ssrc))]
                   [other
                    (raise-syntax-error 'pre-racket
                                        (format "in-vector: expected a (View (Slice ...)) or vector, got ~s"
                                                (type-datum other))
                                        ssrc)])])]
             [else
              (define-values (sb sty sval sdead?)
                (probe-single! start-e (string->symbol (format "for-vstart-~a" idx))
                               (format "~a in-vector start" form-name)))
              (unless (or sdead? (i32-like? sty))
                (raise-syntax-error 'pre-racket
                                    (format "in-vector: start must have type i32, got ~s" (type-datum sty))
                                    (expression-source start-e)))
              (define-values (eb ety eval edead?)
                (probe-single! stop-e (string->symbol (format "for-vstop-~a" idx))
                               (format "~a in-vector stop" form-name)))
              (unless (or edead? (i32-like? ety))
                (raise-syntax-error 'pre-racket
                                    (format "in-vector: stop must have type i32, got ~s" (type-datum ety))
                                    (expression-source stop-e)))
              (cond
                [(or vdead? sdead? edead?) (list 'dead seq-pat ssrc)]
                [else
                 (match (resolve vty)
                   [`(View (Slice ,p ,a ,n ,_e))
                    (define n-res (resolve-nat n))
                    (prove-in-probe! (pred-and (pred-cmp '>= (lin-var sb) (lin-const 0))
                                               (pred-cmp '<= (lin-var sb) (lin-var eb))
                                               (pred-cmp '<= (lin-var eb) n-res))
                                     "in-vector: sub-range bounds must satisfy 0 <= start <= stop <= length"
                                     ssrc)
                    (define sc (and sval (lin-constant? sval)))
                    (define ec (and eval (lin-constant? eval)))
                    (define clen (and sc ec (- ec sc)))
                    (define dlen (lin-sub (lin-var eb) (lin-var sb)))
                    (define rlen (if clen (const-e clen ssrc) (call-e 'i32- (list (var-e eb ssrc) (var-e sb ssrc)) ssrc)))
                    (list 'view-subrange seq-pat vb sb eb p a n-res clen dlen rlen ssrc)]
                   [`(Slice ,_ ,_ ,_ ,_)
                    (raise-syntax-error 'pre-racket
                                        "in-vector with start/stop requires a (View (Slice ...)); wrap the vector in (view (v) ...)"
                                        ssrc)]
                   [other
                    (raise-syntax-error 'pre-racket
                                        (format "in-vector: expected a (View (Slice ...)), got ~s" (type-datum other))
                                        ssrc)])])])]
          [(seq-expr e ssrc)
           (define-values (vb vty _vval vdead?)
             (probe-single! e (string->symbol (format "for-seq-~a" idx))
                            (format "~a sequence ~a" form-name idx)))
           (cond
             [vdead? (list 'dead seq-pat ssrc)]
             [else
              (match (resolve vty)
                [`(View (Slice ,p ,a ,n ,_e))
                 (define n-res (resolve-nat n))
                 (list 'view-whole seq-pat vb p a n-res (lin-constant? n-res) ssrc)]
                [`(Slice ,p ,a ,n ,e)
                 (if (and (eq? kind 'for-fold) (eq? dir 'foldr))
                     (let ([n-res (resolve-nat n)] [e-res (resolve-nat e)])
                       (list 'owned-slice seq-pat vb p a n-res e-res (lin-constant? n-res) ssrc))
                     (raise-syntax-error 'pre-racket
                                         (format "~a cannot consume an owned vector/slice; ~a"
                                                 form-name
                                                 (if (eq? kind 'for-vector)
                                                     "wrap it in (view (v) ...) for read-only iteration"
                                                     "use for/foldr to consume elements right-to-left or wrap in (view (v) ...) for read-only iteration"))
                                         ssrc))]
                [other
                 (raise-syntax-error 'pre-racket
                                     (format "~a: sequence must be (in-range ...), (in-vector ...), or a vector/slice, got ~s"
                                             form-name (type-datum other))
                                     ssrc)])])])))

    ;; Step 4: If any outer expression was dead, just run the outer let-values chain.
    (cond
      [any-outer-dead?
       (define dead-tree (wrap-outer-lets (call-e 'void '())))
       (set-box! state-cell pre-state)
       (set-box! extra-gamma-cell pre-extra)
       (hash-set! rewritten expr dead-tree)
       (infer dead-tree env expected reachable? gamma)]
      [else
       ;; Helper to build the loop body continuation for for/fold and for/foldr:
       ;; Evaluates `body`, updates accumulators in parallel, and tail-calls `lb`.
       (define (build-fold-step lb next-fixed-args acc-params)
         (cond
           [(null? acc-params)
            (define void-tmp (binding 'for-void source))
            (expression `(let-values ,(list void-tmp) #f ,(ann-e body void-type (expression-source body))
                           ,(expression `(loop-call ,lb ,next-fixed-args) source))
                        source)]
           [else
            (define next-accs
              (for/list ([_ (in-list acc-params)] [i (in-naturals 1)])
                (binding (string->symbol (format "for-next-acc-~a" i)) source)))
            (expression `(let-values ,next-accs #f ,body
                           ,(expression `(loop-call ,lb ,(append next-fixed-args (map var-e next-accs))) source))
                        source)]))

       ;; Helper to build base-case return for for/fold and for/foldr.
       (define (build-fold-base owned-params acc-params)
         (define all-ret (append owned-params acc-params))
         (cond
           [(null? all-ret) (call-e 'void '())]
           [(= (length all-ret) 1) (var-e (car all-ret))]
           [else (expression `(values ,(map var-e all-ret)) source)]))

       ;; Helper to build raw-ret-type for for/fold and for/foldr.
       (define (build-fold-ret-type owned-ret-types acc-types)
         (define all-ts (append owned-ret-types acc-types))
         (cond
           [(null? all-ts) void-type]
           [(= (length all-ts) 1) (car all-ts)]
           [else `(Values ,@all-ts)]))

       ;; Helper to wrap accumulator pattern bindings around inner body.
       (define (wrap-acc-pats acc-params inner)
         (for/fold ([e inner]) ([ai (in-list (reverse acc-infos))] [ap (in-list (reverse acc-params))])
           (wrap-pat-bind (car ai) (var-e ap) e)))

       ;; Step 5: Direct-cursor fast path for single (in-range ...) without #:length in for/fold / for/foldr.
       (define single-direct-range?
         (and (eq? kind 'for-fold)
              (not len-expr)
              (= (length seq-infos) 1)
              (eq? (car (car seq-infos)) 'range)
              (or (eq? dir 'fold) (= (abs (list-ref (car seq-infos) 4)) 1))))

       (define full-expr
         (cond
           [single-direct-range?
            (match-define (list 'range seq-pat start-b end-b step-k _sl _el _cl _dl _rl start-term end-term ssrc) (car seq-infos))
            (define lb (loop-binding 'for-loop source))
            (define idx-b (binding 'for-idx ssrc))
            (define acc-params
              (for/list ([_ (in-list acc-infos)] [i (in-naturals 1)])
                (binding (string->symbol (format "for-acc-~a" i)) source)))
            (define acc-inits (map (λ (ai) (var-e (cadr ai))) acc-infos))
            (define acc-types (map caddr acc-infos))

            (define start-expr (if start-b (var-e start-b ssrc) (const-e 0 ssrc)))
            (define end-expr (var-e end-b ssrc))
            (define-values (idx-init idx-ty cond-expr elem-expr next-idx-expr)
              (cond
                [(and (eq? dir 'fold) (> step-k 0))
                 (define hi-term (if (= step-k 1) end-term `(+ ,end-term ,(sub1 step-k))))
                 (define ity `(Refine k (and (>= ,(refine-self) ,start-term)
                                             (or (<= ,(refine-self) ,hi-term) (= ,(refine-self) ,start-term)))))
                 (define ety `(Refine k (and (>= ,(refine-self) ,start-term) (< ,(refine-self) ,end-term))))
                 (values start-expr
                         ity
                         (call-e 's32< (list (var-e idx-b ssrc) end-expr) ssrc)
                         (ann-e (var-e idx-b ssrc) ety ssrc)
                         (call-e 'i32+ (list (var-e idx-b ssrc) (const-e step-k ssrc)) ssrc))]
                [(and (eq? dir 'fold) (< step-k 0))
                 (define lo-term (if (= step-k -1) end-term `(+ ,end-term ,(add1 step-k))))
                 (define ity `(Refine k (and (<= ,(refine-self) ,start-term)
                                             (or (>= ,(refine-self) ,lo-term) (= ,(refine-self) ,start-term)))))
                 (define ety `(Refine k (and (> ,(refine-self) ,end-term) (<= ,(refine-self) ,start-term))))
                 (values start-expr
                         ity
                         (call-e 's32> (list (var-e idx-b ssrc) end-expr) ssrc)
                         (ann-e (var-e idx-b ssrc) ety ssrc)
                         (call-e 'i32+ (list (var-e idx-b ssrc) (const-e step-k ssrc)) ssrc))]
                [(and (eq? dir 'foldr) (= step-k 1))
                 (define ity `(Refine k (and (<= ,(refine-self) ,end-term)
                                             (or (>= ,(refine-self) ,start-term) (= ,(refine-self) ,end-term)))))
                 (define ety `(Refine k (and (>= ,(refine-self) ,start-term) (< ,(refine-self) ,end-term))))
                 (define dec-b (binding 'for-dec ssrc))
                 (values end-expr
                         ity
                         (call-e 's32> (list (var-e idx-b ssrc) start-expr) ssrc)
                         (cons dec-b (list (call-e 'i32- (list (var-e idx-b ssrc) (const-e 1 ssrc)) ssrc) ety))
                         (var-e dec-b ssrc))]
                [else ;; foldr with step-k = -1
                 (define ity `(Refine k (and (>= ,(refine-self) ,end-term)
                                             (or (<= ,(refine-self) ,start-term) (= ,(refine-self) ,end-term)))))
                 (define ety `(Refine k (and (> ,(refine-self) ,end-term) (<= ,(refine-self) ,start-term))))
                 (define inc-b (binding 'for-inc ssrc))
                 (values end-expr
                         ity
                         (call-e 's32< (list (var-e idx-b ssrc) start-expr) ssrc)
                         (cons inc-b (list (call-e 'i32+ (list (var-e idx-b ssrc) (const-e 1 ssrc)) ssrc) ety))
                         (var-e inc-b ssrc))]))
            (define step-body (build-fold-step lb (list next-idx-expr) acc-params))
            (define then-branch
              (if (pair? elem-expr)
                  (let ([eb (car elem-expr)]
                        [rhs (cadr elem-expr)]
                        [ety (caddr elem-expr)])
                    (expression `(let-values ,(list eb) #f ,rhs
                                   ,(wrap-acc-pats acc-params
                                      (wrap-pat-bind seq-pat (ann-e (var-e eb ssrc) ety ssrc) step-body ssrc)))
                                ssrc))
                  (wrap-acc-pats acc-params (wrap-pat-bind seq-pat elem-expr step-body ssrc))))
            (define else-branch (build-fold-base '() acc-params))
            (define loop-body (expression `(if ,cond-expr ,then-branch ,else-branch) source))
            (define nlet
              (expression `(named-let ,lb ()
                                      ,(cons idx-b acc-params)
                                      ,(cons idx-ty acc-types)
                                      ,(cons idx-init acc-inits)
                                      ,(build-fold-ret-type '() acc-types)
                                      ,loop-body)
                          source))
            (wrap-outer-lets nlet)]
           [else
            ;; Step 6: Unified Counter path (for/vector, owned for/foldr, #:length, vectors, or 2+ sequences).
            ;; 6a. Determine common loop length (L-lin, L-const, L-rt).
            (define-values (L-lin L-const L-rt L-existing-b)
              (cond
                [len-b
                 (values (lin-var len-b) len-const (var-e len-b) len-b)]
                [else
                 (define const-cand
                   (for/or ([si (in-list seq-infos)])
                     (match si
                       [(list 'range _ _ _ _ _ _ cl _ _ _ _ ssrc) (and (exact-nonnegative-integer? cl) (list (lin-const cl) cl (const-e cl ssrc) #f))]
                       [(list 'view-whole _ _ _ _ n-res cl ssrc) (and (exact-nonnegative-integer? cl) (list n-res cl (const-e cl ssrc) #f))]
                       [(list 'view-subrange _ _ _ _ _ _ _ cl _ _ ssrc) (and (exact-nonnegative-integer? cl) (list (lin-const cl) cl (const-e cl ssrc) #f))]
                       [(list 'owned-slice _ _ _ _ n-res _ cl ssrc) (and (exact-nonnegative-integer? cl) (list n-res cl (const-e cl ssrc) #f))]
                       [_ #f])))
                 (if const-cand
                     (apply values const-cand)
                     (let ([dyn-cand
                            (for/or ([si (in-list seq-infos)])
                              (match si
                                [(list 'range _ sb eb 1 _ _ _ dl rl _ _ _ssrc)
                                 (and dl rl (list dl #f rl (and (not sb) eb)))]
                                [(list 'range _ _ _ -1 _ _ _ dl rl _ _ _ssrc)
                                 (and dl rl (list dl #f rl #f))]
                                [(list 'view-subrange _ _ _ _ _ _ _ _ dl rl _ssrc)
                                 (and dl rl (list dl #f rl #f))]
                                [_ #f]))])
                       (if dyn-cand
                           (apply values dyn-cand)
                           (raise-syntax-error 'pre-racket
                                               (format "~a: non-constant vector/sequence length requires #:length" form-name)
                                               source))))]))
            (when (and (eq? kind 'for-vector) (not (exact-nonnegative-integer? L-const)))
              (raise-syntax-error 'pre-racket
                                  "for/vector: capacity must be a compile-time non-negative integer constant (provide a constant #:length or a constant-length sequence)"
                                  source))

            ;; 6b. Verify lockstep length equality across ALL sequences.
            (for ([si (in-list seq-infos)])
              (match si
                [(list 'view-whole _ _ _ _ n-res _ ssrc)
                 (prove-in-probe! (pred-eq n-res L-lin)
                                  (format "~a: vector length does not match loop length" form-name)
                                  ssrc)]
                [(list 'owned-slice _ _ _ _ n-res _ _ ssrc)
                 (prove-in-probe! (pred-eq n-res L-lin)
                                  (format "~a: vector length does not match loop length" form-name)
                                  ssrc)]
                [(list 'view-subrange _ _ sb eb _ _ _ _ dlen _ ssrc)
                 (prove-in-probe! (pred-eq dlen L-lin)
                                  (format "~a: in-vector sub-range length does not match loop length" form-name)
                                  ssrc)]
                [(list 'range _ _ _ step-k s-lin e-lin clen _ _ _ _ ssrc)
                 (cond
                   [(= step-k 1)
                    (if (and reachable? (eq? (refine-prove probe-gamma (pred-eq L-lin (lin-const 0))) 'proved))
                        (prove-in-probe! (pred-cmp '>= s-lin e-lin)
                                         (format "~a: in-range length does not match loop length (expected 0)" form-name)
                                         ssrc)
                        (prove-in-probe! (pred-and (pred-cmp '<= s-lin e-lin)
                                                   (pred-eq (lin-sub e-lin s-lin) L-lin))
                                         (format "~a: in-range length does not match loop length" form-name)
                                         ssrc))]
                   [(= step-k -1)
                    (if (and reachable? (eq? (refine-prove probe-gamma (pred-eq L-lin (lin-const 0))) 'proved))
                        (prove-in-probe! (pred-cmp '<= s-lin e-lin)
                                         (format "~a: in-range length does not match loop length (expected 0)" form-name)
                                         ssrc)
                        (prove-in-probe! (pred-and (pred-cmp '>= s-lin e-lin)
                                                   (pred-eq (lin-sub s-lin e-lin) L-lin))
                                         (format "~a: in-range length does not match loop length" form-name)
                                         ssrc))]
                   [else
                    (unless (exact-nonnegative-integer? clen)
                      (raise-syntax-error 'pre-racket
                                          (format "~a: lockstep in-range with step ~a requires compile-time constant bounds" form-name step-k)
                                          ssrc))
                    (prove-in-probe! (pred-eq (lin-const clen) L-lin)
                                     (format "~a: in-range length (~a) does not match loop length" form-name clen)
                                     ssrc)
                    (when (and (> clen 1) (> (* (sub1 clen) (abs step-k)) S32-MAX))
                      (raise-syntax-error 'pre-racket
                                          (format "~a: in-range step span overflows i32" form-name)
                                          ssrc))])]))

            ;; Ensure we have an outer binding `loop-len-b` holding the runtime length.
            (define loop-len-b
              (or L-existing-b
                  (let ([b (binding 'for-len source)])
                    (set! outer-lets (cons (cons b L-rt) outer-lets))
                    b)))

            ;; Helper to construct the element expression for a non-owned sequence given 0-based index `idx-e` (0 <= idx-e < L).
            (define (seq-elem-expr si idx-e)
              (match si
                [(list 'range _ sb eb step-k _ _ _ _ _ sterm eterm ssrc)
                 (cond
                   [(and (not sb) (= step-k 1))
                    (ann-e idx-e `(Refine k (and (>= ,(refine-self) 0) (< ,(refine-self) ,eterm))) ssrc)]
                   [(= step-k 1)
                    (ann-e (call-e 'i32+ (list (var-e sb ssrc) idx-e) ssrc)
                           `(Refine k (and (>= ,(refine-self) ,sterm) (< ,(refine-self) ,eterm)))
                           ssrc)]
                   [(= step-k -1)
                    (ann-e (call-e 'i32- (list (var-e sb ssrc) idx-e) ssrc)
                           `(Refine k (and (> ,(refine-self) ,eterm) (<= ,(refine-self) ,sterm)))
                           ssrc)]
                   [(> step-k 1)
                    (ann-e (call-e 'i32+ (list (var-e sb ssrc) (call-e 'i32* (list (const-e step-k ssrc) idx-e) ssrc)) ssrc)
                           `(Refine k (and (>= ,(refine-self) ,sterm) (< ,(refine-self) ,eterm)))
                           ssrc)]
                   [else ;; step-k < -1
                    (ann-e (call-e 'i32+ (list (var-e sb ssrc) (call-e 'i32* (list (const-e step-k ssrc) idx-e) ssrc)) ssrc)
                           `(Refine k (and (> ,(refine-self) ,eterm) (<= ,(refine-self) ,sterm)))
                           ssrc)])]
                [(list 'view-whole _ vb _ _ _ _ ssrc)
                 (call-e 'vector-ref (list (var-e vb ssrc) idx-e) ssrc)]
                [(list 'view-subrange _ vb sb _ _ _ _ _ _ _ ssrc)
                 (call-e 'vector-ref (list (var-e vb ssrc) (call-e 'i32+ (list (var-e sb ssrc) idx-e) ssrc)) ssrc)]))

            (cond
              [(eq? kind 'for-vector)
               ;; Kind C: for/vector
               (define cap-n L-const)
               (define elem-ty
                 (match expected
                   [(list `(Slice ,_ ,et ,_ ,_)) et]
                   [_ (fresh-unknown!)]))
               (define lb (loop-binding 'for-vec-loop source))
               (define f-sym (gensym 'f))
               (define e-sym (gensym 'e))
               (define k-b (binding 'for-k source))
               (define vec-b (binding 'for-out-vec source))
               (define k-ty `(Refine k (and (= ,(refine-self) ,(refine-nat f-sym))
                                            (= (+ ,(refine-self) ,(refine-nat e-sym)) ,cap-n))))
               (define vec-ty `(Slice ,(prov-root) ,elem-ty ,(lin-var f-sym) ,(lin-var e-sym)))
               (define ret-ty `(Slice ,(prov-root) ,elem-ty ,(lin-add (lin-var f-sym) (lin-var e-sym)) ,(lin-const 0)))
               (define init-vec
                 (ann-e (call-e 'empty-vector '())
                        `(Slice ,(prov-root) ,elem-ty ,(lin-const 0) ,(lin-const cap-n))))
               (define elem-tmp (binding 'for-elem source))
               (define vec-next (binding 'for-out-next source))
               (define push-step
                 (expression `(let-values ,(list elem-tmp) #f ,body
                                ,(expression `(let-values ,(list vec-next) #f
                                                ,(call-e 'vector-push (list (var-e vec-b) (var-e k-b) (var-e elem-tmp)))
                                                ,(expression `(loop-call ,lb ,(list (call-e 'i32+ (list (var-e k-b) (const-e 1)))
                                                                                    (var-e vec-next)))
                                                             source))
                                             source))
                             source))
               (define then-branch
                 (for/fold ([e push-step]) ([si (in-list (reverse seq-infos))])
                   (wrap-pat-bind (cadr si) (seq-elem-expr si (var-e k-b)) e)))
               (define loop-body
                 (expression `(if ,(call-e 's32< (list (var-e k-b) (const-e cap-n)))
                                  ,then-branch
                                  ,(var-e vec-b))
                             source))
               (define nlet
                 (expression `(named-let ,lb ,(list f-sym e-sym)
                                         ,(list k-b vec-b)
                                         ,(list k-ty vec-ty)
                                         ,(list (const-e 0) init-vec)
                                         ,ret-ty
                                         ,loop-body)
                             source))
               (wrap-outer-lets nlet)]
              [(eq? dir 'foldr)
               ;; Kind B: for/foldr (0 or more owned slices)
               (define owned-infos (filter (λ (si) (eq? (car si) 'owned-slice)) seq-infos))
               (define has-owned? (pair? owned-infos))
               (define lb (loop-binding 'for-loop source))
               (define f-sym (and has-owned? (gensym 'f)))
               (define e-syms (for/list ([_ (in-list owned-infos)]) (gensym 'e)))
               (define nat-names (if has-owned? (cons f-sym e-syms) '()))
               (define rem-b (binding 'for-rem source))
               (define rem-ty
                 (if has-owned?
                     `(Refine r (and (= ,(refine-self) ,(refine-nat f-sym))
                                     (<= ,(refine-self) ,(rvar loop-len-b))))
                     `(Refine r (and (>= ,(refine-self) 0)
                                     (<= ,(refine-self) ,(rvar loop-len-b))))))
               (define owned-params
                 (for/list ([i (in-naturals 1)] [_ (in-list owned-infos)])
                   (binding (string->symbol (format "for-owned-~a" i)) source)))
               (define owned-next-params
                 (for/list ([i (in-naturals 1)] [_ (in-list owned-infos)])
                   (binding (string->symbol (format "for-owned-next-~a" i)) source)))
               (define owned-elem-tmps
                 (for/list ([i (in-naturals 1)] [_ (in-list owned-infos)])
                   (binding (string->symbol (format "for-owned-elem-~a" i)) source)))
               (define owned-param-types
                 (for/list ([oi (in-list owned-infos)] [es (in-list e-syms)])
                   (match-define (list 'owned-slice _ _ p a _ _ _ _) oi)
                   `(Slice ,p ,a ,(lin-var f-sym) ,(lin-var es))))
               (define owned-ret-types
                 (for/list ([oi (in-list owned-infos)] [es (in-list e-syms)])
                   (match-define (list 'owned-slice _ _ p a _ _ _ _) oi)
                   `(Slice ,p ,a ,(lin-const 0) ,(lin-add (lin-var f-sym) (lin-var es)))))
               (define owned-inits
                 (for/list ([oi (in-list owned-infos)])
                   (var-e (caddr oi))))
               (define owned-map
                 (for/hasheq ([oi (in-list owned-infos)]
                              [op (in-list owned-params)]
                              [onp (in-list owned-next-params)]
                              [oet (in-list owned-elem-tmps)])
                   (values oi (list op onp oet))))
               (define acc-params
                 (for/list ([_ (in-list acc-infos)] [i (in-naturals 1)])
                   (binding (string->symbol (format "for-acc-~a" i)) source)))
               (define acc-inits (map (λ (ai) (var-e (cadr ai))) acc-infos))
               (define acc-types (map caddr acc-infos))
               (define rem-next-b (binding 'for-rem-next source))
               (define step-core
                 (build-fold-step lb (cons (var-e rem-next-b) (map var-e owned-next-params)) acc-params))
               ;; Bind seq-pats (innermost) around step-core; owned slices get their popped elem-tmp.
               (define with-seq-pats
                 (for/fold ([e step-core]) ([si (in-list (reverse seq-infos))])
                   (if (eq? (car si) 'owned-slice)
                       (let ([oet (caddr (hash-ref owned-map si))])
                         (wrap-pat-bind (cadr si) (var-e oet) e))
                       (wrap-pat-bind (cadr si) (seq-elem-expr si (var-e rem-next-b)) e))))
               ;; Bind acc-pats around seq-pats, then pop owned slices left-to-right, then compute rem-next = rem - 1.
               (define with-acc-pats (wrap-acc-pats acc-params with-seq-pats))
               (define with-pops
                 (for/fold ([e with-acc-pats]) ([oi (in-list (reverse owned-infos))])
                   (match-define (list op onp oet) (hash-ref owned-map oi))
                   (expression `(let-values ,(list onp oet) #f
                                  ,(call-e 'vector-pop (list (var-e op) (var-e rem-b)))
                                  ,e)
                               source)))
               (define then-branch
                 (expression `(let-values ,(list rem-next-b) #f
                                ,(call-e 'i32- (list (var-e rem-b) (const-e 1)))
                                ,with-pops)
                             source))
               (define else-branch (build-fold-base owned-params acc-params))
               (define loop-body
                 (expression `(if ,(call-e 's32> (list (var-e rem-b) (const-e 0)))
                                  ,then-branch
                                  ,else-branch)
                             source))
               (define nlet
                 (expression `(named-let ,lb ,nat-names
                                         ,(cons rem-b (append owned-params acc-params))
                                         ,(cons rem-ty (append owned-param-types acc-types))
                                         ,(cons (var-e loop-len-b) (append owned-inits acc-inits))
                                         ,(build-fold-ret-type owned-ret-types acc-types)
                                         ,loop-body)
                             source))
               (wrap-outer-lets nlet)]
              [else
               ;; Kind A: for/fold (forward, unified counter 0 .. len-1)
               (define lb (loop-binding 'for-loop source))
               (define k-b (binding 'for-k source))
               (define k-ty `(Refine k (and (>= ,(refine-self) 0) (<= ,(refine-self) ,(rvar loop-len-b)))))
               (define acc-params
                 (for/list ([_ (in-list acc-infos)] [i (in-naturals 1)])
                   (binding (string->symbol (format "for-acc-~a" i)) source)))
               (define acc-inits (map (λ (ai) (var-e (cadr ai))) acc-infos))
               (define acc-types (map caddr acc-infos))
               (define step-core
                 (build-fold-step lb (list (call-e 'i32+ (list (var-e k-b) (const-e 1)))) acc-params))
               (define with-seq-pats
                 (for/fold ([e step-core]) ([si (in-list (reverse seq-infos))])
                   (wrap-pat-bind (cadr si) (seq-elem-expr si (var-e k-b)) e)))
               (define then-branch (wrap-acc-pats acc-params with-seq-pats))
               (define else-branch (build-fold-base '() acc-params))
               (define loop-body
                 (expression `(if ,(call-e 's32< (list (var-e k-b) (var-e loop-len-b)))
                                  ,then-branch
                                  ,else-branch)
                             source))
               (define nlet
                 (expression `(named-let ,lb ()
                                         ,(cons k-b acc-params)
                                         ,(cons k-ty acc-types)
                                         ,(cons (const-e 0) acc-inits)
                                         ,(build-fold-ret-type '() acc-types)
                                         ,loop-body)
                             source))
               (wrap-outer-lets nlet)])]))

       (define (has-escaping-refine? ty)
         (let loop ([t (resolve ty)])
           (match t
             [`(Refine ,_ ,pred)
              (ormap (λ (b) (not (set-member? allowed-outer-vers b)))
                     (refine-pred-bindings pred))]
             [`(Slice ,_ ,a ,_ ,_) (loop a)]
             [`(,_ ,elems ...) (ormap loop elems)]
             [_ #f])))
       (set-box! state-cell pre-state)
       (set-box! extra-gamma-cell pre-extra)
       (hash-set! rewritten expr full-expr)
       (define final-res (infer full-expr env expected reachable? gamma))
       (cond
         [(and (eq? kind 'for-vector)
               (result-live? final-res)
               (match (check-result-types final-res)
                 [(list (app resolve `(Slice ,_ ,et ,f-out ,e-out)))
                  (and (has-escaping-refine? et) (list et f-out e-out))]
                 [_ #f]))
          => (λ (info)
               (match-define (list et f-out e-out) info)
               (cond
                 [(and (refine-type? (walk-norm et))
                       (not (and expected
                                 (match expected
                                   [(list (app resolve `(Slice ,_ i32 ,_ ,_))) #t]
                                   [_ #f]))))
                  ;; Top-level Refine element type is a subtype of i32: widen to i32 and re-check.
                  (set-box! state-cell pre-state)
                  (set-box! extra-gamma-cell pre-extra)
                  (elaborate-for-loop expr kind dir acc-clauses len-expr seq-clauses body env source
                                      (list `(Slice ,(prov-root) i32 ,f-out ,e-out))
                                      reachable? gamma)]
                 [else
                  (raise-syntax-error 'pre-racket
                                      "for/vector: inferred element type cannot reference iteration-local or loop-internal bindings"
                                      source)]))]
         [(and (result-live? final-res)
               (ormap has-escaping-refine? (check-result-types final-res)))
          (raise-syntax-error 'pre-racket
                              (format "~a: inferred result type cannot reference iteration-local or loop-internal bindings"
                                      form-name)
                              source)]
         [else final-res])]))

  (define (split-at-expr? e)
    (match (expression-form e)
      [`(ann ,inner ,_) (split-at-expr? inner)]
      [(or `(call vector-split-at ,_) `(inst-call vector-split-at ,_ ,_)) #t]
      [_ #f]))

  (define (infer expr env [expected #f] [reachable? #t] [gamma-in '()])
    (define gamma (current-gamma gamma-in))
    (match-define (expression form source) expr)
    (hash-remove! expr-vals expr)
    (hash-remove! bool-facts expr)
    (define (infer-single-result arg context [want #f] [arg-reachable? reachable?] [arg-gamma gamma])
      (define res
        (parameterize ([current-tail-loop #f])
          (infer arg env (and want (list want)) arg-reachable? arg-gamma)))
      (cond
        [(not (result-has-shape? res)) res]
        [(= (length (check-result-types res)) 1) res]
        [else
         (raise-syntax-error 'pre-racket
                             (format "~a: expected 1 value, got ~a" context (length (check-result-types res)))
                             (expression-source arg))]))
    (define res
      (match form
        [`(const ,n)
         (hash-set! expr-vals expr (lin-const (s32-decode n)))
         (live-result '(i32))]
        [`(bool ,b)
         (hash-set! bool-facts expr b)
         (live-result '(Boolean))]
        [`(var ,binder)
         (when (set-member? (current-frozen) binder)
           (raise-syntax-error 'pre-racket
                               (format "cannot access frozen binding inside view: ~a" (binding-name binder))
                               source))
         (when (set-member? (current-loop-inaccessible) binder)
           (raise-syntax-error 'pre-racket
                               (format "cannot capture outer owned linear binding ~a inside named-let; pass it as an explicit loop state variable"
                                       (binding-name binder))
                               source))
         (define bs (state-ref binder))
         (define-values (ver bt)
           (match bs
             [(bstate-acquired)
              (raise-syntax-error 'pre-racket
                                  (format "cannot access binding ~a while it is acquired by an in-place ! operation"
                                          (binding-name binder))
                                  source)]
             [(bstate-consumed last-ver last-ty)
              (values last-ver last-ty)]
             [(bstate-live v ty)
              (values v ty)]
             [#f
              (values binder (hash-ref env binder))]))
         (unless (eq? ver binder)
           (hash-set! rewritten expr (expression `(var ,ver) source)))
         (define rbt (walk-norm bt))
         (when (or (eq? rbt 'i32) (refine-type? rbt))
           (hash-set! expr-vals expr (lin-var ver)))
         (define bf (hash-ref binder-bool-facts ver 'none))
         (unless (eq? bf 'none)
           (hash-set! bool-facts expr bf))
         (when (and reachable? bs (bstate-live? bs) (definitely-linear-type? bt))
           (state-set! binder (bstate-consumed ver bt)))
         (live-result (list bt))]
        [`(call box-ref ,args)
         (types->check-result (infer-box-ref expr args env source expected reachable? '() gamma))]
        [`(inst-call box-ref ,insts ,args)
         (types->check-result (infer-box-ref expr args env source expected reachable? insts gamma))]
        [`(call ,name ,args)
         #:when (memq name '(empty-vector drop-empty-vector vector-push vector-pop vector-swap vector-ref vector-split-at vector-append))
         (types->check-result (infer-vector-op expr name args env source expected reachable? '() gamma))]
        [`(inst-call ,name ,insts ,args)
         #:when (memq name '(empty-vector drop-empty-vector vector-push vector-pop vector-swap vector-ref vector-split-at vector-append))
         (types->check-result (infer-vector-op expr name args env source expected reachable? insts gamma))]
        [`(call ,name ,args) #:when (memq name '(put take swap peek))
         (types->check-result (infer-heap-op expr name args env source expected reachable? '() gamma))]
        [`(inst-call ,name ,insts ,args) #:when (memq name '(put take swap peek))
         (types->check-result (infer-heap-op expr name args env source expected reachable? insts gamma))]
        [`(apply ,callee ,insts ,prefix-args ,last-arg)
         (define literal-elems
           (match (expression-form last-arg)
             [`(list ,es) es]
             [_ #f]))
         (cond
           [literal-elems
            ;; Literal (list ...) tail rewrites directly to a flat call in a single pass.
            (define all-args (append prefix-args literal-elems))
            (define direct-call
              (expression (if (null? insts)
                              `(call ,callee ,all-args)
                              `(inst-call ,callee ,insts ,all-args))
                          source))
            (hash-set! rewritten expr direct-call)
            (infer direct-call env expected reachable? gamma)]
           [else
            ;; Single-pass elaboration for general apply: infer each prefix arg and
            ;; last-arg exactly once, then elaborate into kernel let-values/list->values.
            (define special-builtin?
              (memq callee '(box-ref empty-vector drop-empty-vector vector-push vector-pop
                                     vector-swap vector-ref vector-split-at vector-append
                                     put take swap peek)))
            (define callee-op (hash-ref operations callee #f))
            (define unpack-op? (and callee-op (eq? (nominal-operation-action callee-op) 'unpack)))
            (define hint-inputs
              (and (pair? prefix-args)
                   (not special-builtin?)
                   (not unpack-op?)
                   (or (hash-has-key? schemes callee)
                       callee-op)
                   (let-values ([(inputs _outputs)
                                 (signature-parts (call-signature expr callee source reachable? gamma insts
                                                                  #:register-instances? #f))])
                     (flatten-call-inputs callee inputs))))
            (when (and hint-inputs (> (length prefix-args) (length hint-inputs)))
              (raise-syntax-error 'pre-racket
                                  (format "~a: expected ~a argument(s), got at least ~a"
                                          callee (length hint-inputs) (length prefix-args))
                                  source))
            (define prefix-tmps
              (for/list ([a (in-list prefix-args)])
                (binding (gensym 'ap) (expression-source a))))
            (define-values (prefix-res-rev prefix-dead?)
              (for/fold ([acc '()] [dead? #f])
                        ([a (in-list prefix-args)] [idx (in-naturals)])
                (define want (and hint-inputs (< idx (length hint-inputs)) (list-ref hint-inputs idx)))
                (define concrete-want
                  (and want
                       (let ([w (resolve want)])
                         (and (not (unresolved? w)) w))))
                (define a-live? (and reachable? (not dead?)))
                (define r (infer-single-result a "apply prefix argument" concrete-want a-live? gamma))
                (when (and want (result-has-shape? r))
                  (check-subtype! want (car (check-result-types r)) a gamma a-live?
                                  (expression-source a) (format "~a argument ~a" callee (add1 idx))))
                (values (cons r acc) (or dead? (result-dead? r)))))
            (define prefix-results (reverse prefix-res-rev))
            (define last-live? (and reachable? (not prefix-dead?)))
            (define last-res (infer-single-result last-arg "apply last argument" #f last-live? gamma))
            (cond
              [(not (result-has-shape? last-res))
               ;; Unannotated dead tail: tail arity is unknown; validate callee, flattened
               ;; fixed + static rest prefix arity, subtypes, and prefix-resolved kind
               ;; constraints without re-inferring any prefix argument.
               (when (or (hash-has-key? schemes callee)
                         callee-op
                         (not special-builtin?))
                 (define-values (inputs _outputs)
                   (signature-parts (call-signature expr callee source reachable? gamma insts)))
                 (define flat-inputs (flatten-call-inputs callee inputs))
                 (when (> (length prefix-args) (length flat-inputs))
                   (raise-syntax-error 'pre-racket
                                       (format "~a: expected ~a argument(s), got at least ~a"
                                               callee (length flat-inputs) (length prefix-args))
                                       source))
                 (for/fold ([dead? #f])
                           ([arg (in-list prefix-args)]
                            [arg-res (in-list prefix-results)]
                            [want (in-list (take flat-inputs (length prefix-args)))]
                            [index (in-naturals 1)])
                   (define context (format "~a argument ~a" callee index))
                   (define arg-live? (and reachable? (not dead?)))
                   (when (result-has-shape? arg-res)
                     (check-subtype! want (car (check-result-types arg-res)) arg gamma arg-live?
                                     (expression-source arg) context))
                   (or dead? (result-dead? arg-res))))
               (define tail-tmp (binding (gensym 'at) (expression-source last-arg)))
               (define tail-var (record-synth-expr! (expression `(var ,tail-tmp) source) (dead-result) expected #f))
               (define dead-body
                 (record-synth-expr!
                  (expression `(let-values ,(list tail-tmp) #f ,last-arg ,tail-var) source)
                  (dead-result) expected #f))
               (define full-expr
                 (for/fold ([acc dead-body])
                           ([tmp (in-list (reverse prefix-tmps))] [a (in-list (reverse prefix-args))])
                   (record-synth-expr!
                    (expression `(let-values ,(list tmp) #f ,a ,acc) source)
                    (dead-result) expected #f)))
               (hash-set! rewritten expr full-expr)
               (dead-result)]
              [else
               ;; Live List tail or annotated Dead List tail: unpack tail once and
               ;; infer only `inner-call` over the bound var expressions.
               (define last-type (car (check-result-types last-res)))
               (define elem-types
                 (match (walk-norm last-type)
                   [`(List ,es ...) es]
                   [other
                    (raise-syntax-error 'pre-racket
                                        (format "apply: last argument must have a (List ...) type, got ~s"
                                                (type-datum (resolve other)))
                                        (expression-source last-arg))]))
               (define tail-tmps
                 (for/list ([_ (in-list elem-types)])
                   (binding (gensym 'at) (expression-source last-arg))))
               (define-values (call-env call-gamma)
                 (let-values ([(e1 g1)
                               (for/fold ([e env] [g gamma])
                                         ([tmp (in-list prefix-tmps)]
                                          [a (in-list prefix-args)]
                                          [r (in-list prefix-results)])
                                 (define t (if (result-has-shape? r)
                                               (car (check-result-types r))
                                               (fresh-unknown!)))
                                 (define g* (gamma-add-binder g tmp t))
                                 (define rv (hash-ref expr-vals a #f))
                                 (define bf (hash-ref bool-facts a 'none))
                                 (unless (eq? bf 'none) (hash-set! binder-bool-facts tmp bf))
                                 (values (hash-set e tmp t)
                                         (if rv (cons (pred-eq (lin-var tmp) rv) g*) g*)))])
                   (for/fold ([e e1] [g g1])
                             ([tmp (in-list tail-tmps)] [t (in-list elem-types)])
                     (values (hash-set e tmp t) (gamma-add-binder g tmp t)))))
               (define all-arg-exprs
                 (for/list ([b (in-list (append prefix-tmps tail-tmps))])
                   (expression `(var ,b) source)))
               (define inner-call
                 (expression (if (null? insts)
                                 `(call ,callee ,all-arg-exprs)
                                 `(inst-call ,callee ,insts ,all-arg-exprs))
                             source))
               (define call-live? (and last-live? (result-live? last-res)))
               (define call-res (infer inner-call call-env expected call-live? call-gamma))
               (define overall-res
                 (cond
                   [(or prefix-dead? (result-dead? last-res) (result-dead? call-res))
                    (dead-result)]
                   [else
                    ;; Discharge any expected result refinement inside `call-gamma`,
                    ;; where synthesized prefix/tail binder facts are in scope.
                    (define coerced
                      (coerce-expected-results! expected (check-result-types call-res)
                                                inner-call call-gamma call-live?
                                                source "apply result"))
                    (live-result coerced)]))
               (define l2v-expr
                 (record-synth-expr!
                  (expression `(list->values ,last-arg) (expression-source last-arg))
                  (check-result (result-dead? last-res) elem-types)
                  #f last-live?))
               (define unpack-last
                 (record-synth-expr!
                  (expression `(let-values ,tail-tmps #f ,l2v-expr ,inner-call) source)
                  (if (or (result-dead? last-res) (result-dead? call-res)) (dead-result) call-res)
                  expected last-live?))
               (define full-expr
                 (for/fold ([acc unpack-last])
                           ([tmp (in-list (reverse prefix-tmps))] [a (in-list (reverse prefix-args))])
                   (record-synth-expr!
                    (expression `(let-values ,(list tmp) #f ,a ,acc) source)
                    overall-res expected reachable?)))
               (hash-set! rewritten expr full-expr)
               overall-res])])]
        [(or `(call ,name ,args) `(inst-call ,name ,_ ,args))
         #:when (and (hash-has-key? rest-arities name)
                     (not (hash-has-key? packed-rest-calls expr)))
         (define call-insts (match form [`(inst-call ,_ ,is ,_) is] [_ '()]))
         (define fixed-k (hash-ref rest-arities name))
         (unless (>= (length args) fixed-k)
           (raise-syntax-error 'pre-racket
                               (format "~a: expected at least ~a argument(s), got ~a"
                                       name fixed-k (length args))
                               source))
         (define packed-rest (expression `(list ,(drop args fixed-k)) source))
         (define packed-args (append (take args fixed-k) (list packed-rest)))
         (define new-call
           (expression (if (null? call-insts)
                           `(call ,name ,packed-args)
                           `(inst-call ,name ,call-insts ,packed-args))
                       source))
         (hash-set! packed-rest-calls new-call #t)
         (hash-set! rewritten expr new-call)
         (infer new-call env expected reachable? gamma)]
        [(or `(call ,name ,args) `(inst-call ,name ,_ ,args))
         (define call-insts (match form [`(inst-call ,_ ,is ,_) is] [_ '()]))
         (define-values (inputs outputs) (signature-parts (call-signature expr name source reachable? gamma call-insts)))
         (unless (= (length inputs) (length args))
           (raise-syntax-error 'pre-racket
                               (format "~a: expected ~a argument(s), got ~a"
                                       name (length inputs) (length args))
                               source))
         (define op (hash-ref operations name #f))
         (define unpack-op? (and op (eq? (nominal-operation-action op) 'unpack)))
         (cond
           [(and unpack-op? (= (length args) 1) (= (length inputs) 1))
            (define arg (car args))
            (define context (format "~a argument 1" name))
            (define arg-res (infer-single-result arg context #f reachable?))
            (cond
              [(result-dead? arg-res) (dead-result)]
              [else
               (define got (car (check-result-types arg-res)))
               (define resolved-got (resolve got))
               (match resolved-got
                 [`(View ,inner)
                  (unify! (car inputs) inner (expression-source arg) context)
                  (live-result (map (λ (o) (view-project (resolve o))) outputs))]
                 [_
                  (unify! (car inputs) got (expression-source arg) context)
                  (live-result outputs)])])]
           [else
            (define call-hints (collect-hints expected outputs))
            (define any-dead?
              (for/fold ([dead? #f]) ([arg (in-list args)] [want (in-list inputs)] [index (in-naturals 1)])
                (define context (format "~a argument ~a" name index))
                (define arg-live? (and reachable? (not dead?)))
                (define arg-res (infer-single-result arg context (apply-hints want call-hints) arg-live? gamma))
                (when (result-has-shape? arg-res)
                  (check-subtype! want (car (check-result-types arg-res)) arg gamma arg-live?
                                  (expression-source arg) context))
                (or dead? (result-dead? arg-res))))
            (cond
              [any-dead? (dead-result)]
              [else
               ;; Record overflow-guarded arithmetic values and signed comparison facts.
               (when reachable?
                 (case name
                   [(i32+ i32- i32*)
                    (define va (hash-ref expr-vals (car args) #f))
                    (define vb (hash-ref expr-vals (cadr args) #f))
                    (when (and va vb)
                      (define math-e
                        (case name
                          [(i32+) (lin-add va vb)]
                          [(i32-) (lin-sub va vb)]
                          [(i32*)
                           (cond
                             [(lin-constant? va) => (λ (k) (lin-scale k vb))]
                             [(lin-constant? vb) => (λ (k) (lin-scale k va))]
                             [else #f])]))
                      (when math-e
                        (define in-range-goal
                          (pred-and (pred-cmp '>= math-e (lin-const S32-MIN))
                                    (pred-cmp '<= math-e (lin-const S32-MAX))))
                        (when (eq? (refine-prove gamma in-range-goal) 'proved)
                          (hash-set! expr-vals expr math-e))))]
                   [(s32< s32<= s32> s32>= i32= i32!=)
                    (define va (hash-ref expr-vals (car args) #f))
                    (define vb (hash-ref expr-vals (cadr args) #f))
                    (when (and va vb)
                      (define cmp-op
                        (case name
                          [(s32<) '<] [(s32<=) '<=] [(s32>) '>] [(s32>=) '>=]
                          [(i32=) '=] [(i32!=) '!=]))
                      (hash-set! bool-facts expr (pred-cmp cmp-op va vb)))]
                   [(not)
                    (define sub-f (hash-ref bool-facts (car args) 'none))
                    (unless (eq? sub-f 'none)
                      (hash-set! bool-facts expr (pred-not sub-f)))]))
               (live-result outputs)])])]
        [`(values ,args)
         (define wants (if (and (list? expected) (= (length expected) (length args)))
                           expected
                           (make-list (length args) #f)))
         (define-values (got-rev any-dead?)
           (for/fold ([acc '()] [dead? #f]) ([arg (in-list args)] [want (in-list wants)])
             (define comp-live? (and reachable? (not dead?)))
             (define arg-res (infer-single-result arg "values component" want comp-live? gamma))
             (define final-got
               (cond
                 [(not (result-has-shape? arg-res)) 'dead]
                 [else
                  (define got (car (check-result-types arg-res)))
                  (if (and want
                           (refine-type? (walk-norm want))
                           (or (refine-type? (walk-norm got)) (eq? (walk-norm got) 'i32)))
                      (begin
                        (check-subtype! want got arg gamma comp-live? (expression-source arg) "values component")
                        want)
                      got)]))
             (values (cons final-got acc) (or dead? (result-dead? arg-res)))))
         (if any-dead? (dead-result) (live-result (reverse got-rev)))]
        [`(list ,args)
         (define wants
           (match expected
             [(list (app walk-norm `(List ,ws ...)))
              #:when (= (length ws) (length args))
              ws]
             [_ (make-list (length args) #f)]))
         (define-values (got-rev any-dead?)
           (for/fold ([acc '()] [dead? #f]) ([arg (in-list args)] [want (in-list wants)])
             (define comp-live? (and reachable? (not dead?)))
             (define arg-res (infer-single-result arg "list element" want comp-live? gamma))
             (define final-got
               (cond
                 [(not (result-has-shape? arg-res)) 'dead]
                 [else
                  (define got (car (check-result-types arg-res)))
                  (if (and want
                           (refine-type? (walk-norm want))
                           (or (refine-type? (walk-norm got)) (eq? (walk-norm got) 'i32)))
                      (begin
                        (check-subtype! want got arg gamma comp-live? (expression-source arg) "list element")
                        want)
                      got)]))
             (values (cons final-got acc) (or dead? (result-dead? arg-res)))))
         (if any-dead? (dead-result) (live-result (list `(List ,@(reverse got-rev)))))]
        [`(list->values ,arg)
         (define list-hint (and (list? expected) `(List ,@expected)))
         (define arg-res (infer-single-result arg "list->values argument 1" list-hint reachable? gamma))
         (cond
           [(not (result-has-shape? arg-res)) (dead-result)]
           [else
            (define got (car (check-result-types arg-res)))
            (define elems
              (match (walk-norm got)
                [`(List ,elems ...) elems]
                [other
                 (raise-syntax-error 'pre-racket
                                     (format "list->values: expected a List type, got ~s"
                                             (type-datum (resolve other)))
                                     (expression-source arg))]))
            (check-result (result-dead? arg-res) elems)])]
        [`(variant ,tag ,arg)
         (cond
           [(not expected)
            (raise-syntax-error 'pre-racket
                                (format "variant ~a: cannot infer sum type; use (ann (variant ~a ...) (⊕ ...))"
                                        tag tag)
                                source)]
           [(and (= (length expected) 1) (unknown? (resolve (car expected))))
            (raise-syntax-error 'pre-racket
                                (format "variant ~a: cannot infer sum type; use (ann (variant ~a ...) (⊕ ...))"
                                        tag tag)
                                source)]
           [(and (= (length expected) 1) (eq? (resolve (car expected)) '0))
            (raise-syntax-error 'pre-racket "cannot construct a value of uninhabited type 0" source)]
           [(and (= (length expected) 1)
                 (let ([t (resolve (car expected))])
                   (and (exact-nonnegative-integer? t) (>= t 1) t)))
            => (λ (n)
                 (unless (< tag n)
                   (raise-syntax-error 'pre-racket
                                       (format "variant tag ~a out of range for ~a-arm sum ~s"
                                               tag n n)
                                       source))
                 (define arg-res (infer-single-result arg (format "variant ~a payload 1" tag) '(List) reachable? gamma))
                 (when (result-has-shape? arg-res)
                   (check-subtype! '(List) (car (check-result-types arg-res)) arg gamma reachable?
                                   (expression-source arg) (format "variant ~a payload 1" tag)))
                 (if (result-dead? arg-res) (dead-result) (live-result (list n))))]
           [(and (= (length expected) 1)
                 (match (resolve (car expected)) [`(⊕ ,arms ...) arms] [_ #f]))
            => (λ (arms)
                 (define target (resolve (car expected)))
                 (unless (< tag (length arms))
                   (raise-syntax-error 'pre-racket
                                       (format "variant tag ~a out of range for ~a-arm sum ~s"
                                               tag (length arms) (type-datum target))
                                       source))
                 (define want (list-ref arms tag))
                 (define context (format "variant ~a payload 1" tag))
                 (define arg-res (infer-single-result arg context want reachable? gamma))
                 (when (result-has-shape? arg-res)
                   (check-subtype! want (car (check-result-types arg-res)) arg gamma reachable?
                                   (expression-source arg) context))
                 (if (result-dead? arg-res) (dead-result) (live-result (list target))))]
           [else
            (define target-types (map resolve expected))
            (if (= (length target-types) 1)
                (raise-syntax-error 'pre-racket
                                    (format "variant ~a: expected a sum or finite type, got ~s"
                                            tag (type-datum (car target-types)))
                                    source)
                (raise-syntax-error 'pre-racket
                                    (format "variant ~a: requires a single-value expected type, got ~a value(s)"
                                            tag (length target-types))
                                    source))])]
        [`(ann ,value ,type)
         (define annotated (validate-refine-type! (substitute-type type (current-rigid-types)) env source))
         (define want-types (unpack-channel-type annotated))
         (define got-res (parameterize ([current-tail-loop #f]) (infer value env want-types reachable? gamma)))
         (unless (result-dead? got-res)
           (check-subtype-results! want-types (check-result-types got-res) value gamma reachable? source "ann"))
         (define val-lin (hash-ref expr-vals value #f))
         (when val-lin (hash-set! expr-vals expr val-lin))
         (define val-bf (hash-ref bool-facts value 'none))
         (unless (eq? val-bf 'none) (hash-set! bool-facts expr val-bf))
         (check-result (result-dead? got-res) want-types)]
        [`(set! ,binder ,rhs)
         (when (set-member? (current-frozen) binder)
           (raise-syntax-error 'pre-racket
                               (format "cannot mutate frozen binding inside view: ~a" (binding-name binder))
                               source))
         (when (set-member? (current-loop-immutable) binder)
           (raise-syntax-error 'pre-racket
                               (format "cannot mutate outer binding ~a across a named-let boundary; pass it as an explicit loop state variable"
                                       (binding-name binder))
                               source))
         (define rhs-res (infer-single-result rhs "set! rhs" #f reachable? gamma))
         (cond
           [(result-dead? rhs-res)
            (hash-set! rewritten expr (expression `(set-version! #f #f ,rhs) source))
            (dead-result)]
           [else
            (define rhs-ty (car (check-result-types rhs-res)))
            (match (state-ref binder)
              [(bstate-acquired)
               (raise-syntax-error 'pre-racket
                                   (format "cannot mutate binding ~a while it is acquired by an in-place ! operation"
                                           (binding-name binder))
                                   source)]
              [(bstate-consumed _ _) (void)]
              [(bstate-live _ old-ty)
               (define rt (resolve old-ty))
               (cond
                 [(copyable-type? rt) (void)]
                 [(or (definitely-linear-type? rt) (contains-view? rt))
                  (raise-syntax-error 'pre-racket
                                      (format "cannot overwrite live non-Copy binding ~a via set!; only Copy or consumed bindings may be assigned"
                                              (binding-name binder))
                                      source)]
                 [else
                  (set! set-writability-checks
                        (cons (list expr binder old-ty source reachable?) set-writability-checks))])]
              [#f
               (raise-syntax-error 'pre-racket
                                   (format "cannot set! out-of-scope binding: ~a" (binding-name binder))
                                   source)])
            (define new-ver (fresh-version binder source))
            (state-set! binder (bstate-live new-ver rhs-ty))
            (define rv (hash-ref expr-vals rhs #f))
            (define bf (hash-ref bool-facts rhs 'none))
            (unless (eq? bf 'none) (hash-set! binder-bool-facts new-ver bf))
            (define extra0 (unbox extra-gamma-cell))
            (define extra1 (gamma-add-binder extra0 new-ver rhs-ty))
            (define extra2 (if rv (cons (pred-eq (lin-var new-ver) rv) extra1) extra1))
            (set-box! extra-gamma-cell extra2)
            (hash-set! rewritten expr (expression `(set-version! ,new-ver ,rhs-ty ,rhs) source))
            (live-result (list void-type))])]
        [`(bang-op ,op ,binder ,args)
         (infer-bang-op expr op binder args env source expected reachable? gamma)]
        [`(for-fold ,dir ,acc-clauses ,len-expr ,seq-clauses ,body)
         (elaborate-for-loop expr 'for-fold dir acc-clauses len-expr seq-clauses body env source expected reachable? gamma)]
        [`(for-vector ,len-expr ,seq-clauses ,body)
         (elaborate-for-loop expr 'for-vector 'fold '() len-expr seq-clauses body env source expected reachable? gamma)]
        [`(named-let ,lb ,nat-names ,param-binders ,raw-param-types ,inits ,raw-ret-type ,body)
         (define outer-rigid (current-rigid-types))
         (define template-subs
           (for/fold ([s outer-rigid]) ([n (in-list nat-names)])
             (hash-set s n (lin-var n))))
         (define param-types-template
           (map (λ (t) (validate-refine-type! (substitute-type t template-subs) env source)) raw-param-types))
         (define ret-types-template
           (map (λ (t) (validate-refine-type! t env source))
                (unpack-channel-type (substitute-type raw-ret-type template-subs))))
         ;; Entry check: instantiate fresh Nat unknowns and check inits left-to-right in outer env.
         (define init-nat-pairs
           (for/list ([n (in-list nat-names)])
             (define nu (fresh-nat-unknown! gamma reachable?))
             (set! instances (cons (list expr (loop-binding-name lb) source nu 'Nat reachable?) instances))
             (cons n nu)))
         (define init-nat-set (for/seteq ([p (in-list init-nat-pairs)]) (cdr p)))
         (define init-nat-subs
           (for/hasheq ([p (in-list init-nat-pairs)])
             (values (car p) (lin-var (cdr p)))))
         (define entry-param-types (map (λ (t) (substitute-type t init-nat-subs)) param-types-template))
         (define entry-ret-types (map (λ (t) (substitute-type t init-nat-subs)) ret-types-template))
         (define deferred-init-refines (box '()))
         (define any-init-dead?
           (parameterize ([current-deferred-refines (cons init-nat-set deferred-init-refines)])
             (for/fold ([dead? #f])
                       ([init (in-list inits)] [want (in-list entry-param-types)] [index (in-naturals 1)])
               (define context (format "named-let ~a init ~a" (loop-binding-name lb) index))
               (define init-live? (and reachable? (not dead?)))
               (define init-res (infer-single-result init context want init-live? gamma))
               (when (result-has-shape? init-res)
                 (check-subtype! want (car (check-result-types init-res)) init gamma init-live?
                                 (expression-source init) context))
               (or dead? (result-dead? init-res)))))
         (when reachable?
           (discharge-deferred-refines! deferred-init-refines (not any-init-dead?)))
         ;; Body check: rigid Nat parameters, explicit state variables, no outer owned linear capture.
         (define body-rigid-subs
           (for/hasheq ([n (in-list nat-names)])
             (values n (lin-var (rigid n 'Nat)))))
         (define body-param-types (map (λ (t) (substitute-type t body-rigid-subs)) param-types-template))
         (define body-ret-types (map (λ (t) (substitute-type t body-rigid-subs)) ret-types-template))
         (hash-set! loop-param-types expr body-param-types)
         (define pre-body-state (unbox state-cell))
         (define pre-body-extra (unbox extra-gamma-cell))
         (define next-inaccessible
           (for/fold ([inacc (current-loop-inaccessible)]) ([(b bs) (in-hash pre-body-state)])
             (match bs
               [(bstate-live _ ty)
                (if (unrestricted-type? (resolve ty)) inacc (set-add inacc b))]
               [_ (set-add inacc b)])))
         (define next-immutable
           (for/fold ([imm (current-loop-immutable)]) ([b (in-hash-keys pre-body-state)])
             (set-add imm b)))
         (define body-env
           (for/fold ([e env]) ([p (in-list param-binders)] [pt (in-list body-param-types)])
             (hash-set e p pt)))
         (define body-state
           (for/fold ([st pre-body-state]) ([p (in-list param-binders)] [pt (in-list body-param-types)])
             (hash-set st p (bstate-live p pt))))
         (define nat-gamma
           (for/fold ([g (current-gamma gamma)]) ([n (in-list nat-names)])
             (cons (pred-cmp '>= (lin-var (rigid n 'Nat)) (lin-const 0)) g)))
         (define body-gamma (gamma-add-binders nat-gamma param-binders body-param-types))
         (define info (loop-info lb nat-names param-types-template body-ret-types ret-types-template))
         (define body-reachable? (and reachable? (not any-init-dead?)))
         (define body-rigid-types
           (for/fold ([s outer-rigid]) ([n (in-list nat-names)])
             (hash-set s n (hash-ref body-rigid-subs n))))
         (set-box! state-cell body-state)
         (set-box! extra-gamma-cell '())
         (define body-res
           (parameterize ([current-tail-loop info]
                          [current-loop-inaccessible next-inaccessible]
                          [current-loop-immutable next-immutable]
                          [current-rigid-types body-rigid-types])
             (infer body body-env body-ret-types body-reachable? body-gamma)))
         (define post-body-gamma (current-gamma body-gamma))
         (set-box! state-cell pre-body-state)
         (set-box! extra-gamma-cell pre-body-extra)
         (unless (result-dead? body-res)
           (check-subtype-results! body-ret-types (check-result-types body-res) body post-body-gamma body-reachable?
                                   (expression-source body) (format "named-let ~a body" (loop-binding-name lb))))
         (if (or any-init-dead? (result-dead? body-res))
             (dead-result)
             (live-result entry-ret-types))]
        [`(loop-call ,lb ,args)
         (define cur (current-tail-loop))
         (unless (and cur (eq? (loop-info-binder cur) lb))
           (if cur
               (raise-syntax-error 'pre-racket
                                   (format "cannot tail-call outer named-let loop ~a across an inner named-let boundary"
                                           (loop-binding-name lb))
                                   source)
               (raise-syntax-error 'pre-racket
                                   (format "named-let loop ~a can only be called in tail position"
                                           (loop-binding-name lb))
                                   source)))
         (match-define (loop-info _ nat-names param-types-template body-ret-types ret-types-template) cur)
         (unless (= (length args) (length param-types-template))
           (raise-syntax-error 'pre-racket
                               (format "~a: expected ~a argument(s), got ~a"
                                       (loop-binding-name lb) (length param-types-template) (length args))
                               source))
         (define back-nat-pairs
           (for/list ([n (in-list nat-names)])
             (cons n (fresh-nat-unknown! gamma reachable?))))
         (define back-nat-set (for/seteq ([p (in-list back-nat-pairs)]) (cdr p)))
         (define back-nat-subs
           (for/hasheq ([p (in-list back-nat-pairs)])
             (values (car p) (lin-var (cdr p)))))
         (define back-param-types (map (λ (t) (substitute-type t back-nat-subs)) param-types-template))
         (define back-ret-types (map (λ (t) (substitute-type t back-nat-subs)) ret-types-template))
         (define deferred-arg-refines (box '()))
         (define any-arg-dead?
           (parameterize ([current-deferred-refines (cons back-nat-set deferred-arg-refines)])
             (for/fold ([dead? #f])
                       ([arg (in-list args)] [want (in-list back-param-types)] [index (in-naturals 1)])
               (define context (format "~a argument ~a" (loop-binding-name lb) index))
               (define arg-live? (and reachable? (not dead?)))
               (define arg-res (infer-single-result arg context want arg-live? gamma))
               (when (result-has-shape? arg-res)
                 (check-subtype! want (car (check-result-types arg-res)) arg gamma arg-live?
                                 (expression-source arg) context))
               (or dead? (result-dead? arg-res)))))
         (when (and reachable? (not any-arg-dead?))
           (for ([want (in-list body-ret-types)] [got (in-list back-ret-types)])
             (unify! want got source (format "~a back-edge return type" (loop-binding-name lb)) gamma reachable?)))
         (when reachable?
           (discharge-deferred-refines! deferred-arg-refines (not any-arg-dead?)))
         (when (and reachable? (not any-arg-dead?))
           (for ([n (in-list nat-names)])
             (define resolved-nat (resolve-nat (hash-ref back-nat-subs n)))
             (when (nat-unresolved? resolved-nat)
               (raise-syntax-error 'pre-racket
                                   (format "~a: cannot infer Nat index parameter ~a on back-edge"
                                           (loop-binding-name lb) n)
                                   source))
             (unless (or (lin-syntactically-nonneg? resolved-nat)
                         (eq? (refine-prove gamma (pred-cmp '>= resolved-nat (lin-const 0))) 'proved))
               (raise-syntax-error 'pre-racket
                                   (format "~a: inferred Nat index ~s cannot be proved non-negative on back-edge"
                                           (loop-binding-name lb) (lin-expr->datum resolved-nat))
                                   source))))
         (dead-result)]
        [`(view ,frozen-pairs ,body)
         (define pre-view-state (unbox state-cell))
         (define-values (body-env body-state next-frozen rewritten-pairs)
           (for/fold ([e env] [st pre-view-state] [f (current-frozen)] [rp '()])
                     ([pair (in-list frozen-pairs)])
             (match-define (cons inner outer) pair)
             (when (set-member? f outer)
               (raise-syntax-error 'pre-racket
                                   (format "cannot access frozen binding inside view: ~a" (binding-name outer))
                                   (binding-source outer)))
             (define-values (outer-ver outer-ty-raw)
               (match (hash-ref pre-view-state outer #f)
                 [(bstate-acquired)
                  (raise-syntax-error 'pre-racket
                                      (format "cannot view binding ~a while it is acquired by an in-place ! operation"
                                              (binding-name outer))
                                      (binding-source outer))]
                 [(bstate-consumed _ _)
                  (raise-syntax-error 'pre-racket
                                      (format "linear binding already consumed: ~a" (binding-name outer))
                                      (binding-source outer))]
                 [(bstate-live v ty) (values v ty)]
                 [#f (values outer (hash-ref env outer))]))
             (define outer-ty (resolve outer-ty-raw))
             (define proj-ty (view-project outer-ty))
             (values (hash-set (hash-remove e outer) inner proj-ty)
                     (hash-set (hash-remove st outer) inner (bstate-live inner proj-ty))
                     (set-add f outer)
                     (cons (cons inner outer-ver) rp))))
         (define frozen-pairs* (reverse rewritten-pairs))
         (when (ormap (λ (p1 p2) (not (eq? (cdr p1) (cdr p2)))) frozen-pairs frozen-pairs*)
           (hash-set! rewritten expr (expression `(view ,frozen-pairs* ,body) source)))
         (set-box! state-cell body-state)
         (define body-res
           (parameterize ([current-frozen next-frozen] [current-tail-loop #f])
             (infer body body-env expected reachable? gamma)))
         (define post-view-state (unbox state-cell))
         ;; Restore frozen outer entries and drop inner view binders, keeping legal outer updates.
         (define restored-state
           (let* ([st1 (for/fold ([st post-view-state]) ([pair (in-list frozen-pairs)])
                         (hash-remove st (car pair)))]
                  [st2 (for/fold ([st st1]) ([pair (in-list frozen-pairs)])
                         (define outer (cdr pair))
                         (if (hash-has-key? pre-view-state outer)
                             (hash-set st outer (hash-ref pre-view-state outer))
                             st))])
             st2))
         (set-box! state-cell restored-state)
         (cond
           [(result-dead? body-res) (dead-result)]
           [else
            (define body-types (check-result-types body-res))
            ;; Scan both result types and any outer binder mutated inside view for escaping Views.
            (define mutated-outer-types
              (for/list ([(b pre-bs) (in-hash pre-view-state)]
                         #:unless (set-member? next-frozen b)
                         #:when (let ([post-bs (hash-ref post-view-state b #f)])
                                  (and (bstate-live? post-bs)
                                       (or (not (bstate-live? pre-bs))
                                           (not (eq? (bstate-live-version pre-bs)
                                                     (bstate-live-version post-bs)))))))
                (define post-ty (bstate-live-type (hash-ref post-view-state b)))
                (define rt (resolve post-ty))
                (when (contains-view? rt)
                  (raise-syntax-error 'pre-racket
                                      (format "view: cannot escape View through set! on outer binding ~a, got ~s"
                                              (binding-name b) (type-datum rt))
                                      source))
                post-ty))
            (set! view-exits (cons (list expr (append body-types mutated-outer-types) source reachable?) view-exits))
            (for ([t (in-list body-types)])
              (define rt (resolve t))
              (when (contains-view? rt)
                (raise-syntax-error 'pre-racket
                                    (format "view: result type cannot contain View, got ~s" (type-datum rt))
                                    source)))
            (live-result body-types)])]
        [`(if ,test ,yes ,no)
         (define cond-res (infer-single-result test "if condition" 'Boolean reachable? gamma))
         (when (result-has-shape? cond-res)
           (unify! 'Boolean (car (check-result-types cond-res)) (expression-source test) "if condition"))
         (define branch-reachable? (and reachable? (result-live? cond-res)))
         (define test-fact (hash-ref bool-facts test 'none))
         (define has-test-fact? (not (eq? test-fact 'none)))
         (define post-cond-state (unbox state-cell))
         (define post-cond-extra (unbox extra-gamma-cell))
         (define yes-gamma (if has-test-fact? (cons test-fact gamma) gamma))
         (define no-gamma (if has-test-fact? (cons (pred-not test-fact) gamma) gamma))
         (set-box! state-cell post-cond-state)
         (set-box! extra-gamma-cell post-cond-extra)
         (define yes-res (infer yes env expected branch-reachable? yes-gamma))
         (define yes-post-state (unbox state-cell))
         (define yes-post-extra (unbox extra-gamma-cell))
         (define yes-live
           (if (result-dead? yes-res)
               'dead
               (coerce-expected-results! expected (check-result-types yes-res) yes
                                         (current-gamma yes-gamma) branch-reachable?
                                         (expression-source yes) "if branch result")))
         (define no-hint (combine-expected expected (widen-sibling-hint yes-live)))
         (set-box! state-cell post-cond-state)
         (set-box! extra-gamma-cell post-cond-extra)
         (define no-res (infer no env no-hint branch-reachable? no-gamma))
         (define no-post-state (unbox state-cell))
         (define no-post-extra (unbox extra-gamma-cell))
         (define no-live
           (if (result-dead? no-res)
               'dead
               (coerce-expected-results! expected (check-result-types no-res) no
                                         (current-gamma no-gamma) branch-reachable?
                                         (expression-source no) "if branch result")))
         (cond
           [(result-dead? cond-res)
            (set-box! state-cell post-cond-state)
            (set-box! extra-gamma-cell post-cond-extra)
            (dead-result)]
           [else
            (define-values (joined-state joined-extra join-decls moves-by-expr)
              (join-branch-states! post-cond-state post-cond-extra
                                   (list (list yes (result-dead? yes-res) yes-post-state yes-post-extra (expression-source yes))
                                         (list no (result-dead? no-res) no-post-state no-post-extra (expression-source no)))
                                   source "if" branch-reachable? gamma))
            (set-box! state-cell joined-state)
            (set-box! extra-gamma-cell joined-extra)
            (for ([(bexpr moves) (in-hash moves-by-expr)])
              (wrap-branch-moves! bexpr moves))
            (wrap-with-locals! expr join-decls)
            (define merged (merge-branch-types yes-live no-live source "if branch result"))
            (when (and (list? merged) (= (length merged) 1) (eq? (walk-norm (car merged)) 'Boolean) has-test-fact?)
              (define py (hash-ref bool-facts yes 'none))
              (define pn (hash-ref bool-facts no 'none))
              (when (and (not (eq? py 'none)) (not (eq? pn 'none)))
                (hash-set! bool-facts expr
                           (pred-or (pred-and test-fact py)
                                    (pred-and (pred-not test-fact) pn)))))
            (if (or (and (result-dead? yes-res) (result-dead? no-res))
                    (eq? merged 'dead))
                (dead-result)
                (live-result merged))])]
        [`(match ,scrutinee ,arms)
         (define pre-scrut-state (unbox state-cell))
         (define pre-scrut-extra (unbox extra-gamma-cell))
         (define scrutinee-res (parameterize ([current-tail-loop #f]) (infer scrutinee env #f reachable? gamma)))
         (if (or (eq? (current-pre-racket-tier) 'kernel)
                 (or (null? arms) (variant-arm-tag (car arms))))
             (infer-kernel-match expr scrutinee scrutinee-res arms env source expected reachable? gamma)
             (compile-base-match expr scrutinee scrutinee-res arms env source expected reachable? gamma pre-scrut-state pre-scrut-extra))]
        [`(match+ ,scrutinee ,arms)
         (define pre-scrut-state (unbox state-cell))
         (define pre-scrut-extra (unbox extra-gamma-cell))
         (define scrutinee-res (parameterize ([current-tail-loop #f]) (infer scrutinee env #f reachable? gamma)))
         (define scrutinee-types (check-result-types scrutinee-res))
         (cond
           [(not (result-has-shape? scrutinee-res))
            (rewrite-dead-match! expr scrutinee source expected)]
           [(and (= (length scrutinee-types) 1) (unknown? (resolve (car scrutinee-types))))
            (raise-syntax-error 'pre-racket "match+: cannot infer scrutinee type; add a type annotation" source)]
           [(not (= (length scrutinee-types) 1))
            (raise-syntax-error 'pre-racket
                                (format "match+ requires a single-value scrutinee, got ~a value(s)"
                                        (length scrutinee-types))
                                source)]
           [(uninhabited-type? (resolve (car scrutinee-types)))
            (unless (null? arms)
              (raise-syntax-error 'pre-racket "match+ on uninhabited type 0 requires 0 branches" source))
            (rewrite-dead-match! expr scrutinee source expected)]
           [(or (match (resolve (car scrutinee-types)) [`(⊕ ,_ ...) #t] [_ #f])
                (and (exact-nonnegative-integer? (resolve (car scrutinee-types)))
                     (>= (resolve (car scrutinee-types)) 1)))
            (define scr-t (resolve (car scrutinee-types)))
            (define active-count (sum-active-count scr-t))
            (unless (= (length arms) active-count)
              (raise-syntax-error 'pre-racket
                                  (format "match+ on ~s requires ~a active branch(es), got ~a"
                                          (type-datum scr-t) active-count (length arms))
                                  source))
            (define active-tags (sum-active-tags scr-t))
            (define wrapped-arms
              (for/list ([arm (in-list arms)] [tag (in-list active-tags)])
                (match-define (variant-arm _ pats arm-body arm-src) arm)
                (variant-arm #f (list (variant-pattern tag (car pats) arm-src)) arm-body arm-src)))
            (compile-base-match expr scrutinee scrutinee-res wrapped-arms env source expected reachable? gamma pre-scrut-state pre-scrut-extra)]
           [else
            (raise-syntax-error 'pre-racket
                                (format "match+ requires a sum or finite type scrutinee, got ~s"
                                        (type-datum (resolve (car scrutinee-types))))
                                source)])]
        [`(let-values ,bindings ,rest-binder ,rhs ,body)
         (define split-rhs? (split-at-expr? rhs))
         (define entry-seq var-seq)
         (define kappa (and split-rhs? (split-id 'split)))
         (define rhs-res
           (parameterize ([current-split-kappa kappa] [current-tail-loop #f])
             (infer rhs env #f reachable? gamma)))
         (define k (length bindings))
         (cond
           [(result-dead? rhs-res)
            (define rhs-values (check-result-types rhs-res))
            (define all-binders (if rest-binder (append bindings (list rest-binder)) bindings))
            (define dead-env
              (if (and (list? rhs-values)
                       (if rest-binder (>= (length rhs-values) k) (= (length rhs-values) k)))
                  (let* ([env1 (for/fold ([env env]) ([binder (in-list bindings)] [type (in-list (take rhs-values k))])
                                 (hash-set env binder type))])
                    (if rest-binder
                        (hash-set env1 rest-binder `(List ,@(drop rhs-values k)))
                        env1))
                  (for/fold ([env env]) ([binder (in-list all-binders)])
                    (hash-set env binder (fresh-unknown!)))))
            (define pre-dead-st (unbox state-cell))
            (define pre-dead-ex (unbox extra-gamma-cell))
            (set-box! state-cell
                      (for/fold ([st pre-dead-st]) ([b (in-list all-binders)])
                        (hash-set st b (bstate-live b (hash-ref dead-env b)))))
            (infer body dead-env expected #f gamma)
            (set-box! state-cell pre-dead-st)
            (set-box! extra-gamma-cell pre-dead-ex)
            (dead-result)]
           [else
            (define rhs-values (check-result-types rhs-res))
            (if rest-binder
                (unless (>= (length rhs-values) k)
                  (raise-syntax-error 'pre-racket
                                      (format "let-values pattern: expected at least ~a value(s), got ~a"
                                              k (length rhs-values))
                                      source))
                (unless (= (length rhs-values) k)
                  (raise-syntax-error 'pre-racket
                                      (format "let-values pattern: expected ~a value(s), got ~a"
                                              k (length rhs-values))
                                      source)))
            (define fixed-types (take rhs-values k))
            (define all-binders (if rest-binder (append bindings (list rest-binder)) bindings))
            (define all-types
              (if rest-binder
                  (append fixed-types (list `(List ,@(drop rhs-values k))))
                  fixed-types))
            (define body-env
              (for/fold ([env env]) ([binder (in-list all-binders)] [type (in-list all-types)])
                (hash-set env binder type)))
            (set-box! state-cell
                      (for/fold ([st (unbox state-cell)]) ([binder (in-list all-binders)] [type (in-list all-types)])
                        (hash-set st binder (bstate-live binder type))))
            (define body-gamma0 (gamma-add-binders (current-gamma gamma) all-binders all-types))
            (define body-gamma
              (if (and (not rest-binder) (= k 1))
                  (let ([b (car bindings)]
                        [rv (hash-ref expr-vals rhs #f)]
                        [bf (hash-ref bool-facts rhs 'none)])
                    (unless (eq? bf 'none) (hash-set! binder-bool-facts b bf))
                    (if rv
                        (cons (pred-eq (lin-var b) rv) body-gamma0)
                        body-gamma0))
                  body-gamma0))
            (define body-res (infer body body-env expected reachable? body-gamma))
            (define post-let-gamma (current-gamma body-gamma))
            (set-box! state-cell
                      (for/fold ([st (unbox state-cell)]) ([binder (in-list all-binders)])
                        (hash-remove st binder)))
            (cond
              [(result-dead? body-res)
               (when kappa
                 (check-no-split-escape! kappa entry-seq 'dead expected source))
               (dead-result)]
              [else
               (define coerced
                 (coerce-expected-results! expected (check-result-types body-res) body post-let-gamma reachable?
                                           (expression-source body) "let-values body"))
               (when kappa
                 (define outer-live-types
                   (for/list ([bs (in-hash-values (unbox state-cell))] #:when (bstate-live? bs))
                     (bstate-live-type bs)))
                 (check-no-split-escape! kappa entry-seq (append coerced outer-live-types) expected source))
               (define bval (hash-ref expr-vals body #f))
               (when bval (hash-set! expr-vals expr bval))
               (define bbf (hash-ref bool-facts body 'none))
               (unless (eq? bbf 'none) (hash-set! bool-facts expr bbf))
               (live-result coerced)])])]))
    (record-synth-expr! expr res expected reachable?)
    res)

  (define (infer-box-ref expr args env source expected reachable? [insts '()] [gamma '()])
    (define (infer-single arg context [want #f] [arg-reachable? reachable?])
      (define res (parameterize ([current-tail-loop #f]) (infer arg env (and want (list want)) arg-reachable? gamma)))
      (cond
        [(not (result-has-shape? res)) 'dead]
        [(= (length (check-result-types res)) 1) (car (check-result-types res))]
        [else (raise-syntax-error 'pre-racket
                                  (format "~a: expected 1 value, got ~a" context (length (check-result-types res)))
                                  (expression-source arg))]))
    (unless (= (length args) 1)
      (raise-syntax-error 'pre-racket (format "box-ref: expected 1 argument(s), got ~a" (length args)) source))
    (define elem-var (fresh-unknown!))
    (define remaining-params 1)
    (for ([inst (in-list insts)])
      (match-define (list idx raw-type inst-source) inst)
      (when (zero? remaining-params)
        (raise-syntax-error 'pre-racket "inst-at: box-ref has no remaining type parameters" inst-source))
      (unless (< idx remaining-params)
        (raise-syntax-error 'pre-racket
                            (format "inst-at: type parameter index ~a out of range for box-ref (~a remaining)"
                                    idx remaining-params)
                            inst-source))
      (define inst-type (resolve-inst-arg raw-type 'BoxRef 'box-ref inst-source))
      (check-box-ref-payload! inst-type inst-source)
      (unify! elem-var inst-type inst-source "box-ref inst-at")
      (set! remaining-params (sub1 remaining-params)))
    (define handle-arg (car args))
    (define handle-type (infer-single handle-arg "box-ref argument 1" #f reachable?))
    (define handle-dead? (dead-expr? handle-arg))
    (unless (eq? handle-type 'dead)
      (define resolved-handle (resolve handle-type))
      (match resolved-handle
        [`(View (EBox ,_))
         (raise-syntax-error 'pre-racket
                             (format "box-ref: cannot dereference View of Empty-Boxof ~s"
                                     (type-datum resolved-handle))
                             (expression-source handle-arg))]
        [_ (void)])
      (unify! `(View (Box ,elem-var)) handle-type (expression-source handle-arg) "box-ref argument 1"))
    (define resolved-elem (resolve elem-var))
    (when (and (not handle-dead?) (not (unknown? resolved-elem)))
      (check-box-ref-payload! resolved-elem source))
    (set! instances (cons (list expr 'box-ref source elem-var 'BoxRef reachable?) instances))
    (cond
      [handle-dead?
       (hash-set! dead expr #t)
       'dead]
      [else
       (list (view-project resolved-elem))]))

  (define (check-vector-payload! callee payload source)
    (define type (resolve payload))
    (when (contains-view? type)
      (raise-syntax-error 'pre-racket
                          (format "~a: cannot store View type ~s in a vector"
                                  callee (type-datum type))
                          source))
    (unless (stack-type? type)
      (raise-syntax-error 'pre-racket
                          (format "~a: requires a stack-passable element type, got ~s"
                                  callee (type-datum type))
                          source)))

  (define (check-vector-cap! callee elem-type cap-expr source)
    (define type (resolve elem-type))
    (check-vector-payload! callee type source)
    (define cap-res (resolve-nat cap-expr))
    (define cap-val (lin-constant? cap-res))
    (unless (and cap-val (>= cap-val 0))
      (raise-syntax-error 'pre-racket
                          (format "~a: capacity must be a compile-time non-negative integer constant, got ~s"
                                  callee (lin-expr->datum cap-res))
                          source))
    (define lay (type-layout type))
    (unless lay
      (raise-syntax-error 'pre-racket
                          (format "~a: element type ~s has no static layout"
                                  callee (type-datum type))
                          source))
    (define stride (layout-size lay))
    (cond
      [(> stride 0)
       (define total-bytes (* cap-val stride))
       (when (> total-bytes 65532)
         (raise-syntax-error 'pre-racket
                             (format "~a: static capacity ~a with element stride ~a bytes exceeds maximum 65532 bytes (~a bytes)"
                                     callee cap-val stride total-bytes)
                             source))
       total-bytes]
      [else
       (when (> cap-val S32-MAX)
         (raise-syntax-error 'pre-racket
                             (format "~a: ZST capacity ~a exceeds maximum signed 32-bit cursor limit ~a"
                                     callee cap-val S32-MAX)
                             source))
       0]))

  (define (nat-only-lin? e)
    (for/and ([v (in-hash-keys (lin-expr-terms e))])
      (or (nat-unknown? v)
          (and (rigid? v) (eq? (rigid-kind v) 'Nat)))))

  ;; Extract a static Nat affine expression M equated to m-arg under gamma / m-type.
  (define (extract-nat-witness m-arg m-type gamma)
    (define m-val (hash-ref expr-vals m-arg #f))
    (cond
      [(and m-val (lin-constant? m-val) (>= (lin-constant? m-val) 0))
       (lin-const (lin-constant? m-val))]
      [else
       (define (collect-le-atoms p acc)
         (match p
           [`(and ,ps ...) (for/fold ([a acc]) ([q (in-list ps)]) (collect-le-atoms q a))]
           [`(le ,e) (cons e acc)]
           [_ acc]))
       (define atoms
         (for/fold ([acc '()]) ([p (in-list gamma)])
           (collect-le-atoms p acc)))
       (define atom-set (for/hash ([e (in-list atoms)]) (values e #t)))
       ;; Build s32-var -> nat-lin-expr map from equalities e <= 0 and -e <= 0 in gamma.
       (define eq-map
         (for/fold ([mp (hash)]) ([e (in-list atoms)])
           (if (hash-has-key? atom-set (lin-neg e))
               (let ([s32-vars (for/list ([(v k) (in-hash (lin-expr-terms e))]
                                          #:when (not (or (nat-unknown? v)
                                                          (and (rigid? v) (eq? (rigid-kind v) 'Nat)))))
                                 (cons v k))])
                 (match s32-vars
                   [(list (cons v k))
                    #:when (or (= k 1) (= k -1))
                    (define rest (lin-expr (lin-expr-const e) (hash-remove (lin-expr-terms e) v)))
                    (define rhs (if (= k 1) (lin-neg rest) rest))
                    (if (and (nat-only-lin? rhs) (not (hash-has-key? mp v)))
                        (hash-set mp v rhs)
                        mp)]
                   [_ mp]))
               mp)))
       (define (subst-s32-vars e)
         (for/fold ([acc (lin-const (lin-expr-const e))]) ([(v k) (in-hash (lin-expr-terms e))])
           (define repl (hash-ref eq-map v (lin-var v)))
           (lin-add acc (lin-scale k repl))))
       (define from-val
         (and m-val
              (let ([substituted (resolve-nat (subst-s32-vars m-val))])
                (and (nat-only-lin? substituted) substituted))))
       (or from-val
           (match (walk-norm m-type)
             [`(Refine ,_ ,pred)
              (define self-sym (gensym 'split-m))
              (define sp (ast-pred->solver-pred pred #f (lin-var self-sym) resolve-nat))
              (define patoms (collect-le-atoms sp '()))
              (define pset (for/hash ([e (in-list patoms)]) (values e #t)))
              (for/or ([e (in-list patoms)])
                (and (hash-has-key? pset (lin-neg e))
                     (let ([coeff (hash-ref (lin-expr-terms e) self-sym #f)])
                       (and coeff (or (= coeff 1) (= coeff -1))
                            (let* ([rest (lin-expr (lin-expr-const e) (hash-remove (lin-expr-terms e) self-sym))]
                                   [rhs (resolve-nat (subst-s32-vars (if (= coeff 1) (lin-neg rest) rest)))])
                              (and (nat-only-lin? rhs) rhs))))))]
             [_ #f]))]))

  (define (infer-vector-op expr name args env source expected reachable? [insts '()] [gamma '()])
    (define split-kappa (and (eq? name 'vector-split-at) (current-split-kappa)))
    (define (infer-single arg context [want #f] [arg-reachable? reachable?])
      (parameterize ([current-split-kappa #f])
        (define res (parameterize ([current-tail-loop #f]) (infer arg env (and want (list want)) arg-reachable? gamma)))
        (cond
          [(not (result-has-shape? res)) 'dead]
          [(= (length (check-result-types res)) 1) (car (check-result-types res))]
          [else (raise-syntax-error 'pre-racket
                                    (format "~a: expected 1 value, got ~a" context (length (check-result-types res)))
                                    (expression-source arg))])))
    (define elem-var (fresh-unknown!))
    (define param-specs
      (cond
        [(memq name '(empty-vector drop-empty-vector))
         (list (list 't 'Type) (list 'cap 'Nat))]
        [(eq? name 'vector-split-at)
         (list (list 'm 'Nat) (list 'p 'Prov) (list 't 'Type) (list 'f 'Nat) (list 'e 'Nat))]
        [(eq? name 'vector-append)
         (list (list 'p 'Prov) (list 't 'Type) (list 'f1 'Nat) (list 'e1 'Nat) (list 'f2 'Nat) (list 'e2 'Nat))]
        [else
         (list (list 't 'Type) (list 'f 'Nat) (list 'e 'Nat) (list 'p 'Prov))]))
    (define-values (remaining explicit-subs)
      (for/fold ([rem param-specs] [subs (hasheq)]) ([inst (in-list insts)])
        (match-define (list idx raw-type inst-source) inst)
        (when (null? rem)
          (raise-syntax-error 'pre-racket (format "inst-at: ~a has no remaining type parameters" name) inst-source))
        (unless (< idx (length rem))
          (raise-syntax-error 'pre-racket
                              (format "inst-at: type parameter index ~a out of range for ~a (~a remaining)"
                                      idx name (length rem))
                              inst-source))
        (match-define (list pname pkind) (list-ref rem idx))
        (define inst-val
          (cond
            [(eq? pkind 'Nat)
             (resolve-inst-arg raw-type 'Nat name inst-source)]
            [(eq? pkind 'Prov)
             (resolve-inst-arg raw-type 'Prov name inst-source)]
            [else
             (define it (resolve-inst-arg raw-type pkind name inst-source))
             (check-vector-payload! name it inst-source)
             it]))
        (values (append (take rem idx) (drop rem (add1 idx)))
                (hash-set subs pname inst-val))))
    (when (hash-has-key? explicit-subs 't)
      (unify! elem-var (hash-ref explicit-subs 't) source (format "~a inst-at" name)))
    (define (nat-param-or-fresh pname)
      (if (hash-has-key? explicit-subs pname)
          (hash-ref explicit-subs pname)
          (lin-var (fresh-nat-unknown! gamma reachable?))))
    (define (prov-param-or-fresh pname)
      (if (hash-has-key? explicit-subs pname)
          (hash-ref explicit-subs pname)
          (fresh-prov-unknown! reachable?)))
    (define (record-vec-elem!)
      (set! instances (cons (list expr name source elem-var 'VectorElem reachable?) instances)))
    (case name
      [(empty-vector)
       (unless (null? args)
         (raise-syntax-error 'pre-racket (format "empty-vector: expected 0 argument(s), got ~a" (length args)) source))
       (define cap-lin (nat-param-or-fresh 'cap))
       (record-vec-elem!)
       (set! vector-caps (cons (list expr name source elem-var cap-lin reachable?) vector-caps))
       (list `(Slice ,(prov-root) ,elem-var ,(lin-const 0) ,cap-lin))]
      [(drop-empty-vector)
       (unless (= (length args) 1)
         (raise-syntax-error 'pre-racket (format "drop-empty-vector: expected 1 argument(s), got ~a" (length args)) source))
       (define cap-lin (nat-param-or-fresh 'cap))
       (define handle-arg (car args))
       (define handle-type (infer-single handle-arg "drop-empty-vector argument 1" #f reachable?))
       (define handle-dead? (dead-expr? handle-arg))
       (unless (eq? handle-type 'dead)
         (match (walk-norm handle-type)
           [`(Slice ,p-got ,a-got ,f-got ,e-got)
            (unify-prov! (prov-root) p-got (expression-source handle-arg)
                         "drop-empty-vector (cannot free a slice; only Root vectors can be freed)" reachable?)
            (unify! elem-var a-got (expression-source handle-arg) "drop-empty-vector argument 1" gamma reachable?)
            (unify-nat! (lin-const 0) f-got (expression-source handle-arg)
                        "drop-empty-vector (vector must be empty, filled = 0)" gamma reachable?)
            (unify-nat! cap-lin e-got (expression-source handle-arg) "drop-empty-vector argument 1" gamma reachable?)]
           [other
            (raise-syntax-error 'pre-racket
                                (format "drop-empty-vector argument 1: expected (Vectorof ~s 0 ~s), got ~s"
                                        (type-datum (resolve elem-var)) (lin-expr->datum (resolve-nat cap-lin))
                                        (type-datum (resolve other)))
                                (expression-source handle-arg))]))
       (record-vec-elem!)
       (set! vector-caps (cons (list expr name source elem-var cap-lin reachable?) vector-caps))
       (if handle-dead?
           (begin (hash-set! dead expr #t) 'dead)
           (list void-type))]
      [(vector-push vector-swap)
       (unless (= (length args) 3)
         (raise-syntax-error 'pre-racket (format "~a: expected 3 argument(s), got ~a" name (length args)) source))
       (define f-param (nat-param-or-fresh 'f))
       (define e-param (nat-param-or-fresh 'e))
       (define p-param (prov-param-or-fresh 'p))
       (define expected-elem
         (match expected
           [(cons `(Slice ,_ ,t ,_ ,_) _) (resolve t)]
           [_ #f]))
       (define handle-arg (car args))
       (define idx-arg (cadr args))
       (define val-arg (caddr args))
       (define handle-type (infer-single handle-arg (format "~a argument 1" name) #f reachable?))
       (define handle-dead? (dead-expr? handle-arg))
       (define-values (p-actual f-actual e-actual e-next)
         (if (eq? handle-type 'dead)
             (values p-param f-param e-param e-param)
             (match (walk-norm handle-type)
               [`(Slice ,p-got ,a-got ,f-got ,e-got)
                (unify-prov! p-param p-got (expression-source handle-arg) (format "~a argument 1" name) reachable?)
                (unify! elem-var a-got (expression-source handle-arg) (format "~a argument 1" name) gamma reachable?)
                (unify-nat! f-param f-got (expression-source handle-arg) (format "~a argument 1" name) gamma reachable?)
                (define e-got* (resolve-nat e-got))
                (cond
                  [(eq? name 'vector-push)
                   (when (and reachable? (not handle-dead?))
                     (unless (eq? (refine-prove gamma (pred-cmp '>= e-got* (lin-const 1))) 'proved)
                       (raise-syntax-error 'pre-racket
                                           (format "vector-push: cannot prove remaining capacity (empty >= 1) for ~s"
                                                   (type-datum (resolve handle-type)))
                                           source)))
                   (define e-dec (lin-sub e-got* (lin-const 1)))
                   (unify-nat! e-param e-dec (expression-source handle-arg) "vector-push argument 1" gamma reachable?)
                   (values (resolve-prov p-got) (resolve-nat f-got) e-got* e-dec)]
                  [else
                   (unify-nat! e-param e-got* (expression-source handle-arg) "vector-swap argument 1" gamma reachable?)
                   (values (resolve-prov p-got) (resolve-nat f-got) e-got* e-got*)])]
               [other
                #:when (and (not reachable?) (unknown? other))
                (values p-param f-param e-param e-param)]
               [other
                (raise-syntax-error 'pre-racket
                                    (format "~a argument 1: expected a Vectorof or Slice, got ~s"
                                            name (type-datum (resolve other)))
                                    (expression-source handle-arg))])))
       (define resolved-elem (resolve elem-var))
       (when (and (not handle-dead?) (not (unknown? resolved-elem)))
         (check-vector-payload! name resolved-elem source))
       (define idx-want
         (if (eq? name 'vector-push)
             `(Refine k (= ,(refine-self) ,(refine-idx f-actual)))
             `(Refine i (and (>= ,(refine-self) 0) (< ,(refine-self) ,(refine-idx f-actual))))))
       (define idx-live? (and reachable? (not handle-dead?)))
       (define idx-type (infer-single idx-arg (format "~a argument 2" name) idx-want idx-live?))
       (unless (eq? idx-type 'dead)
         (check-subtype! idx-want idx-type idx-arg gamma idx-live? (expression-source idx-arg)
                         (format "~a argument 2" name)))
       (define idx-dead? (or handle-dead? (dead-expr? idx-arg)))
       (define val-live? (and reachable? (not idx-dead?)))
       (define val-context (format "~a argument 3" name))
       (define valid-expected-elem
         (and expected-elem (not (unknown? expected-elem)) (stack-type? expected-elem) expected-elem))
       (define val-hint
         (if (not (unknown? resolved-elem))
             (car (combine-expected (list resolved-elem) (and valid-expected-elem (list valid-expected-elem))))
             valid-expected-elem))
       (define val-got (infer-single val-arg val-context val-hint val-live?))
       (unless (eq? val-got 'dead)
         (cond
           [(not (unknown? resolved-elem))
            (check-subtype! resolved-elem val-got val-arg gamma val-live? (expression-source val-arg) val-context)]
           [else
            (define hw (and valid-expected-elem (walk-norm valid-expected-elem)))
            (define gw (walk-norm val-got))
            (define selected
              (if (and (eq? name 'vector-push) (not handle-dead?) hw
                       (or (refine-type? hw) (eq? hw 'i32))
                       (or (refine-type? gw) (eq? gw 'i32)))
                  (begin
                    (check-subtype! valid-expected-elem val-got val-arg gamma val-live?
                                    (expression-source val-arg) val-context)
                    valid-expected-elem)
                  val-got))
            (unify! elem-var selected (expression-source val-arg) val-context)]))
       (define any-dead? (or idx-dead? (dead-expr? val-arg)))
       (record-vec-elem!)
       (cond
         [any-dead?
          (hash-set! dead expr #t)
          'dead]
         [(eq? name 'vector-push)
          (list `(Slice ,(resolve-prov p-actual) ,elem-var ,(lin-add (resolve-nat f-actual) (lin-const 1)) ,(resolve-nat e-next)))]
         [else
          (list `(Slice ,(resolve-prov p-actual) ,elem-var ,(resolve-nat f-actual) ,(resolve-nat e-actual))
                (resolve elem-var))])]
      [(vector-pop)
       (unless (= (length args) 2)
         (raise-syntax-error 'pre-racket (format "vector-pop: expected 2 argument(s), got ~a" (length args)) source))
       (define f-param (nat-param-or-fresh 'f))
       (define e-param (nat-param-or-fresh 'e))
       (define p-param (prov-param-or-fresh 'p))
       (define handle-arg (car args))
       (define idx-arg (cadr args))
       (define handle-type (infer-single handle-arg "vector-pop argument 1" #f reachable?))
       (define handle-dead? (dead-expr? handle-arg))
       (define-values (p-actual f-actual f-next e-actual)
         (if (eq? handle-type 'dead)
             (values p-param (lin-add f-param (lin-const 1)) f-param e-param)
             (match (walk-norm handle-type)
               [`(Slice ,p-got ,a-got ,f-got ,e-got)
                (unify-prov! p-param p-got (expression-source handle-arg) "vector-pop argument 1" reachable?)
                (unify! elem-var a-got (expression-source handle-arg) "vector-pop argument 1" gamma reachable?)
                (unify-nat! e-param e-got (expression-source handle-arg) "vector-pop argument 1" gamma reachable?)
                (define f-got* (resolve-nat f-got))
                (when (and reachable? (not handle-dead?))
                  (unless (eq? (refine-prove gamma (pred-cmp '>= f-got* (lin-const 1))) 'proved)
                    (raise-syntax-error 'pre-racket
                                        (format "vector-pop: cannot prove vector is non-empty (filled >= 1) for ~s"
                                                (type-datum (resolve handle-type)))
                                        source)))
                (define f-dec (lin-sub f-got* (lin-const 1)))
                (unify-nat! f-param f-dec (expression-source handle-arg) "vector-pop argument 1" gamma reachable?)
                (values (resolve-prov p-got) f-got* f-dec (resolve-nat e-got))]
               [other
                #:when (and (not reachable?) (unknown? other))
                (values p-param (lin-add f-param (lin-const 1)) f-param e-param)]
               [other
                (raise-syntax-error 'pre-racket
                                    (format "vector-pop argument 1: expected a Vectorof or Slice, got ~s"
                                            (type-datum (resolve other)))
                                    (expression-source handle-arg))])))
       (define resolved-elem (resolve elem-var))
       (when (and (not handle-dead?) (not (unknown? resolved-elem)))
         (check-vector-payload! 'vector-pop resolved-elem source))
       (define idx-want `(Refine k (= ,(refine-self) ,(refine-idx f-actual))))
       (define idx-live? (and reachable? (not handle-dead?)))
       (define idx-type (infer-single idx-arg "vector-pop argument 2" idx-want idx-live?))
       (unless (eq? idx-type 'dead)
         (check-subtype! idx-want idx-type idx-arg gamma idx-live? (expression-source idx-arg) "vector-pop argument 2"))
       (define any-dead? (or handle-dead? (dead-expr? idx-arg)))
       (record-vec-elem!)
       (cond
         [any-dead?
          (hash-set! dead expr #t)
          'dead]
         [else
          (list `(Slice ,(resolve-prov p-actual) ,elem-var ,(resolve-nat f-next) ,(lin-add (resolve-nat e-actual) (lin-const 1)))
                (resolve elem-var))])]
      [(vector-ref)
       (unless (= (length args) 2)
         (raise-syntax-error 'pre-racket (format "vector-ref: expected 2 argument(s), got ~a" (length args)) source))
       (define f-param (nat-param-or-fresh 'f))
       (define e-param (nat-param-or-fresh 'e))
       (define p-param (prov-param-or-fresh 'p))
       (define handle-arg (car args))
       (define idx-arg (cadr args))
       (define handle-type (infer-single handle-arg "vector-ref argument 1" #f reachable?))
       (define handle-dead? (dead-expr? handle-arg))
       (define f-actual
         (if (eq? handle-type 'dead)
             f-param
             (match (walk-norm handle-type)
               [`(View (Slice ,p-got ,a-got ,f-got ,e-got))
                (unify-prov! p-param p-got (expression-source handle-arg) "vector-ref argument 1" reachable?)
                (unify! elem-var a-got (expression-source handle-arg) "vector-ref argument 1" gamma reachable?)
                (unify-nat! f-param f-got (expression-source handle-arg) "vector-ref argument 1" gamma reachable?)
                (unify-nat! e-param e-got (expression-source handle-arg) "vector-ref argument 1" gamma reachable?)
                (resolve-nat f-got)]
               [other
                (raise-syntax-error 'pre-racket
                                    (format "vector-ref argument 1: expected (View (Vectorof ...)) or (View (Slice ...)), got ~s"
                                            (type-datum (resolve other)))
                                    (expression-source handle-arg))])))
       (define resolved-elem (resolve elem-var))
       (when (and (not handle-dead?) (not (unknown? resolved-elem)))
         (check-vector-payload! 'vector-ref resolved-elem source))
       (define idx-want `(Refine i (and (>= ,(refine-self) 0) (< ,(refine-self) ,(refine-idx f-actual)))))
       (define idx-live? (and reachable? (not handle-dead?)))
       (define idx-type (infer-single idx-arg "vector-ref argument 2" idx-want idx-live?))
       (unless (eq? idx-type 'dead)
         (check-subtype! idx-want idx-type idx-arg gamma idx-live? (expression-source idx-arg) "vector-ref argument 2"))
       (define any-dead? (or handle-dead? (dead-expr? idx-arg)))
       (record-vec-elem!)
       (cond
         [any-dead?
          (hash-set! dead expr #t)
          'dead]
         [else
          (list (view-project (resolve elem-var)))])]
      [(vector-split-at)
       (unless (= (length args) 2)
         (raise-syntax-error 'pre-racket (format "vector-split-at: expected 2 argument(s), got ~a" (length args)) source))
       (unless split-kappa
         (raise-syntax-error 'pre-racket
                             "vector-split-at must be bound directly by let-values, let*-values, or match-let*-values"
                             source))
       (define p-param (prov-param-or-fresh 'p))
       (define f-param (nat-param-or-fresh 'f))
       (define e-param (nat-param-or-fresh 'e))
       (define handle-arg (car args))
       (define idx-arg (cadr args))
       (define handle-type (infer-single handle-arg "vector-split-at argument 1" #f reachable?))
       (define handle-dead? (dead-expr? handle-arg))
       (define-values (p-actual f-actual e-actual)
         (if (eq? handle-type 'dead)
             (values p-param f-param e-param)
             (match (walk-norm handle-type)
               [`(Slice ,p-got ,a-got ,f-got ,e-got)
                (unify-prov! p-param p-got (expression-source handle-arg) "vector-split-at argument 1" reachable?)
                (unify! elem-var a-got (expression-source handle-arg) "vector-split-at argument 1" gamma reachable?)
                (unify-nat! f-param f-got (expression-source handle-arg) "vector-split-at argument 1" gamma reachable?)
                (unify-nat! e-param e-got (expression-source handle-arg) "vector-split-at argument 1" gamma reachable?)
                (values (resolve-prov p-got) (resolve-nat f-got) (resolve-nat e-got))]
               [other
                #:when (and (not reachable?) (unknown? other))
                (values p-param f-param e-param)]
               [other
                (raise-syntax-error 'pre-racket
                                    (format "vector-split-at argument 1: expected a Vectorof or Slice, got ~s"
                                            (type-datum (resolve other)))
                                    (expression-source handle-arg))])))
       (define resolved-elem (resolve elem-var))
       (when (and (not handle-dead?) (not (unknown? resolved-elem)))
         (check-vector-payload! 'vector-split-at resolved-elem source))
       (define idx-live? (and reachable? (not handle-dead?)))
       (define explicit-m (hash-ref explicit-subs 'm #f))
       (define idx-hint (and explicit-m `(Refine k (= ,(refine-self) ,(refine-idx explicit-m)))))
       (define idx-type (infer-single idx-arg "vector-split-at argument 2" idx-hint idx-live?))
       (define any-dead? (or handle-dead? (dead-expr? idx-arg)))
       (record-vec-elem!)
       (cond
         [any-dead?
          (hash-set! dead expr #t)
          'dead]
         [else
          (define m-nat
            (or explicit-m
                (extract-nat-witness idx-arg idx-type gamma)
                (if (not idx-live?)
                    (lin-const 0)
                    (raise-syntax-error 'pre-racket
                                        "vector-split-at argument 2: cannot determine static Nat split index; use a non-negative literal, a Refine witness (= m M), or inst-at"
                                        (expression-source idx-arg)))))
          (define idx-want `(Refine k (= ,(refine-self) ,(refine-idx m-nat))))
          (check-subtype! idx-want idx-type idx-arg gamma idx-live? (expression-source idx-arg) "vector-split-at argument 2")
          (define p* (resolve-prov p-actual))
          (define f* (resolve-nat f-actual))
          (define e* (resolve-nat e-actual))
          (define m* (resolve-nat m-nat))
          (define gamma* (gamma-add-slice-bounds gamma `(Slice ,p* ,elem-var ,f* ,e*)))
          (define-values (fL eL fR eR)
            (cond
              [(not idx-live?)
               (values m* (lin-const 0) (lin-sub f* m*) e*)]
              [(eq? (refine-prove gamma* (pred-and (pred-cmp '>= m* (lin-const 0))
                                                   (pred-cmp '<= m* f*)))
                    'proved)
               ;; Prefix split: 0 <= M <= f
               (values m* (lin-const 0) (lin-sub f* m*) e*)]
              [(eq? (refine-prove gamma* (pred-and (pred-cmp '>= m* f*)
                                                   (pred-cmp '<= m* (lin-add f* e*))))
                    'proved)
               ;; Suffix split: f <= M <= f + e
               (values f* (lin-sub m* f*) (lin-const 0) (lin-sub (lin-add f* e*) m*))]
              [else
               (raise-syntax-error 'pre-racket
                                   (format "vector-split-at: cannot prove split index ~s is within prefix [0, ~s] or suffix [~s, ~s]"
                                           (lin-expr->datum m*) (lin-expr->datum f*)
                                           (lin-expr->datum f*) (lin-expr->datum (lin-add f* e*)))
                                   source)]))
          (list `(Slice ,(prov-left split-kappa p*) ,elem-var ,fL ,eL)
                `(Slice ,(prov-right split-kappa p*) ,elem-var ,fR ,eR))])]
      [(vector-append)
       (unless (= (length args) 2)
         (raise-syntax-error 'pre-racket (format "vector-append: expected 2 argument(s), got ~a" (length args)) source))
       (define p-param (prov-param-or-fresh 'p))
       (define f1-param (nat-param-or-fresh 'f1))
       (define e1-param (nat-param-or-fresh 'e1))
       (define f2-param (nat-param-or-fresh 'f2))
       (define e2-param (nat-param-or-fresh 'e2))
       (define left-arg (car args))
       (define right-arg (cadr args))
       (define left-type (infer-single left-arg "vector-append argument 1" #f reachable?))
       (define left-dead? (dead-expr? left-arg))
       (define right-live? (and reachable? (not left-dead?)))
       (define right-type (infer-single right-arg "vector-append argument 2" #f right-live?))
       (define any-dead? (or left-dead? (dead-expr? right-arg)))
       (record-vec-elem!)
       (cond
         [any-dead?
          (hash-set! dead expr #t)
          'dead]
         [else
          (match* ((walk-norm left-type) (walk-norm right-type))
            [(`(Slice ,pL ,aL ,fL ,eL) `(Slice ,pR ,aR ,fR ,eR))
             (define pL* (resolve-prov pL))
             (define pR* (resolve-prov pR))
             (define parent-prov
               (match* (pL* pR*)
                 [((prov-left idL parL) (prov-right idR parR))
                  (unless (eq? idL idR)
                    (raise-syntax-error 'pre-racket
                                        (format "vector-append: slices do not come from the same vector-split-at (~s vs ~s)"
                                                (prov->datum pL*) (prov->datum pR*))
                                        source))
                  (unify-prov! parL parR source "vector-append" reachable?)
                  (unify-prov! p-param parL source "vector-append" reachable?)
                  (resolve-prov parL)]
                 [(_ _)
                  (raise-syntax-error 'pre-racket
                                      (format "vector-append: expected matching (Left κ P) and (Right κ P) slices, got ~s and ~s"
                                              (prov->datum pL*) (prov->datum pR*))
                                      source)]))
             (unify! elem-var aL (expression-source left-arg) "vector-append argument 1" gamma reachable?)
             (unify! elem-var aR (expression-source right-arg) "vector-append argument 2" gamma reachable?)
             (unify-nat! f1-param fL (expression-source left-arg) "vector-append argument 1" gamma reachable?)
             (unify-nat! e1-param eL (expression-source left-arg) "vector-append argument 1" gamma reachable?)
             (unify-nat! f2-param fR (expression-source right-arg) "vector-append argument 2" gamma reachable?)
             (unify-nat! e2-param eR (expression-source right-arg) "vector-append argument 2" gamma reachable?)
             (define eL* (resolve-nat eL))
             (define fR* (resolve-nat fR))
             (when reachable?
               ;; Single disjunctive refine-prove call: eL = 0 \/ fR = 0.
               (define join-goal (pred-or (pred-eq eL* (lin-const 0)) (pred-eq fR* (lin-const 0))))
               (case (refine-prove gamma join-goal)
                 [(proved) (void)]
                 [(refuted)
                  (raise-syntax-error 'pre-racket
                                      (format "vector-append: cannot prove contiguous prefix join condition (refuted: left empty = ~s, right filled = ~s)"
                                              (lin-expr->datum eL*) (lin-expr->datum fR*))
                                      source)]
                 [(unknown)
                  (raise-syntax-error 'pre-racket
                                      (format "vector-append: cannot prove contiguous prefix join condition (unknown: left empty = ~s, right filled = ~s)"
                                              (lin-expr->datum eL*) (lin-expr->datum fR*))
                                      source)]))
             (list `(Slice ,parent-prov ,elem-var ,(lin-add (resolve-nat fL) fR*) ,(lin-add eL* (resolve-nat eR))))]
            [(l r)
             #:when (and (not reachable?) (or (unknown? l) (unknown? r)))
             (list `(Slice ,p-param ,elem-var ,(lin-add f1-param f2-param) ,(lin-add e1-param e2-param)))]
            [(l r)
             (raise-syntax-error 'pre-racket
                                 (format "vector-append: expected two Slice arguments, got ~s and ~s"
                                         (type-datum (resolve l)) (type-datum (resolve r)))
                                 source)])])]))

  (define (infer-heap-op expr name args env source expected reachable? [insts '()] [gamma '()])
    (when (and (eq? (current-pre-racket-tier) 'kernel) (memq name '(swap peek)))
      (raise-syntax-error 'pre-racket
                          (format "~a is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket" name)
                          source))
    (define (infer-single arg context [want #f] [arg-reachable? reachable?])
      (define res (parameterize ([current-tail-loop #f]) (infer arg env (and want (list want)) arg-reachable? gamma)))
      (cond
        [(not (result-has-shape? res)) 'dead]
        [(= (length (check-result-types res)) 1) (car (check-result-types res))]
        [else (raise-syntax-error 'pre-racket
                                  (format "~a: expected 1 value, got ~a" context (length (check-result-types res)))
                                  (expression-source arg))]))
    (define elem-var (fresh-unknown!))
    (define remaining-params 1)
    (for ([inst (in-list insts)])
      (match-define (list idx raw-type inst-source) inst)
      (when (zero? remaining-params)
        (raise-syntax-error 'pre-racket (format "inst-at: ~a has no remaining type parameters" name) inst-source))
      (unless (< idx remaining-params)
        (raise-syntax-error 'pre-racket
                            (format "inst-at: type parameter index ~a out of range for ~a (~a remaining)"
                                    idx name remaining-params)
                            inst-source))
      (define inst-type (resolve-inst-arg raw-type (if (eq? name 'peek) 'Peek 'Stack) name inst-source))
      (if (eq? name 'peek)
          (check-peek-payload! inst-type inst-source)
          (check-stack-payload! name inst-type inst-source))
      (unify! elem-var inst-type inst-source (format "~a inst-at" name))
      (set! remaining-params (sub1 remaining-params)))
    (define (record-heap-instance! kind)
      (set! instances (cons (list expr name source elem-var kind reachable?) instances)))
    (case name
      [(put swap)
       (define handle-ctor (if (eq? name 'put) 'EBox 'Box))
       (unless (= (length args) 2)
         (raise-syntax-error 'pre-racket (format "~a: expected 2 argument(s), got ~a" name (length args)) source))
       (define expected-elem
         (match expected
           [(cons `(Box ,t) _) (resolve t)]
           [_ #f]))
       (define handle-arg (car args))
       (define val-arg (cadr args))
       (define handle-hint (and expected-elem `(,handle-ctor ,expected-elem)))
       (define handle-type (infer-single handle-arg (format "~a argument 1" name) handle-hint reachable?))
       (define handle-dead? (dead-expr? handle-arg))
       (unless (eq? handle-type 'dead)
         (unify! `(,handle-ctor ,elem-var) handle-type (expression-source handle-arg)
                 (format "~a argument 1" name)))
       (define resolved-elem (resolve elem-var))
       (when (and (not handle-dead?) (not (unknown? resolved-elem)))
         (check-stack-payload! name resolved-elem source))
       (define val-live? (and reachable? (not handle-dead?)))
       (define val-context (format "~a argument 2" name))
       (define valid-expected-elem
         (and expected-elem (not (unknown? expected-elem)) (stack-type? expected-elem) expected-elem))
       (define val-hint
         (if (not (unknown? resolved-elem))
             (car (combine-expected (list resolved-elem) (and valid-expected-elem (list valid-expected-elem))))
             valid-expected-elem))
       (define val-got (infer-single val-arg val-context val-hint val-live?))
       (unless (eq? val-got 'dead)
         (cond
           [(not (unknown? resolved-elem))
            (check-subtype! resolved-elem val-got val-arg gamma val-live? (expression-source val-arg) val-context)]
           [else
            (define hw (and valid-expected-elem (walk-norm valid-expected-elem)))
            (define gw (walk-norm val-got))
            (define selected
              (if (and (eq? name 'put) (not handle-dead?) hw
                       (or (refine-type? hw) (eq? hw 'i32))
                       (or (refine-type? gw) (eq? gw 'i32)))
                  (begin
                    (check-subtype! valid-expected-elem val-got val-arg gamma val-live?
                                    (expression-source val-arg) val-context)
                    valid-expected-elem)
                  val-got))
            (unify! elem-var selected (expression-source val-arg) val-context)]))
       (define any-dead? (or handle-dead? (dead-expr? val-arg)))
       (when (and any-dead? (not handle-dead?) valid-expected-elem)
         (set! fallbacks (cons (cons elem-var valid-expected-elem) fallbacks)))
       (record-heap-instance! 'Stack)
       (cond
         [any-dead?
          (hash-set! dead expr #t)
          'dead]
         [(eq? name 'put)
          (list `(Box ,elem-var))]
         [else
          (list `(Box ,elem-var) (resolve elem-var))])]
      [(take peek)
       (unless (= (length args) 1)
         (raise-syntax-error 'pre-racket (format "~a: expected 1 argument(s), got ~a" name (length args)) source))
       (define handle-arg (car args))
       (define expected-elem
         (match expected
           [(cons `(,(? (λ (c) (eq? c (if (eq? name 'take) 'EBox 'Box)))) ,t) _) (resolve t)]
           [_ #f]))
       (define handle-type
         (infer-single handle-arg (format "~a argument 1" name)
                       (and expected-elem `(Box ,expected-elem)) reachable?))
       (define handle-dead? (dead-expr? handle-arg))
       (unless (eq? handle-type 'dead)
         (unify! `(Box ,elem-var) handle-type (expression-source handle-arg)
                 (format "~a argument 1" name)))
       (define resolved-elem (resolve elem-var))
       (when (and (not handle-dead?) (not (unknown? resolved-elem)))
         (cond
           [(eq? name 'peek)
            (when (or (not (stack-type? resolved-elem)) (not (unresolved? resolved-elem)))
              (check-peek-payload! resolved-elem (expression-source handle-arg)))]
           [else
            (check-stack-payload! name resolved-elem source)]))
       (record-heap-instance! (if (eq? name 'peek) 'Peek 'Stack))
       (cond
         [handle-dead?
          (hash-set! dead expr #t)
          'dead]
         [else
          (define out-handle (if (eq? name 'take) `(EBox ,elem-var) `(Box ,elem-var)))
          (list out-handle resolved-elem)])]))

  (define (infer-bang-op expr op binder args env source expected reachable? gamma)
    (when (set-member? (current-frozen) binder)
      (raise-syntax-error 'pre-racket
                          (format "cannot mutate frozen binding inside view: ~a" (binding-name binder))
                          source))
    (when (set-member? (current-loop-immutable) binder)
      (raise-syntax-error 'pre-racket
                          (format "cannot mutate outer binding ~a across a named-let boundary; pass it as an explicit loop state variable"
                                  (binding-name binder))
                          source))
    (define-values (old-ver old-ty)
      (match (state-ref binder)
        [(bstate-acquired)
         (raise-syntax-error 'pre-racket
                             (format "cannot use binding ~a while it is already acquired by an in-place ! operation"
                                     (binding-name binder))
                             source)]
        [(bstate-consumed _ _)
         (raise-syntax-error 'pre-racket
                             (format "linear binding already consumed: ~a" (binding-name binder))
                             source)]
        [(bstate-live v ty) (values v ty)]
        [#f
         (raise-syntax-error 'pre-racket
                             (format "cannot mutate out-of-scope binding: ~a" (binding-name binder))
                             source)]))
    ;; Acquire the owner BEFORE evaluating remaining arguments so the owner
    ;; cannot be read or mutated during argument evaluation.
    (state-set! binder (bstate-acquired))
    (define (infer-single arg context [want #f] [arg-reachable? reachable?])
      (define res (parameterize ([current-tail-loop #f]) (infer arg env (and want (list want)) arg-reachable? gamma)))
      (cond
        [(not (result-has-shape? res)) 'dead]
        [(= (length (check-result-types res)) 1) (car (check-result-types res))]
        [else (raise-syntax-error 'pre-racket
                                  (format "~a: expected 1 value, got ~a" context (length (check-result-types res)))
                                  (expression-source arg))]))
    (define elem-var (fresh-unknown!))
    (define cur-gamma (current-gamma gamma))
    (case op
      [(put! swap! box-set!)
       (define handle-ctor (if (eq? op 'put!) 'EBox 'Box))
       (unless (= (length args) 1)
         (raise-syntax-error 'pre-racket (format "~a: expected 2 argument(s), got ~a" op (add1 (length args))) source))
       (unify! `(,handle-ctor ,elem-var) old-ty source (format "~a argument 1" op) cur-gamma reachable?)
       (define resolved-elem (resolve elem-var))
       (when (not (unknown? resolved-elem))
         (check-stack-payload! op resolved-elem source))
       (define val-arg (car args))
       (define val-context (format "~a argument 2" op))
       (define val-hint (and (not (unknown? resolved-elem)) resolved-elem))
       (define val-got (infer-single val-arg val-context val-hint reachable?))
       (define post-gamma (current-gamma gamma))
       (unless (eq? val-got 'dead)
         (define re (resolve elem-var))
         (cond
           [(not (unknown? re))
            (check-subtype! re val-got val-arg post-gamma reachable? (expression-source val-arg) val-context)]
           [else
            (unify! elem-var val-got (expression-source val-arg) val-context post-gamma reachable?)]))
       (set! instances (cons (list expr op source elem-var 'Stack reachable?) instances))
       (when (eq? op 'box-set!)
         (set! copy-checks (cons (list expr op elem-var source reachable?) copy-checks)))
       (cond
         [(dead-expr? val-arg)
          (hash-set! rewritten expr (expression `(bang-op ,op ,old-ver #f ,old-ty #f (,val-arg)) source))
          (dead-result)]
         [else
          (define new-ver (fresh-version binder source))
          (define new-ty `(Box ,elem-var))
          (state-set! binder (bstate-live new-ver new-ty))
          (hash-set! rewritten expr (expression `(bang-op ,op ,old-ver ,new-ver ,old-ty ,new-ty (,val-arg)) source))
          (live-result (if (eq? op 'swap!) (list (resolve elem-var)) (list void-type)))])]
      [(take!)
       (unless (null? args)
         (raise-syntax-error 'pre-racket (format "take!: expected 1 argument(s), got ~a" (add1 (length args))) source))
       (unify! `(Box ,elem-var) old-ty source "take! argument 1" cur-gamma reachable?)
       (define resolved-elem (resolve elem-var))
       (when (not (unknown? resolved-elem))
         (check-stack-payload! 'take! resolved-elem source))
       (set! instances (cons (list expr 'take! source elem-var 'Stack reachable?) instances))
       (define new-ver (fresh-version binder source))
       (define new-ty `(EBox ,elem-var))
       (state-set! binder (bstate-live new-ver new-ty))
       (hash-set! rewritten expr (expression `(bang-op take! ,old-ver ,new-ver ,old-ty ,new-ty ()) source))
       (live-result (list (resolve elem-var)))]
      [(debox!)
       (unless (null? args)
         (raise-syntax-error 'pre-racket (format "debox!: expected 1 argument(s), got ~a" (add1 (length args))) source))
       (unify! `(EBox ,elem-var) old-ty source "debox! argument 1" cur-gamma reachable?)
       (set! instances (cons (list expr 'debox! source elem-var 'Debox reachable?) instances))
       (state-set! binder (bstate-consumed old-ver old-ty))
       (hash-set! rewritten expr (expression `(bang-op debox! ,old-ver #f ,old-ty #f ()) source))
       (live-result (list void-type))]
      [(drop-empty-vector!)
       (unless (null? args)
         (raise-syntax-error 'pre-racket (format "drop-empty-vector!: expected 1 argument(s), got ~a" (add1 (length args))) source))
       (define cap-lin (lin-var (fresh-nat-unknown! cur-gamma reachable?)))
       (match (walk-norm old-ty)
         [`(Slice ,p-got ,a-got ,f-got ,e-got)
          (unify-prov! (prov-root) p-got source
                       "drop-empty-vector! (cannot free a slice; only Root vectors can be freed)" reachable?)
          (unify! elem-var a-got source "drop-empty-vector! argument 1" cur-gamma reachable?)
          (unify-nat! (lin-const 0) f-got source
                      "drop-empty-vector! (vector must be empty, filled = 0)" cur-gamma reachable?)
          (unify-nat! cap-lin e-got source "drop-empty-vector! argument 1" cur-gamma reachable?)]
         [other
          (raise-syntax-error 'pre-racket
                              (format "drop-empty-vector! argument 1: expected (Vectorof ~s 0 ~s), got ~s"
                                      (type-datum (resolve elem-var)) (lin-expr->datum (resolve-nat cap-lin))
                                      (type-datum (resolve other)))
                              source)])
       (set! instances (cons (list expr 'drop-empty-vector! source elem-var 'VectorElem reachable?) instances))
       (set! vector-caps (cons (list expr 'drop-empty-vector! source elem-var cap-lin reachable?) vector-caps))
       (state-set! binder (bstate-consumed old-ver old-ty))
       (hash-set! rewritten expr (expression `(bang-op drop-empty-vector! ,old-ver #f ,old-ty #f ()) source))
       (live-result (list void-type))]
      [(vector-push! vector-swap! vector-set!)
       (unless (= (length args) 2)
         (raise-syntax-error 'pre-racket (format "~a: expected 3 argument(s), got ~a" op (add1 (length args))) source))
       (define idx-arg (car args))
       (define val-arg (cadr args))
       (define-values (p-actual f-actual e-actual e-next)
         (match (walk-norm old-ty)
           [`(Slice ,p-got ,a-got ,f-got ,e-got)
            (unify! elem-var a-got source (format "~a argument 1" op) cur-gamma reachable?)
            (define e-got* (resolve-nat e-got))
            (cond
              [(eq? op 'vector-push!)
               (when reachable?
                 (unless (eq? (refine-prove cur-gamma (pred-cmp '>= e-got* (lin-const 1))) 'proved)
                   (raise-syntax-error 'pre-racket
                                       (format "vector-push!: cannot prove remaining capacity (empty >= 1) for ~s"
                                               (type-datum (resolve old-ty)))
                                       source)))
               (define e-dec (lin-sub e-got* (lin-const 1)))
               (values (resolve-prov p-got) (resolve-nat f-got) e-got* e-dec)]
              [else
               (values (resolve-prov p-got) (resolve-nat f-got) e-got* e-got*)])]
           [other
            (raise-syntax-error 'pre-racket
                                (format "~a argument 1: expected a Vectorof or Slice, got ~s"
                                        op (type-datum (resolve other)))
                                source)]))
       (define resolved-elem (resolve elem-var))
       (when (not (unknown? resolved-elem))
         (check-vector-payload! op resolved-elem source))
       (define idx-want
         (if (eq? op 'vector-push!)
             `(Refine k (= ,(refine-self) ,(refine-idx f-actual)))
             `(Refine i (and (>= ,(refine-self) 0) (< ,(refine-self) ,(refine-idx f-actual))))))
       (define idx-type (infer-single idx-arg (format "~a argument 2" op) idx-want reachable?))
       (define gamma-after-idx (current-gamma gamma))
       (unless (eq? idx-type 'dead)
         (check-subtype! idx-want idx-type idx-arg gamma-after-idx reachable?
                         (expression-source idx-arg) (format "~a argument 2" op)))
       (define idx-dead? (dead-expr? idx-arg))
       (define val-live? (and reachable? (not idx-dead?)))
       (define val-context (format "~a argument 3" op))
       (define val-hint (and (not (unknown? (resolve elem-var))) (resolve elem-var)))
       (define val-got (infer-single val-arg val-context val-hint val-live?))
       (define gamma-after-val (current-gamma gamma))
       (unless (eq? val-got 'dead)
         (define re (resolve elem-var))
         (cond
           [(not (unknown? re))
            (check-subtype! re val-got val-arg gamma-after-val val-live? (expression-source val-arg) val-context)]
           [else
            (unify! elem-var val-got (expression-source val-arg) val-context gamma-after-val val-live?)]))
       (set! instances (cons (list expr op source elem-var 'VectorElem reachable?) instances))
       (when (eq? op 'vector-set!)
         (set! copy-checks (cons (list expr op elem-var source reachable?) copy-checks)))
       (cond
         [(or idx-dead? (dead-expr? val-arg))
          (hash-set! rewritten expr (expression `(bang-op ,op ,old-ver #f ,old-ty #f (,idx-arg ,val-arg)) source))
          (dead-result)]
         [else
          (define new-ver (fresh-version binder source))
          (define new-ty
            (if (eq? op 'vector-push!)
                `(Slice ,(resolve-prov p-actual) ,elem-var ,(lin-add (resolve-nat f-actual) (lin-const 1)) ,(resolve-nat e-next))
                `(Slice ,(resolve-prov p-actual) ,elem-var ,(resolve-nat f-actual) ,(resolve-nat e-actual))))
          (state-set! binder (bstate-live new-ver new-ty))
          (hash-set! rewritten expr (expression `(bang-op ,op ,old-ver ,new-ver ,old-ty ,new-ty (,idx-arg ,val-arg)) source))
          (live-result (if (eq? op 'vector-swap!) (list (resolve elem-var)) (list void-type)))])]
      [(vector-pop!)
       (unless (= (length args) 1)
         (raise-syntax-error 'pre-racket (format "vector-pop!: expected 2 argument(s), got ~a" (add1 (length args))) source))
       (define idx-arg (car args))
       (define-values (p-actual f-actual f-next e-actual)
         (match (walk-norm old-ty)
           [`(Slice ,p-got ,a-got ,f-got ,e-got)
            (unify! elem-var a-got source "vector-pop! argument 1" cur-gamma reachable?)
            (define f-got* (resolve-nat f-got))
            (when reachable?
              (unless (eq? (refine-prove cur-gamma (pred-cmp '>= f-got* (lin-const 1))) 'proved)
                (raise-syntax-error 'pre-racket
                                    (format "vector-pop!: cannot prove vector is non-empty (filled >= 1) for ~s"
                                            (type-datum (resolve old-ty)))
                                    source)))
            (define f-dec (lin-sub f-got* (lin-const 1)))
            (values (resolve-prov p-got) f-got* f-dec (resolve-nat e-got))]
           [other
            (raise-syntax-error 'pre-racket
                                (format "vector-pop! argument 1: expected a Vectorof or Slice, got ~s"
                                        (type-datum (resolve other)))
                                source)]))
       (define resolved-elem (resolve elem-var))
       (when (not (unknown? resolved-elem))
         (check-vector-payload! 'vector-pop! resolved-elem source))
       (define idx-want `(Refine k (= ,(refine-self) ,(refine-idx f-actual))))
       (define idx-type (infer-single idx-arg "vector-pop! argument 2" idx-want reachable?))
       (define gamma-after-idx (current-gamma gamma))
       (unless (eq? idx-type 'dead)
         (check-subtype! idx-want idx-type idx-arg gamma-after-idx reachable?
                         (expression-source idx-arg) "vector-pop! argument 2"))
       (set! instances (cons (list expr 'vector-pop! source elem-var 'VectorElem reachable?) instances))
       (cond
         [(dead-expr? idx-arg)
          (hash-set! rewritten expr (expression `(bang-op vector-pop! ,old-ver #f ,old-ty #f (,idx-arg)) source))
          (dead-result)]
         [else
          (define new-ver (fresh-version binder source))
          (define new-ty `(Slice ,(resolve-prov p-actual) ,elem-var ,(resolve-nat f-next) ,(lin-add (resolve-nat e-actual) (lin-const 1))))
          (state-set! binder (bstate-live new-ver new-ty))
          (hash-set! rewritten expr (expression `(bang-op vector-pop! ,old-ver ,new-ver ,old-ty ,new-ty (,idx-arg)) source))
          (live-result (list (resolve elem-var)))])]))

  (define-values (inputs outputs) (signature-parts (substitute-type arrow rigid-types)))
  (define env (for/hasheq ([param (in-list params)] [type (in-list inputs)])
                (values param type)))
  (set-box! state-cell
            (for/hasheq ([param (in-list params)] [type (in-list inputs)])
              (values param (bstate-live param type))))
  (define nat-gamma
    (for/fold ([g '()]) ([binding (in-list type-bindings)])
      (match-define `(,bname : ,kind) binding)
      (if (eq? kind 'Nat)
          (cons (pred-cmp '>= (lin-var (rigid bname 'Nat)) (lin-const 0)) g)
          g)))
  (define init-gamma (gamma-add-binders nat-gamma params inputs))
  (define body-res (infer body env outputs #t init-gamma))
  (unless (result-dead? body-res)
    (check-subtype-results! outputs (check-result-types body-res) body init-gamma #t (expression-source body) (format "~a return" name)))
  ;; Apply dead-path contextual layout fallbacks only to holes left unresolved by live constraints,
  ;; leaving any hole with conflicting dead-path hints unresolved so an explicit annotation is required.
  (define fallback-candidates (make-hasheq))
  (for ([fallback (in-list (reverse fallbacks))])
    (collect-fallback-candidates! fallback-candidates (car fallback) (cdr fallback)))
  (for ([(var candidate) (in-hash fallback-candidates)]
        #:unless (or (eq? candidate 'conflict) (occurs? var candidate)))
    (hash-set! links var candidate))
  ;; Check producers before expressions that consume or forward their results.
  (for ([expr (in-list (reverse expressions))])
    (define raw (hash-ref results expr))
    (unless (eq? raw 'dead)
      (define types (map resolve raw))
      (when (and (not (dead-expr? expr)) (ormap unresolved? types))
        (define message
          (match (expression-form expr)
            [(or `(call ebox ()) `(inst-call ebox ,_ ()))
             "ebox: cannot infer the element type and its static layout; use (ann (ebox) (EBox T))"]
            [(or `(call empty-vector ()) `(inst-call empty-vector ,_ ()))
             "empty-vector: cannot infer the element type and capacity; use (ann (empty-vector) (Empty-Vectorof A cap))"]
            [(or `(call ,name ,_) `(inst-call ,name ,_ ,_)) (format "~a: cannot infer the result type" name)]
            [_ "cannot infer the expression type"]))
        (raise-syntax-error 'pre-racket message (expression-source expr)))
      (hash-set! results expr types)))
  ;; Re-verify all reachable view exit types after full unification.
  (for ([exit (in-list (reverse view-exits))])
    (match-define (list view-expr body-types view-source view-reachable?) exit)
    (when (and view-reachable? (not (dead-expr? view-expr)))
      (for ([t (in-list body-types)])
        (define rt (resolve t))
        (when (contains-view? rt)
          (raise-syntax-error 'pre-racket
                              (format "view: result type cannot contain View, got ~s" (type-datum rt))
                              view-source)))))
  ;; Validate static capacity bounds on empty-vector and drop-empty-vector after unification,
  ;; and record the verified total byte size for lowering.
  (for ([vc (in-list (reverse vector-caps))])
    (match-define (list call-expr callee cap-source elem-var cap-expr cap-reachable?) vc)
    (when (and cap-reachable? (not (dead-expr? call-expr)))
      (define total-bytes (check-vector-cap! callee elem-var cap-expr cap-source))
      (hash-set! vector-sizes call-expr total-bytes)))
  ;; A variable can be inferred through a handle without ever appearing by value.
  ;; Check the original instantiations after unification has resolved their links.
  (for ([instance (in-list (reverse instances))])
    (match-define (list call-expr callee source variable kind inst-reachable?) instance)
    (cond
      [(eq? kind 'Nat)
       (define resolved-nat (resolve-nat (lin-var variable)))
       (when (and inst-reachable? (not (dead-expr? call-expr)))
         (when (nat-unresolved? resolved-nat)
           (raise-syntax-error 'pre-racket
                               (format "~a: cannot infer Nat index parameter; use inst-at or a type annotation" callee)
                               source))
         (define origin (hash-ref nat-origins variable #f))
         (define intro-gamma (and origin (car origin)))
         (unless (or (lin-syntactically-nonneg? resolved-nat)
                     (and intro-gamma
                          (eq? (refine-prove intro-gamma (pred-cmp '>= resolved-nat (lin-const 0))) 'proved)))
           (raise-syntax-error 'pre-racket
                               (format "~a: inferred Nat index ~s cannot be proved non-negative at its call site"
                                       callee (lin-expr->datum resolved-nat))
                               source)))]
      [(eq? kind 'Prov)
       (define resolved-prov (resolve-prov variable))
       (when (and inst-reachable? (not (dead-expr? call-expr)) (prov-unresolved? resolved-prov))
         (raise-syntax-error 'pre-racket
                             (format "~a: cannot infer Prov provenance parameter; use inst-at or a type annotation" callee)
                             source))]
      [else
       (define type (resolve variable))
       (unless (and (or (not inst-reachable?) (dead-expr? call-expr))
                    (unknown? type))
         (cond
           [(eq? kind 'VectorElem) (check-vector-payload! callee type source)]
           [(eq? kind 'Stack) (check-stack-payload! callee variable source)]
           [(eq? kind 'BoxRef) (check-box-ref-payload! type source)]
           [(eq? kind 'Peek) (check-peek-payload! type source)]
        ;; Allocation and release quantify over objects with a static layout.
        [(memq callee '(ebox debox debox!))
         (unless (type-layout type)
           (raise-syntax-error 'pre-racket (format "~a: expected an object with a static layout, got ~s"
                                            callee (type-datum type)) source))]
        [(eq? kind 'Copy) (check-copy! callee type source)]
           [else
            (unless (word-type? type)
              (raise-syntax-error 'pre-racket
                                  (format "~a: type parameter requires a Word, got ~s" callee (type-datum type))
                                  source))]))]))
  ;; Verify deferred set! writability checks after full unification.
  (for ([wc (in-list (reverse set-writability-checks))])
    (match-define (list set-expr binder old-ty set-source set-reachable?) wc)
    (when (and set-reachable? (not (dead-expr? set-expr)))
      (define rt (resolve old-ty))
      (unless (copyable-type? rt)
        (raise-syntax-error 'pre-racket
                            (format "cannot overwrite live non-Copy binding ~a via set!; only Copy or consumed bindings may be assigned"
                                    (binding-name binder))
                            set-source))))
  ;; Verify Copy-element requirement for box-set! and vector-set! after full unification.
  (for ([cc (in-list (reverse copy-checks))])
    (match-define (list call-expr op elem-var cc-source cc-reachable?) cc)
    (when (and cc-reachable? (not (dead-expr? call-expr)))
      (define rt (resolve elem-var))
      (unless (copyable-type? rt)
        (raise-syntax-error 'pre-racket
                            (format "~a: element type must be Copy, got ~s" op (type-datum rt))
                            cc-source))))
  (define (copy-expr-metadata! from to)
    (when (hash-has-key? results from)
      (hash-set! results to (hash-ref results from)))
    (when (hash-has-key? dead from)
      (hash-set! dead to #t))
    (when (hash-has-key? resolved-matches from)
      (hash-set! resolved-matches to (hash-ref resolved-matches from)))
    (when (hash-has-key? vector-sizes from)
      (hash-set! vector-sizes to (hash-ref vector-sizes from)))
    (when (hash-has-key? loop-param-types from)
      (hash-set! loop-param-types to (hash-ref loop-param-types from))))
  (define (apply-rewrites e [seen (seteq)])
    (define e* (and (not (set-member? seen e)) (hash-ref rewritten e #f)))
    (if e*
        (let ([res (apply-rewrites e* (set-add seen e))])
          (copy-expr-metadata! e res)
          res)
        (let ()
          (define (rw x) (apply-rewrites x seen))
          (match-define (expression form source) e)
          (define form*
            (match form
              [(or `(const ,_) `(bool ,_) `(var ,_)) form]
              [`(ann ,v ,t) `(ann ,(rw v) ,t)]
              [`(view ,pairs ,b) `(view ,pairs ,(rw b))]
              [`(set-version! ,nv ,vt ,r) `(set-version! ,nv ,(and vt (resolve vt)) ,(rw r))]
              [`(bang-op ,op ,ov ,nv ,ot ,nt ,as)
               `(bang-op ,op ,ov ,nv ,(resolve ot) ,(and nt (resolve nt)) ,(map rw as))]
              [`(with-locals ,decls ,inner)
               `(with-locals ,(for/list ([d (in-list decls)]) (cons (car d) (resolve (cdr d)))) ,(rw inner))]
              [`(branch-moves ,moves ,b)
               `(branch-moves ,moves ,(rw b))]
              [`(list->values ,a) `(list->values ,(rw a))]
              [`(variant ,k ,a) `(variant ,k ,(rw a))]
              [`(values ,as) `(values ,(map rw as))]
              [`(list ,as) `(list ,(map rw as))]
              [`(call ,c ,as) `(call ,c ,(map rw as))]
              [`(inst-call ,c ,is ,as) `(inst-call ,c ,is ,(map rw as))]
              [`(if ,t ,y ,n) `(if ,(rw t) ,(rw y) ,(rw n))]
              [`(named-let ,lb ,ns ,ps ,pts ,inits ,rt ,b)
               `(named-let ,lb ,ns ,ps ,pts ,(map rw inits) ,rt ,(rw b))]
              [`(loop-call ,lb ,as) `(loop-call ,lb ,(map rw as))]
              [`(let-values ,bs ,rb ,r ,b) `(let-values ,bs ,rb ,(rw r) ,(rw b))]
              [`(match ,s ,arms)
               (define resolved-arms (hash-ref resolved-matches e arms))
               (define arms*
                 (for/list ([arm (in-list resolved-arms)])
                   (struct-copy variant-arm arm [body (rw (variant-arm-body arm))])))
               (when (hash-has-key? resolved-matches e)
                 (hash-set! resolved-matches e arms*))
               `(match ,(rw s) ,arms*)]
              [_ form]))
          (if (equal? form form*)
              e
              (let ([new-e (expression form* source)])
                (copy-expr-metadata! e new-e)
                new-e)))))
  (define body* (apply-rewrites body))
  (for ([(k v) (in-hash loop-param-types)])
    (hash-set! loop-param-types k (map resolve v)))
  (values inputs (struct-copy definition def [body body*]) loop-param-types version-owners))

(define (check-linearity def inputs results resolved-matches loop-param-types version-owners)
  (define (dead? state) (eq? state 'dead))
  (define linear-binders (mutable-seteq))
  (define (owner-of v) (hash-ref version-owners v v))

  (define (available-add available binders types)
    (for/fold ([available available])
              ([binder (in-list binders)] [type (in-list types)] #:unless (unrestricted-type? type))
      (set-add! linear-binders binder)
      (set-add available binder)))

  (define (show-bindings binders)
    (define names (sort (map binding-name (set->list binders)) symbol<?))
    (if (null? names) "(none)" (string-join (map symbol->string names) ", ")))

  (define (check-exit available binders)
    (define binder-set (for/seteq ([b (in-list binders)]) b))
    (for ([v (in-set available)] #:when (set-member? binder-set (owner-of v)))
      (raise-syntax-error 'pre-racket
                          (format "unused linear binding: ~a" (binding-name v))
                          (binding-source v))))

  (define (merge-arms states error-message)
    (for/fold ([expected 'dead]) ([entry (in-list states)])
      (match-define (cons state arm-source) entry)
      (cond
        [(dead? state) expected]
        [(dead? expected) state]
        [(set=? expected state) expected]
        [else (raise-syntax-error 'pre-racket error-message arm-source)])))

  (define (use expr state)
    (if (dead? state)
        'dead
        (let ()
          (match-define (expression form source) expr)
          (match form
            [(or `(const ,_) `(bool ,_)) state]
            [`(var ,binder)
             (cond
               [(unrestricted-type? (car (hash-ref results expr))) state]
               [(set-member? state binder) (set-remove state binder)]
               [else
                (raise-syntax-error 'pre-racket
                                    (format "linear binding already consumed: ~a" (binding-name binder))
                                    source)])]
            [`(ann ,value ,_) (use value state)]
            [`(set-version! ,new-ver ,val-ty ,rhs)
             (define after-rhs (use rhs state))
             (cond
               [(dead? after-rhs) 'dead]
               [new-ver (available-add after-rhs (list new-ver) (list val-ty))]
               [else after-rhs])]
            [`(bang-op ,_op ,old-ver ,new-ver ,old-ty ,new-ty ,args)
             (define after-acquire
               (cond
                 [(unrestricted-type? old-ty) state]
                 [(set-member? state old-ver) (set-remove state old-ver)]
                 [else
                  (raise-syntax-error 'pre-racket
                                      (format "linear binding already consumed: ~a" (binding-name old-ver))
                                      source)]))
             (define after-args
               (for/fold ([st after-acquire]) ([arg (in-list args)])
                 (use arg st)))
             (cond
               [(dead? after-args) 'dead]
               [new-ver (available-add after-args (list new-ver) (list new-ty))]
               [else after-args])]
            [`(with-locals ,_decls ,inner)
             (use inner state)]
            [`(branch-moves ,moves ,body)
             (define after-body (use body state))
             (if (dead? after-body)
                 'dead
                 (for/fold ([st after-body]) ([mv (in-list moves)])
                   (match-define (cons v-join v-src) mv)
                   (if (set-member? st v-src)
                       (begin
                         (set-add! linear-binders v-join)
                         (set-add (set-remove st v-src) v-join))
                       st)))]
            [`(view ,frozen-pairs ,body)
             (define-values (inner-state frozen-linear)
               (for/fold ([st state] [fl (seteq)]) ([pair (in-list frozen-pairs)])
                 (match-define (cons _inner outer) pair)
                 (cond
                   [(not (set-member? linear-binders outer))
                    (values st fl)]
                   [(set-member? st outer)
                    (values (set-remove st outer) (set-add fl outer))]
                   [else
                    (raise-syntax-error 'pre-racket
                                        (format "linear binding already consumed: ~a" (binding-name outer))
                                        (binding-source outer))])))
             (define after-body (use body inner-state))
             (if (dead? after-body)
                 'dead
                 (set-union after-body frozen-linear))]
            [(or `(list->values ,arg) `(variant ,_ ,arg)) (use arg state)]
            [(or `(call ,_ ,args) `(inst-call ,_ ,_ ,args) `(values ,args) `(list ,args))
             (for/fold ([state state]) ([arg (in-list args)])
               (use arg state))]
            [`(if ,test ,yes ,no)
             (define after-test (use test state))
             (cond
               [(dead? after-test) 'dead]
               [else
                (define after-yes (use yes after-test))
                (define after-no (use no after-test))
                (cond
                  [(dead? after-yes) after-no]
                  [(dead? after-no) after-yes]
                  [(set=? after-yes after-no) after-yes]
                  [else
                   (raise-syntax-error
                    'pre-racket
                    (format "if branches consume different linear bindings; then only: ~a; else only: ~a"
                            (show-bindings (set-subtract after-no after-yes))
                            (show-bindings (set-subtract after-yes after-no)))
                    source)])])]
            [`(match ,scrutinee ,arms)
             (define after-scrutinee (use scrutinee state))
             (define resolved-arms (hash-ref resolved-matches expr arms))
             (cond
               [(dead? after-scrutinee) 'dead]
               [(null? resolved-arms) 'dead]
               [else
                (define scrutinee-types (hash-ref results scrutinee))
                (define arm-states
                  (for/list ([arm (in-list resolved-arms)])
                    (match-define (variant-arm tag binders body arm-source) arm)
                    (define field-types
                      (if (eq? tag 'else)
                          scrutinee-types
                          (match scrutinee-types
                            [`((⊕ ,sum-arms ...))
                             (list (list-ref sum-arms tag))]
                            [(list (? exact-nonnegative-integer?)) '((List))]
                            [ts ts])))
                    (define (flatten-pattern-leaves pats types)
                      (append*
                       (for/list ([pat (in-list pats)] [type (in-list types)])
                         (match pat
                           [(? binding?) (list (cons pat type))]
                           [(struct-pattern _ sub-pats _)
                            (define-values (viewing? inner)
                              (match type
                                [`(View ,inner) (values #t inner)]
                                [_ (values #f type)]))
                            (define raw-sub-types (nominal-instantiated-fields (car inner) (cdr inner)))
                            (define sub-types (if viewing? (map view-project raw-sub-types) raw-sub-types))
                            (flatten-pattern-leaves sub-pats sub-types)]))))
                    (define leaf-pairs (flatten-pattern-leaves binders field-types))
                    (define leaf-binders (map car leaf-pairs))
                    (define leaf-types (map cdr leaf-pairs))
                    (define after-body (use body (available-add after-scrutinee leaf-binders leaf-types)))
                    (unless (dead? after-body)
                      (check-exit after-body leaf-binders))
                    (cons after-body arm-source)))
                (merge-arms arm-states "match/values-at branches consume different outer linear bindings")])]
            [`(named-let ,_lb ,_nat-names ,params ,raw-param-types ,inits ,_ret-type ,body)
             (define after-inits
               (for/fold ([st state]) ([init (in-list inits)])
                 (use init st)))
             (cond
               [(dead? after-inits) 'dead]
               [else
                (define ptypes (hash-ref loop-param-types expr raw-param-types))
                (define loop-linear (available-add (seteq) params ptypes))
                (define after-body (use body loop-linear))
                (cond
                  [(dead? after-body) 'dead]
                  [else
                   (unless (set-empty? after-body)
                     (raise-syntax-error 'pre-racket
                                         (format "unused linear binding in named-let body: ~a"
                                                 (show-bindings after-body))
                                         source))
                   after-inits])])]
            [`(loop-call ,_lb ,args)
             (define after-args
               (for/fold ([st state]) ([arg (in-list args)])
                 (use arg st)))
             (unless (or (dead? after-args) (set-empty? after-args))
               (raise-syntax-error 'pre-racket
                                   (format "unused linear binding before loop back-edge: ~a"
                                           (show-bindings after-args))
                                   source))
             'dead]
            [`(let-values ,binders ,rest-binder ,rhs ,body)
             (define after-rhs (use rhs state))
             (cond
               [(dead? after-rhs) 'dead]
               [else
                (define rhs-types (hash-ref results rhs))
                (define k (length binders))
                (define all-binders (if rest-binder (append binders (list rest-binder)) binders))
                (define all-types
                  (if rest-binder
                      (append (take rhs-types k) (list `(List ,@(drop rhs-types k))))
                      rhs-types))
                (define after-body
                  (use body (available-add after-rhs all-binders all-types)))
                (cond
                  [(dead? after-body) 'dead]
                  [else
                   (check-exit after-body all-binders)
                   after-body])])]))))

  (match-define (definition _ fixed-params rest-param _ body _) def)
  (define params (if rest-param (append fixed-params (list rest-param)) fixed-params))
  (define final-state (use body (available-add (seteq) params inputs)))
  (unless (dead? final-state)
    (check-exit final-state params)
    (unless (set-empty? final-state)
      (define leaked (car (set->list final-state)))
      (raise-syntax-error 'pre-racket
                          (format "unused linear binding: ~a" (binding-name leaked))
                          (binding-source leaked)))))
