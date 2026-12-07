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

(define fixed-slot-primitives '(put take swap))

(define primitive-types
  (let ([bin-i32  (normalize-scheme #'(→ i32 i32 i32))]
        [cmp-i32  (normalize-scheme #'(→ i32 i32 Boolean))])
    (hasheq 'ebox   (normalize-scheme #'(∀ (t) (→ (EBox t))))
            'debox  (normalize-scheme #'(∀ (t) (→ (EBox t) 1)))
            'put    (normalize-scheme #'(∀ (t) (→ (EBox t) t (Box t))))
            'take   (normalize-scheme #'(∀ (t) (→ (Box t) (⊗ (EBox t) t))))
            'swap   (normalize-scheme #'(∀ (t) (→ (Box t) t (⊗ (Box t) t))))
            'peek   (normalize-scheme #'(∀ ([t : Copy]) (→ (Box t) (⊗ (Box t) t))))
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
                                                 (⊗ (Slice p t f (+ e 1)) t))))
            'vector-swap (normalize-scheme #'(∀ ([t : Word] [f : Nat] [e : Nat] [p : Prov])
                                               (→ (Slice p t f e)
                                                  (Refine [i : i32] (and (>= i 0) (< i f)))
                                                  t
                                                  (⊗ (Slice p t f e) t))))
            'vector-ref (normalize-scheme #'(∀ ([t : Word] [f : Nat] [e : Nat] [p : Prov])
                                              (→ (View (Slice p t f e))
                                                 (Refine [i : i32] (and (>= i 0) (< i f)))
                                                 (View t))))
            'vector-split-at (normalize-scheme #'(∀ ([m : Nat] [p : Prov] [t : Word] [f : Nat] [e : Nat])
                                                   (→ (Slice p t f e)
                                                      (Refine [k : i32] (= k m))
                                                      (⊗ (Slice p t f e) (Slice p t f e)))))
            'vector-append (normalize-scheme #'(∀ ([p : Prov] [t : Word] [f1 : Nat] [e1 : Nat] [f2 : Nat] [e2 : Nat])
                                                 (→ (Slice p t f1 e1)
                                                    (Slice p t f2 e2)
                                                    (Slice p t (+ f1 f2) (+ e1 e2)))))
            'void   (normalize-scheme #'(→ Void))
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
  (define results (make-hasheq))
  (define dead (make-hasheq))
  (define resolved-matches (make-hasheq))
  (define vector-sizes (make-hasheq))
  (for ([def (in-list definitions)])
    (define inputs (check-types def schemes operations results dead resolved-matches vector-sizes))
    (check-linearity def inputs results resolved-matches))
  (checked-module definitions operations results dead resolved-matches vector-sizes)))

(define (check-types def schemes operations results dead resolved-matches vector-sizes)
  (match-define (definition name params scheme body _) def)
  (define-values (type-bindings arrow) (scheme-parts scheme))
  (define rigid-types (for/hasheq ([binding (in-list type-bindings)])
                        (match-define `(,bname : ,kind) binding)
                        (values bname
                                (cond
                                  [(eq? kind 'Nat) (lin-var (rigid bname 'Nat))]
                                  [(eq? kind 'Prov) (rigid bname 'Prov)]
                                  [else (rigid bname kind)]))))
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
        [`(⊗ ,parts ...) (for/fold ([acc g]) ([p (in-list parts)]) (loop p acc))]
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

  (define (validate-refine-type! type env source)
    (let loop ([t type])
      (match t
        [`(Refine ,_ ,pred)
         (for ([b (in-list (refine-pred-bindings pred))])
           (when (set-member? (current-frozen) b)
             (raise-syntax-error 'pre-racket
                                 (format "cannot access frozen binding inside view: ~a" (binding-name b))
                                 source))
           (define bt (resolve (hash-ref env b)))
           (unless (or (eq? bt 'i32) (refine-type? bt))
             (raise-syntax-error 'pre-racket
                                 (format "Refine predicate variable ~a must have type i32 or Refine, got ~s"
                                         (binding-name b) (type-datum bt))
                                 source)))]
        [`(,_ ,elems ...) (for-each loop elems)]
        [_ (void)])))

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

  (define (check-subtype! want got expr gamma reachable? source context)
    (define w (walk-norm want))
    (define g (walk-norm got))
    (cond
      [(and (eq? w 'i32) (refine-type? g))
       (void)]
      [(and (refine-type? w) (or (eq? g 'i32) (refine-type? g)))
       (when (and reachable? (not (and expr (dead-expr? expr))))
         (match-define `(Refine ,_ ,pred) w)
         (define val (and expr (hash-ref expr-vals expr #f)))
         (define self-lin (or val (lin-var (gensym 'val))))
         (define gamma*
           (match g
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
                                source)]))]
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
       (substitute-nat-expr (normalize-nat-arg type-stx tbindings) rigid-types)]
      [(eq? kind 'Prov)
       (substitute-prov (normalize-prov-arg type-stx tbindings) rigid-types)]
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
       (substitute-type raw-type rigid-types)]))

  (define (call-signature expr name source reachable? gamma [insts '()])
    (when (and (eq? (current-pre-racket-tier) 'kernel) (memq name '(void not)))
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
           (set! instances (cons (list expr name source nu 'Nat reachable?) instances))
           (hash-set subs param-name (lin-var nu))]
          [(eq? kind 'Prov)
           (define pu (fresh-prov-unknown! reachable?))
           (set! instances (cons (list expr name source pu 'Prov reachable?) instances))
           (hash-set subs param-name pu)]
          [else
           (define variable (fresh-unknown!))
           (set! instances (cons (list expr name source variable kind reachable?) instances))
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
                          (format "~a: requires a Word, 1, ⊗, or ⊕ payload, got ~s; use a generated structure operation for aggregates"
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

  (define (infer-match-variant expr scrutinee scrutinee-types arms env source expected reachable? [tagged? #t] [gamma '()])
    (define form-name (if tagged? "match/values-at" "match/values"))
    (define (bind-pattern pat type env gamma)
      (match pat
        [(? binding?) (values (hash-set env pat type) (gamma-add-binder gamma pat type))]
        [(struct-pattern ctor sub-pats pat-source)
         (define op (hash-ref operations ctor #f))
         (unless (and op (eq? (nominal-operation-action op) 'pack))
           (raise-syntax-error 'pre-racket
                               (format "match/values-at pattern ~a is not a declared struct constructor" ctor)
                               pat-source))
         (define-values (bindings arrow) (scheme-parts (nominal-operation-scheme op)))
         (define subs
           (for/hasheq ([binding (in-list bindings)])
             (match-define `(,param-name : ,kind) binding)
             (define var (fresh-unknown!))
             (set! instances (cons (list expr ctor pat-source var kind reachable?) instances))
             (values param-name var)))
         (define-values (field-types outs) (signature-parts (substitute-type arrow subs)))
         (define expected-type (car outs))
         (define resolved-type (resolve type))
         (define-values (viewing? target-type)
           (match resolved-type
             [`(View ,inner) (values #t inner)]
             [_ (values #f type)]))
         (unify! expected-type target-type pat-source (format "match/values-at pattern ~a" ctor))
         (unless (= (length sub-pats) (length field-types))
           (raise-syntax-error 'pre-racket
                               (format "struct pattern ~a requires ~a field(s), got ~a"
                                       ctor (length field-types) (length sub-pats))
                               pat-source))
         (for/fold ([env env] [g gamma]) ([sp (in-list sub-pats)] [ft (in-list field-types)])
           (bind-pattern sp (if viewing? (view-project (resolve ft)) ft) env g))]))
    (cond
      [(or (eq? scrutinee-types 'dead) (dead-expr? scrutinee))
       (hash-set! dead expr #t)
       (hash-set! resolved-matches expr '())
       'dead]
      [(and (= (length scrutinee-types) 1) (unknown? (resolve (car scrutinee-types))))
       (raise-syntax-error 'pre-racket
                           (format "~a: cannot infer scrutinee type; add a type annotation" form-name)
                           source)]
      [(and (= (length scrutinee-types) 1) (eq? (resolve (car scrutinee-types)) '0))
       (unless (null? arms)
         (raise-syntax-error 'pre-racket (format "~a on 0 requires 0 branches" form-name) source))
       (hash-set! dead expr #t)
       (hash-set! resolved-matches expr '())
       'dead]
      [(and (= (length scrutinee-types) 1)
            (let ([t (resolve (car scrutinee-types))])
              (and (exact-nonnegative-integer? t) (>= t 2) t)))
       => (λ (count)
            (define resolved-arms
              (cond
                [tagged?
                 (define seen (mutable-seteqv))
                 (for ([arm (in-list arms)])
                   (match-define (variant-arm tag binders _ arm-source) arm)
                   (unless (< tag count)
                     (raise-syntax-error 'pre-racket
                                         (format "match/values-at tag ~a out of range for ~a-arm sum ~s"
                                                 tag count count)
                                         arm-source))
                   (when (set-member? seen tag)
                     (raise-syntax-error 'pre-racket (format "duplicate match/values-at tag: ~a" tag) arm-source))
                   (set-add! seen tag)
                   (unless (null? binders)
                     (raise-syntax-error 'pre-racket
                                         (format "match/values-at tag ~a requires 0 field binding(s), got ~a"
                                                 tag (length binders))
                                         arm-source)))
                 (unless (= (set-count seen) count)
                   (define missing
                     (for/list ([tag (in-range (min count 10))] #:unless (set-member? seen tag))
                       (number->string tag)))
                   (define suffix (if (> (- count (set-count seen)) (length missing)) ", ..." ""))
                   (raise-syntax-error 'pre-racket
                                       (format "non-exhaustive match/values-at; missing tag(s): ~a~a"
                                               (string-join missing ", ") suffix)
                                       source))
                 arms]
                [else
                 (unless (= (length arms) count)
                   (raise-syntax-error 'pre-racket
                                       (format "non-exhaustive match/values: ~a-arm sum ~s requires ~a branch(es), got ~a"
                                               count count count (length arms))
                                       source))
                 (for/list ([arm (in-list arms)] [tag (in-naturals)])
                   (match-define (variant-arm _ binders _ arm-source) arm)
                   (unless (null? binders)
                     (raise-syntax-error 'pre-racket
                                         (format "match/values tag ~a requires 0 field binding(s), got ~a"
                                                 tag (length binders))
                                         arm-source))
                   (struct-copy variant-arm arm [tag tag]))]))
            (hash-set! resolved-matches expr resolved-arms)
            (define merged
              (for/fold ([branch-expected #f]) ([arm (in-list resolved-arms)])
                (define arm-body (variant-arm-body arm))
                (define target (combine-expected expected (widen-sibling-hint branch-expected)))
                (define actual (infer arm-body env target reachable? gamma))
                (define actual-live
                  (if (dead-expr? arm-body)
                      'dead
                      (coerce-expected-results! expected actual arm-body gamma reachable?
                                                (variant-arm-source arm) (format "~a branch result" form-name))))
                (merge-branch-types branch-expected actual-live (variant-arm-source arm)
                                    (format "~a branch result" form-name))))
            (when (or (not merged) (eq? merged 'dead))
              (hash-set! dead expr #t))
            (or merged 'dead))]
      [(and (= (length scrutinee-types) 1)
            (match (resolve (car scrutinee-types)) [`(⊕ ,sum-arms ...) sum-arms] [_ #f]))
       => (λ (sum-arms)
            (define sum-type (resolve (car scrutinee-types)))
            (define count (length sum-arms))
            (define inhabited-tags
              (for/list ([arm-type (in-list sum-arms)]
                         [tag (in-naturals)]
                         #:unless (uninhabited-type? arm-type))
                tag))
            (define inhabited-count (length inhabited-tags))
            (define-values (resolved-arms inputs)
              (cond
                [tagged?
                 (define seen (mutable-seteq))
                 (define arm-inputs
                   (for/list ([arm (in-list arms)])
                     (match-define (variant-arm tag binders _ arm-source) arm)
                     (unless (< tag count)
                       (raise-syntax-error 'pre-racket
                                           (format "match/values-at tag ~a out of range for ~a-arm sum ~s"
                                                   tag count (type-datum sum-type))
                                           arm-source))
                     (when (set-member? seen tag)
                       (raise-syntax-error 'pre-racket (format "duplicate match/values-at tag: ~a" tag) arm-source))
                     (set-add! seen tag)
                     (define types (unpack-channel-type (list-ref sum-arms tag)))
                     (unless (= (length types) (length binders))
                       (raise-syntax-error 'pre-racket
                                           (format "match/values-at tag ~a requires ~a field binding(s), got ~a"
                                                   tag (length types) (length binders))
                                           arm-source))
                     types))
                 (define missing
                   (for/list ([tag (in-list inhabited-tags)] #:unless (set-member? seen tag))
                     (number->string tag)))
                 (unless (null? missing)
                   (raise-syntax-error 'pre-racket
                                       (format "non-exhaustive match/values-at; missing tag(s): ~a"
                                               (string-join missing ", "))
                                       source))
                 (values arms arm-inputs)]
                [else
                 (define arm-count (length arms))
                 (define assigned-tags
                   (cond
                     [(= arm-count inhabited-count) inhabited-tags]
                     [(and (< inhabited-count count) (= arm-count count)) (range count)]
                     [(< inhabited-count count)
                      (raise-syntax-error 'pre-racket
                                          (format "match/values on ~a-arm sum ~s requires ~a inhabited branch(es) (or all ~a), got ~a"
                                                  count (type-datum sum-type) inhabited-count count arm-count)
                                          source)]
                     [else
                      (raise-syntax-error 'pre-racket
                                          (format "non-exhaustive match/values: ~a-arm sum ~s requires ~a branch(es), got ~a"
                                                  count (type-datum sum-type) count arm-count)
                                          source)]))
                 (define resolved
                   (for/list ([arm (in-list arms)] [tag (in-list assigned-tags)])
                     (struct-copy variant-arm arm [tag tag])))
                 (define arm-inputs
                   (for/list ([arm (in-list resolved)])
                     (match-define (variant-arm tag binders _ arm-source) arm)
                     (define types (unpack-channel-type (list-ref sum-arms tag)))
                     (unless (= (length types) (length binders))
                       (raise-syntax-error 'pre-racket
                                           (format "match/values-at tag ~a requires ~a field binding(s), got ~a"
                                                   tag (length types) (length binders))
                                           arm-source))
                     types))
                 (values resolved arm-inputs)]))
            (hash-set! resolved-matches expr resolved-arms)
            (define merged
              (for/fold ([branch-expected #f]) ([arm (in-list resolved-arms)] [types (in-list inputs)])
                (define-values (branch-env branch-gamma)
                  (for/fold ([env env] [g gamma]) ([pat (in-list (variant-arm-binders arm))] [type (in-list types)])
                    (bind-pattern pat type env g)))
                (define arm-body (variant-arm-body arm))
                (define target (combine-expected expected (widen-sibling-hint branch-expected)))
                (define actual (infer arm-body branch-env target reachable? branch-gamma))
                (define actual-live
                  (if (dead-expr? arm-body)
                      'dead
                      (coerce-expected-results! expected actual arm-body branch-gamma reachable?
                                                (variant-arm-source arm) (format "~a branch result" form-name))))
                (merge-branch-types branch-expected actual-live (variant-arm-source arm)
                                    (format "~a branch result" form-name))))
            (when (or (not merged) (eq? merged 'dead))
              (hash-set! dead expr #t))
            (or merged 'dead))]
      [else
       (define resolved-types (map resolve scrutinee-types))
       (when (null? arms)
         (define got
           (match resolved-types
             ['() '1]
             [(list t) (type-datum t)]
             [ts `(⊗ ,@(map type-datum ts))]))
         (raise-syntax-error 'pre-racket
                             (format "~a with 0 branches requires a scrutinee of type 0, got ~s" form-name got)
                             source))
       (unless (= (length arms) 1)
         (raise-syntax-error 'pre-racket
                             (format "~a on non-sum type requires exactly 1 branch, got ~a" form-name (length arms))
                             source))
       (match-define (variant-arm tag binders arm-body arm-source) (car arms))
       (when tagged?
         (unless (zero? tag)
           (raise-syntax-error 'pre-racket
                               (format "match/values-at tag ~a out of range for 1-arm type" tag)
                               arm-source)))
       (unless (= (length binders) (length resolved-types))
         (raise-syntax-error 'pre-racket
                             (format "match/values-at tag 0 requires ~a field binding(s), got ~a"
                                     (length resolved-types) (length binders))
                             arm-source))
       (define resolved-arm (if tagged? (car arms) (struct-copy variant-arm (car arms) [tag 0])))
       (hash-set! resolved-matches expr (list resolved-arm))
       (define-values (branch-env branch-gamma)
         (for/fold ([env env] [g gamma]) ([pat (in-list binders)] [type (in-list resolved-types)])
           (bind-pattern pat type env g)))
       (define res (infer arm-body branch-env expected reachable? branch-gamma))
       (cond
         [(dead-expr? arm-body)
          (hash-set! dead expr #t)
          'dead]
         [else
          (coerce-expected-results! expected res arm-body branch-gamma reachable?
                                    arm-source (format "~a branch result" form-name))])]))

  (define (split-at-expr? e)
    (match (expression-form e)
      [`(ann ,inner ,_) (split-at-expr? inner)]
      [(or `(call vector-split-at ,_) `(inst-call vector-split-at ,_ ,_)) #t]
      [_ #f]))

  (define (infer expr env [expected #f] [reachable? #t] [gamma '()])
    (match-define (expression form source) expr)
    (define (infer-single arg context [want #f] [arg-reachable? reachable?] [arg-gamma gamma])
      (match (infer arg env (and want (list want)) arg-reachable? arg-gamma)
        ['dead 'dead]
        [(list type) type]
        [types (raise-syntax-error 'pre-racket
                                   (format "~a: expected 1 value, got ~a" context (length types))
                                   (expression-source arg))]))
    (define types
      (match form
        [`(const ,n)
         (hash-set! expr-vals expr (lin-const (s32-decode n)))
         '(i32)]
        [`(bool ,b)
         (hash-set! bool-facts expr b)
         '(Boolean)]
        [`(var ,binder)
         (when (set-member? (current-frozen) binder)
           (raise-syntax-error 'pre-racket
                               (format "cannot access frozen binding inside view: ~a" (binding-name binder))
                               source))
         (define bt (hash-ref env binder))
         (define rbt (walk-norm bt))
         (when (or (eq? rbt 'i32) (refine-type? rbt))
           (hash-set! expr-vals expr (lin-var binder)))
         (define bf (hash-ref binder-bool-facts binder 'none))
         (unless (eq? bf 'none)
           (hash-set! bool-facts expr bf))
         (list bt)]
        [`(call box-ref ,args)
         (infer-box-ref expr args env source expected reachable? '() gamma)]
        [`(inst-call box-ref ,insts ,args)
         (infer-box-ref expr args env source expected reachable? insts gamma)]
        [`(call ,name ,args)
         #:when (memq name '(empty-vector drop-empty-vector vector-push vector-pop vector-swap vector-ref vector-split-at vector-append))
         (infer-vector-op expr name args env source expected reachable? '() gamma)]
        [`(inst-call ,name ,insts ,args)
         #:when (memq name '(empty-vector drop-empty-vector vector-push vector-pop vector-swap vector-ref vector-split-at vector-append))
         (infer-vector-op expr name args env source expected reachable? insts gamma)]
        [`(call ,name ,args) #:when (memq name '(put take swap peek))
         (infer-heap-op expr name args env source expected reachable? '() gamma)]
        [`(inst-call ,name ,insts ,args) #:when (memq name '(put take swap peek))
         (infer-heap-op expr name args env source expected reachable? insts gamma)]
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
            (define got (infer-single arg context #f reachable?))
            (cond
              [(or (eq? got 'dead) (dead-expr? arg))
               (hash-set! dead expr #t)
               'dead]
              [else
               (define resolved-got (resolve got))
               (match resolved-got
                 [`(View ,inner)
                  (unify! (car inputs) inner (expression-source arg) context)
                  (map (λ (o) (view-project (resolve o))) outputs)]
                 [_
                  (unify! (car inputs) got (expression-source arg) context)
                  outputs])])]
           [else
            (define call-hints (collect-hints expected outputs))
            (define any-dead?
              (for/fold ([dead? #f]) ([arg (in-list args)] [want (in-list inputs)] [index (in-naturals 1)])
                (define context (format "~a argument ~a" name index))
                (define arg-live? (and reachable? (not dead?)))
                (define got (infer-single arg context (apply-hints want call-hints) arg-live? gamma))
                (unless (eq? got 'dead)
                  (check-subtype! want got arg gamma arg-live? (expression-source arg) context))
                (or dead? (dead-expr? arg))))
            (cond
              [any-dead?
               (hash-set! dead expr #t)
               'dead]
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
               outputs])])]
        [`(values ,args)
         (define wants (if (and (list? expected) (= (length expected) (length args)))
                           expected
                           (make-list (length args) #f)))
         (define-values (got-rev any-dead?)
           (for/fold ([acc '()] [dead? #f]) ([arg (in-list args)] [want (in-list wants)])
             (define comp-live? (and reachable? (not dead?)))
             (define got (infer-single arg "values component" want comp-live? gamma))
             (define final-got
               (if (and want (not (eq? got 'dead))
                        (refine-type? (walk-norm want))
                        (or (refine-type? (walk-norm got)) (eq? (walk-norm got) 'i32)))
                   (begin
                     (check-subtype! want got arg gamma comp-live? (expression-source arg) "values component")
                     want)
                   got))
             (values (cons final-got acc) (or dead? (dead-expr? arg)))))
         (define got-list (reverse got-rev))
         (when any-dead?
           (hash-set! dead expr #t))
         (if (or any-dead? (memq 'dead got-list)) 'dead got-list)]
        [`(values-at ,tag ,args)
         (cond
           [(not expected)
            (raise-syntax-error 'pre-racket
                                (format "values-at ~a: cannot infer sum type; use (ann (values-at ~a ...) (⊕ ...))"
                                        tag tag)
                                source)]
           [(and (= (length expected) 1) (unknown? (resolve (car expected))))
            (raise-syntax-error 'pre-racket
                                (format "values-at ~a: cannot infer sum type; use (ann (values-at ~a ...) (⊕ ...))"
                                        tag tag)
                                source)]
           [(and (= (length expected) 1) (eq? (resolve (car expected)) '0))
            (raise-syntax-error 'pre-racket "cannot construct a value of uninhabited type 0" source)]
           [(and (= (length expected) 1)
                 (let ([t (resolve (car expected))])
                   (and (exact-nonnegative-integer? t) (>= t 2) t)))
            => (λ (n)
                 (unless (< tag n)
                   (raise-syntax-error 'pre-racket
                                       (format "values-at tag ~a out of range for ~a-arm sum ~s"
                                               tag n n)
                                       source))
                 (unless (null? args)
                   (raise-syntax-error 'pre-racket
                                       (format "values-at ~a: expected 0 payload value(s), got ~a"
                                               tag (length args))
                                       source))
                 (list n))]
           [(and (= (length expected) 1)
                 (match (resolve (car expected)) [`(⊕ ,arms ...) arms] [_ #f]))
            => (λ (arms)
                 (define target (resolve (car expected)))
                 (unless (< tag (length arms))
                   (raise-syntax-error 'pre-racket
                                       (format "values-at tag ~a out of range for ~a-arm sum ~s"
                                               tag (length arms) (type-datum target))
                                       source))
                 (define arm-types (unpack-channel-type (list-ref arms tag)))
                 (unless (= (length args) (length arm-types))
                   (raise-syntax-error 'pre-racket
                                       (format "values-at ~a: expected ~a payload value(s), got ~a"
                                               tag (length arm-types) (length args))
                                       source))
                 (define any-dead?
                   (for/fold ([dead? #f]) ([arg (in-list args)] [want (in-list arm-types)] [index (in-naturals 1)])
                     (define context (format "values-at ~a payload ~a" tag index))
                     (define arg-live? (and reachable? (not dead?)))
                     (define got (infer-single arg context want arg-live? gamma))
                     (unless (eq? got 'dead)
                       (check-subtype! want got arg gamma arg-live? (expression-source arg) context))
                     (or dead? (dead-expr? arg))))
                 (cond
                   [any-dead?
                    (hash-set! dead expr #t)
                    'dead]
                   [else (list target)]))]
           [else
            (define target-types (map resolve expected))
            (unless (zero? tag)
              (define target-datum
                (match target-types
                  ['() '1]
                  [(list t) (type-datum t)]
                  [ts `(⊗ ,@(map type-datum ts))]))
              (raise-syntax-error 'pre-racket
                                  (format "values-at tag ~a out of range for 1-arm type ~s"
                                          tag target-datum)
                                  source))
            (unless (= (length args) (length target-types))
              (raise-syntax-error 'pre-racket
                                  (format "values-at 0: expected ~a payload value(s), got ~a"
                                          (length target-types) (length args))
                                  source))
            (define-values (got-rev any-dead?)
              (for/fold ([acc '()] [dead? #f]) ([arg (in-list args)] [want (in-list target-types)] [index (in-naturals 1)])
                (define context (format "values-at 0 payload ~a" index))
                (define arg-live? (and reachable? (not dead?)))
                (define got (infer-single arg context want arg-live? gamma))
                (define final-got
                  (cond
                    [(eq? got 'dead) 'dead]
                    [else
                     (check-subtype! want got arg gamma arg-live? (expression-source arg) context)
                     (if (and (refine-type? (walk-norm want))
                              (or (refine-type? (walk-norm got)) (eq? (walk-norm got) 'i32)))
                         want
                         got)]))
                (values (cons final-got acc) (or dead? (dead-expr? arg)))))
            (cond
              [any-dead?
               (hash-set! dead expr #t)
               'dead]
              [else (reverse got-rev)])])]
        [`(ann ,value ,type)
         (define annotated (substitute-type type rigid-types))
         (validate-refine-type! annotated env source)
         (define want-types (unpack-channel-type annotated))
         (define got-types (infer value env want-types reachable? gamma))
         (unless (or (eq? got-types 'dead) (dead-expr? value))
           (check-subtype-results! want-types got-types value gamma reachable? source "ann"))
         (when (dead-expr? value)
           (hash-set! dead expr #t))
         (define val-lin (hash-ref expr-vals value #f))
         (when val-lin (hash-set! expr-vals expr val-lin))
         (define val-bf (hash-ref bool-facts value 'none))
         (unless (eq? val-bf 'none) (hash-set! bool-facts expr val-bf))
         want-types]
        [`(view ,frozen-pairs ,body)
         (define-values (body-env next-frozen)
           (for/fold ([e env] [f (current-frozen)]) ([pair (in-list frozen-pairs)])
             (match-define (cons inner outer) pair)
             (when (set-member? f outer)
               (raise-syntax-error 'pre-racket
                                   (format "cannot access frozen binding inside view: ~a" (binding-name outer))
                                   (binding-source outer)))
             (define outer-ty (resolve (hash-ref env outer)))
             (values (hash-set (hash-remove e outer) inner (view-project outer-ty))
                     (set-add f outer))))
         (define body-types
           (parameterize ([current-frozen next-frozen])
             (infer body body-env expected reachable? gamma)))
         (cond
           [(or (eq? body-types 'dead) (dead-expr? body))
            (hash-set! dead expr #t)
            'dead]
           [else
            (set! view-exits (cons (list expr body-types source reachable?) view-exits))
            (for ([t (in-list body-types)])
              (define rt (resolve t))
              (when (contains-view? rt)
                (raise-syntax-error 'pre-racket
                                    (format "view: result type cannot contain View, got ~s" (type-datum rt))
                                    source)))
            body-types])]
        [`(if ,test ,yes ,no)
         (define cond-type (infer-single test "if condition" 'Boolean reachable? gamma))
         (unless (eq? cond-type 'dead)
           (unify! 'Boolean cond-type (expression-source test) "if condition"))
         (define branch-reachable? (and reachable? (not (dead-expr? test))))
         (define test-fact (hash-ref bool-facts test 'none))
         (define has-test-fact? (not (eq? test-fact 'none)))
         (define yes-gamma (if has-test-fact? (cons test-fact gamma) gamma))
         (define no-gamma (if has-test-fact? (cons (pred-not test-fact) gamma) gamma))
         (define yes-types (infer yes env expected branch-reachable? yes-gamma))
         (define yes-live
           (if (dead-expr? yes)
               'dead
               (coerce-expected-results! expected yes-types yes yes-gamma branch-reachable?
                                         (expression-source yes) "if branch result")))
         (define no-hint (combine-expected expected (widen-sibling-hint yes-live)))
         (define no-types (infer no env no-hint branch-reachable? no-gamma))
         (define no-live
           (if (dead-expr? no)
               'dead
               (coerce-expected-results! expected no-types no no-gamma branch-reachable?
                                         (expression-source no) "if branch result")))
         (cond
           [(dead-expr? test)
            (hash-set! dead expr #t)
            'dead]
           [else
            (when (and (dead-expr? yes) (dead-expr? no))
              (hash-set! dead expr #t))
            (define merged (merge-branch-types yes-live no-live source "if branch result"))
            (when (and (list? merged) (= (length merged) 1) (eq? (walk-norm (car merged)) 'Boolean) has-test-fact?)
              (define py (hash-ref bool-facts yes 'none))
              (define pn (hash-ref bool-facts no 'none))
              (when (and (not (eq? py 'none)) (not (eq? pn 'none)))
                (hash-set! bool-facts expr
                           (pred-or (pred-and test-fact py)
                                    (pred-and (pred-not test-fact) pn)))))
            merged])]
        [`(match/values-at ,scrutinee ,arms)
         (define scrutinee-types (infer scrutinee env #f reachable? gamma))
         (infer-match-variant expr scrutinee scrutinee-types arms env source expected reachable? #t gamma)]
        [`(match/values ,scrutinee ,arms)
         (define split-rhs? (and (= (length arms) 1) (split-at-expr? scrutinee)))
         (define entry-seq var-seq)
         (define kappa (and split-rhs? (split-id 'split)))
         (define scrutinee-types
           (parameterize ([current-split-kappa kappa])
             (infer scrutinee env #f reachable? gamma)))
         (define res (infer-match-variant expr scrutinee scrutinee-types arms env source expected reachable? #f gamma))
         (when kappa
           (check-no-split-escape! kappa entry-seq res expected source))
         res]
        [`(let-values ,bindings ,rhs ,body)
         (define split-rhs? (split-at-expr? rhs))
         (define entry-seq var-seq)
         (define kappa (and split-rhs? (split-id 'split)))
         (define rhs-values
           (parameterize ([current-split-kappa kappa])
             (infer rhs env #f reachable? gamma)))
         (cond
           [(or (eq? rhs-values 'dead) (dead-expr? rhs))
            (hash-set! dead expr #t)
            (define dead-env
              (if (and (list? rhs-values) (= (length bindings) (length rhs-values)))
                  (for/fold ([env env]) ([binder (in-list bindings)] [type (in-list rhs-values)])
                    (hash-set env binder type))
                  (for/fold ([env env]) ([binder (in-list bindings)])
                    (hash-set env binder (fresh-unknown!)))))
            (infer body dead-env expected #f gamma)
            'dead]
           [else
            (unless (= (length bindings) (length rhs-values))
              (raise-syntax-error 'pre-racket
                                  (format "let-values pattern: expected ~a value(s), got ~a"
                                          (length bindings) (length rhs-values))
                                  source))
            (define body-env
              (for/fold ([env env]) ([binder (in-list bindings)] [type (in-list rhs-values)])
                (hash-set env binder type)))
            (define body-gamma0 (gamma-add-binders gamma bindings rhs-values))
            (define body-gamma
              (if (= (length bindings) 1)
                  (let ([b (car bindings)]
                        [rv (hash-ref expr-vals rhs #f)]
                        [bf (hash-ref bool-facts rhs 'none)])
                    (unless (eq? bf 'none) (hash-set! binder-bool-facts b bf))
                    (if rv
                        (cons (pred-eq (lin-var b) rv) body-gamma0)
                        body-gamma0))
                  body-gamma0))
            (define body-types (infer body body-env expected reachable? body-gamma))
            (cond
              [(dead-expr? body)
               (when kappa
                 (check-no-split-escape! kappa entry-seq 'dead expected source))
               (hash-set! dead expr #t)
               'dead]
              [else
               (define coerced
                 (coerce-expected-results! expected body-types body body-gamma reachable?
                                           (expression-source body) "let-values body"))
               (when kappa
                 (check-no-split-escape! kappa entry-seq coerced expected source))
               (define bval (hash-ref expr-vals body #f))
               (when bval (hash-set! expr-vals expr bval))
               (define bbf (hash-ref bool-facts body 'none))
               (unless (eq? bbf 'none) (hash-set! bool-facts expr bbf))
               coerced])])]))
    (when (eq? types 'dead)
      (hash-set! dead expr #t))
    (hash-set! results expr (if (and (eq? types 'dead) expected) expected types))
    (when reachable?
      (set! expressions (cons expr expressions)))
    types)

  (define (infer-box-ref expr args env source expected reachable? [insts '()] [gamma '()])
    (define (infer-single arg context [want #f] [arg-reachable? reachable?])
      (match (infer arg env (and want (list want)) arg-reachable? gamma)
        ['dead 'dead]
        [(list type) type]
        [types (raise-syntax-error 'pre-racket
                                   (format "~a: expected 1 value, got ~a" context (length types))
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
       (unpack-channel-type (view-project resolved-elem))]))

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
        (match (infer arg env (and want (list want)) arg-reachable? gamma)
          ['dead 'dead]
          [(list type) type]
          [types (raise-syntax-error 'pre-racket
                                     (format "~a: expected 1 value, got ~a" context (length types))
                                     (expression-source arg))])))
    (define (channel-from-list ts)
      (match ts
        ['() '1]
        [(list single) single]
        [_ `(⊗ ,@ts)]))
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
           '())]
      [(vector-push vector-swap)
       (when (< (length args) 2)
         (raise-syntax-error 'pre-racket (format "~a: expected at least 2 arguments, got ~a" name (length args)) source))
       (define f-param (nat-param-or-fresh 'f))
       (define e-param (nat-param-or-fresh 'e))
       (define p-param (prov-param-or-fresh 'p))
       (define expected-elem
         (match expected
           [(cons `(Slice ,_ ,t ,_ ,_) _) (resolve t)]
           [_ #f]))
       (define handle-arg (car args))
       (define idx-arg (cadr args))
       (define payload-args (cddr args))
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
       (define any-dead?
         (cond
           [(not (unknown? resolved-elem))
            (define want-payloads (unpack-channel-type resolved-elem))
            (unless (= (length payload-args) (length want-payloads))
              (raise-syntax-error 'pre-racket
                                  (format "~a: expected ~a argument(s), got ~a"
                                          name (+ 2 (length want-payloads)) (length args))
                                  source))
            (define expected-payloads
              (and expected-elem (not (unknown? expected-elem)) (stack-type? expected-elem)
                   (unpack-channel-type expected-elem)))
            (define hint-payloads (combine-expected want-payloads expected-payloads))
            (for/fold ([d idx-dead?]) ([arg (in-list payload-args)]
                                       [want (in-list want-payloads)]
                                       [hint (in-list hint-payloads)]
                                       [index (in-naturals 3)])
              (define context (format "~a argument ~a" name index))
              (define arg-live? (and reachable? (not d)))
              (define got (infer-single arg context hint arg-live?))
              (unless (eq? got 'dead)
                (check-subtype! want got arg gamma arg-live? (expression-source arg) context))
              (or d (dead-expr? arg)))]
           [else
            (define-values (got-rev dead?)
              (for/fold ([acc '()] [d idx-dead?]) ([arg (in-list payload-args)] [index (in-naturals 3)])
                (define context (format "~a argument ~a" name index))
                (define arg-live? (and reachable? (not d)))
                (define got (infer-single arg context #f arg-live?))
                (values (cons got acc) (or d (dead-expr? arg)))))
            (unless (memq 'dead got-rev)
              (define inferred (channel-from-list (reverse got-rev)))
              (unify! elem-var inferred
                      (if (pair? payload-args) (expression-source (car payload-args)) source)
                      (format "~a argument 3" name)))
            dead?]))
       (record-vec-elem!)
       (cond
         [any-dead?
          (hash-set! dead expr #t)
          'dead]
         [(eq? name 'vector-push)
          (list `(Slice ,(resolve-prov p-actual) ,elem-var ,(lin-add (resolve-nat f-actual) (lin-const 1)) ,(resolve-nat e-next)))]
         [else
          (cons `(Slice ,(resolve-prov p-actual) ,elem-var ,(resolve-nat f-actual) ,(resolve-nat e-actual))
                (unpack-channel-type (resolve elem-var)))])]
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
          (cons `(Slice ,(resolve-prov p-actual) ,elem-var ,(resolve-nat f-next) ,(lin-add (resolve-nat e-actual) (lin-const 1)))
                (unpack-channel-type (resolve elem-var)))])]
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
          (unpack-channel-type (view-project (resolve elem-var)))])]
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
      (match (infer arg env (and want (list want)) arg-reachable? gamma)
        ['dead 'dead]
        [(list type) type]
        [types (raise-syntax-error 'pre-racket
                                   (format "~a: expected 1 value, got ~a" context (length types))
                                   (expression-source arg))]))
    (define (channel-from-list ts)
      (match ts
        ['() '1]
        [(list single) single]
        [_ `(⊗ ,@ts)]))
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
       (when (null? args)
         (raise-syntax-error 'pre-racket (format "~a: expected at least 1 argument, got 0" name) source))
       (define expected-elem
         (match expected
           [(cons `(Box ,t) _) (resolve t)]
           [_ #f]))
       (define handle-arg (car args))
       (define handle-hint (and expected-elem `(,handle-ctor ,expected-elem)))
       (define handle-type (infer-single handle-arg (format "~a argument 1" name) handle-hint reachable?))
       (define handle-dead? (dead-expr? handle-arg))
       (unless (eq? handle-type 'dead)
         (unify! `(,handle-ctor ,elem-var) handle-type (expression-source handle-arg)
                 (format "~a argument 1" name)))
       (define resolved-elem (resolve elem-var))
       (when (and (not handle-dead?) (not (unknown? resolved-elem)))
         (check-stack-payload! name resolved-elem source))
       (define payload-args (cdr args))
       (define any-dead?
         (cond
           [(not (unknown? resolved-elem))
            (define want-payloads (unpack-channel-type resolved-elem))
            (unless (= (length payload-args) (length want-payloads))
              (raise-syntax-error 'pre-racket
                                  (format "~a: expected ~a argument(s), got ~a"
                                          name (add1 (length want-payloads)) (length args))
                                  source))
            (define expected-payloads
              (and expected-elem (not (unknown? expected-elem)) (stack-type? expected-elem)
                   (unpack-channel-type expected-elem)))
            (define hint-payloads (combine-expected want-payloads expected-payloads))
            (for/fold ([d handle-dead?]) ([arg (in-list payload-args)]
                                          [want (in-list want-payloads)]
                                          [hint (in-list hint-payloads)]
                                          [index (in-naturals 2)])
              (define context (format "~a argument ~a" name index))
              (define arg-live? (and reachable? (not d)))
              (define got (infer-single arg context hint arg-live?))
              (unless (eq? got 'dead)
                (check-subtype! want got arg gamma arg-live? (expression-source arg) context))
              (or d (dead-expr? arg)))]
           [else
            (define hint-payloads
              (if (and expected-elem (not (unknown? expected-elem)) (stack-type? expected-elem))
                  (let ([ps (unpack-channel-type expected-elem)])
                    (if (= (length ps) (length payload-args))
                        ps
                        (make-list (length payload-args) #f)))
                  (make-list (length payload-args) #f)))
            (define-values (got-rev live-rev dead?)
              (for/fold ([acc '()] [lacc '()] [d handle-dead?])
                        ([arg (in-list payload-args)]
                         [hint (in-list hint-payloads)]
                         [index (in-naturals 2)])
                (define context (format "~a argument ~a" name index))
                (define arg-live? (and reachable? (not d)))
                (define got (infer-single arg context hint arg-live?))
                (values (cons got acc) (cons arg-live? lacc) (or d (dead-expr? arg)))))
            (unless (memq 'dead got-rev)
              (define got-list (reverse got-rev))
              (define live-list (reverse live-rev))
              (define selected-list
                (if (and (eq? name 'put) (not handle-dead?)
                         (= (length got-list) (length hint-payloads)))
                    (for/list ([arg (in-list payload-args)]
                               [got (in-list got-list)]
                               [arg-live? (in-list live-list)]
                               [hint (in-list hint-payloads)]
                               [index (in-naturals 2)])
                      (define hw (and hint (walk-norm hint)))
                      (define gw (walk-norm got))
                      (if (and hw
                               (or (refine-type? hw) (eq? hw 'i32))
                               (or (refine-type? gw) (eq? gw 'i32)))
                          (begin
                            (check-subtype! hint got arg gamma arg-live?
                                            (expression-source arg) (format "~a argument ~a" name index))
                            hint)
                          got))
                    got-list))
              (define inferred (channel-from-list selected-list))
              (unify! elem-var inferred
                      (if (pair? payload-args) (expression-source (car payload-args)) source)
                      (format "~a argument 2" name)))
            dead?]))
       (when (and any-dead? (not handle-dead?)
                  expected-elem (not (unknown? expected-elem)) (stack-type? expected-elem))
         (set! fallbacks (cons (cons elem-var expected-elem) fallbacks)))
       (record-heap-instance! 'Stack)
       (cond
         [any-dead?
          (hash-set! dead expr #t)
          'dead]
         [(eq? name 'put)
          (list `(Box ,elem-var))]
         [else
          (cons `(Box ,elem-var) (unpack-channel-type (resolve elem-var)))])]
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
          (cons out-handle (unpack-channel-type resolved-elem))])]))

  (define-values (inputs outputs) (signature-parts (substitute-type arrow rigid-types)))
  (define env (for/hasheq ([param (in-list params)] [type (in-list inputs)])
                (values param type)))
  (define nat-gamma
    (for/fold ([g '()]) ([binding (in-list type-bindings)])
      (match-define `(,bname : ,kind) binding)
      (if (eq? kind 'Nat)
          (cons (pred-cmp '>= (lin-var (rigid bname 'Nat)) (lin-const 0)) g)
          g)))
  (define init-gamma (gamma-add-binders nat-gamma params inputs))
  (define body-types (infer body env outputs #t init-gamma))
  (unless (dead-expr? body)
    (check-subtype-results! outputs body-types body init-gamma #t (expression-source body) (format "~a return" name)))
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
        [(memq callee '(ebox debox))
         (unless (type-layout type)
           (raise-syntax-error 'pre-racket (format "~a: expected an object with a static layout, got ~s"
                                            callee (type-datum type)) source))]
        [(eq? kind 'Copy) (check-copy! callee type source)]
           [else
            (unless (word-type? type)
              (raise-syntax-error 'pre-racket
                                  (format "~a: type parameter requires a Word, got ~s" callee (type-datum type))
                                  source))]))]))
  inputs)

(define (check-linearity def inputs results resolved-matches)
  (define (dead? state) (eq? state 'dead))
  (define linear-binders (mutable-seteq))

  (define (available-add available binders types)
    (for/fold ([available available])
              ([binder (in-list binders)] [type (in-list types)] #:unless (unrestricted-type? type))
      (set-add! linear-binders binder)
      (set-add available binder)))

  (define (show-bindings binders)
    (define names (sort (map binding-name (set->list binders)) symbol<?))
    (if (null? names) "(none)" (string-join (map symbol->string names) ", ")))

  (define (check-exit available binders)
    (for ([binder (in-list binders)] #:when (set-member? available binder))
      (raise-syntax-error 'pre-racket
                          (format "unused linear binding: ~a" (binding-name binder))
                          (binding-source binder))))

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
            [(or `(call ,_ ,args) `(inst-call ,_ ,_ ,args) `(values ,args) `(values-at ,_ ,args))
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
            [(or `(match/values-at ,scrutinee ,arms) `(match/values ,scrutinee ,arms))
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
                      (match scrutinee-types
                        [`((⊕ ,sum-arms ...)) (unpack-channel-type (list-ref sum-arms tag))]
                        [(list (? exact-nonnegative-integer?)) '()]
                        [ts ts]))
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
            [`(let-values ,binders ,rhs ,body)
             (define after-rhs (use rhs state))
             (cond
               [(dead? after-rhs) 'dead]
               [else
                (define after-body
                  (use body (available-add after-rhs binders (hash-ref results rhs))))
                (cond
                  [(dead? after-body) 'dead]
                  [else
                   (check-exit after-body binders)
                   after-body])])]))))

  (match-define (definition _ params _ body _) def)
  (define final-state (use body (available-add (seteq) params inputs)))
  (unless (dead? final-state)
    (check-exit final-state params)))
