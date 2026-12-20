#lang racket/base

(require racket/list
         racket/match
         racket/set
         racket/string
         "../ast.rkt"
         "../refine.rkt"
         "phase1-proof.rkt"
         "../types.rkt"
         "context.rkt")

(provide check-no-split-escape!
         unify-prov!
         validate-refine-type!
         lin-syntactically-nonneg?
         find-solvable-nat-unknown
         unify-nat!
         unify!
         unify-results!
         refine-has-unresolved-nat?
         prove-refine-subtype!
         discharge-deferred-refines!
         check-subtype!
         check-subtype-results!
         type-has-vector?
         coerce-expected-results!
         collect-hints
         apply-hints
         widen-sibling-hint
         combine-expected
         collect-fallback-candidates!
         merge-branch-types
         join-scalar-types
         join-branch-states!)

;; Deep anti-escape check when exiting a scoped vector-split-at let-values/match-values:
;; neither the scope result, expected types, nor any outer unification variable may contain kappa.
(define (check-no-split-escape! ctx kappa entry-seq result-types expected-types source)
  (define links (check-ctx-links ctx))
  (define prov-links (check-ctx-prov-links ctx))
  (define var-seqs (check-ctx-var-seqs ctx))
  (when (list? result-types)
    (for ([t (in-list result-types)])
      (define rt (resolve ctx t))
      (when (type-contains-split-id? rt kappa)
        (raise-syntax-error 'pre-racket
                            (format "vector-split-at: slice provenance cannot escape its split scope (found in ~s)"
                                    (type-datum rt))
                            source))))
  (when (list? expected-types)
    (for ([t (in-list expected-types)])
      (define rt (resolve ctx t))
      (when (type-contains-split-id? rt kappa)
        (raise-syntax-error 'pre-racket
                            (format "vector-split-at: slice provenance cannot escape its split scope (found in ~s)"
                                    (type-datum rt))
                            source))))
  (for ([u (in-hash-keys links)])
    (when (<= (hash-ref var-seqs u 0) entry-seq)
      (define rt (resolve ctx u))
      (when (type-contains-split-id? rt kappa)
        (raise-syntax-error 'pre-racket
                            (format "vector-split-at: slice provenance cannot escape into outer type variable (~s)"
                                    (type-datum rt))
                            source))))
  (for ([p (in-hash-keys prov-links)])
    (when (<= (hash-ref var-seqs p 0) entry-seq)
      (define rp (resolve-prov ctx p))
      (when (prov-contains-split-id? rp kappa)
        (raise-syntax-error 'pre-racket
                            (format "vector-split-at: slice provenance cannot escape into outer provenance variable (~s)"
                                    (prov->datum rp))
                            source)))))

(define (unify-prov! ctx left right source context [reachable? #t])
  (define prov-links (check-ctx-prov-links ctx))
  (define prov-origins (check-ctx-prov-origins ctx))
  (define var-seqs (check-ctx-var-seqs ctx))
  (define l (resolve-prov ctx left))
  (define r (resolve-prov ctx right))
  (define (bind-prov! u target)
    (when (prov-occurs? ctx u target)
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
     (unify-prov! ctx p1 p2 source context reachable?)]
    [((prov-right id1 p1) (prov-right id2 p2))
     #:when (eq? id1 id2)
     (unify-prov! ctx p1 p2 source context reachable?)]
    [(_ _)
     (unless (not reachable?)
       (raise-syntax-error 'pre-racket
                           (format "~a: slice provenance mismatch: expected ~s, got ~s"
                                   context (prov->datum l) (prov->datum r))
                           source))]))

(define (validate-refine-type! ctx type env source)
  (define frozen ((check-ctx-current-frozen ctx)))
  (define version-owners (check-ctx-version-owners ctx))
  (let loop ([t type])
    (match t
      [`(Refine ,base ,v ,pred)
       (define sorts (make-hasheq))
       (define (record! key sort)
         (define old (hash-ref sorts key sort))
         (unless (eq? old sort)
           (raise-syntax-error 'pre-racket "Refine predicate: inconsistent sorts for one lexical observation" source))
         (hash-set! sorts key sort))
       (let uses ([p pred])
         (match p
           [`(truth ,(refine-var _ key)) (record! key 'Boolean)]
           [(refine-var _ key) (record! key 'i32)]
           [(cons a d) (uses a) (uses d)]
           [_ (void)]))
       (define subs
         (for/hasheq ([b (in-list (refine-pred-bindings pred))])
           (define needed (hash-ref sorts b))
           (when (set-member? frozen b)
             (raise-syntax-error 'pre-racket
                                 (format "cannot access frozen binding inside view: ~a" (binding-name b))
                                 source))
           (define-values (ver raw-bt)
             (match (state-ref ctx b)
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
                        (when (set-member? frozen owner)
                          (raise-syntax-error 'pre-racket
                                              (format "cannot access frozen binding inside view: ~a"
                                                      (binding-name owner))
                                              source))
                        (values b needed))]
                  [else (values b (hash-ref env b))])]))
           (define bt (resolve ctx raw-bt))
           (unless (eq? (refine-mother bt) needed)
             (raise-syntax-error 'pre-racket
                                 (format "Refine predicate variable ~a must have type ~a or Refine, got ~s"
                                         (binding-name b) needed (type-datum bt))
                                 source))
           (values b ver)))
       `(Refine ,base ,v ,(subst-refine-pred-bindings pred subs))]
      [`(,ctor ,elems ...) `(,ctor ,@(map loop elems))]
      [_ t])))

(define (lin-syntactically-nonneg? e)
  (and (>= (lin-expr-const e) 0)
       (for/and ([k (in-hash-values (lin-expr-terms e))])
         (>= k 0))))

;; Prefer solving the most recently introduced (innermost) nat-unknown so outer
;; inference variables are never silently linked to inner branch-local unknowns.
(define (find-solvable-nat-unknown ctx diff)
  (define nat-origins (check-ctx-nat-origins ctx))
  (for/fold ([best #f] [best-seq -1] #:result best) ([(v k) (in-hash (lin-expr-terms diff))])
    (if (and (nat-unknown? v) (or (= k 1) (= k -1)))
        (let* ([origin (hash-ref nat-origins v #f)]
               [seq (if origin (caddr origin) 0)])
          (if (> seq best-seq)
              (values (cons v k) seq)
              (values best best-seq)))
        (values best best-seq))))

(define (unify-nat! ctx left right source context [gamma #f] [reachable? #t])
  (define nat-links (check-ctx-nat-links ctx))
  (define nat-origins (check-ctx-nat-origins ctx))
  (define l (resolve-nat ctx left))
  (define r (resolve-nat ctx right))
  (define diff (lin-sub l r))
  (cond
    [(equal? diff (lin-const 0)) (void)]
    [(not reachable?)
     ;; An unreachable branch's constraints are vacuous and must never mutate
     ;; outer live nat-unknowns. Only bind a nat-unknown introduced inside an
     ;; unreachable branch itself.
     (match (find-solvable-nat-unknown ctx diff)
       [(cons u k)
        (define origin (hash-ref nat-origins u #f))
        (define intro-reachable? (if origin (cadr origin) #t))
        (unless intro-reachable?
          (define rest (lin-expr (lin-expr-const diff) (hash-remove (lin-expr-terms diff) u)))
          (define rhs (if (= k 1) (lin-neg rest) rest))
          (unless (nat-occurs? ctx u rhs)
            (hash-set! nat-links u rhs)))]
       [#f (void)])]
    [(find-solvable-nat-unknown ctx diff)
     => (λ (vk)
          (match-define (cons u k) vk)
          (define rest (lin-expr (lin-expr-const diff) (hash-remove (lin-expr-terms diff) u)))
          (define rhs (if (= k 1) (lin-neg rest) rest))
          (define origin (hash-ref nat-origins u #f))
          (define intro-gamma (if origin (car origin) gamma))
          (define intro-reachable? (if origin (cadr origin) reachable?))
          (cond
            [(nat-occurs? ctx u rhs)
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

(define (unify! ctx expected actual source context [gamma #f] [reachable? #t])
  (define links (check-ctx-links ctx))
  (define (bind! variable type)
    (when (occurs? ctx variable type)
      (raise-syntax-error 'pre-racket
                          (format "~a: infinite type (occurs check failed in ~s)"
                                  context (type-datum (resolve ctx type)))
                          source))
    (hash-set! links variable type))
  (let unify ([left (walk-norm ctx expected)] [right (walk-norm ctx actual)])
    (match* (left right)
      [(_ _) #:when (or (eq? left right) (and (exact-integer? left) (equal? left right))) (void)]
      [((? refine-type?) (? refine-type?)) #:when (refine-alpha-equal? left right) (void)]
      [(`(Slice ,p1 ,a1 ,f1 ,e1) `(Slice ,p2 ,a2 ,f2 ,e2))
       (unify-prov! ctx p1 p2 source context reachable?)
       (unify (walk-norm ctx a1) (walk-norm ctx a2))
       (unify-nat! ctx f1 f2 source context gamma reachable?)
       (unify-nat! ctx e1 e2 source context gamma reachable?)]
      [((? unknown? variable) _) (bind! variable right)]
      [(_ (? unknown? variable)) (bind! variable left)]
      [(`(,constructor ,left-elements ...) `(,other ,right-elements ...))
       #:when (and (eq? constructor other) (= (length left-elements) (length right-elements)))
       (for ([left (in-list left-elements)] [right (in-list right-elements)])
         (unify (walk-norm ctx left) (walk-norm ctx right)))]
      [(_ _)
       (raise-syntax-error
        'pre-racket
        (format "~a: expected ~s, got ~s"
                context (type-datum (resolve ctx expected)) (type-datum (resolve ctx actual)))
        source)])))

(define (unify-results! ctx expected actual source context)
  (unless (or (eq? expected 'dead) (eq? actual 'dead))
    (unless (= (length expected) (length actual))
      (raise-syntax-error 'pre-racket
                          (format "~a: expected ~a value(s), got ~a"
                                  context (length expected) (length actual))
                          source))
    (for ([want (in-list expected)] [got (in-list actual)])
      (unify! ctx want got source context))))

(define (refine-has-unresolved-nat? ctx type [target-nats #f])
  (match (walk-norm ctx type)
    [`(Refine i32 ,_ ,pred)
     (let loop ([p pred])
       (match p
         [(refine-idx idx-expr)
          (define resolved (resolve-nat ctx idx-expr))
          (if target-nats
              (for/or ([v (in-hash-keys (lin-expr-terms resolved))])
                (and (nat-unknown? v) (set-member? target-nats v)))
              (nat-unresolved? ctx resolved))]
         [(cons a d) (or (loop a) (loop d))]
         [_ #f]))]
    [_ #f]))

(define (prove-refine-subtype! ctx want g val gamma source context)
  (define base (refine-mother (walk-norm ctx want)))
  (define self
    (case base
      [(i32) (or val (lin-var (gensym 'word)))]
      [(Boolean) (if (boolean-observation? val)
                     (boolean-observation-proposition val)
                     (fresh-Boolean-proposition))]))
  (define gamma*
    (if (refine-type? (walk-norm ctx g))
        (cons (value-refinement-fact ctx g self) gamma)
        gamma))
  (define goal (value-refinement-fact ctx want self))
  (define verdict (refine-prove gamma* goal))
  ;; A model of an opaque Boolean observation is not necessarily a
  ;; concrete runtime counterexample. Keep known false distinct from
  ;; unproved, as in scoped Boolean clauses.
  (case (if (and (eq? base 'Boolean) (eq? verdict 'refuted)
                 (not (eq? goal #f)))
            'unknown
            verdict)
    [(proved) (void)]
    [(refuted)
     (raise-syntax-error 'pre-racket
                         (format "~a: refinement failed (refuted) for ~s"
                                 context (type-datum (resolve ctx want)))
                         source)]
    [(unknown)
     (raise-syntax-error 'pre-racket
                         (format "~a: refinement failed (unknown) for ~s"
                                 context (type-datum (resolve ctx want)))
                         source)]))

(define (discharge-deferred-refines! ctx deferred-box [edge-live? #t])
  (for ([obl (in-list (reverse (unbox deferred-box)))])
    (match-define (list want g val gamma source context) obl)
    (when (or edge-live? (not (refine-has-unresolved-nat? ctx want)))
      (prove-refine-subtype! ctx want g val gamma source context))))

(define (check-subtype! ctx want got expr gamma reachable? source context #:scalar-snapshot [snapshot #f])
  (define w (walk-norm ctx want))
  (define g (walk-norm ctx got))
  (define base (refine-mother w))
  (cond
    [(and (not (refine-type? w)) (refine-type? g) (eq? base (refine-mother g)))
     (void)]
    [(and (refine-type? w) (eq? base (refine-mother g)))
     (when (and reachable? (not (and expr (dead-expr? ctx expr))))
       (define value
         (case base
           [(i32) (or (and (lin-expr? snapshot) snapshot)
                      (and expr (hash-ref (check-ctx-expr-vals ctx) expr #f)))]
           [(Boolean) (or (and (boolean-observation? snapshot) snapshot)
                          (and expr (hash-has-key? (check-ctx-bool-facts ctx) expr)
                               (boolean-observation (hash-ref (check-ctx-bool-facts ctx) expr))))]))
       (define deferred ((check-ctx-current-deferred-refines ctx)))
       (if (and deferred (refine-has-unresolved-nat? ctx w (car deferred)))
           (set-box! (cdr deferred) (cons (list want g value gamma source context) (unbox (cdr deferred))))
           (prove-refine-subtype! ctx want g value gamma source context)))]
    [else (unify! ctx want got source context gamma reachable?)]))

(define (check-subtype-results! ctx expected actual expr gamma reachable? source context
                                #:scalar-snapshots [snapshots #f])
  (unless (or (eq? expected 'dead) (eq? actual 'dead))
    (unless (= (length expected) (length actual))
      (raise-syntax-error 'pre-racket
                          (format "~a: expected ~a value(s), got ~a"
                                  context (length expected) (length actual))
                          source))
    (define single-expr (and (= (length expected) 1) expr))
    (for ([want (in-list expected)] [got (in-list actual)]
          [snapshot (in-list (or snapshots (make-list (length actual) #f)))])
      (check-subtype! ctx want got single-expr gamma reachable? source context
                      #:scalar-snapshot snapshot))))

;; Discharge Refine/i32 subtyping against an expected type inside the local gamma
;; (e.g. at branch or let-values exits) before leaving that gamma's scope.
(define (type-has-vector? ctx type)
  (match (walk-norm ctx type)
    [`(Slice ,_ ,_ ,_ ,_) #t]
    [(? refine-type?) #f]
    [`(,_ ,elems ...) (ormap (λ (el) (type-has-vector? ctx el)) elems)]
    [_ #f]))

(define (coerce-expected-results! ctx expected actual expr gamma reachable? source context)
  (if (and (list? expected) (list? actual) (= (length expected) (length actual)))
      (let ([single-expr (and (= (length expected) 1) expr)])
        (for/list ([want (in-list expected)] [got (in-list actual)])
          (define w (walk-norm ctx want))
          (define g (walk-norm ctx got))
          (cond
            [(and (refine-type? w)
                  (eq? (refine-mother w) (refine-mother g)))
             (check-subtype! ctx want got single-expr gamma reachable? source context)
             want]
            [(and (type-has-vector? ctx w) (type-has-vector? ctx g))
             (check-subtype! ctx want got single-expr gamma reachable? source context)
             want]
            [else got])))
      actual))

(define (collect-hints ctx expected actual)
  (define hints (make-hasheq))
  (when (and (list? expected) (list? actual) (= (length expected) (length actual)))
    (let loop-list ([es expected] [as actual])
      (for ([e (in-list es)] [a (in-list as)])
        (let loop ([left (walk-norm ctx e)] [right (walk-norm ctx a)])
          (match* (left right)
            [(_ _) #:when (or (eq? left right) (and (exact-integer? left) (equal? left right))) (void)]
            [(_ (? unknown? var))
             (unless (or (unknown? left) (hash-has-key? hints var))
               (hash-set! hints var left))]
            [((? refine-type?) _) (void)]
            [(_ (? refine-type?)) (void)]
            [(`(,c1 ,ls ...) `(,c2 ,rs ...))
             #:when (and (eq? c1 c2) (= (length ls) (length rs)))
             (loop-list ls rs)]
            [(_ _) (void)])))))
  hints)

(define (apply-hints ctx type hints)
  (if (hash-empty? hints)
      type
      (let subst ([t (walk ctx type)])
        (match t
          [(? refine-type?) t]
          [`(Slice ,p ,a ,f ,e) `(Slice ,p ,(subst a) ,f ,e)]
          [(? unknown? var) (hash-ref hints var t)]
          [`(View ,inner) (view-project (subst inner))]
          [`(,c ,elems ...) `(,c ,@(map subst elems))]
          [_ t]))))

;; Erase top-level scalar refinements from sibling branch hints so a sibling
;; arm never imposes its refinement on another arm when no enclosing expected
;; type requires it (while preserving sum/box/struct layout hints).
(define (widen-sibling-hint ctx types)
  (if (list? types)
      (map (λ (t) (if (refine-type? (walk-norm ctx t)) (refine-mother (walk-norm ctx t)) t)) types)
      types))

(define (combine-expected ctx primary fallback)
  (cond
    [(or (not primary) (eq? primary 'dead)) fallback]
    [(or (not fallback) (eq? fallback 'dead)) primary]
    [(= (length primary) (length fallback))
     (map (λ (p f)
            (let combine ([p (walk ctx p)] [f (walk ctx f)])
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

(define (collect-fallback-candidates! ctx candidates actual expected)
  (when expected
    (let loop ([a (walk ctx actual)] [e (resolve ctx expected)])
      (match* (a e)
        [(_ _) #:when (eq? a e) (void)]
        [((? unknown? var) _)
         (unless (or (unknown? e) (occurs? ctx var e))
           (cond
             [(not (hash-has-key? candidates var))
              (hash-set! candidates var e)]
             [(equal? (hash-ref candidates var) e)
              (void)]
             [else
              (hash-set! candidates var 'conflict)]))]
        [((? refine-type?) _) (void)]
        [(_ (? refine-type?)) (void)]
        [(`(Slice ,_ ,a1 ,_ ,_) `(Slice ,_ ,a2 ,_ ,_)) (loop (walk ctx a1) a2)]
        [(`(,c1 ,as ...) `(,c2 ,es ...))
         #:when (and (eq? c1 c2) (= (length as) (length es)))
         (for ([a (in-list as)] [e (in-list es)])
           (loop (walk ctx a) e))]
        [(_ _) (void)]))))

(define (merge-branch-types ctx current actual source context)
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
       (define cw (walk-norm ctx c))
       (define aw (walk-norm ctx a))
       (cond
         [(and (eq? (refine-mother cw) (refine-mother aw))
               (or (refine-type? cw) (refine-type? aw)))
          (if (refine-alpha-equal? cw aw) c (refine-mother cw))]
         [else
          (unify! ctx c a source context)
          c]))]))

(define (join-scalar-types ctx a t cur-gamma)
  (cond
    [(and (word-refine-type? a) (word-refine-type? t))
     (match-define `(Refine i32 ,v1 ,p1) a)
     (match-define `(Refine i32 ,_v2 ,p2) t)
     (cond
       [(refine-alpha-equal? a t) a]
       [else
        (define cs1 (flatten-and-conjuncts p1))
        (define cs2 (flatten-and-conjuncts p2))
        (define dummy (binding (gensym 'rjoin) #f))
        (define (fact p) (value-refinement-fact ctx `(Refine i32 ,v1 ,p) (lin-var dummy)))
        (define g1 (cons (fact p1) cur-gamma))
        (define g2 (cons (fact p2) cur-gamma))
        (define keep1
          (for/list ([c (in-list cs1)]
                     #:when (or (member c cs2)
                                (eq? (refine-prove g2 (fact c)) 'proved)))
            c))
        (define keep2
          (for/list ([c (in-list cs2)]
                     #:when (and (not (member c keep1))
                                 (eq? (refine-prove g1 (fact c)) 'proved)))
            c))
        (define common (remove-duplicates (append keep1 keep2)))
        (cond
          [(null? common) 'i32]
          [(= (length common) 1) `(Refine i32 ,v1 ,(car common))]
          [else `(Refine i32 ,v1 (and ,@common))])])]
    [else 'i32]))

;; Join flow-sensitive post-states across control-flow branches.
;; Each entry in `branch-entries` is (list branch-expr dead? post-state).
;; Returns (values joined-state joined-extra join-decls per-branch-moves-hash).
(define (join-branch-states! ctx pre-state pre-extra branch-entries source context reachable? gamma)
  (define live-entries (filter (λ (e) (not (cadr e))) branch-entries))
  (cond
    [(null? live-entries)
     (values pre-state pre-extra '() (hasheq))]
    [else
     ;; The ambient extra cell may still hold the last checked predecessor.
     ;; Only the facts captured before the split are common here.
     (define cur-gamma (gamma-with-extra gamma pre-extra))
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
                   (define a (walk-norm ctx acc))
                   (define t (walk-norm ctx ty))
                   (cond
                     [(and (eq? (refine-mother a) 'i32) (eq? (refine-mother t) 'i32))
                      (join-scalar-types ctx a t cur-gamma)]
                     [(and (eq? (refine-mother a) 'Boolean) (eq? (refine-mother t) 'Boolean))
                      (if (refine-alpha-equal? a t) a 'Boolean)]
                     [else
                      (unify! ctx acc ty source
                              (format "~a: incompatible types for ~a across branches" context (binding-name b))
                              cur-gamma reachable?)
                      acc])))
               (define v-join (fresh-version ctx b source))
               (set! join-decls (cons (cons v-join joined-ty) join-decls))
               (for ([e (in-list live-entries)] [bs (in-list b-states)])
                 (define bexpr (car e))
                 (hash-set! moves-by-expr bexpr
                            (cons (cons v-join (bstate-live-version bs))
                                  (hash-ref moves-by-expr bexpr '()))))
               (set! joined-extra (gamma-add-binder ctx joined-extra v-join joined-ty))
               (hash-set st b (bstate-live v-join joined-ty))])])))
     (values joined-state joined-extra (reverse join-decls) moves-by-expr)]))
