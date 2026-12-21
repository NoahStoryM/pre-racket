#lang racket/base

(require racket/list
         racket/match
         racket/set
         (only-in "types.rkt"
                  lin-expr lin-expr? lin-expr-const lin-expr-terms
                  lin-const lin-var lin-add lin-sub lin-neg lin-scale lin-constant? lin-subst lin-eval
                  rigid? rigid-kind nat-unknown?
                  refine-self? refine-var? refine-var-key refine-nat? refine-nat-name refine-idx? refine-idx-expr))

(provide S32-MIN S32-MAX s32-decode
         (struct-out nat-var)
         lin-expr lin-expr? lin-expr-const lin-expr-terms
         lin-const lin-var lin-add lin-sub lin-neg lin-scale lin-constant?
         pred-true pred-false pred-le pred-and pred-or pred-not pred-cmp pred-eq
         pred-if pred-boolean=? split-refine-guard call-with-refine-splits
         ast-pred->solver-pred fresh-Boolean-proposition
         refine-prove)

(define S32-MIN (- (expt 2 31)))
(define S32-MAX (sub1 (expt 2 31)))

(define (s32-decode n)
  (if (>= n (expt 2 31))
      (- n (expt 2 32))
      n))

;; Explicit Nat-sorted solver variable wrapper (in addition to rigid 'Nat and var-sorts map).
(struct nat-var (name) #:transparent)

(define (var-sort v var-sorts)
  (cond
    [(and var-sorts (hash-has-key? var-sorts v)) (hash-ref var-sorts v)]
    [(nat-var? v) 'nat]
    [(nat-unknown? v) 'nat]
    [(and (rigid? v) (eq? (rigid-kind v) 'Nat)) 'nat]
    [else 's32]))

;; --- NNF Solver Predicates ---
;; Values:
;;   #t | #f
;;   `(le ,lin-expr)          meaning lin-expr <= 0
;;   `(and ,p ...)            conjunction
;;   `(or ,p ...)             disjunction

(define pred-true #t)
(define pred-false #f)

(define (pred-le e)
  (define k (lin-constant? e))
  (if k
      (<= k 0)
      `(le ,e)))

(define (pred-and . ps)
  (define flat
    (append-map (λ (p)
                  (match p
                    [#t '()]
                    [`(and ,xs ...) xs]
                    [_ (list p)]))
                ps))
  (cond
    [(memq #f flat) #f]
    [(null? flat) #t]
    [(null? (cdr flat)) (car flat)]
    [else `(and ,@flat)]))

(define (pred-or . ps)
  (define flat
    (append-map (λ (p)
                  (match p
                    [#f '()]
                    [`(or ,xs ...) xs]
                    [_ (list p)]))
                ps))
  (cond
    [(memq #t flat) #t]
    [(null? flat) #f]
    [(null? (cdr flat)) (car flat)]
    [else `(or ,@flat)]))

(define (pred-if guard yes no)
  (cond [(eq? guard #t) yes]
        [(eq? guard #f) no]
        [(equal? yes no) yes]
        [else `(if ,guard ,yes ,no)]))

(define (pred-boolean=? a b)
  (cond [(eq? a #t) b]
        [(eq? b #t) a]
        [(eq? a #f) (pred-not b)]
        [(eq? b #f) (pred-not a)]
        [(equal? a b) #t]
        [else `(bool-equality #t ,a ,b)]))

;; Strictly bound conditional term expansion before it reaches the DNF oracle.
;; The failure continuation must never supply a concrete Boolean answer.
(define current-refine-split! (make-parameter void))
(define (call-with-refine-splits fallback thunk)
  (let/ec stop
    (define fuel 128)
    (parameterize ([current-refine-split!
                    (λ () (when (zero? fuel) (stop (fallback)))
                      (set! fuel (sub1 fuel)))])
      (thunk))))

(define (split-refine-guard guard yes no)
  (cond [(eq? guard #t) (yes)]
        [(eq? guard #f) (no)]
        [else
         ((current-refine-split!))
         (define a (yes))
         (define b (no))
         (and a b (list (pred-if guard (car a) (car b))))]))

(define (pred-not p)
  (match p
    [#t #f]
    [#f #t]
    [(budget-limited p) (budget-limited (pred-not p))]
    ;; ¬(e <= 0) ⇔ e >= 1 ⇔ -e + 1 <= 0
    [`(le ,e) (pred-le (lin-add (lin-neg e) (lin-const 1)))]
    [`(if ,c ,a ,b) (pred-if c (pred-not a) (pred-not b))]
    [`(bool-equality ,same? ,a ,b) `(bool-equality ,(not same?) ,a ,b)]
    [`(and ,ps ...) (apply pred-or (map pred-not ps))]
    [`(or ,ps ...) (apply pred-and (map pred-not ps))]))

(define (pred-eq e1 e2)
  (define d (lin-sub e1 e2))
  (pred-and (pred-le d) (pred-le (lin-neg d))))

(define (pred-cmp op e1 e2)
  (define d (lin-sub e1 e2))
  (case op
    [(=)  (pred-eq e1 e2)]
    [(!=) (pred-or (pred-le (lin-add d (lin-const 1)))
                   (pred-le (lin-add (lin-neg d) (lin-const 1))))]
    [(<)  (pred-le (lin-add d (lin-const 1)))]
    [(<=) (pred-le d)]
    [(>)  (pred-le (lin-add (lin-neg d) (lin-const 1)))]
    [(>=) (pred-le (lin-neg d))]
    [else (error 'pred-cmp "unknown comparison operator: ~a" op)]))

;; A fresh ghost atom covers both Boolean truth values but is never a
;; source-visible word. Its encoding is private to this prover.
(define (fresh-Boolean-proposition)
  (pred-cmp '> (lin-var (gensym 'truth)) (lin-const 0)))

;; Convert a normalized Refine predicate AST into a solver predicate,
;; substituting self-binder with self-lin (a lin-expr).
(define (ast-pred->solver-pred ast self-binder self-lin [resolve-idx values]
                              #:truth [truth 'not-a-Boolean]
                              #:truth-var [truth-var (λ (_) (error 'refine "unbound Boolean observation"))])
  (define self-nonnegative? (make-parameter #f))
  (define (conv-term t k)
    (define (bin a b f)
      (conv-term a (λ (x) (conv-term b (λ (y) (k (f x y)))))))
    (match t
      [(? exact-integer? n) (k (lin-const n))]
      [(? refine-self?) (k self-lin)]
      [(? symbol? s) #:when (and self-binder (eq? s self-binder)) (k self-lin)]
      [(? refine-var? rv) (k (lin-var (refine-var-key rv)))]
      [(? refine-nat? rn) (k (lin-var (nat-var (refine-nat-name rn))))]
      [(? refine-idx? ri) (k (resolve-idx (refine-idx-expr ri)))]
      [(? lin-expr? le) (k (resolve-idx le))]
      [`(u32->nat ,(? refine-self?))
       #:when (self-nonnegative?)
       (k self-lin)]
      [`(u32->nat ,word)
       (conv-term word
                  (λ (w)
                    (split-refine-guard (pred-cmp '< w (lin-const 0))
                                        (λ () (k (lin-add w (lin-const (expt 2 32)))))
                                        (λ () (k w)))))]
      [`(if ,c ,a ,b)
       (split-refine-guard (conv-p c) (λ () (conv-term a k)) (λ () (conv-term b k)))]
      [`(+ ,a ,b) (bin a b lin-add)]
      [`(- ,a) (conv-term a (λ (x) (k (lin-neg x))))]
      [`(- ,a ,b) (bin a b lin-sub)]
      [`(* ,a ,b)
       (bin a b
            (λ (x y)
              (cond [(lin-constant? x) => (λ (n) (lin-scale n y))]
                    [(lin-constant? y) => (λ (n) (lin-scale n x))]
                    [else (error 'ast-pred->solver-pred "non-linear multiplication in Refine predicate")])))]
      [v (k (lin-var v))]))
  (define (conv-p p)
    (match p
      [(? boolean?) p]
      [`(truth ,(? refine-self?)) truth]
      [`(truth ,(? refine-var? ref)) (truth-var (refine-var-key ref))]
      [`(not ,sub) (pred-not (conv-p sub))]
      [`(and ,subs ...)
       ;; Within this conjunction the explicit sign check makes the
       ;; unsigned projection of this same self exactly its signed value.
       ;; Keep the guard in the obligation; do not treat a disjunction,
       ;; an outer binding, or an unknown sign as an unconditional proof.
       (define guarded?
         (for/or ([sub (in-list subs)])
           (match sub
             [`(>= ,(? refine-self?) 0) #t]
             [`(<= 0 ,(? refine-self?)) #t]
             [_ #f])))
       (parameterize ([self-nonnegative? (and self-lin (or (self-nonnegative?) guarded?))])
         (apply pred-and (map conv-p subs)))]
      [`(or ,subs ...) (apply pred-or (map conv-p subs))]
      [`(boolean=? ,a ,b) (pred-boolean=? (conv-p a) (conv-p b))]
      [`(if ,c ,a ,b) (pred-if (conv-p c) (conv-p a) (conv-p b))]
      [`(,op ,a ,b) #:when (memq op '(= != < <= > >=))
       (car (conv-term a (λ (x) (conv-term b (λ (y) (list (pred-cmp op x y)))))))]
      [_ (error 'ast-pred->solver-pred "unexpected predicate form: ~s" p)]))
  ;; A fresh unknown over-approximates the entire predicate. A goal cannot
  ;; prove it merely because a separate conversion exhausted its own budget.
  (call-with-refine-splits (λ () (budget-limited (fresh-Boolean-proposition)))
                           (λ () (conv-p ast))))

;; --- Mixed-Sort Conjunction Solver (Intervals + Difference Constraints + Equality Substitution) ---
;; Variable sorts:
;;   's32 : bounded [S32-MIN, S32-MAX]
;;   'nat : bounded [0, +∞) (unbounded above; hi = #f)

(struct budget-limited (proposition) #:transparent)

(define MAX-DNF-BRANCHES 64)
(define MAX-SUBST-STEPS 128)

(define (hi-min a b)
  (cond
    [(not a) b]
    [(not b) a]
    [else (min a b)]))

(define (lo>hi? l h)
  (and h (> l h)))

;; Collect all variables occurring in a list of lin-exprs.
(define (collect-vars exprs)
  (for/fold ([vs (set)]) ([e (in-list exprs)])
    (for/fold ([vs vs]) ([v (in-hash-keys (lin-expr-terms e))])
      (set-add vs v))))

;; Find an equality e1 <= 0 and (-e1) <= 0 in exprs where some variable has coefficient ±1.
;; Returns (values var rhs) or (values #f #f).
(define (find-unit-equality exprs)
  (define expr-set (list->set exprs))
  (let loop ([rem exprs])
    (match rem
      ['() (values #f #f)]
      [(cons e rest)
       (define neg-e (lin-neg e))
       (if (set-member? expr-set neg-e)
           (let/ec return
             (for ([(v k) (in-hash (lin-expr-terms e))])
               (when (or (= k 1) (= k -1))
                 ;; k*v + rest = 0  =>  v = (-k) * rest
                 (define rest-expr (lin-expr (lin-expr-const e) (hash-remove (lin-expr-terms e) v)))
                 (define rhs (if (= k 1) (lin-neg rest-expr) rest-expr))
                 (return v rhs)))
             (loop rest))
           (loop rest))])))

;; Check a single conjunction of (le expr) constraints.
;; Returns 'unsat | 'sat | 'unknown.
(define (check-conjunction orig-exprs var-sorts)
  (define all-orig-vars (collect-vars orig-exprs))
  ;; Step 1: Equality substitution loop (sort-aware range preservation!).
  (define-values (exprs subst-history subst-exhausted?)
    (let loop ([es orig-exprs] [hist '()] [steps 0])
      (if (>= steps MAX-SUBST-STEPS)
          (values es hist #t)
          (let-values ([(v rhs) (find-unit-equality es)])
            (if (not v)
                (values es hist #f)
                (let* ([es1 (map (λ (e) (lin-subst e v rhs)) es)]
                       [es2
                        (if (eq? (var-sort v var-sorts) 'nat)
                            ;; 'nat variable: preserve ONLY 0 <= rhs (i.e. -rhs <= 0), NEVER an upper bound!
                            (cons (lin-neg rhs) es1)
                            ;; 's32 variable: preserve S32-MIN <= rhs <= S32-MAX:
                            (let ([ub (lin-sub rhs (lin-const S32-MAX))]
                                  [lb (lin-sub (lin-const S32-MIN) rhs)])
                              (cons ub (cons lb es1))))])
                  (loop es2 (cons (cons v rhs) hist) (add1 steps))))))))

  ;; Step 2: Classify constraints into constants, 1-var intervals, 2-var diffs, and general.
  (define rem-vars (collect-vars exprs))
  (define lo (make-hash))
  (define hi (make-hash))
  (for ([v (in-set rem-vars)])
    (if (eq? (var-sort v var-sorts) 'nat)
        (begin
          (hash-set! lo v 0)
          (hash-set! hi v #f))
        (begin
          (hash-set! lo v S32-MIN)
          (hash-set! hi v S32-MAX))))

  (define diff-edges '())
  (define general-exprs '())
  (define unsat? #f)

  (for ([e (in-list exprs)] #:break unsat?)
    (define terms (lin-expr-terms e))
    (define c (lin-expr-const e))
    (define n (hash-count terms))
    (cond
      [(= n 0)
       (when (> c 0)
         (set! unsat? #t))]
      [(= n 1)
       (match-define (cons v a)
         (for/first ([(k val) (in-hash terms)]) (cons k val)))
       (cond
         [(> a 0)
          ;; a*v + c <= 0  =>  v <= floor(-c / a)
          (define ub (floor (/ (- c) a)))
          (define new-hi (hi-min (hash-ref hi v #f) ub))
          (hash-set! hi v new-hi)
          (when (lo>hi? (hash-ref lo v) new-hi)
            (set! unsat? #t))]
         [else
          ;; a*v + c <= 0 with a < 0  =>  (-a)*v >= c  =>  v >= ceiling(c / (-a))
          (define lb (ceiling (/ c (- a))))
          (define new-lo (max (hash-ref lo v) lb))
          (hash-set! lo v new-lo)
          (when (lo>hi? new-lo (hash-ref hi v #f))
            (set! unsat? #t))])]
      [(= n 2)
       (define entries (hash->list terms))
       (match-define (cons v1 a1) (car entries))
       (match-define (cons v2 a2) (cadr entries))
       (cond
         [(and (= a1 1) (= a2 -1))
          ;; v1 - v2 + c <= 0  =>  v1 - v2 <= -c
          (set! diff-edges (cons (list v1 v2 (- c)) diff-edges))]
         [(and (= a1 -1) (= a2 1))
          ;; v2 - v1 + c <= 0  =>  v2 - v1 <= -c
          (set! diff-edges (cons (list v2 v1 (- c)) diff-edges))]
         [else
          (set! general-exprs (cons e general-exprs))])]
      [else
       (set! general-exprs (cons e general-exprs))]))

  (cond
    [unsat? 'unsat]
    [else
     ;; Step 3: Interval evaluation check on general constraints (sound UNSAT check, sort-aware for hi = #f).
     (define remaining-general
       (for/fold ([acc '()]) ([e (in-list general-exprs)] #:break unsat?)
         (define min-v
           (for/fold ([sum (lin-expr-const e)]) ([(v a) (in-hash (lin-expr-terms e))] #:break (not sum))
             (if (> a 0)
                 (+ sum (* a (hash-ref lo v)))
                 (let ([vh (hash-ref hi v #f)])
                   (and vh (+ sum (* a vh)))))))
         (define max-v
           (for/fold ([sum (lin-expr-const e)]) ([(v a) (in-hash (lin-expr-terms e))] #:break (not sum))
             (if (> a 0)
                 (let ([vh (hash-ref hi v #f)])
                   (and vh (+ sum (* a vh))))
                 (+ sum (* a (hash-ref lo v))))))
         (cond
           [(and min-v (> min-v 0))
            (set! unsat? #t)
            acc]
           [(and max-v (<= max-v 0))
            acc]
           [else
            (cons e acc)])))
     (cond
       [unsat? 'unsat]
       [else
        ;; Step 4: Bellman-Ford on difference graph (interval bounds + diff-edges).
        ;; For 'nat variables with hi = #f, emit ONLY the lower-bound edge (ZERO - v <= -v-lo).
        (define ZERO (gensym 'ZERO))
        (define all-edges
          (for/fold ([es diff-edges]) ([v (in-set rem-vars)])
            (define v-lo (hash-ref lo v))
            (define v-hi (hash-ref hi v #f))
            (define with-lb (cons (list ZERO v (- v-lo)) es))
            (if v-hi
                (cons (list v ZERO v-hi) with-lb)
                with-lb)))
        (define dist (make-hash))
        (hash-set! dist ZERO 0)
        (for ([v (in-set rem-vars)])
          (hash-set! dist v 0))
        (define num-nodes (add1 (set-count rem-vars)))
        (define neg-cycle? #f)
        (for ([iter (in-range num-nodes)])
          (define changed? #f)
          (for ([edge (in-list all-edges)])
            (match-define (list u v w) edge)
            (define cand (+ (hash-ref dist v) w))
            (when (< cand (hash-ref dist u))
              (hash-set! dist u cand)
              (set! changed? #t)))
          (when (and changed? (= iter (sub1 num-nodes)))
            (set! neg-cycle? #t)))
        (cond
          [neg-cycle? 'unsat]
          [else
           ;; Reconstruct full candidate integer valuation and verify against ALL original constraints.
           (define z0 (hash-ref dist ZERO))
           (define full-val (make-hash))
           (for ([v (in-set rem-vars)])
             (hash-set! full-val v (- (hash-ref dist v) z0)))
           (for ([entry (in-list subst-history)])
             (match-define (cons v rhs) entry)
             (hash-set! full-val v (lin-eval rhs full-val)))
           (define valid-model?
             (and (for/and ([v (in-set all-orig-vars)])
                    (define val (hash-ref full-val v 0))
                    (if (eq? (var-sort v var-sorts) 'nat)
                        (>= val 0)
                        (<= S32-MIN val S32-MAX)))
                  (for/and ([e (in-list orig-exprs)])
                    (<= (lin-eval e full-val) 0))))
           (cond
             [valid-model? 'sat]
             [subst-exhausted? 'unknown]
             [(null? remaining-general) 'unknown]
             [else 'unknown])])])]))

;; Expand a solver predicate into a list of conjunctions (each a list of lin-exprs),
;; or return 'overflow if the DNF branch budget is exceeded.
(define (expand-dnf pred)
  (define fuel 4096)
  (let loop ([p pred] [branches (list '())])
    (cond
      [(eq? branches 'overflow) 'overflow]
      [(null? branches) '()]
      [(or (zero? fuel) (> (length branches) MAX-DNF-BRANCHES)) 'overflow]
      [else
       (set! fuel (sub1 fuel))
       (match p
         [#t branches]
         [#f '()]
         [(budget-limited sub) (loop sub branches)]
         [`(le ,e) (map (λ (b) (cons e b)) branches)]
         [`(and ,ps ...)
          (for/fold ([bs branches]) ([sub (in-list ps)])
            (loop sub bs))]
         [`(if ,c ,a ,b)
          (loop (pred-or (pred-and c a) (pred-and (pred-not c) b)) branches)]
         [`(bool-equality ,same? ,a ,b)
          (loop (pred-if a (if same? b (pred-not b)) (if same? (pred-not b) b))
                branches)]
         [`(or ,ps ...)
          (for/fold ([acc '()]) ([sub (in-list ps)])
            (if (eq? acc 'overflow)
                'overflow
                (let ([res (loop sub branches)])
                  (cond
                    [(eq? res 'overflow) 'overflow]
                    [(> (+ (length acc) (length res)) MAX-DNF-BRANCHES) 'overflow]
                    [else (append acc res)]))))])])))

;; Prove gamma ⊢ goal by checking unsatisfiability of (gamma ∧ ¬goal).
;; Returns strictly one of: 'proved | 'refuted | 'unknown.
(define (refine-prove gamma-facts goal [var-sorts #f])
  (if (budget-limited? goal)
      'unknown
      (prove/affine gamma-facts goal var-sorts)))

(define (prove/affine gamma-facts goal var-sorts)
  (define combined (apply pred-and (pred-not goal) gamma-facts))
  (define branches (expand-dnf combined))
  (cond
    [(eq? branches 'overflow) 'unknown]
    [(null? branches) 'proved]
    [else
     (let loop ([rem branches] [saw-unknown? #f])
       (match rem
         ['() (if saw-unknown? 'unknown 'proved)]
         [(cons b rest)
          (case (check-conjunction b var-sorts)
            [(unsat) (loop rest saw-unknown?)]
            [(sat) 'refuted]
            [(unknown) (loop rest #t)])]))]))
