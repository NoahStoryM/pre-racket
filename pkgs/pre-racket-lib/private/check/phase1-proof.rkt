#lang racket/base

(require racket/list
         racket/match
         "../phase1-signature.rkt"
         "../refine.rkt")

(provide prove-observation-clause observation-clause-fact
         (struct-out boolean-observation) fresh-boolean-observation
         (struct-out word-exit) common-word-result-facts)

(define word-mod (expt 2 32))
(define (proved? gamma goal) (eq? (refine-prove gamma goal) 'proved))

;; Adapt the restricted word terms to the signed affine oracle. Closed terms
;; always use machine arithmetic. Open arithmetic is translated only after a
;; range proof; #f denotes an unsupported derivation, not logical false.
;; An unknown stable Boolean is represented by a fresh, proof-only atom.
;; Its integer embedding is never returned as a runtime word observation.
(struct boolean-observation (proposition) #:transparent)
(define (fresh-boolean-observation)
  (boolean-observation (fresh-Boolean-proposition)))

(define (observation-clause-fact term inputs outputs gamma #:resolve-nat [resolve-nat values])
  (define (lookup ref)
    (define snapshots (if (eq? (position-side ref) 'in) inputs outputs))
    (list-ref snapshots (position-index ref)))
  (define (guarded c gamma yes no)
    (define g (loop c gamma))
    (and g
         (let* ([p (car g)]
                [selected (cond [(or (eq? p #t) (proved? gamma p)) #t]
                                [(or (eq? p #f) (proved? gamma (pred-not p))) #f]
                                [else p])])
           (split-refine-guard selected
                               (λ () (yes (cons p gamma)))
                               (λ () (no (cons (pred-not p) gamma)))))))
  (define (word t gamma k)
    (match t
      [(? exact-integer? n) (k (lin-const n) gamma)]
      [(position _ _ 'i32)
       (define observed (lookup t))
       (and (lin-expr? observed) (k observed gamma))]
      [`(if ,c ,a ,b)
       (guarded c gamma (λ (g) (word a g k)) (λ (g) (word b g k)))]
      [`(,op ,a ,b)
       (word a gamma
             (λ (x g)
               (word b g
                     (λ (y g)
                       (define sum ((if (eq? op 'i32+) lin-add lin-sub) x y))
                       (define constant (lin-constant? sum))
                       (cond [constant (k (lin-const (signed-word constant)) g)]
                             [(proved? g (pred-and (pred-cmp '>= sum (lin-const S32-MIN))
                                                  (pred-cmp '<= sum (lin-const S32-MAX))))
                              (k sum g)]
                             [else #f])))))]))
  (define (unsigned e gamma)
    (define k (lin-constant? e))
    (cond [k (lin-const (modulo k word-mod))]
          [(proved? gamma (pred-cmp '>= e (lin-const 0))) e]
          [(proved? gamma (pred-cmp '< e (lin-const 0))) (lin-add e (lin-const word-mod))]
          [else #f]))
  (define (nat t gamma k)
    (match t
      [`(static-nat ,e) (k (resolve-nat e) gamma)]
      [`(+ ,a ,b)
       (nat a gamma (λ (x g) (nat b g (λ (y gg) (k (lin-add x y) gg)))))]
      [`(u32->nat ,a)
       (word a gamma
             (λ (w g)
               (define u (unsigned w g))
               (if u
                   (k u g)
                   (let ([sign (pred-cmp '< w (lin-const 0))])
                     (split-refine-guard sign
                                         (λ () (k (lin-add w (lin-const word-mod)) (cons sign g)))
                                         (λ () (k w (cons (pred-not sign) g))))))))]))
  ;; Wrap a predicate in a pair: #f itself means an unsupported proof.
  (define (loop p gamma)
    (match p
      [(? boolean?) (list p)]
      [(position _ _ 'Boolean)
       (define observed (lookup p))
       (and (boolean-observation? observed)
            (list (boolean-observation-proposition observed)))]
      [`(not ,q)
       (define got (loop q gamma))
       (and got (list (pred-not (car got))))]
      [`(,op ,qs ...) #:when (memq op '(and or))
       (define got (map (λ (q) (loop q gamma)) qs))
       (and (andmap values got)
            (list (apply (if (eq? op 'and) pred-and pred-or) (map car got))))]
      [`(boolean=? ,a ,b)
       (define x (loop a gamma))
       (define y (loop b gamma))
       (and x y (list (pred-boolean=? (car x) (car y))))]
      [`(if ,c ,a ,b)
       (guarded c gamma (λ (g) (loop a g)) (λ (g) (loop b g)))]
      [`(nat-cmp ,op ,a ,b)
       (nat a gamma (λ (x g) (nat b g (λ (y _) (list (pred-cmp op x y))))))]
      [`(,op ,a ,b)
       (define unsigned? (memq op '(u32< u32<= u32> u32>=)))
       (word a gamma
             (λ (x0 g)
               (word b g
                     (λ (y0 g)
                       (define x (if unsigned? (unsigned x0 g) x0))
                       (define y (if unsigned? (unsigned y0 g) y0))
                       (and x y
                            (list (pred-cmp (case op
                                              [(i32=) '=] [(i32!=) '!=]
                                              [(s32< u32<) '<] [(s32<= u32<=) '<=]
                                              [(s32> u32>) '>] [(s32>= u32>=) '>=])
                                            x y)))))))]))
  (call-with-refine-splits (λ () #f) (λ () (loop term gamma))))

(define (prove-observation-clause c inputs outputs gamma context
                          #:site [site #f] #:input-labels [labels #f]
                          #:resolve-nat [resolve-nat values])
  (define (rename-inputs term)
    (match term
      [(position 'in i _) (list-ref labels i)]
      [(? list?) (map rename-inputs term)]
      [_ term]))
  (define displayed
    (if labels (rename-inputs (clause-term c)) (syntax->datum (clause-source c))))
  (define fact (observation-clause-fact (clause-term c) inputs outputs gamma #:resolve-nat resolve-nat))
  (define result (if fact (refine-prove gamma (car fact)) 'unknown))
  ;; A model of the affine over-approximation is not necessarily a concrete
  ;; execution. Only a directly false clause justifies a definite diagnostic
  ;; here; do not describe an unknown projection as a real counterexample.
  (define verdict
    (if (and (eq? result 'refuted) (not (equal? fact '(#f)))) 'unknown result))
  (unless (eq? verdict 'proved)
    (raise-syntax-error 'pre-racket
                        (format "~a: refinement failed (~a): ~s"
                                context verdict displayed)
                        (or site (clause-source c))))
  (car fact))

;; A projection at an if join. Do not copy *any* branch facts to the
;; continuation. Query each normal predecessor in its own assumptions, then
;; express the shared equalities only in fresh result ids and entry-visible
;; scalar identities. This is deliberately incomplete and bounded: it is not
;; a general disjunctive solver, nor does it move a branch-local term outward.
(struct word-exit (observations facts) #:transparent)

(define join-result-cap 8)
(define join-constant-cap 8)
(define join-local-fact-cap 24)
(define join-query-cap 40)

(define (prefix xs n)
  (for/list ([x (in-list xs)] [_ (in-range n)]) x))

(define (fact-constants facts)
  (let loop ([work (prefix facts join-local-fact-cap)] [fuel join-local-fact-cap] [out '()])
    (cond
      [(or (zero? fuel) (null? work)) out]
      [else
       (define rest (cdr work))
       (define left (sub1 fuel))
       (match (car work)
         [`(le ,e)
          (define k (lin-expr-const e))
          (loop rest left (cons k (cons (- k) out)))]
         [`(and ,ps ...) (loop (append (prefix ps left) rest) left out)]
         [_ (loop rest left out)])])))

(define (common-word-result-facts joined exits entry-ids)
  (unless (pair? exits)
    (error 'phase1 "result projection requires a normal predecessor"))
  (define slots
    (for/list ([out (in-list (prefix joined join-result-cap))]
               [i (in-naturals)]
               #:when (lin-expr? out))
      i))
  (define constants
    (prefix
     (remove-duplicates
      (filter (lambda (k) (<= S32-MIN k S32-MAX))
              (append
               (for*/list ([path (in-list exits)]
                           [observation (in-list (prefix (word-exit-observations path) join-result-cap))]
                           #:when (and (lin-expr? observation) (lin-constant? observation)))
                 (lin-constant? observation))
               (append-map (lambda (path) (fact-constants (word-exit-facts path)))
                           exits))))
     join-constant-cap))
  (define (visible? observation)
    (for/and ([id (in-hash-keys (lin-expr-terms observation))])
      (hash-has-key? entry-ids id)))
  (define pairs
    (for*/list ([i (in-list slots)] [j (in-list slots)] #:when (< i j))
      (cons i j)))
  (define projected
    (append
     (for*/list ([i (in-list slots)] [path (in-list exits)]
                 #:do [(define candidate (list-ref (word-exit-observations path) i))]
                 #:when (and (lin-expr? candidate) (visible? candidate)))
       (cons i candidate))
     (for*/list ([k (in-list constants)] [i (in-list slots)])
       (cons i (lin-const k)))))
  (define (known-on-all? i rhs)
    (for/and ([path (in-list exits)])
      (define values (word-exit-observations path))
      (define lhs (list-ref values i))
      (define goal-rhs (if (exact-nonnegative-integer? rhs) (list-ref values rhs) rhs))
      (and (lin-expr? lhs) (lin-expr? goal-rhs) (proved? (word-exit-facts path) (pred-eq lhs goal-rhs)))))
  (for/list ([candidate (in-list (prefix (remove-duplicates (append pairs projected))
                                        join-query-cap))]
             #:when (known-on-all? (car candidate) (cdr candidate)))
    (define rhs (cdr candidate))
    (pred-eq (list-ref joined (car candidate))
             (if (exact-nonnegative-integer? rhs) (list-ref joined rhs) rhs))))
