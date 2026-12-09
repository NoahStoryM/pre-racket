#lang racket/base

(require racket/list
         racket/match
         racket/set
         "../ast.rkt"
         "../refine.rkt"
         "../types.rkt"
         "context.rkt"
         "unify.rkt")

(provide elaborate-for-loop)

;; Type-directed elaboration of for/fold, for/foldr, and for/vector onto
;; named-let + let-values + match + vector-ref/vector-pop/vector-push.
(define (elaborate-for-loop ctx expr kind dir acc-clauses len-expr seq-clauses body env source expected reachable? gamma)
  (define state-cell (check-ctx-state-cell ctx))
  (define extra-gamma-cell (check-ctx-extra-gamma-cell ctx))
  (define version-owners (check-ctx-version-owners ctx))
  (define current-tail-loop (check-ctx-current-tail-loop ctx))
  (define expr-vals (check-ctx-expr-vals ctx))
  (define rewritten (check-ctx-rewritten ctx))
  (define bool-facts (check-ctx-bool-facts ctx))
  (define binder-bool-facts (check-ctx-binder-bool-facts ctx))
  (define current-split-kappa (check-ctx-current-split-kappa ctx))
  (define current-loop-immutable (check-ctx-current-loop-immutable ctx))
  (define current-loop-inaccessible (check-ctx-current-loop-inaccessible ctx))
  (define form-name
    (cond
      [(eq? kind 'for-vector) "for/vector"]
      [(eq? dir 'foldr) "for/foldr"]
      [else "for/fold"]))
  (define pre-state (unbox state-cell))
  (define pre-extra (unbox extra-gamma-cell))
  (define prior-versions (for/seteq ([v (in-hash-keys version-owners)]) v))
  (define setup-env env)
  (define setup-gamma gamma)
  (define any-outer-dead? #f)
  (define dead-exit-state #f)
  (define dead-exit-extra #f)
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
  (define (wrap-checked-setup inner res)
    (for/fold ([e inner]) ([entry (in-list outer-lets)])
      (match-define (list b rhs live?) entry)
      (state-remove! ctx b)
      (record-synth-expr! ctx
                          (expression `(let-values ,(list b) #f ,rhs ,e) (expression-source rhs))
                          res expected live?)))

  (define (i32-like? t)
    (define r (walk-norm ctx t))
    (or (eq? r 'i32) (refine-type? r)))

  ;; Check each setup expression once, in the same order as the generated lets.
  ;; In particular, both the loop's types and the lowered setup now use the
  ;; same SSA identities; a second check of the setup would mint different ones.
  (define (check-setup-single! rhs-expr name-sym context [want #f])
    (define live? (and reachable? (not any-outer-dead?)))
    (define res
      (parameterize ([current-tail-loop #f]
                     [current-split-kappa (and (split-at-expr? rhs-expr) (split-id 'split))])
        (ctx-infer ctx rhs-expr setup-env (and want (list want)) live? setup-gamma)))
    (when (and (result-has-shape? res) (not (= (length (check-result-types res)) 1)))
      (raise-syntax-error 'pre-racket
                          (format "~a: expected 1 value, got ~a" context (length (check-result-types res)))
                          (expression-source rhs-expr)))
    (define ty (and (result-has-shape? res) (resolve ctx (car (check-result-types res)))))
    (define val (hash-ref expr-vals rhs-expr #f))
    (define b (binding name-sym (expression-source rhs-expr)))
    (define bt (or ty (fresh-unknown! ctx)))
    (when (and (result-dead? res) (not any-outer-dead?))
      (set! dead-exit-state (unbox state-cell))
      (set! dead-exit-extra (unbox extra-gamma-cell))
      (set! any-outer-dead? #t))
    (set! outer-lets (cons (list b rhs-expr live?) outer-lets))
    (set! setup-env (hash-set setup-env b bt))
    (state-set! ctx b (bstate-live b bt))
    (when (and ty (not any-outer-dead?))
      (set! setup-gamma (gamma-add-binders ctx (current-gamma ctx setup-gamma) (list b) (list ty)))
      (when val
        (set! setup-gamma (cons (pred-eq (lin-var b) val) setup-gamma)))
      (define bf (hash-ref bool-facts rhs-expr 'none))
      (unless (eq? bf 'none) (hash-set! binder-bool-facts b bf)))
    (values b ty val (result-dead? res)))

  (define (prove-in-probe! goal err-msg err-src)
    (when (and reachable? (not any-outer-dead?))
      (unless (eq? (refine-prove setup-gamma goal) 'proved)
        (raise-syntax-error 'pre-racket err-msg err-src))))

  ;; Step 1: Check accumulators (for/fold & for/foldr) left-to-right.
  (define m (length acc-clauses))
  (define acc-wants
    (if (and (eq? kind 'for-fold) (list? expected) (>= (length expected) m))
        (take-right expected m)
        (make-list m #f)))
  (define acc-infos
    (for/list ([cl (in-list acc-clauses)] [want (in-list acc-wants)] [idx (in-naturals 1)])
      (match-define (cons acc-pat init-e) cl)
      (define-values (init-b init-ty _init-val dead?)
        (check-setup-single! init-e (string->symbol (format "for-acc-init-~a" idx))
                       (format "~a accumulator ~a init" form-name idx) want))
      (define acc-ty
        (cond
          [dead? init-ty]
          [(and want (not (unknown? (walk-norm ctx want)))
                (i32-like? want) (i32-like? init-ty))
           (walk-norm ctx want)]
          [else init-ty]))
      (list acc-pat init-b acc-ty)))

  ;; Step 2: Check optional #:length expression.
  (define-values (len-b len-val len-const)
    (if len-expr
        (let ()
          (define-values (lb lty lval ldead?)
            (check-setup-single! len-expr 'for-len (format "~a #:length" form-name)))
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

  ;; Step 3: Check sequence clauses left-to-right.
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
              (check-setup-single! end-e (string->symbol (format "for-end-~a" idx))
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
              (check-setup-single! start-e (string->symbol (format "for-start-~a" idx))
                             (format "~a in-range start" form-name)))
            (unless (or sdead? (i32-like? sty))
              (raise-syntax-error 'pre-racket
                                  (format "in-range: start must have type i32, got ~s" (type-datum sty))
                                  (expression-source start-e)))
            (define-values (eb ety eval edead?)
              (check-setup-single! end-e (string->symbol (format "for-end-~a" idx))
                             (format "~a in-range end" form-name)))
            (unless (or edead? (i32-like? ety))
              (raise-syntax-error 'pre-racket
                                  (format "in-range: end must have type i32, got ~s" (type-datum ety))
                                  (expression-source end-e)))
            (define step-k
              (if step-e
                  (let ()
                    (define-values (_stb stty stval stdead?)
                      (check-setup-single! step-e (string->symbol (format "for-step-~a" idx))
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
            (define le-proved? (and live? (eq? (refine-prove setup-gamma (pred-cmp '<= s-lin e-lin)) 'proved)))
            (define ge-proved? (and live? (eq? (refine-prove setup-gamma (pred-cmp '>= s-lin e-lin)) 'proved)))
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
                                   (eq? (refine-prove setup-gamma (pred-cmp '<= (lin-sub e-lin s-lin) (lin-const S32-MAX))) 'proved))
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
                                   (eq? (refine-prove setup-gamma (pred-cmp '<= (lin-sub s-lin e-lin) (lin-const S32-MAX))) 'proved))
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
         (define-values (vb vty _vval _vdead?)
           (check-setup-single! vec-e (string->symbol (format "for-vec-~a" idx))
                          (format "~a in-vector target" form-name)))
         (cond
           [(not start-e)
            (cond
              [(not vty) (list 'dead seq-pat ssrc)]
              [else
               (match (resolve ctx vty)
                 [`(View (Slice ,p ,a ,n ,_e))
                  (define n-res (resolve-nat ctx n))
                  (list 'view-whole seq-pat vb p a n-res (lin-constant? n-res) ssrc)]
                 [`(Slice ,p ,a ,n ,e)
                  (if (and (eq? kind 'for-fold) (eq? dir 'foldr))
                      (let ([n-res (resolve-nat ctx n)] [e-res (resolve-nat ctx e)])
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
              (check-setup-single! start-e (string->symbol (format "for-vstart-~a" idx))
                             (format "~a in-vector start" form-name)))
            (unless (or sdead? (i32-like? sty))
              (raise-syntax-error 'pre-racket
                                  (format "in-vector: start must have type i32, got ~s" (type-datum sty))
                                  (expression-source start-e)))
            (define-values (eb ety eval edead?)
              (check-setup-single! stop-e (string->symbol (format "for-vstop-~a" idx))
                             (format "~a in-vector stop" form-name)))
            (unless (or edead? (i32-like? ety))
              (raise-syntax-error 'pre-racket
                                  (format "in-vector: stop must have type i32, got ~s" (type-datum ety))
                                  (expression-source stop-e)))
            (cond
              [(not vty) (list 'dead seq-pat ssrc)]
              [else
               (match (resolve ctx vty)
                 [`(View (Slice ,p ,a ,n ,_e))
                  (define n-res (resolve-nat ctx n))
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
         (define-values (vb vty _vval _vdead?)
           (check-setup-single! e (string->symbol (format "for-seq-~a" idx))
                          (format "~a sequence ~a" form-name idx)))
         (cond
           [(not vty) (list 'dead seq-pat ssrc)]
           [else
            (match (resolve ctx vty)
              [`(View (Slice ,p ,a ,n ,_e))
               (define n-res (resolve-nat ctx n))
               (list 'view-whole seq-pat vb p a n-res (lin-constant? n-res) ssrc)]
              [`(Slice ,p ,a ,n ,e)
               (if (and (eq? kind 'for-fold) (eq? dir 'foldr))
                   (let ([n-res (resolve-nat ctx n)] [e-res (resolve-nat ctx e)])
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

  ;; Step 4: Unreachable setup still requires a well-formed source body.
  ;; Check under the usual pattern machinery, but synthesize no runtime loop.
  (cond
    [any-outer-dead?
     (define dead-env setup-env)
     (define pre-dead-state (unbox state-cell))
     (define (wrap-dead-pat pat ty inner [ssrc source])
       (define b (binding (gensym 'dead-for-element) ssrc))
       (define bt (or ty (fresh-unknown! ctx)))
       (set! dead-env (hash-set dead-env b bt))
       (state-set! ctx b (bstate-live b bt))
       (wrap-pat-bind pat (var-e b ssrc) inner ssrc))
     (define acc-types (map (λ (ai) (or (caddr ai) (fresh-unknown! ctx))) acc-infos))
     (define wants
       (cond
         [(eq? kind 'for-fold) (if (null? acc-types) (list void-type) acc-types)]
         [else
          (match expected
            [(list (app (λ (ty) (walk-norm ctx ty)) `(Slice ,_ ,et ,_ ,_))) (list et)]
            [_ (list (fresh-unknown! ctx))])]))
     (define with-seqs
       (for/fold ([e body]) ([si (in-list (reverse seq-infos))])
         (define-values (ty ssrc)
           (match si
             [(list 'range _ _ _ _ _ _ _ _ _ _ _ ssrc) (values 'i32 ssrc)]
             [(list 'view-whole _ _ _ a _ _ ssrc) (values (view-project a) ssrc)]
             [(list 'view-subrange _ _ _ _ _ a _ _ _ _ ssrc) (values (view-project a) ssrc)]
             [(list 'owned-slice _ _ _ a _ _ _ ssrc) (values a ssrc)]
             [(list 'dead _ ssrc) (values #f ssrc)]))
         (wrap-dead-pat (cadr si) ty e ssrc)))
     (define dead-body
       (for/fold ([e with-seqs]) ([ai (in-list (reverse acc-infos))]
                                 [ty (in-list (reverse acc-types))])
         (wrap-dead-pat (car ai) ty e)))
     (define next-inacc
       (for/fold ([inacc (current-loop-inaccessible)]) ([(b bs) (in-hash pre-dead-state)])
         (match bs
           [(bstate-live _ ty)
            (if (unrestricted-type? (resolve ctx ty)) inacc (set-add inacc b))]
           [_ (set-add inacc b)])))
     (define next-imm
       (for/fold ([imm (current-loop-immutable)]) ([b (in-hash-keys pre-dead-state)])
         (set-add imm b)))
     (define body-res
       (parameterize ([current-tail-loop #f]
                      [current-loop-inaccessible next-inacc]
                      [current-loop-immutable next-imm])
         (ctx-infer ctx dead-body dead-env wants #f setup-gamma)))
     (unless (result-dead? body-res)
       (check-subtype-results! ctx wants (check-result-types body-res) dead-body setup-gamma #f
                               (expression-source body) (format "~a body" form-name)))
     ;; As with a Dead let RHS, retain only the state through the first
     ;; non-returning setup operand, not effects of diagnostics after it.
     (set-box! state-cell dead-exit-state)
     (set-box! extra-gamma-cell dead-exit-extra)
     (define res (dead-result))
     (define tail (record-synth-expr! ctx (call-e 'void '()) (live-result (list void-type)) #f #f))
     (hash-set! rewritten expr (wrap-checked-setup tail res))
     res]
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

     (define loop-expr
       (cond
         [single-direct-range?
          (match-define (list 'range seq-pat start-b end-b step-k _sl _el _cl _dl _rl start-term end-term ssrc) (car seq-infos))
          (define lb (loop-binding 'for-loop source))
          (define idx-b (binding 'for-idx ssrc))
          (define acc-params
            (for/list ([_ (in-list acc-infos)] [i (in-naturals 1)])
              (binding (string->symbol (format "for-acc-~a" i)) source)))
          (define acc-inits (map (λ (ai) (var-e (cadr ai))) acc-infos))
          (define acc-types (map (λ (ai) (checked-loop-type (caddr ai))) acc-infos))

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
          nlet]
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
                  (if (and reachable? (eq? (refine-prove setup-gamma (pred-eq L-lin (lin-const 0))) 'proved))
                      (prove-in-probe! (pred-cmp '>= s-lin e-lin)
                                       (format "~a: in-range length does not match loop length (expected 0)" form-name)
                                       ssrc)
                      (prove-in-probe! (pred-and (pred-cmp '<= s-lin e-lin)
                                                 (pred-eq (lin-sub e-lin s-lin) L-lin))
                                       (format "~a: in-range length does not match loop length" form-name)
                                       ssrc))]
                 [(= step-k -1)
                  (if (and reachable? (eq? (refine-prove setup-gamma (pred-eq L-lin (lin-const 0))) 'proved))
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
                (let-values ([(b _ty _val _dead?)
                              (check-setup-single! L-rt 'for-len (format "~a loop length" form-name))])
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
                 [_ (fresh-unknown! ctx)]))
             (define lb (loop-binding 'for-vec-loop source))
             (define f-sym (gensym 'f))
             (define e-sym (gensym 'e))
             (define k-b (binding 'for-k source))
             (define vec-b (binding 'for-out-vec source))
             (define k-ty `(Refine k (and (= ,(refine-self) ,(refine-nat f-sym))
                                          (= (+ ,(refine-self) ,(refine-nat e-sym)) ,cap-n))))
             (define vec-ty (checked-loop-type `(Slice ,(prov-root) ,elem-ty ,(lin-var f-sym) ,(lin-var e-sym))))
             (define ret-ty
               (checked-loop-type
                `(Slice ,(prov-root) ,elem-ty ,(lin-add (lin-var f-sym) (lin-var e-sym)) ,(lin-const 0))))
             (define init-vec
               (ann-e (call-e 'empty-vector '())
                      (checked-loop-type `(Slice ,(prov-root) ,elem-ty ,(lin-const 0) ,(lin-const cap-n)))))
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
             nlet]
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
                 (checked-loop-type `(Slice ,p ,a ,(lin-var f-sym) ,(lin-var es)))))
             (define owned-ret-types
               (for/list ([oi (in-list owned-infos)] [es (in-list e-syms)])
                 (match-define (list 'owned-slice _ _ p a _ _ _ _) oi)
                 (checked-loop-type `(Slice ,p ,a ,(lin-const 0) ,(lin-add (lin-var f-sym) (lin-var es))))))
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
             (define acc-types (map (λ (ai) (checked-loop-type (caddr ai))) acc-infos))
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
             nlet]
            [else
             ;; Kind A: for/fold (forward, unified counter 0 .. len-1)
             (define lb (loop-binding 'for-loop source))
             (define k-b (binding 'for-k source))
             (define k-ty `(Refine k (and (>= ,(refine-self) 0) (<= ,(refine-self) ,(rvar loop-len-b)))))
             (define acc-params
               (for/list ([_ (in-list acc-infos)] [i (in-naturals 1)])
                 (binding (string->symbol (format "for-acc-~a" i)) source)))
             (define acc-inits (map (λ (ai) (var-e (cadr ai))) acc-infos))
             (define acc-types (map (λ (ai) (checked-loop-type (caddr ai))) acc-infos))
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
             nlet])]))

     ;; Snapshot once-only SSA versions before checking any iteration. Keep
     ;; historical versions of outer source bindings, but not generated range
     ;; temporaries or local binders that cannot appear in the result's scope.
     (define allowed-outer-vers
       (for/fold ([s (set-union prior-versions (for/seteq ([b (in-hash-keys env)]) b))])
                 ([(v owner) (in-hash version-owners)] #:when (hash-has-key? env owner))
         (set-add s v)))
     (define (has-escaping-refine? ty)
       (let loop ([t (resolve ctx ty)])
         (match t
           [`(Refine ,_ ,pred)
            (ormap (λ (b) (not (set-member? allowed-outer-vers b)))
                   (refine-pred-bindings pred))]
           [`(Slice ,_ ,a ,_ ,_) (loop a)]
           [`(,_ ,elems ...) (ormap loop elems)]
           [_ #f])))
     (define loop-res (ctx-infer ctx loop-expr setup-env expected reachable? setup-gamma))
     (define final-res
       (if (result-dead? loop-res)
           (dead-result)
           (live-result
            (coerce-expected-results! ctx expected (check-result-types loop-res) loop-expr
                                      (current-gamma ctx setup-gamma) reachable?
                                      source (format "~a result" form-name)))))
     (hash-set! rewritten expr (wrap-checked-setup loop-expr final-res))
     (cond
       [(and (eq? kind 'for-vector)
             (result-live? final-res)
             (match (check-result-types final-res)
               [(list (app (λ (x) (resolve ctx x)) `(Slice ,_ ,et ,f-out ,e-out)))
                (and (has-escaping-refine? et) (list et f-out e-out))]
               [_ #f]))
        => (λ (info)
             (match-define (list et f-out e-out) info)
             (cond
               [(and (refine-type? (walk-norm ctx et))
                     (not (and expected
                               (match expected
                                 [(list (app (λ (x) (resolve ctx x)) `(Slice ,_ i32 ,_ ,_))) #t]
                                 [_ #f]))))
                ;; Top-level Refine element type is a subtype of i32: widen to i32 and re-check.
                (set-box! state-cell pre-state)
                (set-box! extra-gamma-cell pre-extra)
                (elaborate-for-loop ctx expr kind dir acc-clauses len-expr seq-clauses body env source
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
