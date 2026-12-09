#lang racket/base

(require racket/match
         racket/set
         "../ast.rkt"
         "../refine.rkt"
         "../structs.rkt"
         "../types.rkt"
         "context.rkt"
         "unify.rkt"
         "primitives.rkt")

(provide infer-set!
         infer-bang-op)

(define (infer-set! ctx expr binder rhs env source reachable? gamma)
  (define current-frozen (check-ctx-current-frozen ctx))
  (define current-loop-immutable (check-ctx-current-loop-immutable ctx))
  (define current-tail-loop (check-ctx-current-tail-loop ctx))
  (define rewritten (check-ctx-rewritten ctx))
  (define expr-vals (check-ctx-expr-vals ctx))
  (define bool-facts (check-ctx-bool-facts ctx))
  (define binder-bool-facts (check-ctx-binder-bool-facts ctx))
  (define extra-gamma-cell (check-ctx-extra-gamma-cell ctx))
  (when (set-member? (current-frozen) binder)
    (raise-syntax-error 'pre-racket
                        (format "cannot mutate frozen binding inside view: ~a" (binding-name binder))
                        source))
  (when (set-member? (current-loop-immutable) binder)
    (raise-syntax-error 'pre-racket
                        (format "cannot mutate outer binding ~a across a named-let boundary; pass it as an explicit loop state variable"
                                (binding-name binder))
                        source))
  (define rhs-res
    (let ([res (parameterize ([current-tail-loop #f]) (ctx-infer ctx rhs env #f reachable? gamma))])
      (when (and (result-has-shape? res) (not (= (length (check-result-types res)) 1)))
        (raise-syntax-error 'pre-racket
                            (format "set! rhs: expected 1 value, got ~a" (length (check-result-types res)))
                            (expression-source rhs)))
      res))
  (cond
    [(result-dead? rhs-res)
     (hash-set! rewritten expr (expression `(set-version! #f #f ,rhs) source))
     (dead-result)]
    [else
     (define rhs-ty (car (check-result-types rhs-res)))
     (match (state-ref ctx binder)
       [(bstate-acquired)
        (raise-syntax-error 'pre-racket
                            (format "cannot mutate binding ~a while it is acquired by an in-place ! operation"
                                    (binding-name binder))
                            source)]
       [(bstate-consumed _ _) (void)]
       [(bstate-live _ old-ty)
        (define rt (resolve ctx old-ty))
        (cond
          [(copyable-type? rt) (void)]
          [(or (definitely-linear-type? ctx rt) (contains-view? rt))
           (raise-syntax-error 'pre-racket
                               (format "cannot overwrite live non-Copy binding ~a via set!; only Copy or consumed bindings may be assigned"
                                       (binding-name binder))
                               source)]
          [else
           (add-set-writability-check! ctx (list expr binder old-ty source reachable?))])]
       [#f
        (raise-syntax-error 'pre-racket
                            (format "cannot set! out-of-scope binding: ~a" (binding-name binder))
                            source)])
     (define new-ver (fresh-version ctx binder source))
     (state-set! ctx binder (bstate-live new-ver rhs-ty))
     (define rv (hash-ref expr-vals rhs #f))
     (define bf (hash-ref bool-facts rhs 'none))
     (unless (eq? bf 'none) (hash-set! binder-bool-facts new-ver bf))
     (define extra0 (unbox extra-gamma-cell))
     (define extra1 (gamma-add-binder ctx extra0 new-ver rhs-ty))
     (define extra2 (if rv (cons (pred-eq (lin-var new-ver) rv) extra1) extra1))
     (set-box! extra-gamma-cell extra2)
     (hash-set! rewritten expr (expression `(set-version! ,new-ver ,rhs-ty ,rhs) source))
     (live-result (list void-type))]))

(define (infer-bang-op ctx expr op binder args env source expected reachable? gamma)
  (define current-frozen (check-ctx-current-frozen ctx))
  (define current-loop-immutable (check-ctx-current-loop-immutable ctx))
  (define current-tail-loop (check-ctx-current-tail-loop ctx))
  (define rewritten (check-ctx-rewritten ctx))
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
    (match (state-ref ctx binder)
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
  (state-set! ctx binder (bstate-acquired))
  (define (infer-single arg context [want #f] [arg-reachable? reachable?])
    (define res (parameterize ([current-tail-loop #f]) (ctx-infer ctx arg env (and want (list want)) arg-reachable? gamma)))
    (cond
      [(not (result-has-shape? res)) 'dead]
      [(= (length (check-result-types res)) 1) (car (check-result-types res))]
      [else (raise-syntax-error 'pre-racket
                                (format "~a: expected 1 value, got ~a" context (length (check-result-types res)))
                                (expression-source arg))]))
  (define elem-var (fresh-unknown! ctx))
  (define cur-gamma (current-gamma ctx gamma))
  (case op
    [(put! swap! box-set!)
     (define handle-ctor (if (eq? op 'put!) 'EBox 'Box))
     (unless (= (length args) 1)
       (raise-syntax-error 'pre-racket (format "~a: expected 2 argument(s), got ~a" op (add1 (length args))) source))
     (unify! ctx `(,handle-ctor ,elem-var) old-ty source (format "~a argument 1" op) cur-gamma reachable?)
     (define resolved-elem (resolve ctx elem-var))
     (when (not (unknown? resolved-elem))
       (check-stack-payload! ctx op resolved-elem source))
     (define val-arg (car args))
     (define val-context (format "~a argument 2" op))
     (define val-hint (and (not (unknown? resolved-elem)) resolved-elem))
     (define val-got (infer-single val-arg val-context val-hint reachable?))
     (define post-gamma (current-gamma ctx gamma))
     (unless (eq? val-got 'dead)
       (define re (resolve ctx elem-var))
       (cond
         [(not (unknown? re))
          (check-subtype! ctx re val-got val-arg post-gamma reachable? (expression-source val-arg) val-context)]
         [else
          (unify! ctx elem-var val-got (expression-source val-arg) val-context post-gamma reachable?)]))
     (add-instance! ctx (list expr op source elem-var 'Stack reachable?))
     (when (eq? op 'box-set!)
       (add-copy-check! ctx (list expr op elem-var source reachable?)))
     (cond
       [(dead-expr? ctx val-arg)
        (hash-set! rewritten expr (expression `(bang-op ,op ,old-ver #f ,old-ty #f (,val-arg)) source))
        (dead-result)]
       [else
        (define new-ver (fresh-version ctx binder source))
        (define new-ty `(Box ,elem-var))
        (state-set! ctx binder (bstate-live new-ver new-ty))
        (hash-set! rewritten expr (expression `(bang-op ,op ,old-ver ,new-ver ,old-ty ,new-ty (,val-arg)) source))
        (live-result (if (eq? op 'swap!) (list (resolve ctx elem-var)) (list void-type)))])]
    [(take!)
     (unless (null? args)
       (raise-syntax-error 'pre-racket (format "take!: expected 1 argument(s), got ~a" (add1 (length args))) source))
     (unify! ctx `(Box ,elem-var) old-ty source "take! argument 1" cur-gamma reachable?)
     (define resolved-elem (resolve ctx elem-var))
     (when (not (unknown? resolved-elem))
       (check-stack-payload! ctx 'take! resolved-elem source))
     (add-instance! ctx (list expr 'take! source elem-var 'Stack reachable?))
     (define new-ver (fresh-version ctx binder source))
     (define new-ty `(EBox ,elem-var))
     (state-set! ctx binder (bstate-live new-ver new-ty))
     (hash-set! rewritten expr (expression `(bang-op take! ,old-ver ,new-ver ,old-ty ,new-ty ()) source))
     (live-result (list (resolve ctx elem-var)))]
    [(debox!)
     (unless (null? args)
       (raise-syntax-error 'pre-racket (format "debox!: expected 1 argument(s), got ~a" (add1 (length args))) source))
     (unify! ctx `(EBox ,elem-var) old-ty source "debox! argument 1" cur-gamma reachable?)
     (add-instance! ctx (list expr 'debox! source elem-var 'Debox reachable?))
     (state-set! ctx binder (bstate-consumed old-ver old-ty))
     (hash-set! rewritten expr (expression `(bang-op debox! ,old-ver #f ,old-ty #f ()) source))
     (live-result (list void-type))]
    [(drop-empty-vector!)
     (unless (null? args)
       (raise-syntax-error 'pre-racket (format "drop-empty-vector!: expected 1 argument(s), got ~a" (add1 (length args))) source))
     (define cap-lin (lin-var (fresh-nat-unknown! ctx cur-gamma reachable?)))
     (match (walk-norm ctx old-ty)
       [`(Slice ,p-got ,a-got ,f-got ,e-got)
        (unify-prov! ctx (prov-root) p-got source
                     "drop-empty-vector! (cannot free a slice; only Root vectors can be freed)" reachable?)
        (unify! ctx elem-var a-got source "drop-empty-vector! argument 1" cur-gamma reachable?)
        (unify-nat! ctx (lin-const 0) f-got source
                    "drop-empty-vector! (vector must be empty, filled = 0)" cur-gamma reachable?)
        (unify-nat! ctx cap-lin e-got source "drop-empty-vector! argument 1" cur-gamma reachable?)]
       [other
        (raise-syntax-error 'pre-racket
                            (format "drop-empty-vector! argument 1: expected (Vectorof ~s 0 ~s), got ~s"
                                    (type-datum (resolve ctx elem-var)) (lin-expr->datum (resolve-nat ctx cap-lin))
                                    (type-datum (resolve ctx other)))
                            source)])
     (add-instance! ctx (list expr 'drop-empty-vector! source elem-var 'VectorElem reachable?))
     (add-vector-cap! ctx (list expr 'drop-empty-vector! source elem-var cap-lin reachable?))
     (state-set! ctx binder (bstate-consumed old-ver old-ty))
     (hash-set! rewritten expr (expression `(bang-op drop-empty-vector! ,old-ver #f ,old-ty #f ()) source))
     (live-result (list void-type))]
    [(vector-push! vector-swap! vector-set!)
     (unless (= (length args) 2)
       (raise-syntax-error 'pre-racket (format "~a: expected 3 argument(s), got ~a" op (add1 (length args))) source))
     (define idx-arg (car args))
     (define val-arg (cadr args))
     (define-values (p-actual f-actual e-actual e-next)
       (match (walk-norm ctx old-ty)
         [`(Slice ,p-got ,a-got ,f-got ,e-got)
          (unify! ctx elem-var a-got source (format "~a argument 1" op) cur-gamma reachable?)
          (define e-got* (resolve-nat ctx e-got))
          (cond
            [(eq? op 'vector-push!)
             (when reachable?
               (unless (eq? (refine-prove cur-gamma (pred-cmp '>= e-got* (lin-const 1))) 'proved)
                 (raise-syntax-error 'pre-racket
                                     (format "vector-push!: cannot prove remaining capacity (empty >= 1) for ~s"
                                             (type-datum (resolve ctx old-ty)))
                                     source)))
             (define e-dec (lin-sub e-got* (lin-const 1)))
             (values (resolve-prov ctx p-got) (resolve-nat ctx f-got) e-got* e-dec)]
            [else
             (values (resolve-prov ctx p-got) (resolve-nat ctx f-got) e-got* e-got*)])]
         [other
          (raise-syntax-error 'pre-racket
                              (format "~a argument 1: expected a Vectorof or Slice, got ~s"
                                      op (type-datum (resolve ctx other)))
                              source)]))
     (define resolved-elem (resolve ctx elem-var))
     (when (not (unknown? resolved-elem))
       (check-vector-payload! ctx op resolved-elem source))
     (define idx-want
       (if (eq? op 'vector-push!)
           `(Refine k (= ,(refine-self) ,(refine-idx f-actual)))
           `(Refine i (and (>= ,(refine-self) 0) (< ,(refine-self) ,(refine-idx f-actual))))))
     (define idx-type (infer-single idx-arg (format "~a argument 2" op) idx-want reachable?))
     (define gamma-after-idx (current-gamma ctx gamma))
     (unless (eq? idx-type 'dead)
       (check-subtype! ctx idx-want idx-type idx-arg gamma-after-idx reachable?
                       (expression-source idx-arg) (format "~a argument 2" op)))
     (define idx-dead? (dead-expr? ctx idx-arg))
     (define val-live? (and reachable? (not idx-dead?)))
     (define val-context (format "~a argument 3" op))
     (define val-hint (and (not (unknown? (resolve ctx elem-var))) (resolve ctx elem-var)))
     (define val-got (infer-single val-arg val-context val-hint val-live?))
     (define gamma-after-val (current-gamma ctx gamma))
     (unless (eq? val-got 'dead)
       (define re (resolve ctx elem-var))
       (cond
         [(not (unknown? re))
          (check-subtype! ctx re val-got val-arg gamma-after-val val-live? (expression-source val-arg) val-context)]
         [else
          (unify! ctx elem-var val-got (expression-source val-arg) val-context gamma-after-val val-live?)]))
     (add-instance! ctx (list expr op source elem-var 'VectorElem reachable?))
     (when (eq? op 'vector-set!)
       (add-copy-check! ctx (list expr op elem-var source reachable?)))
     (cond
       [(or idx-dead? (dead-expr? ctx val-arg))
        (hash-set! rewritten expr (expression `(bang-op ,op ,old-ver #f ,old-ty #f (,idx-arg ,val-arg)) source))
        (dead-result)]
       [else
        (define new-ver (fresh-version ctx binder source))
        (define new-ty
          (if (eq? op 'vector-push!)
              `(Slice ,(resolve-prov ctx p-actual) ,elem-var ,(lin-add (resolve-nat ctx f-actual) (lin-const 1)) ,(resolve-nat ctx e-next))
              `(Slice ,(resolve-prov ctx p-actual) ,elem-var ,(resolve-nat ctx f-actual) ,(resolve-nat ctx e-actual))))
        (state-set! ctx binder (bstate-live new-ver new-ty))
        (hash-set! rewritten expr (expression `(bang-op ,op ,old-ver ,new-ver ,old-ty ,new-ty (,idx-arg ,val-arg)) source))
        (live-result (if (eq? op 'vector-swap!) (list (resolve ctx elem-var)) (list void-type)))])]
    [(vector-pop!)
     (unless (= (length args) 1)
       (raise-syntax-error 'pre-racket (format "vector-pop!: expected 2 argument(s), got ~a" (add1 (length args))) source))
     (define idx-arg (car args))
     (define-values (p-actual f-actual f-next e-actual)
       (match (walk-norm ctx old-ty)
         [`(Slice ,p-got ,a-got ,f-got ,e-got)
          (unify! ctx elem-var a-got source "vector-pop! argument 1" cur-gamma reachable?)
          (define f-got* (resolve-nat ctx f-got))
          (when reachable?
            (unless (eq? (refine-prove cur-gamma (pred-cmp '>= f-got* (lin-const 1))) 'proved)
              (raise-syntax-error 'pre-racket
                                  (format "vector-pop!: cannot prove vector is non-empty (filled >= 1) for ~s"
                                          (type-datum (resolve ctx old-ty)))
                                  source)))
          (define f-dec (lin-sub f-got* (lin-const 1)))
          (values (resolve-prov ctx p-got) f-got* f-dec (resolve-nat ctx e-got))]
         [other
          (raise-syntax-error 'pre-racket
                              (format "vector-pop! argument 1: expected a Vectorof or Slice, got ~s"
                                      (type-datum (resolve ctx other)))
                              source)]))
     (define resolved-elem (resolve ctx elem-var))
     (when (not (unknown? resolved-elem))
       (check-vector-payload! ctx 'vector-pop! resolved-elem source))
     (define idx-want `(Refine k (= ,(refine-self) ,(refine-idx f-actual))))
     (define idx-type (infer-single idx-arg "vector-pop! argument 2" idx-want reachable?))
     (define gamma-after-idx (current-gamma ctx gamma))
     (unless (eq? idx-type 'dead)
       (check-subtype! ctx idx-want idx-type idx-arg gamma-after-idx reachable?
                       (expression-source idx-arg) "vector-pop! argument 2"))
     (add-instance! ctx (list expr 'vector-pop! source elem-var 'VectorElem reachable?))
     (cond
       [(dead-expr? ctx idx-arg)
        (hash-set! rewritten expr (expression `(bang-op vector-pop! ,old-ver #f ,old-ty #f (,idx-arg)) source))
        (dead-result)]
       [else
        (define new-ver (fresh-version ctx binder source))
        (define new-ty `(Slice ,(resolve-prov ctx p-actual) ,elem-var ,(resolve-nat ctx f-next) ,(lin-add (resolve-nat ctx e-actual) (lin-const 1))))
        (state-set! ctx binder (bstate-live new-ver new-ty))
        (hash-set! rewritten expr (expression `(bang-op vector-pop! ,old-ver ,new-ver ,old-ty ,new-ty (,idx-arg)) source))
        (live-result (list (resolve ctx elem-var)))])]
    [else
     (define nom-op (hash-ref (check-ctx-operations ctx) op #f))
     (unless (and nom-op (memq (nominal-operation-action nom-op) '(put! take! swap! set!)))
       (raise-syntax-error 'pre-racket (format "unknown ! operation: ~a" op) source))
     (define action (nominal-operation-action nom-op))
     (define arrow (call-signature ctx expr op source reachable? cur-gamma))
     (define-values (inst-inputs inst-outputs) (signature-parts arrow))
     (define expected-extra (sub1 (length inst-inputs)))
     (unless (= (length args) expected-extra)
       (raise-syntax-error 'pre-racket
                           (format "~a: expected ~a argument(s), got ~a"
                                   op (length inst-inputs) (add1 (length args)))
                           source))
     (define target-expected (car inst-inputs))
     (unify! ctx target-expected old-ty source (format "~a argument 1" op) cur-gamma reachable?)
     (define any-dead? #f)
     (for ([arg (in-list args)]
           [want-raw (in-list (cdr inst-inputs))]
           [idx (in-naturals 2)])
       (define arg-live? (and reachable? (not any-dead?)))
       (define arg-ctx (format "~a argument ~a" op idx))
       (define want (resolve ctx want-raw))
       (define want-hint (and (not (unknown? want)) want))
       (define got (infer-single arg arg-ctx want-hint arg-live?))
       (define post-gamma (current-gamma ctx gamma))
       (unless (eq? got 'dead)
         (define w (resolve ctx want-raw))
         (cond
           [(not (unknown? w))
            (check-subtype! ctx w got arg post-gamma arg-live? (expression-source arg) arg-ctx)]
           [else
            (unify! ctx want-raw got (expression-source arg) arg-ctx post-gamma arg-live?)]))
       (when (dead-expr? ctx arg)
         (set! any-dead? #t)))
     (cond
       [any-dead?
        (hash-set! rewritten expr (expression `(bang-op ,op ,old-ver #f ,old-ty #f ,args) source))
        (dead-result)]
       [else
        (define new-ver (fresh-version ctx binder source))
        (define struct-ty (cadr target-expected))
        (define new-ty
          (case action
            [(put! set! swap!) `(Box ,struct-ty)]
            [(take!) `(EBox ,struct-ty)]))
        (state-set! ctx binder (bstate-live new-ver new-ty))
        (hash-set! rewritten expr (expression `(bang-op ,op ,old-ver ,new-ver ,old-ty ,new-ty ,args) source))
        (live-result (map (λ (t) (resolve ctx t)) inst-outputs))])]))
