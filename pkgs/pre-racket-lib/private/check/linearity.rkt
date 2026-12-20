#lang racket/base

(require racket/list
         racket/match
         racket/set
         racket/string
         "../ast.rkt"
         "../structs.rkt"
         "../types.rkt")

(provide check-linearity)

;; Track currently available linear bindings alongside unique straight-line
;; consumption sites (`syntax?` for a single known first consumption, or
;; `'multiple` when merged across distinct control-flow paths).
(struct lin-state (available consumed-at) #:transparent)

(define (check-linearity def inputs results resolved-matches loop-param-types version-owners)
  (define (dead? state) (eq? state 'dead))
  (define empty-state (lin-state (seteq) (hasheq)))
  (define linear-binders (mutable-seteq))
  (define (owner-of v) (hash-ref version-owners v v))

  (define (raise-already-consumed! binder source first-src)
    (if (and (syntax? first-src) (not (eq? first-src source)))
        (raise-syntax-error 'pre-racket
                            (format "linear binding already consumed: ~a" (binding-name binder))
                            source
                            #f
                            (list first-src))
        (raise-syntax-error 'pre-racket
                            (format "linear binding already consumed: ~a" (binding-name binder))
                            source)))

  (define (available-add state binders types)
    (for/fold ([avail (lin-state-available state)]
               [consumed (lin-state-consumed-at state)]
               #:result (lin-state avail consumed))
              ([binder (in-list binders)] [type (in-list types)] #:unless (unrestricted-type? type))
      (set-add! linear-binders binder)
      (values (set-add avail binder) (hash-remove consumed binder))))

  (define (consume-binder state binder source)
    (define avail (lin-state-available state))
    (define consumed (lin-state-consumed-at state))
    (if (set-member? avail binder)
        (lin-state (set-remove avail binder) (hash-set consumed binder source))
        (raise-already-consumed! binder source (hash-ref consumed binder #f))))

  (define (merge-consumed-at c1 c2)
    (for/fold ([acc c1]) ([(b v2) (in-hash c2)])
      (define v1 (hash-ref acc b #f))
      (cond
        [(and (syntax? v1) (eq? v1 v2)) acc]
        [else (hash-set acc b 'multiple)])))

  (define (show-bindings binders)
    (define names (sort (map binding-name (set->list binders)) symbol<?))
    (if (null? names) "(none)" (string-join (map symbol->string names) ", ")))

  (define (check-exit state binders)
    (define binder-set (for/seteq ([b (in-list binders)]) b))
    (for ([v (in-set (lin-state-available state))] #:when (set-member? binder-set (owner-of v)))
      (raise-syntax-error 'pre-racket
                          (format "unused linear binding: ~a" (binding-name v))
                          (binding-source v))))

  (define (merge-arms states error-message)
    (for/fold ([expected 'dead]) ([entry (in-list states)])
      (match-define (cons state arm-source) entry)
      (cond
        [(dead? state) expected]
        [(dead? expected) state]
        [(set=? (lin-state-available expected) (lin-state-available state))
         (lin-state (lin-state-available expected)
                    (merge-consumed-at (lin-state-consumed-at expected)
                                       (lin-state-consumed-at state)))]
        [else (raise-syntax-error 'pre-racket error-message arm-source)])))

  (define (use expr state)
    (if (dead? state)
        'dead
        (let ()
          (match-define (expression form source) expr)
          (match form
            [(or `(const ,_) `(bool ,_)) state]
            [`(var ,binder)
             (if (unrestricted-type? (car (hash-ref results expr)))
                 state
                 (consume-binder state binder source))]
            [`(ann ,value ,_) (use value state)]
            [`(set-version! ,new-ver ,val-ty ,rhs)
             (define after-rhs (use rhs state))
             (cond
               [(dead? after-rhs) 'dead]
               [new-ver (available-add after-rhs (list new-ver) (list val-ty))]
               [else after-rhs])]
            [`(bang-op ,_op ,old-ver ,new-ver ,old-ty ,new-ty ,args)
             (define after-acquire
               (if (unrestricted-type? old-ty)
                   state
                   (consume-binder state old-ver source)))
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
                 (for/fold ([avail (lin-state-available after-body)]
                            #:result (lin-state avail (lin-state-consumed-at after-body)))
                           ([mv (in-list moves)])
                   (match-define (cons v-join v-src) mv)
                   (if (set-member? avail v-src)
                       (begin
                         (set-add! linear-binders v-join)
                         (set-add (set-remove avail v-src) v-join))
                       avail)))]
            [`(view ,frozen-pairs ,body)
             (define-values (inner-avail frozen-linear)
               (for/fold ([avail (lin-state-available state)] [fl (seteq)]) ([pair (in-list frozen-pairs)])
                 (match-define (cons _inner outer) pair)
                 (cond
                   [(not (set-member? linear-binders outer))
                    (values avail fl)]
                   [(set-member? avail outer)
                    (values (set-remove avail outer) (set-add fl outer))]
                   [else
                    (raise-already-consumed! outer
                                             (binding-source outer)
                                             (hash-ref (lin-state-consumed-at state) outer #f))])))
             (define after-body (use body (lin-state inner-avail (lin-state-consumed-at state))))
             (if (dead? after-body)
                 'dead
                 (lin-state (set-union (lin-state-available after-body) frozen-linear)
                            (lin-state-consumed-at after-body)))]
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
                  [(set=? (lin-state-available after-yes) (lin-state-available after-no))
                   (lin-state (lin-state-available after-yes)
                              (merge-consumed-at (lin-state-consumed-at after-yes)
                                                 (lin-state-consumed-at after-no)))]
                  [else
                   (raise-syntax-error
                    'pre-racket
                    (format "if branches consume different linear bindings; then only: ~a; else only: ~a"
                            (show-bindings (set-subtract (lin-state-available after-no)
                                                         (lin-state-available after-yes)))
                            (show-bindings (set-subtract (lin-state-available after-yes)
                                                         (lin-state-available after-no))))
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
                (define loop-linear (available-add empty-state params ptypes))
                (define after-body (use body loop-linear))
                (cond
                  [(dead? after-body) 'dead]
                  [else
                   (unless (set-empty? (lin-state-available after-body))
                     (raise-syntax-error 'pre-racket
                                         (format "unused linear binding in named-let body: ~a"
                                                 (show-bindings (lin-state-available after-body)))
                                         source))
                   after-inits])])]
            [`(loop-call ,_lb ,args)
             (define after-args
               (for/fold ([st state]) ([arg (in-list args)])
                 (use arg st)))
             (unless (or (dead? after-args) (set-empty? (lin-state-available after-args)))
               (raise-syntax-error 'pre-racket
                                   (format "unused linear binding before loop back-edge: ~a"
                                           (show-bindings (lin-state-available after-args)))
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
  (define final-state (use body (available-add empty-state params inputs)))
  (unless (dead? final-state)
    (check-exit final-state params)
    (unless (set-empty? (lin-state-available final-state))
      (define leaked (car (set->list (lin-state-available final-state))))
      (raise-syntax-error 'pre-racket
                          (format "unused linear binding: ~a" (binding-name leaked))
                          (binding-source leaked)))))
