#lang racket/base

(require racket/list
         racket/match
         racket/set
         racket/string
         "../ast.rkt"
         "../structs.rkt"
         "../types.rkt")

(provide check-linearity)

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
