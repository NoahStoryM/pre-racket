#lang racket/base

(require racket/list
         racket/match
         "../ast.rkt"
         "../types.rkt"
         "context.rkt"
         "primitives.rkt"
         "unify.rkt")

(provide check-list-cons
         check-list-split-at
         check-list-append
         check-list-append*
         check-list-flatten
         check-list-cxr)

(define (infer-single ctx infer-proc arg env context [want #f] [reachable? #t] [gamma '()])
  (define res
    (parameterize ([(check-ctx-current-tail-loop ctx) #f])
      (infer-proc arg env (and want (list want)) reachable? gamma)))
  (cond
    [(not (result-has-shape? res)) res]
    [(= (length (check-result-types res)) 1) res]
    [else
     (raise-syntax-error 'pre-racket
                         (format "~a: expected 1 value, got ~a"
                                 context (length (check-result-types res)))
                         (expression-source arg))]))

(define (make-var-expr ctx b ty is-dead? live? src)
  (record-synth-expr! ctx
                      (expression `(var ,b) src)
                      (check-result is-dead? (list ty))
                      #f
                      live?))

(define (make-l2v-expr ctx arg elem-types is-dead? live? src)
  (record-synth-expr! ctx
                      (expression `(list->values ,arg) src)
                      (check-result is-dead? elem-types)
                      #f
                      live?))

(define (elaborate-dead-sequence ctx expr args source expected)
  (cond
    [(null? args)
     (define u (record-synth-expr! ctx (expression '(list ()) source) (dead-result) expected #f))
     (hash-set! (check-ctx-rewritten ctx) expr u)
     (dead-result)]
    [else
     (define tmps (for/list ([a (in-list args)]) (binding (gensym 'ld) (expression-source a))))
     (define leaf (record-synth-expr! ctx (expression `(var ,(last tmps)) source) (dead-result) expected #f))
     (define full
       (for/fold ([acc leaf])
                 ([tmp (in-list (reverse tmps))] [a (in-list (reverse args))])
         (record-synth-expr! ctx
                             (expression `(let-values ,(list tmp) #f ,a ,acc) source)
                             (dead-result)
                             expected
                             #f)))
     (hash-set! (check-ctx-rewritten ctx) expr full)
     (dead-result)]))

(define (extract-list-elems ctx ty op-label arg-label src)
  (match (walk-norm ctx ty)
    [`(List ,elems ...) elems]
    [other
     (raise-syntax-error 'pre-racket
                         (format "~a: ~a must be a (List ...) type, got ~s"
                                 op-label arg-label (type-datum (resolve ctx other)))
                         src)]))

;; (cons x xs) : A × (List T1 ... Tn) -> (List A T1 ... Tn)
(define (check-list-cons ctx infer-proc expr x-expr xs-expr source env expected reachable? gamma)
  (define-values (want-head want-tail)
    (match expected
      [(list (app (λ (t) (walk-norm ctx t)) `(List ,wh ,wt ...)))
       (values wh `(List ,@wt))]
      [_ (values #f #f)]))
  (define x-res (infer-single ctx infer-proc x-expr env "cons argument 1" want-head reachable? gamma))
  (define xs-live? (and reachable? (not (result-dead? x-res))))
  (define xs-res (infer-single ctx infer-proc xs-expr env "cons argument 2" want-tail xs-live? gamma))
  (cond
    [(or (not (result-has-shape? x-res)) (not (result-has-shape? xs-res)))
     (when (result-has-shape? xs-res)
       (extract-list-elems ctx (car (check-result-types xs-res))
                           "cons" "second argument" (expression-source xs-expr)))
     (elaborate-dead-sequence ctx expr (list x-expr xs-expr) source expected)]
    [else
     (define x-raw-ty (car (check-result-types x-res)))
     (define x-ty
       (if (and want-head
                (word-refine-type? (walk-norm ctx want-head))
                (or (word-refine-type? (walk-norm ctx x-raw-ty)) (eq? (walk-norm ctx x-raw-ty) 'i32)))
           (begin
             (check-subtype! ctx want-head x-raw-ty x-expr gamma reachable?
                             (expression-source x-expr) "cons argument 1")
             want-head)
           x-raw-ty))
     (define elem-types
       (extract-list-elems ctx (car (check-result-types xs-res))
                           "cons" "second argument" (expression-source xs-expr)))
     (define overall-dead? (or (result-dead? x-res) (result-dead? xs-res)))
     (define overall-live? (and reachable? (not overall-dead?)))
     (define res-ty `(List ,x-ty ,@elem-types))
     (define final-res (check-result overall-dead? (list res-ty)))
     (define tx (binding (gensym 'ch) (expression-source x-expr)))
     (define ts (for/list ([_ (in-list elem-types)]) (binding (gensym 'ct) (expression-source xs-expr))))
     (define elem-vars
       (cons (make-var-expr ctx tx x-ty overall-dead? overall-live? source)
             (for/list ([b (in-list ts)] [t (in-list elem-types)])
               (make-var-expr ctx b t overall-dead? overall-live? source))))
     (define list-expr
       (record-synth-expr! ctx (expression `(list ,elem-vars) source) final-res expected overall-live?))
     (define l2v-expr
       (make-l2v-expr ctx xs-expr elem-types (result-dead? xs-res) xs-live? (expression-source xs-expr)))
     (define inner-let
       (record-synth-expr! ctx
                           (expression `(let-values ,ts #f ,l2v-expr ,list-expr) source)
                           final-res expected xs-live?))
     (define outer-let
       (record-synth-expr! ctx
                           (expression `(let-values ,(list tx) #f ,x-expr ,inner-let) source)
                           final-res expected reachable?))
     (hash-set! (check-ctx-rewritten ctx) expr outer-let)
     final-res]))

;; (split-at xs k) : (List T1 ... Tn) -> (Values (List T1 ... Tk) (List Tk+1 ... Tn))
;;                   (View (List T1 ... Tn)) already normalizes via walk-norm to (List (View T1) ... (View Tn)).
(define (check-list-split-at ctx infer-proc expr xs-expr k source env expected reachable? gamma)
  (define xs-hint
    (match expected
      [(list (app (λ (t) (walk-norm ctx t)) `(List ,ls ...))
             (app (λ (t) (walk-norm ctx t)) `(List ,rs ...)))
       #:when (= (length ls) k)
       `(List ,@ls ,@rs)]
      [_ #f]))
  (define xs-res (infer-single ctx infer-proc xs-expr env "split-at argument 1" xs-hint reachable? gamma))
  (cond
    [(not (result-has-shape? xs-res))
     (hash-set! (check-ctx-rewritten ctx) expr xs-expr)
     (dead-result)]
    [else
     (define xs-ty (car (check-result-types xs-res)))
     (define elem-types
       (match (walk-norm ctx xs-ty)
         [`(List ,elems ...) elems]
         [other
          (raise-syntax-error 'pre-racket
                              (format "split-at: first argument must be a (List ...) or (View (List ...)) type, got ~s"
                                      (type-datum (resolve ctx other)))
                              (expression-source xs-expr))]))
     (define n (length elem-types))
     (when (> k n)
       (raise-syntax-error 'pre-racket
                           (format "split-at: index ~a out of bounds for List of length ~a" k n)
                           source))
     (define left-tys (take elem-types k))
     (define right-tys (drop elem-types k))
     (define is-dead? (result-dead? xs-res))
     (define live? (and reachable? (not is-dead?)))
     (define left-ty `(List ,@left-tys))
     (define right-ty `(List ,@right-tys))
     (define final-res (check-result is-dead? (list left-ty right-ty)))
     (define tmps (for/list ([_ (in-list elem-types)]) (binding (gensym 'sp) source)))
     (define left-vars
       (for/list ([b (in-list (take tmps k))] [t (in-list left-tys)])
         (make-var-expr ctx b t is-dead? live? source)))
     (define right-vars
       (for/list ([b (in-list (drop tmps k))] [t (in-list right-tys)])
         (make-var-expr ctx b t is-dead? live? source)))
     (define left-list
       (record-synth-expr! ctx (expression `(list ,left-vars) source)
                           (check-result is-dead? (list left-ty)) #f live?))
     (define right-list
       (record-synth-expr! ctx (expression `(list ,right-vars) source)
                           (check-result is-dead? (list right-ty)) #f live?))
     (define vals-expr
       (record-synth-expr! ctx (expression `(values ,(list left-list right-list)) source)
                           final-res expected live?))
     (define l2v-expr
       (make-l2v-expr ctx xs-expr elem-types is-dead? reachable? (expression-source xs-expr)))
     (define full
       (record-synth-expr! ctx (expression `(let-values ,tmps #f ,l2v-expr ,vals-expr) source)
                           final-res expected reachable?))
     (hash-set! (check-ctx-rewritten ctx) expr full)
     final-res]))

;; (append xs ...)
(define (check-list-append ctx infer-proc expr args source env expected reachable? gamma)
  (cond
    [(null? args)
     (define-values (_in-types out-types)
       (signature-parts
        (instantiate-builtin-type-descriptor
         (hash-ref builtin-type-descriptors 'append)
         (hasheq 'P '()))))
     (define final-res (live-result out-types))
     (define empty-expr
       (record-synth-expr! ctx (expression '(list ()) source) final-res expected reachable?))
     (hash-set! (check-ctx-rewritten ctx) expr empty-expr)
     final-res]
    [else
     (define-values (res-rev live-rev any-dead?)
       (for/fold ([acc '()] [lives '()] [dead? #f]) ([a (in-list args)] [idx (in-naturals 1)])
         (define a-live? (and reachable? (not dead?)))
         (define r (infer-single ctx infer-proc a env (format "append argument ~a" idx) #f a-live? gamma))
         (values (cons r acc) (cons a-live? lives) (or dead? (result-dead? r)))))
     (define arg-results (reverse res-rev))
     (define arg-lives (reverse live-rev))
     (cond
       [(ormap (λ (r) (not (result-has-shape? r))) arg-results)
        (for ([a (in-list args)] [r (in-list arg-results)] [idx (in-naturals 1)])
          (when (result-has-shape? r)
            (extract-list-elems ctx (car (check-result-types r))
                                "append" (format "argument ~a" idx) (expression-source a))))
        (elaborate-dead-sequence ctx expr args source expected)]
       [else
        (define arg-elem-lists
          (for/list ([a (in-list args)] [r (in-list arg-results)] [idx (in-naturals 1)])
            (extract-list-elems ctx (car (check-result-types r))
                                "append" (format "argument ~a" idx) (expression-source a))))
        (define-values (_in-types out-types)
          (signature-parts
           (instantiate-builtin-type-descriptor
            (hash-ref builtin-type-descriptors 'append)
            (hasheq 'P arg-elem-lists))))
        (define all-elem-types (match (car out-types) [`(List ,es ...) es]))
        (define overall-live? (and reachable? (not any-dead?)))
        (define final-res (check-result any-dead? out-types))
        (define arg-tmp-lists
          (for/list ([a (in-list args)] [es (in-list arg-elem-lists)])
            (for/list ([_ (in-list es)]) (binding (gensym 'ap) (expression-source a)))))
        (define all-vars
          (for/list ([b (in-list (append* arg-tmp-lists))] [t (in-list all-elem-types)])
            (make-var-expr ctx b t any-dead? overall-live? source)))
        (define list-expr
          (record-synth-expr! ctx (expression `(list ,all-vars) source) final-res expected overall-live?))
        (define full
          (for/fold ([acc list-expr])
                    ([a (in-list (reverse args))]
                     [r (in-list (reverse arg-results))]
                     [a-live? (in-list (reverse arg-lives))]
                     [es (in-list (reverse arg-elem-lists))]
                     [tmps (in-list (reverse arg-tmp-lists))])
            (define l2v (make-l2v-expr ctx a es (result-dead? r) a-live? (expression-source a)))
            (record-synth-expr! ctx
                                (expression `(let-values ,tmps #f ,l2v ,acc) source)
                                final-res expected a-live?)))
        (hash-set! (check-ctx-rewritten ctx) expr full)
        final-res])]))

;; (append* xs ... xss)
(define (check-list-append* ctx infer-proc expr args source env expected reachable? gamma)
  (define-values (res-rev live-rev any-dead?)
    (for/fold ([acc '()] [lives '()] [dead? #f]) ([a (in-list args)] [idx (in-naturals 1)])
      (define a-live? (and reachable? (not dead?)))
      (define r (infer-single ctx infer-proc a env (format "append* argument ~a" idx) #f a-live? gamma))
      (values (cons r acc) (cons a-live? lives) (or dead? (result-dead? r)))))
  (define arg-results (reverse res-rev))
  (define arg-lives (reverse live-rev))
  (define prefix-args (drop-right args 1))
  (define prefix-results (drop-right arg-results 1))
  (define prefix-lives (drop-right arg-lives 1))
  (define last-arg (last args))
  (define last-res (last arg-results))
  (define last-live? (last arg-lives))
  (define (extract-xss-elems r)
    (define outer-elems
      (match (walk-norm ctx (car (check-result-types r)))
        [`(List ,es ...) es]
        [other
         (raise-syntax-error 'pre-racket
                             (format "append*: last argument must be a (List ...) of Lists, got ~s"
                                     (type-datum (resolve ctx other)))
                             (expression-source last-arg))]))
    (for/list ([outer-ty (in-list outer-elems)] [j (in-naturals 1)])
      (match (walk-norm ctx outer-ty)
        [`(List ,ies ...) ies]
        [other
         (raise-syntax-error 'pre-racket
                             (format "append*: element ~a of last argument must be a (List ...) type, got ~s"
                                     j (type-datum (resolve ctx other)))
                             (expression-source last-arg))])))
  (cond
    [(ormap (λ (r) (not (result-has-shape? r))) arg-results)
     (for ([a (in-list prefix-args)] [r (in-list prefix-results)] [idx (in-naturals 1)])
       (when (result-has-shape? r)
         (extract-list-elems ctx (car (check-result-types r))
                             "append*" (format "argument ~a" idx) (expression-source a))))
     (when (result-has-shape? last-res)
       (extract-xss-elems last-res))
     (elaborate-dead-sequence ctx expr args source expected)]
    [else
     (define prefix-elem-lists
       (for/list ([a (in-list prefix-args)] [r (in-list prefix-results)] [idx (in-naturals 1)])
         (extract-list-elems ctx (car (check-result-types r))
                             "append*" (format "argument ~a" idx) (expression-source a))))
     (define inner-elem-lists (extract-xss-elems last-res))
     (define outer-elem-types
       (match (walk-norm ctx (car (check-result-types last-res)))
         [`(List ,es ...) es]))
     (define-values (_in-types out-types)
       (signature-parts
        (instantiate-builtin-type-descriptor
         (hash-ref builtin-type-descriptors 'append*)
         (hasheq 'P prefix-elem-lists 'Q inner-elem-lists))))
     (define all-elem-types (match (car out-types) [`(List ,es ...) es]))
     (define overall-live? (and reachable? (not any-dead?)))
     (define final-res (check-result any-dead? out-types))
     (define prefix-tmp-lists
       (for/list ([a (in-list prefix-args)] [es (in-list prefix-elem-lists)])
         (for/list ([_ (in-list es)]) (binding (gensym 'as) (expression-source a)))))
     (define outer-tmps
       (for/list ([_ (in-list outer-elem-types)]) (binding (gensym 'ao) (expression-source last-arg))))
     (define inner-tmp-lists
       (for/list ([es (in-list inner-elem-lists)])
         (for/list ([_ (in-list es)]) (binding (gensym 'ai) (expression-source last-arg)))))
     (define all-tmps (append (append* prefix-tmp-lists) (append* inner-tmp-lists)))
     (define all-vars
       (for/list ([b (in-list all-tmps)] [t (in-list all-elem-types)])
         (make-var-expr ctx b t any-dead? overall-live? source)))
     (define list-expr
       (record-synth-expr! ctx (expression `(list ,all-vars) source) final-res expected overall-live?))
     ;; Unpack each inner list u_j from xss
     (define after-inners
       (for/fold ([acc list-expr])
                 ([u (in-list (reverse outer-tmps))]
                  [uty (in-list (reverse outer-elem-types))]
                  [ies (in-list (reverse inner-elem-lists))]
                  [itmps (in-list (reverse inner-tmp-lists))])
         (define u-var (make-var-expr ctx u uty any-dead? overall-live? (expression-source last-arg)))
         (define u-l2v (make-l2v-expr ctx u-var ies any-dead? overall-live? (expression-source last-arg)))
         (record-synth-expr! ctx
                             (expression `(let-values ,itmps #f ,u-l2v ,acc) source)
                             final-res expected overall-live?)))
     ;; Unpack xss itself
     (define last-l2v
       (make-l2v-expr ctx last-arg outer-elem-types (result-dead? last-res) last-live? (expression-source last-arg)))
     (define after-last
       (record-synth-expr! ctx
                           (expression `(let-values ,outer-tmps #f ,last-l2v ,after-inners) source)
                           final-res expected overall-live?))
     ;; Unpack prefix lists left-to-right
     (define full
       (for/fold ([acc after-last])
                 ([a (in-list (reverse prefix-args))]
                  [r (in-list (reverse prefix-results))]
                  [a-live? (in-list (reverse prefix-lives))]
                  [es (in-list (reverse prefix-elem-lists))]
                  [tmps (in-list (reverse prefix-tmp-lists))])
         (define l2v (make-l2v-expr ctx a es (result-dead? r) a-live? (expression-source a)))
         (record-synth-expr! ctx
                             (expression `(let-values ,tmps #f ,l2v ,acc) source)
                             final-res expected a-live?)))
     (hash-set! (check-ctx-rewritten ctx) expr full)
     final-res]))

;; (flatten x)
;; Recursively flattens nested (List ...) values left-to-right.
;; Does not recurse into struct, Box, ⊕, Slice, non-List View, or uninstantiated type variables.
(define (check-list-flatten ctx infer-proc expr x-expr source env expected reachable? gamma)
  (define x-res (infer-single ctx infer-proc x-expr env "flatten argument 1" #f reachable? gamma))
  (cond
    [(not (result-has-shape? x-res))
     (hash-set! (check-ctx-rewritten ctx) expr x-expr)
     (dead-result)]
    [else
     (define x-ty (car (check-result-types x-res)))
     (define is-dead? (result-dead? x-res))
     (define live? (and reachable? (not is-dead?)))
     (define (flatten-node node-expr node-ty [fresh-binder #f])
       (define norm-ty (walk-norm ctx node-ty))
       (cond
         [(unknown? norm-ty)
          (raise-syntax-error 'pre-racket
                              "flatten: cannot determine whether type is a List; add a type annotation"
                              source)]
         [(match norm-ty [`(List ,es ...) es] [_ #f])
          => (λ (elem-types)
               (define tmps (for/list ([_ (in-list elem-types)]) (binding (gensym 'fl) source)))
               (define l2v (make-l2v-expr ctx node-expr elem-types is-dead? live? source))
               (define-values (sub-wraps-rev sub-leaves-rev sub-types-rev)
                 (for/fold ([ws '()] [ls '()] [ts '()])
                           ([b (in-list tmps)] [ety (in-list elem-types)])
                   (define bvar (make-var-expr ctx b ety is-dead? live? source))
                   (define-values (sw sl st) (flatten-node bvar ety b))
                   (values (cons sw ws) (cons sl ls) (cons st ts))))
               (define sub-wraps (reverse sub-wraps-rev))
               (define leaf-binders (append* (reverse sub-leaves-rev)))
               (define leaf-types (append* (reverse sub-types-rev)))
               (define (wrap body final-res)
                 (define inner
                   (for/fold ([acc body]) ([sw (in-list (reverse sub-wraps))])
                     (sw acc final-res)))
                 (record-synth-expr! ctx
                                     (expression `(let-values ,tmps #f ,l2v ,inner) source)
                                     final-res expected reachable?))
               (values wrap leaf-binders leaf-types))]
         [else
          ;; Only use the direct-binder shortcut for a binder we synthesized.
          ;; A source variable may have been rewritten to a new SSA version.
          (if fresh-binder
              (values (λ (body _final-res) body) (list fresh-binder) (list node-ty))
              (let ([tmp (binding (gensym 'fl) source)])
                (define (wrap body final-res)
                  (record-synth-expr! ctx
                                      (expression `(let-values ,(list tmp) #f ,node-expr ,body) source)
                                      final-res expected reachable?))
                (values wrap (list tmp) (list node-ty))))]))
     (define-values (wrap leaf-binders leaf-types) (flatten-node x-expr x-ty))
     (define-values (_in-types out-types)
       (signature-parts
        (instantiate-builtin-type-descriptor
         (hash-ref builtin-type-descriptors 'flatten)
         (hasheq 'tree x-ty 'A leaf-types)
         #:normalize (λ (t) (walk-norm ctx t))
         #:on-unknown (λ (_)
                        (raise-syntax-error 'pre-racket
                                            "flatten: cannot determine whether type is a List; add a type annotation"
                                            source)))))
     (define final-res (check-result is-dead? out-types))
     (define leaf-vars
       (for/list ([b (in-list leaf-binders)] [t (in-list leaf-types)])
         (make-var-expr ctx b t is-dead? live? source)))
     (define list-expr
       (record-synth-expr! ctx (expression `(list ,leaf-vars) source) final-res expected live?))
     (define full (wrap list-expr final-res))
     (hash-set! (check-ctx-rewritten ctx) expr full)
     final-res]))

;; c[ad]{1,4}r (car, cdr, caar, ..., cddddr)
(define (check-list-cxr ctx infer-proc expr op x-expr source env expected reachable? gamma)
  (define steps (cxr-steps op))
  (define x-res (infer-single ctx infer-proc x-expr env (format "~a argument 1" op) #f reachable? gamma))
  (cond
    [(not (result-has-shape? x-res))
     (hash-set! (check-ctx-rewritten ctx) expr x-expr)
     (dead-result)]
    [else
     (define is-dead? (result-dead? x-res))
     (define live? (and reachable? (not is-dead?)))
     (define-values (wrappers-rev final-expr final-ty)
       (for/fold ([ws '()] [cur-expr x-expr] [cur-ty (car (check-result-types x-res))])
                 ([step (in-list steps)])
         (define elem-types
           (match (walk-norm ctx cur-ty)
             [`(List ,es ...) es]
             [other
              (raise-syntax-error 'pre-racket
                                  (format "~a: expected a (List ...) or (View (List ...)) type, got ~s"
                                          op (type-datum (resolve ctx other)))
                                  source)]))
         (when (null? elem-types)
           (raise-syntax-error 'pre-racket
                               (format "~a: cannot apply to empty (List)" op)
                               source))
         (define head-ty (car elem-types))
         (define tail-tys (cdr elem-types))
         (define discarded-tys (if (eq? step 'a) tail-tys (list head-ty)))
         (for ([dty (in-list discarded-tys)])
           (define rt (resolve ctx dty))
           (cond
             [(unresolved? ctx rt)
              (add-copy-check! ctx (list expr op dty source live? #t))]
             [(and live? (not (unrestricted-type? rt)))
              (raise-syntax-error 'pre-racket
                                  (format "~a: cannot discard non-Copy element of type ~s; use match or split-at to preserve linear elements"
                                          op (type-datum rt))
                                  source)]))
         (define tmps (for/list ([_ (in-list elem-types)]) (binding (gensym 'cx) source)))
         (define l2v (make-l2v-expr ctx cur-expr elem-types is-dead? live? source))
         (define-values (next-expr next-ty)
           (if (eq? step 'a)
               (values (make-var-expr ctx (car tmps) head-ty is-dead? live? source)
                       head-ty)
               (let* ([tail-vars (for/list ([b (in-list (cdr tmps))] [t (in-list tail-tys)])
                                   (make-var-expr ctx b t is-dead? live? source))]
                      [nty `(List ,@tail-tys)]
                      [le (record-synth-expr! ctx (expression `(list ,tail-vars) source)
                                              (check-result is-dead? (list nty)) #f live?)])
                 (values le nty))))
         (values (cons (list tmps l2v) ws) next-expr next-ty)))
     (define final-res (check-result is-dead? (list final-ty)))
     (define full
       (for/fold ([acc final-expr]) ([w (in-list wrappers-rev)])
         (match-define (list tmps l2v) w)
         (record-synth-expr! ctx
                             (expression `(let-values ,tmps #f ,l2v ,acc) source)
                             final-res expected reachable?)))
     (hash-set! (check-ctx-rewritten ctx) expr full)
     final-res]))
