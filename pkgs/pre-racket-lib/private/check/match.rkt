#lang racket/base

(require racket/list
         racket/match
         racket/set
         racket/string
         "../ast.rkt"
         (only-in "../refine.rkt" pred-eq)
         "../structs.rkt"
         "../types.rkt"
         "context.rkt"
         "unify.rkt")

(provide infer-kernel-match
         compile-base-match)

(define (infer-kernel-match ctx expr scrutinee scrutinee-res arms env source expected reachable? gamma)
  (define resolved-matches (check-ctx-resolved-matches ctx))
  (define state-cell (check-ctx-state-cell ctx))
  (define extra-gamma-cell (check-ctx-extra-gamma-cell ctx))
  (define scrutinee-dead? (result-dead? scrutinee-res))
  (define scrutinee-types (check-result-types scrutinee-res))
  (cond
    [(not (result-has-shape? scrutinee-res))
     (hash-set! resolved-matches expr '())
     (dead-result)]
    [(and (= (length scrutinee-types) 1) (unknown? (resolve ctx (car scrutinee-types))))
     (raise-syntax-error 'pre-racket "match: cannot infer scrutinee type; add a type annotation" source)]
    [(and (= (length scrutinee-types) 1) (uninhabited-type? (resolve ctx (car scrutinee-types))))
     (unless (null? arms)
       (raise-syntax-error 'pre-racket "match on uninhabited type 0 requires 0 branches" source))
     (hash-set! resolved-matches expr '())
     (dead-result)]
    [(and (= (length scrutinee-types) 1)
          (let ([t (resolve ctx (car scrutinee-types))])
            (or (match t [`(⊕ ,_ ...) #t] [_ #f])
                (and (exact-nonnegative-integer? t) (>= t 1)))))
     (define sum-type (resolve ctx (car scrutinee-types)))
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
            (define branch-gamma (gamma-add-binder ctx gamma binder arm-type))
            (define arm-body (variant-arm-body arm))
            (define target (combine-expected ctx expected (widen-sibling-hint ctx branch-expected)))
            (set-box! state-cell (hash-set pre-state binder (bstate-live binder arm-type)))
            (set-box! extra-gamma-cell pre-extra)
            (define actual-res (ctx-infer ctx arm-body branch-env target reachable? branch-gamma))
            (define post-arm-state (hash-remove (unbox state-cell) binder))
            (define post-arm-extra (unbox extra-gamma-cell))
            (define actual-live
              (if (result-dead? actual-res)
                  'dead
                  (coerce-expected-results! ctx expected (check-result-types actual-res) arm-body
                                            (current-gamma ctx branch-gamma) reachable?
                                            (variant-arm-source arm) "match branch result")))
            (define next-merged
              (merge-branch-types ctx branch-expected actual-live (variant-arm-source arm) "match branch result"))
            (values next-merged
                    (cons (list arm-body (result-dead? actual-res) post-arm-state post-arm-extra (variant-arm-source arm))
                          entries))))
        (define-values (joined-state joined-extra join-decls moves-by-expr)
          (join-branch-states! ctx pre-state pre-extra (reverse branch-entries-rev) source "match" reachable? gamma))
        (set-box! state-cell joined-state)
        (set-box! extra-gamma-cell joined-extra)
        (for ([(bexpr moves) (in-hash moves-by-expr)])
          (wrap-branch-moves! ctx bexpr moves))
        (wrap-with-locals! ctx expr join-decls)
        (if (or (not merged) (eq? merged 'dead))
            (dead-result)
            (live-result merged))])]
    [else
     (if (= (length scrutinee-types) 1)
         (raise-syntax-error 'pre-racket
                             (format "match requires a sum or finite type scrutinee, got ~s"
                                     (type-datum (resolve ctx (car scrutinee-types))))
                             source)
         (raise-syntax-error 'pre-racket
                             (format "match requires a single-value scrutinee, got ~a value(s)"
                                     (length scrutinee-types))
                             source))]))

(define (compile-base-match ctx expr scrutinee scrutinee-res arms env source expected reachable? gamma pre-scrut-state pre-scrut-extra)
  (define operations (check-ctx-operations ctx))
  (define state-cell (check-ctx-state-cell ctx))
  (define extra-gamma-cell (check-ctx-extra-gamma-cell ctx))
  (define rewritten (check-ctx-rewritten ctx))
  (define scrutinee-types (check-result-types scrutinee-res))
  (cond
    [(not (result-has-shape? scrutinee-res))
     (rewrite-dead-match! ctx expr scrutinee source expected)]
    [(and (= (length scrutinee-types) 1) (unknown? (resolve ctx (car scrutinee-types))))
     (raise-syntax-error 'pre-racket "match: cannot infer scrutinee type; add a type annotation" source)]
    [(not (= (length scrutinee-types) 1))
     (raise-syntax-error 'pre-racket
                         (format "match requires a single-value scrutinee, got ~a value(s)"
                                 (length scrutinee-types))
                         source)]
    [(uninhabited-type? (resolve ctx (car scrutinee-types)))
     (unless (null? arms)
       (raise-syntax-error 'pre-racket "match on uninhabited type 0 requires 0 branches" source))
     (rewrite-dead-match! ctx expr scrutinee source expected)]
    [else
     ;; Phase 1: Validate and resolve every source pattern once (including clauses
     ;; after wildcards), performing constructor lookup, View field projection,
     ;; tag bounds, 0-arm checks, and list arity validation upfront.
     (define (resolve-pattern! pat pat-type fallback-src)
       (define T (resolve ctx pat-type))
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
             (define elem-vars (for/list ([_ (in-list subpats)]) (fresh-unknown! ctx)))
             (unify! ctx `(List ,@elem-vars) T pat-src "match list pattern")
             (resolve-pattern! pat (resolve ctx T) fallback-src)]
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
                 (values param-name (fresh-unknown! ctx))))
             (define-values (_field-types outs) (signature-parts (substitute-type arrow subs)))
             (unify! ctx (car outs) T pat-src (format "match pattern ~a" ctor))
             (resolve-pattern! pat (resolve ctx T) fallback-src)]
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
                 [(? (λ (x) (or (eq? x 'i32) (word-refine-type? x))))
                  (raise-syntax-error 'pre-racket
                                      "expected integer literal, _, or variable in i32 match"
                                      pat-src)]
                 [_ (raise-syntax-error 'pre-racket
                                        (format "cannot destructure type ~s in match" (type-datum T))
                                        pat-src)]))
             (define raw-fields (nominal-instantiated-fields head args))
             (define field-types (if viewing? (map view-project raw-fields) raw-fields))
             (define expected-ctor (lookup-struct-pack-ctor ctx head))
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
             (unless (or (eq? T 'i32) (word-refine-type? T))
               (raise-syntax-error 'pre-racket
                                   (format "integer literal pattern does not match type ~s" (type-datum T))
                                   pat-src))
             (rpat-lit v pat-src)]
            [else
             (raise-syntax-error 'pre-racket "unsupported literal pattern" pat-src)])]
         [_ (raise-syntax-error 'pre-racket "unsupported match pattern" fallback-src)]))

     (define initial-scr-type (resolve ctx (car scrutinee-types)))
     (define init-rows
       (for/list ([arm (in-list arms)])
         (match-define (variant-arm _ pats arm-body arm-src) arm)
         (list (list (resolve-pattern! (car pats) initial-scr-type arm-src)) arm-body arm-src)))
     (define scr-type (resolve ctx (car scrutinee-types)))
     ;; Reuse a variable scrutinee directly unless it is linear (or unresolved)
     ;; and the first row is a top-level `_` wildcard, which would otherwise drop
     ;; the scrutinee before check-linearity can enforce use-after-consume and
     ;; non-droppability.
     (define top-wildcard?
       (and (pair? init-rows)
            (rpat-wild? (car (car (car init-rows))))))
     (define existing-var
       (and (or (not top-wildcard?)
                (and (not (unresolved? ctx scr-type))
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
             (define T (resolve ctx (list-ref col-types j)))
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
        (rewrite-dead-match! ctx expr scrutinee source expected)]
       [existing-var
        ;; A bare variable has no evaluation effects to preserve. Let the
        ;; decision tree account for its actual uses (not the type probe).
        (set-box! state-cell pre-scrut-state)
        (set-box! extra-gamma-cell pre-scrut-extra)
        (hash-set! rewritten expr tree)
        (ctx-infer ctx tree env expected reachable? gamma)]
       [else
        ;; The scrutinee already has a checked type and an elaborated RHS.
        ;; Bind that result with the ordinary let facts, then check just the
        ;; decision tree. Re-inferring the RHS would replay SSA joins and
        ;; other edits on the same AST nodes.
        (define rv (hash-ref (check-ctx-expr-vals ctx) scrutinee #f))
        (define bf (hash-ref (check-ctx-bool-facts ctx) scrutinee 'none))
        (unless (eq? bf 'none)
          (hash-set! (check-ctx-binder-bool-facts ctx) scr-var bf))
        (define body-gamma0
          (gamma-add-binder ctx (current-gamma ctx gamma) scr-var scr-type))
        (define body-gamma
          (if rv (cons (pred-eq (lin-var scr-var) rv) body-gamma0) body-gamma0))
        (state-set! ctx scr-var (bstate-live scr-var scr-type))
        (define body-res
          (ctx-infer ctx tree (hash-set env scr-var scr-type) expected reachable? body-gamma))
        (define post-gamma (current-gamma ctx body-gamma))
        (state-remove! ctx scr-var)
        (define res
          (if (result-dead? body-res)
              (dead-result)
              (live-result (coerce-expected-results! ctx expected (check-result-types body-res)
                                                     tree post-gamma reachable? source "match result"))))
        (define full-expr (wrap-bind scr-var scrutinee tree source))
        (record-synth-expr! ctx full-expr res expected reachable?)
        (hash-set! rewritten expr full-expr)
        res])]))
