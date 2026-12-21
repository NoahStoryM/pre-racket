#lang racket/base

(require racket/list
         racket/match
         racket/set
         "ast.rkt"
         "structs.rkt"
         "refine.rkt"
         "types.rkt"
         "phase1-signature.rkt"
         "check/phase1-proof.rkt"
         "check/context.rkt"
         "check/primitives.rkt"
         "check/unify.rkt"
         "check/match.rkt"
         "check/bang.rkt"
         "check/for.rkt"
         "check/list.rkt"
         "check/linearity.rkt")

(provide check-module
         checked-drop-bytes
         (struct-out checked-module)
         checked-module-with-exports
         checked-module-export-names
         checked-module-entry-boundary?
         checked-module-exported?)

;; Keep all definitions available for internal calls and named evaluation.
;; Successful checking always records a concrete export policy. The base
;; constructor remains available for private evaluator fixtures; lowering
;; must not infer an export policy from a value made with that constructor.
(struct checked-entry checked-module (exports entry-boundary?) #:transparent)

(define (checked-module-with-exports checked exports)
  (match-define (checked-module defs ops results dead matches sizes) checked)
  (checked-entry defs ops results dead matches sizes exports #t))

(define (checked-module-export-names checked)
  (unless (checked-entry? checked)
    (error 'checked-ir "lowering requires a checked export policy"))
  (checked-entry-exports checked))

;; Preserve the existing lowering optimization boundary for explicit and
;; linked entries, independently of how many names their set contains.
(define (checked-module-entry-boundary? checked)
  (checked-entry-entry-boundary? checked))

(define (checked-module-exported? checked name)
  (or (not (checked-entry? checked))
      (set-member? (checked-entry-exports checked) (symbol->string name))))

;; A lowered release must have a verified size on the final node. Unlike
;; ordinary calls this writeback has no operand expression to query. Check
;; against its resolved pre-state, never a stale node or a guessed zero.
(define (checked-drop-bytes checked expr)
  (define recorded
    (hash-ref (checked-module-vector-sizes checked) expr
              (lambda () (error 'checked-ir "drop-empty-vector!: missing byte count"))))
  (match-define (list 'bang-op 'drop-empty-vector! _ #f
                      (list 'Slice (prov-root) elem _filled empty) #f '())
    (expression-form expr))
  (define cap (lin-constant? empty))
  (define layout (type-layout elem))
  ;; Emptiness was proved under the local refinement context. The filled
  ;; index need not be a literal zero. Only the allocation size is static.
  (unless (and (exact-nonnegative-integer? cap) layout
               (equal? recorded (* cap (layout-size layout))))
    (error 'checked-ir "drop-empty-vector!: inconsistent byte count ~e" recorded))
  recorded)

(define (check-module parsed
                      #:tier [tier (current-pre-racket-tier)]
                      #:imported-schemes [imported-schemes (hasheq)]
                      #:export-names [export-names #f])
  (parameterize ([current-pre-racket-tier tier])
    (match-define (program definitions operations) parsed)
    (define builtin-schemes
      (for/fold ([schemes primitive-types]) ([(name op) (in-hash operations)])
        (hash-set schemes name (nominal-operation-scheme op))))
    (define base-schemes
      (for/fold ([schemes builtin-schemes]) ([(name scheme) (in-hash imported-schemes)])
        (when (hash-has-key? primitive-types name)
          (raise-syntax-error 'pre-racket
                              (format "imported function ~a conflicts with a primitive" name)
                              #f))
        (when (hash-has-key? operations name)
          (raise-syntax-error 'pre-racket
                              (format "imported function ~a conflicts with a nominal operation" name)
                              #f))
        (hash-set schemes name scheme)))
    (define schemes
      (for/fold ([schemes base-schemes]) ([def (in-list definitions)])
        (define name (definition-name def))
        (when (hash-has-key? primitive-types name)
          (raise-syntax-error 'pre-racket "cannot redefine a primitive" (definition-source def)))
        (when (hash-has-key? imported-schemes name)
          (raise-syntax-error 'pre-racket
                              (format "cannot redefine imported function: ~a" name)
                              (definition-source def)))
        (hash-set schemes name (definition-scheme def))))
    (define results (make-hasheq))
    (define dead (make-hasheq))
    (define resolved-matches (make-hasheq))
    (define vector-sizes (make-hasheq))
    ;; A Boolean observation may occur inside an i32 refinement too. The
    ;; normalized truth wrapper identifies that requirement without enabling
    ;; snapshot tracking for ordinary unrefined Boolean programs.
    (define (predicate-uses-Boolean? p)
      (match p
        [`(truth ,_) #t]
        [(cons a d) (or (predicate-uses-Boolean? a) (predicate-uses-Boolean? d))]
        [_ #f]))
    (define (mentions-Boolean-refine? node)
      (match node
        [`(Refine Boolean ,_ ,_) #t]
        [`(Refine i32 ,_ ,pred) (predicate-uses-Boolean? pred)]
        [(expression form _) (mentions-Boolean-refine? form)]
        [(variant-arm _ _ body _) (mentions-Boolean-refine? body)]
        [(seq-range start end step _) (mentions-Boolean-refine? (list start end step))]
        [(seq-in-vector vec start stop _) (mentions-Boolean-refine? (list vec start stop))]
        [(seq-expr expr _) (mentions-Boolean-refine? expr)]
        [(? call-contract? c) (mentions-Boolean-refine? (call-contract-arrow c))]
        [(cons a d) (or (mentions-Boolean-refine? a)
                        (mentions-Boolean-refine? d))]
        [_ #f]))
    (define Boolean-values?
      (for/or ([def (in-list definitions)])
        (or (mentions-Boolean-refine? (definition-scheme def))
            (mentions-Boolean-refine? (definition-body def)))))
    (define phase1?
      (or Boolean-values?
          (for/or ([def (in-list definitions)])
            (define-values (_ arrow) (scheme-parts (definition-scheme def)))
            (call-contract? arrow))))
    (define (uses-word-contract? node)
      (match node
        [(expression (and form (list (or 'call 'inst-call) name _ ...)) _)
         (or (let ([scheme (hash-ref schemes name #f)])
               (and scheme (let-values ([(_ arrow) (scheme-parts scheme)])
                             (call-contract? arrow))))
             (uses-word-contract? form))]
        [(expression form _) (uses-word-contract? form)]
        [(variant-arm _ _ body _) (uses-word-contract? body)]
        [(seq-range start end step _) (uses-word-contract? (list start end step))]
        [(seq-in-vector vec start stop _) (uses-word-contract? (list vec start stop))]
        [(seq-expr expr _) (uses-word-contract? expr)]
        [(cons a d) (or (uses-word-contract? a) (uses-word-contract? d))]
        [_ #f]))
    (define checked-defs
      (for/list ([def (in-list definitions)])
        (define-values (param-types def* loop-param-types version-owners)
          (check-types def schemes operations results dead resolved-matches vector-sizes
                       (and phase1?
                            (let-values ([(_ arrow) (scheme-parts (definition-scheme def))])
                              (or Boolean-values?
                                  (call-contract? arrow)
                                  (uses-word-contract? (definition-body def)))))))
        (check-linearity def* param-types results resolved-matches loop-param-types version-owners)
        def*))
    (define exports
      (or export-names
          (for/set ([def (in-list checked-defs)]
                    #:when (scalar-export-scheme? (definition-scheme def)))
            (symbol->string (definition-name def)))))
    (define erased
      (if phase1?
          (for/list ([def (in-list checked-defs)])
            (struct-copy definition def [scheme (erase-contract-scheme (definition-scheme def))]))
          checked-defs))
    (checked-entry erased operations results dead resolved-matches vector-sizes
                   exports (and export-names #t))))

(define (check-types def schemes operations results dead resolved-matches vector-sizes phase1?)
  (match-define (definition name fixed-params rest-param scheme body _) def)
  (define params (if rest-param (append fixed-params (list rest-param)) fixed-params))
  (define-values (type-bindings arrow) (scheme-parts scheme))
  (define rigid-types
    (for/hasheq ([binding (in-list type-bindings)])
      (match-define `(,bname : ,kind) binding)
      (values bname
              (cond
                [(eq? kind 'Nat) (lin-var (rigid bname 'Nat))]
                [(eq? kind 'Prov) (rigid bname 'Prov)]
                [else (rigid bname kind)]))))
  (define ctx
    (make-check-ctx schemes operations results dead resolved-matches vector-sizes rigid-types))
  (define rewritten (check-ctx-rewritten ctx))
  (define current-rigid-types (check-ctx-current-rigid-types ctx))
  (define links (check-ctx-links ctx))
  (define nat-origins (check-ctx-nat-origins ctx))
  (define current-split-kappa (check-ctx-current-split-kappa ctx))
  (define current-frozen (check-ctx-current-frozen ctx))
  (define current-tail-loop (check-ctx-current-tail-loop ctx))
  (define current-loop-inaccessible (check-ctx-current-loop-inaccessible ctx))
  (define current-deferred-refines (check-ctx-current-deferred-refines ctx))
  (define current-loop-immutable (check-ctx-current-loop-immutable ctx))
  (define state-cell (check-ctx-state-cell ctx))
  (define extra-gamma-cell (check-ctx-extra-gamma-cell ctx))
  (define version-owners (check-ctx-version-owners ctx))
  (define loop-param-types (check-ctx-loop-param-types ctx))
  (define expr-vals (check-ctx-expr-vals ctx))
  (define bool-facts (check-ctx-bool-facts ctx))
  (define binder-bool-facts (check-ctx-binder-bool-facts ctx))

  ;; Proof-only snapshots keyed by source computations. No generated loads, calls,
  ;; copies or output slots. The usual SSA variable identity and left-to-right
  ;; inference supply the observations; fresh unknowns describe unread results.
  (define tuple-vals (and phase1? (make-hasheq)))
  (define proof-contexts (and phase1? (make-hasheq)))
  (define rest-observations (and phase1? (make-hasheq)))
  (define entry-rest '())
  (define (observation-sort t)
    (phase1-observation-sort (walk-norm ctx t)))
  (define (i32-observation-type? t)
    (eq? (observation-sort t) 'i32))
  (define (fresh-observation t [word-id (gensym 'word)])
    (case (observation-sort t)
      [(i32) (lin-var word-id)]
      [(Boolean) (fresh-boolean-observation)]
      [else #f]))
  (define (opaque-Boolean-fact)
    (fresh-Boolean-proposition))
  (define (observe-Boolean expr)
    (boolean-observation (hash-ref! bool-facts expr opaque-Boolean-fact)))
  (define (observe-scalar expr t)
    (case (observation-sort t)
      [(i32) (or (hash-ref expr-vals expr #f) (fresh-observation t))]
      [(Boolean) (observe-Boolean expr)]
      [else #f]))
  (define (observe-results expr types)
    (or (and tuple-vals (hash-ref tuple-vals expr #f))
        (if (= (length types) 1)
            (list (observe-scalar expr (car types)))
            (map fresh-observation types))))
  (define (remember-results! expr observations)
    (hash-set! tuple-vals expr observations)
    (when (= (length observations) 1)
      (define value (car observations))
      (cond [(lin-expr? value) (hash-set! expr-vals expr value)]
            [(boolean-observation? value)
             (hash-set! bool-facts expr (boolean-observation-proposition value))])))
  ;; A selected Boolean observation names an already evaluated result. Do
  ;; not copy a predecessor's assumptions; guard each value by that path.
  (define (select-Boolean test yes no)
    (cond
      [(and yes no (equal? yes no)) yes]
      [(and yes no test)
       (boolean-observation
        (pred-or (pred-and (boolean-observation-proposition test)
                           (boolean-observation-proposition yes))
                 (pred-and (pred-not (boolean-observation-proposition test))
                           (boolean-observation-proposition no))))]
      [(and yes no) (fresh-boolean-observation)]
      [else (or yes no (fresh-boolean-observation))]))
  (define (contract-label ctxt labels snapshots args)
    (format "~a (actual ~s)" ctxt
            (for/list ([label (in-list labels)] [value (in-list snapshots)] [arg (in-list args)]
                       #:when value)
              (list label
                    (let ([source-datum
                           (λ () (if (syntax? (expression-source arg))
                                     (syntax->datum (expression-source arg))
                                     'snapshot))])
                      (if (boolean-observation? value)
                          (let ([truth (boolean-observation-proposition value)])
                            (if (boolean? truth) truth (source-datum)))
                          (or (lin-constant? value) (source-datum))))))))

  (define (resolve-annotation type substitutions env source)
    (match type
      [(checked-loop-type checked) (substitute-type checked substitutions)]
      [_ (validate-refine-type! ctx (substitute-type type substitutions) env source)]))

  (define (infer expr env [expected #f] [reachable? #t] [gamma-in '()])
    (define gamma (current-gamma ctx gamma-in))
    (match-define (expression form source) expr)
    (hash-remove! expr-vals expr)
    (hash-remove! bool-facts expr)
    (when tuple-vals (hash-remove! tuple-vals expr))
    (when rest-observations (hash-remove! rest-observations expr))
    (define (infer-single-result arg context [want #f] [arg-reachable? reachable?] [arg-gamma gamma])
      (define res
        (parameterize ([current-tail-loop #f])
          (infer arg env (and want (list want)) arg-reachable? arg-gamma)))
      (cond
        [(not (result-has-shape? res)) res]
        [(= (length (check-result-types res)) 1) res]
        [else
         (raise-syntax-error 'pre-racket
                             (format "~a: expected 1 value, got ~a" context (length (check-result-types res)))
                             (expression-source arg))]))
    (define res
      (match form
        [`(const ,n)
         (hash-set! expr-vals expr (lin-const (s32-decode n)))
         (live-result '(i32))]
        [`(bool ,b)
         (hash-set! bool-facts expr b)
         (live-result '(Boolean))]
        [`(var ,binder)
         (when (set-member? (current-frozen) binder)
           (raise-syntax-error 'pre-racket
                               (format "cannot access frozen binding inside view: ~a" (binding-name binder))
                               source))
         (when (set-member? (current-loop-inaccessible) binder)
           (raise-syntax-error 'pre-racket
                               (format "cannot capture outer owned linear binding ~a inside named-let; pass it as an explicit loop state variable"
                                       (binding-name binder))
                               source))
         (define bs (state-ref ctx binder))
         (define-values (ver bt)
           (match bs
             [(bstate-acquired)
              (raise-syntax-error 'pre-racket
                                  (format "cannot access binding ~a while it is acquired by an in-place ! operation"
                                          (binding-name binder))
                                  source)]
             [(bstate-consumed last-ver last-ty)
              (values last-ver last-ty)]
             [(bstate-live v ty)
              (values v ty)]
             [#f
              (values binder (hash-ref env binder))]))
         (unless (eq? ver binder)
           (hash-set! rewritten expr (expression `(var ,ver) source)))
         (when (and rest-observations (eq? binder rest-param) (eq? ver binder)
                    (pair? entry-rest))
           (hash-set! rest-observations expr entry-rest))
         (define rbt (walk-norm ctx bt))
         (when (i32-observation-type? rbt)
           (hash-set! expr-vals expr (lin-var ver)))
         (define bf
           (if (and phase1? (eq? (refine-mother rbt) 'Boolean))
               (hash-ref! binder-bool-facts ver opaque-Boolean-fact)
               (hash-ref binder-bool-facts ver 'none)))
         (unless (eq? bf 'none)
           (hash-set! bool-facts expr bf))
         (when (and reachable? bs (bstate-live? bs) (definitely-linear-type? ctx bt))
           (state-set! ctx binder (bstate-consumed ver bt)))
         (live-result (list bt))]
        [`(call box-ref ,args)
         (types->check-result (infer-box-ref ctx expr args env source expected reachable? '() gamma))]
        [`(inst-call box-ref ,insts ,args)
         (types->check-result (infer-box-ref ctx expr args env source expected reachable? insts gamma))]
        [`(call ,name ,args)
         #:when (memq name '(empty-vector drop-empty-vector vector-push vector-pop vector-swap vector-ref vector-split-at vector-append))
         (types->check-result (infer-vector-op ctx expr name args env source expected reachable? '() gamma))]
        [`(inst-call ,name ,insts ,args)
         #:when (memq name '(empty-vector drop-empty-vector vector-push vector-pop vector-swap vector-ref vector-split-at vector-append))
         (types->check-result (infer-vector-op ctx expr name args env source expected reachable? insts gamma))]
        [`(call ,name ,args) #:when (memq name '(put take swap peek))
         (types->check-result (infer-heap-op ctx expr name args env source expected reachable? '() gamma))]
        [`(inst-call ,name ,insts ,args) #:when (memq name '(put take swap peek))
         (types->check-result (infer-heap-op ctx expr name args env source expected reachable? insts gamma))]
        [`(apply ,callee ,insts ,prefix-args ,last-arg)
         (check-ordinary-call! ctx callee source)
         (define callee-scheme (hash-ref schemes callee #f))
         (when callee-scheme
           (define-values (_ arrow) (scheme-parts callee-scheme))
           (when (call-contract? arrow)
             (raise-syntax-error 'pre-racket
                                 "Phase 1 dependent contracts require a fixed-arity direct call"
                                 source)))
         (define literal-elems
           (match (expression-form last-arg)
             [`(list ,es) es]
             [_ #f]))
         (cond
           [literal-elems
            ;; Literal (list ...) tail rewrites directly to a flat call in a single pass.
            (define all-args (append prefix-args literal-elems))
            (define direct-call
              (expression (cond
                            [(and (eq? callee 'append) (null? insts))
                             `(list-append ,all-args)]
                            [(null? insts)
                             `(call ,callee ,all-args)]
                            [else
                             `(inst-call ,callee ,insts ,all-args)])
                          source))
            (hash-set! rewritten expr direct-call)
            (infer direct-call env expected reachable? gamma)]
           [else
            ;; Single-pass elaboration for general apply: infer each prefix arg and
            ;; last-arg exactly once, then elaborate into kernel let-values/list->values.
            (define special-builtin?
              (memq callee '(box-ref empty-vector drop-empty-vector vector-push vector-pop
                                     vector-swap vector-ref vector-split-at vector-append
                                     put take swap peek append)))
            (define (check-append-list-arg! ty idx arg-src)
              (match (walk-norm ctx ty)
                [`(List ,_ ...) (void)]
                [other
                 (raise-syntax-error 'pre-racket
                                     (format "append: argument ~a must be a (List ...) type, got ~s"
                                             idx (type-datum (resolve ctx other)))
                                     arg-src)]))
            (define callee-op (hash-ref operations callee #f))
            (define unpack-op? (and callee-op (eq? (nominal-operation-action callee-op) 'unpack)))
            (define hint-inputs
              (and (pair? prefix-args)
                   (not special-builtin?)
                   (not unpack-op?)
                   (or (hash-has-key? schemes callee)
                       callee-op)
                   (let-values ([(inputs _outputs)
                                 (signature-parts (call-signature ctx expr callee source reachable? gamma insts
                                                                  #:register-instances? #f))])
                     inputs)))
            (when (and hint-inputs (> (length prefix-args) (length hint-inputs)))
              (raise-syntax-error 'pre-racket
                                  (format "~a: expected ~a argument(s), got at least ~a"
                                          callee (length hint-inputs) (length prefix-args))
                                  source))
            (define prefix-tmps
              (for/list ([a (in-list prefix-args)])
                (binding (gensym 'ap) (expression-source a))))
            (define-values (prefix-res-rev prefix-dead?)
              (for/fold ([acc '()] [dead? #f])
                        ([a (in-list prefix-args)] [idx (in-naturals)])
                (define want (and hint-inputs (< idx (length hint-inputs)) (list-ref hint-inputs idx)))
                (define concrete-want
                  (and want
                       (let ([w (resolve ctx want)])
                         (and (not (unresolved? ctx w)) w))))
                (define a-live? (and reachable? (not dead?)))
                (define r (infer-single-result a "apply prefix argument" concrete-want a-live? gamma))
                (when (and want (result-has-shape? r))
                  (check-subtype! ctx want (car (check-result-types r)) a gamma a-live?
                                  (expression-source a) (format "~a argument ~a" callee (add1 idx))))
                (values (cons r acc) (or dead? (result-dead? r)))))
            (define prefix-results (reverse prefix-res-rev))
            (define last-live? (and reachable? (not prefix-dead?)))
            (define last-res (infer-single-result last-arg "apply last argument" #f last-live? gamma))
            (cond
              [(not (result-has-shape? last-res))
               ;; Unannotated dead tail: tail arity is unknown; validate callee, declared
               ;; input prefix arity, subtypes, and prefix-resolved kind constraints
               ;; without re-inferring any prefix argument.
               (when (eq? callee 'append)
                 (for ([a (in-list prefix-args)] [r (in-list prefix-results)] [idx (in-naturals 1)])
                   (when (result-has-shape? r)
                     (check-append-list-arg! (car (check-result-types r)) idx (expression-source a)))))
               (when (or (hash-has-key? schemes callee)
                         callee-op
                         (not special-builtin?))
                 (define-values (inputs _outputs)
                   (signature-parts (call-signature ctx expr callee source reachable? gamma insts)))
                 (when (> (length prefix-args) (length inputs))
                   (raise-syntax-error 'pre-racket
                                       (format "~a: expected ~a argument(s), got at least ~a"
                                               callee (length inputs) (length prefix-args))
                                       source))
                 (for/fold ([dead? #f])
                           ([arg (in-list prefix-args)]
                            [arg-res (in-list prefix-results)]
                            [want (in-list (take inputs (length prefix-args)))]
                            [index (in-naturals 1)])
                   (define context (format "~a argument ~a" callee index))
                   (define arg-live? (and reachable? (not dead?)))
                   (when (result-has-shape? arg-res)
                     (check-subtype! ctx want (car (check-result-types arg-res)) arg gamma arg-live?
                                     (expression-source arg) context))
                   (or dead? (result-dead? arg-res))))
               (define tail-tmp (binding (gensym 'at) (expression-source last-arg)))
               (define tail-var (record-synth-expr! ctx (expression `(var ,tail-tmp) source) (dead-result) expected #f))
               (define dead-body
                 (record-synth-expr! ctx
                  (expression `(let-values ,(list tail-tmp) #f ,last-arg ,tail-var) source)
                  (dead-result) expected #f))
               (define full-expr
                 (for/fold ([acc dead-body])
                           ([tmp (in-list (reverse prefix-tmps))] [a (in-list (reverse prefix-args))])
                   (record-synth-expr! ctx
                    (expression `(let-values ,(list tmp) #f ,a ,acc) source)
                    (dead-result) expected #f)))
               (hash-set! rewritten expr full-expr)
               (dead-result)]
              [else
               ;; Live List tail or annotated Dead List tail: unpack tail once and
               ;; infer only `inner-call` over the bound var expressions.
               (define last-type (car (check-result-types last-res)))
               (define elem-types
                 (match (walk-norm ctx last-type)
                   [`(List ,es ...) es]
                   [other
                    (raise-syntax-error 'pre-racket
                                        (format "apply: last argument must have a (List ...) type, got ~s"
                                                (type-datum (resolve ctx other)))
                                        (expression-source last-arg))]))
               (cond
                 [(and (eq? callee 'append)
                       (ormap (λ (r) (not (result-has-shape? r))) prefix-results))
                  (for ([a (in-list prefix-args)] [r (in-list prefix-results)] [idx (in-naturals 1)])
                    (when (result-has-shape? r)
                      (check-append-list-arg! (car (check-result-types r)) idx (expression-source a))))
                  (for ([et (in-list elem-types)] [idx (in-naturals (add1 (length prefix-args)))])
                    (check-append-list-arg! et idx (expression-source last-arg)))
                  (define tail-tmp (binding (gensym 'at) (expression-source last-arg)))
                  (define tail-var (record-synth-expr! ctx (expression `(var ,tail-tmp) source) (dead-result) expected #f))
                  (define dead-body
                    (record-synth-expr! ctx
                     (expression `(let-values ,(list tail-tmp) #f ,last-arg ,tail-var) source)
                     (dead-result) expected #f))
                  (define full-expr
                    (for/fold ([acc dead-body])
                              ([tmp (in-list (reverse prefix-tmps))] [a (in-list (reverse prefix-args))])
                      (record-synth-expr! ctx
                       (expression `(let-values ,(list tmp) #f ,a ,acc) source)
                       (dead-result) expected #f)))
                  (hash-set! rewritten expr full-expr)
                  (dead-result)]
                 [else
               (define tail-tmps
                 (for/list ([_ (in-list elem-types)])
                   (binding (gensym 'at) (expression-source last-arg))))
               (define-values (call-env call-gamma)
                 (let-values ([(e1 g1)
                               (for/fold ([e env] [g gamma])
                                         ([tmp (in-list prefix-tmps)]
                                          [a (in-list prefix-args)]
                                          [r (in-list prefix-results)])
                                 (define t (if (result-has-shape? r)
                                               (car (check-result-types r))
                                               (fresh-unknown! ctx)))
                                 (define g* (gamma-add-binder ctx g tmp t))
                                 (define rv (hash-ref expr-vals a #f))
                                 (define bf (hash-ref bool-facts a 'none))
                                 (unless (eq? bf 'none) (hash-set! binder-bool-facts tmp bf))
                                 (values (hash-set e tmp t)
                                         (if rv (cons (pred-eq (lin-var tmp) rv) g*) g*)))])
                   (for/fold ([e e1] [g g1])
                             ([tmp (in-list tail-tmps)] [t (in-list elem-types)])
                     (values (hash-set e tmp t) (gamma-add-binder ctx g tmp t)))))
               (define all-arg-exprs
                 (for/list ([b (in-list (append prefix-tmps tail-tmps))])
                   (expression `(var ,b) source)))
               (define append-apply? (and (eq? callee 'append) (null? insts)))
               (define inner-call
                 (expression (cond
                               [append-apply?
                                `(list-append ,all-arg-exprs)]
                               [(null? insts)
                                `(call ,callee ,all-arg-exprs)]
                               [else
                                `(inst-call ,callee ,insts ,all-arg-exprs)])
                             source))
               (define call-live? (and last-live? (result-live? last-res)))
               (define call-res (infer inner-call call-env expected call-live? call-gamma))
               (define any-dead? (or prefix-dead? (result-dead? last-res) (result-dead? call-res)))
               (define overall-res
                 (cond
                   [(and any-dead? (not (and append-apply? (result-has-shape? call-res))))
                    (dead-result)]
                   [else
                    ;; Discharge any expected result refinement inside `call-gamma`,
                    ;; where synthesized prefix/tail binder facts are in scope.
                    (define coerced
                      (if any-dead?
                          (check-result-types call-res)
                          (coerce-expected-results! ctx expected (check-result-types call-res)
                                                    inner-call call-gamma call-live?
                                                    source "apply result")))
                    (define prefix-types (map (λ (r) (car (check-result-types r))) prefix-results))
                    (define-values (_in-types out-types)
                      (signature-parts
                       (instantiate-builtin-type-descriptor
                        (hash-ref builtin-type-descriptors 'apply)
                        (hasheq 'f (static-callee-result callee (types->channel-type coerced))
                                'A prefix-types
                                'B elem-types))))
                    (check-result any-dead? out-types)]))
               (define l2v-expr
                 (record-synth-expr! ctx
                  (expression `(list->values ,last-arg) (expression-source last-arg))
                  (check-result (result-dead? last-res) elem-types)
                  #f last-live?))
               (define unpack-last-res
                 (cond
                   [(or (result-dead? last-res) (result-dead? call-res))
                    (if (and append-apply? (result-has-shape? call-res))
                        (dead-result (check-result-types call-res))
                        (dead-result))]
                   [else call-res]))
               (define unpack-last
                 (record-synth-expr! ctx
                  (expression `(let-values ,tail-tmps #f ,l2v-expr ,inner-call) source)
                  unpack-last-res
                  expected last-live?))
               (define full-expr
                 (for/fold ([acc unpack-last])
                           ([tmp (in-list (reverse prefix-tmps))] [a (in-list (reverse prefix-args))])
                   (record-synth-expr! ctx
                    (expression `(let-values ,(list tmp) #f ,a ,acc) source)
                    overall-res expected reachable?)))
               (hash-set! rewritten expr full-expr)
               overall-res])])])]
        [(or `(call ,name ,args) `(inst-call ,name ,_ ,args))
         (define call-insts (match form [`(inst-call ,_ ,is ,_) is] [_ '()]))
         (define signature (call-signature ctx expr name source reachable? gamma call-insts))
         (define-values (inputs outputs) (signature-parts signature))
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
            (define arg-res (infer-single-result arg context #f reachable?))
            (cond
              [(result-dead? arg-res) (dead-result)]
              [else
               (define got (car (check-result-types arg-res)))
               (define resolved-got (resolve ctx got))
               (match resolved-got
                 [`(View ,inner)
                  (unify! ctx (car inputs) inner (expression-source arg) context)
                  (live-result (map (λ (o) (view-project (resolve ctx o))) outputs))]
                 [_
                  (unify! ctx (car inputs) got (expression-source arg) context)
                  (live-result outputs)])])]
           [else
            (define call-hints (collect-hints ctx expected outputs))
            (define snapshots '())
            (define any-dead?
              (for/fold ([dead? #f]) ([arg (in-list args)] [want (in-list inputs)] [index (in-naturals 1)])
                (define context (format "~a argument ~a" name index))
                (define arg-live? (and reachable? (not dead?)))
                (define arg-res (infer-single-result arg context (apply-hints ctx want call-hints) arg-live? gamma))
                 (when (result-has-shape? arg-res)
                   (check-subtype! ctx want (car (check-result-types arg-res)) arg gamma arg-live?
                                   (expression-source arg) context))
                 (when (call-contract? signature)
                   (set! snapshots
                         (cons (and (result-has-shape? arg-res)
                                    (observe-scalar arg (car (check-result-types arg-res))))
                               snapshots)))
                 (or dead? (result-dead? arg-res))))
            (cond
              [any-dead? (dead-result)]
              [else
               (when (and reachable? (call-contract? signature))
                 (define actuals (reverse snapshots))
                 (define available (current-gamma ctx gamma))
                 (for ([p (in-list (call-contract-inputs signature))])
                   (prove-observation-clause p actuals '() available
                                             (contract-label (format "~a input" name)
                                                             (call-contract-labels signature) actuals args)
                                             #:site source
                                             #:input-labels (call-contract-labels signature)
                                             #:resolve-nat (λ (e) (resolve-nat ctx e)))))
               (when (and reachable? tuple-vals
                          (or (call-contract? signature)
                              (ormap (λ (t) (refine-type? (walk-norm ctx t))) outputs)))
                 (define returned (map fresh-observation outputs))
                 (remember-results! expr returned)
                 (for ([t (in-list outputs)] [v (in-list returned)]
                       #:when (refine-type? (walk-norm ctx t)))
                   (define self (if (boolean-observation? v) (boolean-observation-proposition v) v))
                   (set-box! extra-gamma-cell
                             (cons (value-refinement-fact ctx t self) (unbox extra-gamma-cell))))
                 (when (call-contract? signature)
                   (define available (current-gamma ctx gamma))
                   (for ([q (in-list (call-contract-outputs signature))])
                     (define fact (observation-clause-fact (clause-term q) (reverse snapshots) returned available
                                                           #:resolve-nat (λ (e) (resolve-nat ctx e))))
                     (when fact
                       (set-box! extra-gamma-cell (cons (car fact) (unbox extra-gamma-cell)))))))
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
                         (cond
                           [(eq? (refine-prove gamma in-range-goal) 'proved)
                            (hash-set! expr-vals expr math-e)]
                           ;; Machine results are signed word observations even
                           ;; when no dependent signature appears in the module.
                           [(lin-constant? math-e)
                            (hash-set! expr-vals expr
                                       (lin-const (signed-word (lin-constant? math-e))))])))]
                   [(s32< s32<= s32> s32>= i32= i32!=)
                    (define va (hash-ref expr-vals (car args) #f))
                    (define vb (hash-ref expr-vals (cadr args) #f))
                    (when (and va vb)
                      (define cmp-op
                        (case name
                          [(s32<) '<] [(s32<=) '<=] [(s32>) '>] [(s32>=) '>=]
                          [(i32=) '=] [(i32!=) '!=]))
                      (hash-set! bool-facts expr (pred-cmp cmp-op va vb)))]
                   [(boolean=?)
                    (define a (hash-ref bool-facts (car args) 'none))
                    (define b (hash-ref bool-facts (cadr args) 'none))
                    (unless (or (eq? a 'none) (eq? b 'none))
                      (hash-set! bool-facts expr (pred-boolean=? a b)))]
                   [(not)
                    (define sub-f (hash-ref bool-facts (car args) 'none))
                    (unless (eq? sub-f 'none)
                      (hash-set! bool-facts expr (pred-not sub-f)))]))
               (live-result outputs)])])]
        [`(values ,args)
         (define wants (if (and (list? expected) (= (length expected) (length args)))
                           expected
                           (make-list (length args) #f)))
         (define-values (got-rev any-dead?)
           (for/fold ([acc '()] [dead? #f]) ([arg (in-list args)] [want (in-list wants)])
             (define comp-live? (and reachable? (not dead?)))
             (define arg-res (infer-single-result arg "values component" want comp-live? gamma))
             (define final-got
               (cond
                 [(not (result-has-shape? arg-res)) 'dead]
                 [else
                  (define got (car (check-result-types arg-res)))
                  (if (and want
                           (refine-type? (walk-norm ctx want))
                           (eq? (refine-mother (walk-norm ctx want))
                                (refine-mother (walk-norm ctx got))))
                      (begin
                        (check-subtype! ctx want got arg gamma comp-live? (expression-source arg) "values component")
                        want)
                      got)]))
             (values (cons final-got acc) (or dead? (result-dead? arg-res)))))
          (define types (reverse got-rev))
          (when (and phase1? (not any-dead?))
            (remember-results! expr
                               (for/list ([a (in-list args)] [t (in-list types)])
                                 (observe-scalar a t))))
          (if any-dead? (dead-result) (live-result types))]
        [`(list ,args)
         (define wants
           (match expected
             [(list (app (λ (x) (walk-norm ctx x)) `(List ,ws ...)))
              #:when (= (length ws) (length args))
              ws]
             [_ (make-list (length args) #f)]))
         (define-values (got-rev any-dead?)
           (for/fold ([acc '()] [dead? #f]) ([arg (in-list args)] [want (in-list wants)])
             (define comp-live? (and reachable? (not dead?)))
             (define arg-res (infer-single-result arg "list element" want comp-live? gamma))
             (define final-got
               (cond
                 [(not (result-has-shape? arg-res)) 'dead]
                 [else
                  (define got (car (check-result-types arg-res)))
                  (if (and want
                           (refine-type? (walk-norm ctx want))
                           (eq? (refine-mother (walk-norm ctx want))
                                (refine-mother (walk-norm ctx got))))
                      (begin
                        (check-subtype! ctx want got arg gamma comp-live? (expression-source arg) "list element")
                        want)
                      got)]))
             (values (cons final-got acc) (or dead? (result-dead? arg-res)))))
         (if any-dead?
             (dead-result)
             (let ()
               (define-values (_in-types out-types)
                 (signature-parts
                  (instantiate-builtin-sequence-scheme
                   (hash-ref builtin-sequence-types 'list)
                   (reverse got-rev))))
               (live-result out-types)))]
        [`(list->values ,arg)
         (define list-hint
           (and (list? expected)
                (andmap value-type? expected)
                (let-values ([(in-types _out-types)
                              (signature-parts
                               (instantiate-builtin-sequence-scheme
                                (hash-ref builtin-sequence-types 'list->values)
                                expected))])
                  (car in-types))))
         (define arg-res (infer-single-result arg "list->values argument 1" list-hint reachable? gamma))
         (cond
           [(not (result-has-shape? arg-res)) (dead-result)]
           [else
            (define got (car (check-result-types arg-res)))
            (define elems
              (match (walk-norm ctx got)
                [`(List ,elems ...) elems]
                [other
                 (raise-syntax-error 'pre-racket
                                     (format "list->values: expected a List type, got ~s"
                                             (type-datum (resolve ctx other)))
                                     (expression-source arg))]))
            (define-values (_in-types out-types)
              (signature-parts
               (instantiate-builtin-sequence-scheme
                (hash-ref builtin-sequence-types 'list->values)
                elems)))
            (when (and rest-observations (not (result-dead? arg-res)))
              (define known (hash-ref rest-observations arg #f))
              (when known (remember-results! expr known)))
            (check-result (result-dead? arg-res) out-types)])]
        [`(list-cons ,x ,xs)
         (check-list-cons ctx infer expr x xs source env expected reachable? gamma)]
        [`(list-split-at ,xs ,k)
         (check-list-split-at ctx infer expr xs k source env expected reachable? gamma)]
        [`(list-append ,args)
         (check-list-append ctx infer expr args source env expected reachable? gamma)]
        [`(list-append* ,args)
         (check-list-append* ctx infer expr args source env expected reachable? gamma)]
        [`(list-flatten ,x)
         (check-list-flatten ctx infer expr x source env expected reachable? gamma)]
        [`(list-cxr ,op ,x)
         (define out (check-list-cxr ctx infer expr op x source env expected reachable? gamma))
         (when (and rest-observations reachable? (result-live? out))
           (define base-list (hash-ref rest-observations x #f))
           (when base-list
             (define projected
               (for/fold ([current base-list]) ([step (in-list (cxr-steps op))])
                 ;; An aggregate slot is intentionally unobserved; further
                 ;; selectors still run normally but yield no proof fact.
                 (and (pair? current)
                      (if (eq? step 'a) (car current) (cdr current)))))
             (cond [(list? projected) (hash-set! rest-observations expr projected)]
                   [(lin-expr? projected) (hash-set! expr-vals expr projected)]
                   [(boolean-observation? projected)
                    (hash-set! bool-facts expr (boolean-observation-proposition projected))])))
         out]
        [`(variant ,tag ,arg)
         (cond
           [(not expected)
            (raise-syntax-error 'pre-racket
                                (format "variant ~a: cannot infer sum type; use (ann (variant ~a ...) (⊕ ...))"
                                        tag tag)
                                source)]
           [(and (= (length expected) 1) (unknown? (resolve ctx (car expected))))
            (raise-syntax-error 'pre-racket
                                (format "variant ~a: cannot infer sum type; use (ann (variant ~a ...) (⊕ ...))"
                                        tag tag)
                                source)]
           [(and (= (length expected) 1) (eq? (resolve ctx (car expected)) '0))
            (raise-syntax-error 'pre-racket "cannot construct a value of uninhabited type 0" source)]
           [(and (= (length expected) 1)
                 (let ([t (resolve ctx (car expected))])
                   (and (exact-nonnegative-integer? t) (>= t 1) t)))
            => (λ (n)
                 (unless (< tag n)
                   (raise-syntax-error 'pre-racket
                                       (format "variant tag ~a out of range for ~a-arm sum ~s"
                                               tag n n)
                                       source))
                 (define arg-res (infer-single-result arg (format "variant ~a payload 1" tag) '(List) reachable? gamma))
                 (when (result-has-shape? arg-res)
                   (check-subtype! ctx '(List) (car (check-result-types arg-res)) arg gamma reachable?
                                   (expression-source arg) (format "variant ~a payload 1" tag)))
                 (if (result-dead? arg-res) (dead-result) (live-result (list n))))]
           [(and (= (length expected) 1)
                 (match (resolve ctx (car expected)) [`(⊕ ,arms ...) arms] [_ #f]))
            => (λ (arms)
                 (define target (resolve ctx (car expected)))
                 (unless (< tag (length arms))
                   (raise-syntax-error 'pre-racket
                                       (format "variant tag ~a out of range for ~a-arm sum ~s"
                                               tag (length arms) (type-datum target))
                                       source))
                 (define want (list-ref arms tag))
                 (define context (format "variant ~a payload 1" tag))
                 (define arg-res (infer-single-result arg context want reachable? gamma))
                 (when (result-has-shape? arg-res)
                   (check-subtype! ctx want (car (check-result-types arg-res)) arg gamma reachable?
                                   (expression-source arg) context))
                 (if (result-dead? arg-res) (dead-result) (live-result (list target))))]
           [else
            (define target-types (map (λ (t) (resolve ctx t)) expected))
            (if (= (length target-types) 1)
                (raise-syntax-error 'pre-racket
                                    (format "variant ~a: expected a sum or finite type, got ~s"
                                            tag (type-datum (car target-types)))
                                    source)
                (raise-syntax-error 'pre-racket
                                    (format "variant ~a: requires a single-value expected type, got ~a value(s)"
                                            tag (length target-types))
                                    source))])]
        [`(ann ,value ,type)
         (define annotated (resolve-annotation type (current-rigid-types) env source))
         (define want-types (unpack-channel-type annotated))
         (define got-res (parameterize ([current-tail-loop #f]) (infer value env want-types reachable? gamma)))
         (unless (result-dead? got-res)
           (check-subtype-results! ctx want-types (check-result-types got-res) value gamma reachable? source "ann"))
         (define val-lin (hash-ref expr-vals value #f))
         (when val-lin (hash-set! expr-vals expr val-lin))
         (define val-bf (hash-ref bool-facts value 'none))
         (unless (eq? val-bf 'none) (hash-set! bool-facts expr val-bf))
         (check-result (result-dead? got-res) want-types)]
        [`(set! ,binder ,rhs)
         (infer-set! ctx expr binder rhs env source reachable? gamma)]
        [`(bang-op ,op ,binder ,args)
         (infer-bang-op ctx expr op binder args env source expected reachable? gamma)]
        [`(for-fold ,dir ,acc-clauses ,len-expr ,seq-clauses ,body)
         (elaborate-for-loop ctx expr 'for-fold dir acc-clauses len-expr seq-clauses body env source expected reachable? gamma)]
        [`(for-vector ,len-expr ,seq-clauses ,body)
         (elaborate-for-loop ctx expr 'for-vector 'fold '() len-expr seq-clauses body env source expected reachable? gamma)]
        [`(for-vector-element ,body ,allowed)
         ;; This internal form occurs only when the vector element type is
         ;; being inferred. Widen an escaping scalar Refine, but leave
         ;; aggregates and their invariant element types intact.
         (define got (infer body env expected reachable? gamma))
         (hash-set! rewritten expr body)
         (define val (hash-ref expr-vals body #f))
         (when val (hash-set! expr-vals expr val))
         (define bf (hash-ref bool-facts body 'none))
         (unless (eq? bf 'none) (hash-set! bool-facts expr bf))
         (match (check-result-types got)
           [(list (app (λ (t) (walk-norm ctx t)) `(Refine ,base ,_ ,pred)))
            #:when (ormap (λ (b) (not (set-member? allowed b)))
                          (refine-pred-bindings pred))
            (check-result (result-dead? got) (list base))]
           [_ got])]
        [`(named-let ,lb ,nat-names ,param-binders ,raw-param-types ,inits ,raw-ret-type ,body)
         (define outer-rigid (current-rigid-types))
         (define template-subs
           (for/fold ([s outer-rigid]) ([n (in-list nat-names)])
             (hash-set s n (lin-var n))))
         (define (resolve-loop-type t) (resolve-annotation t template-subs env source))
         (define param-types-template (map resolve-loop-type raw-param-types))
         (define ret-types-template (map resolve-loop-type (unpack-channel-type raw-ret-type)))
         ;; Entry check: instantiate fresh Nat unknowns and check inits left-to-right in outer env.
         (define init-nat-pairs
           (for/list ([n (in-list nat-names)])
             (define nu (fresh-nat-unknown! ctx gamma reachable?))
             (add-instance! ctx (list expr (loop-binding-name lb) source nu 'Nat reachable?))
             (cons n nu)))
         (define init-nat-set (for/seteq ([p (in-list init-nat-pairs)]) (cdr p)))
         (define init-nat-subs
           (for/hasheq ([p (in-list init-nat-pairs)])
             (values (car p) (lin-var (cdr p)))))
         (define entry-param-types (map (λ (t) (substitute-type t init-nat-subs)) param-types-template))
         (define entry-ret-types (map (λ (t) (substitute-type t init-nat-subs)) ret-types-template))
         (define deferred-init-refines (box '()))
         (define any-init-dead?
           (parameterize ([current-deferred-refines (cons init-nat-set deferred-init-refines)])
             (for/fold ([dead? #f])
                       ([init (in-list inits)] [want (in-list entry-param-types)] [index (in-naturals 1)])
               (define context (format "named-let ~a init ~a" (loop-binding-name lb) index))
               (define init-live? (and reachable? (not dead?)))
               (define init-res (infer-single-result init context want init-live? gamma))
               (when (result-has-shape? init-res)
                 (check-subtype! ctx want (car (check-result-types init-res)) init gamma init-live?
                                 (expression-source init) context))
               (or dead? (result-dead? init-res)))))
         (when reachable?
           (discharge-deferred-refines! ctx deferred-init-refines (not any-init-dead?)))
         ;; Body check: rigid Nat parameters, explicit state variables, no outer owned linear capture.
         (define body-rigid-subs
           (for/hasheq ([n (in-list nat-names)])
             (values n (lin-var (rigid n 'Nat)))))
         (define body-param-types (map (λ (t) (substitute-type t body-rigid-subs)) param-types-template))
         (define body-ret-types (map (λ (t) (substitute-type t body-rigid-subs)) ret-types-template))
         (hash-set! loop-param-types expr body-param-types)
         (define pre-body-state (unbox state-cell))
         (define pre-body-extra (unbox extra-gamma-cell))
         (define next-inaccessible
           (for/fold ([inacc (current-loop-inaccessible)]) ([(b bs) (in-hash pre-body-state)])
             (match bs
               [(bstate-live _ ty)
                (if (unrestricted-type? (resolve ctx ty)) inacc (set-add inacc b))]
               [_ (set-add inacc b)])))
         (define next-immutable
           (for/fold ([imm (current-loop-immutable)]) ([b (in-hash-keys pre-body-state)])
             (set-add imm b)))
         (define body-env
           (for/fold ([e env]) ([p (in-list param-binders)] [pt (in-list body-param-types)])
             (hash-set e p pt)))
         (define body-state
           (for/fold ([st pre-body-state]) ([p (in-list param-binders)] [pt (in-list body-param-types)])
             (hash-set st p (bstate-live p pt))))
         (define nat-gamma
           (for/fold ([g (current-gamma ctx gamma)]) ([n (in-list nat-names)])
             (cons (pred-cmp '>= (lin-var (rigid n 'Nat)) (lin-const 0)) g)))
         (define body-gamma (gamma-add-binders ctx nat-gamma param-binders body-param-types))
         (define info (loop-info lb nat-names param-types-template body-ret-types ret-types-template))
         (define body-reachable? (and reachable? (not any-init-dead?)))
         (define body-rigid-types
           (for/fold ([s outer-rigid]) ([n (in-list nat-names)])
             (hash-set s n (hash-ref body-rigid-subs n))))
         (set-box! state-cell body-state)
         (set-box! extra-gamma-cell '())
         (define body-res
           (parameterize ([current-tail-loop info]
                          [current-loop-inaccessible next-inaccessible]
                          [current-loop-immutable next-immutable]
                          [current-rigid-types body-rigid-types])
             (infer body body-env body-ret-types body-reachable? body-gamma)))
         (define post-body-gamma (current-gamma ctx body-gamma))
         (set-box! state-cell pre-body-state)
         (set-box! extra-gamma-cell pre-body-extra)
         (unless (result-dead? body-res)
           (check-subtype-results! ctx body-ret-types (check-result-types body-res) body post-body-gamma body-reachable?
                                   (expression-source body) (format "named-let ~a body" (loop-binding-name lb))))
         (if (or any-init-dead? (result-dead? body-res))
             (dead-result)
             (live-result entry-ret-types))]
        [`(loop-call ,lb ,args)
         (define cur (current-tail-loop))
         (unless (and cur (eq? (loop-info-binder cur) lb))
           (if cur
               (raise-syntax-error 'pre-racket
                                   (format "cannot tail-call outer named-let loop ~a across an inner named-let boundary"
                                           (loop-binding-name lb))
                                   source)
               (raise-syntax-error 'pre-racket
                                   (format "named-let loop ~a can only be called in tail position"
                                           (loop-binding-name lb))
                                   source)))
         (match-define (loop-info _ nat-names param-types-template body-ret-types ret-types-template) cur)
         (unless (= (length args) (length param-types-template))
           (raise-syntax-error 'pre-racket
                               (format "~a: expected ~a argument(s), got ~a"
                                       (loop-binding-name lb) (length param-types-template) (length args))
                               source))
         (define back-nat-pairs
           (for/list ([n (in-list nat-names)])
             (cons n (fresh-nat-unknown! ctx gamma reachable?))))
         (define back-nat-set (for/seteq ([p (in-list back-nat-pairs)]) (cdr p)))
         (define back-nat-subs
           (for/hasheq ([p (in-list back-nat-pairs)])
             (values (car p) (lin-var (cdr p)))))
         (define back-param-types (map (λ (t) (substitute-type t back-nat-subs)) param-types-template))
         (define back-ret-types (map (λ (t) (substitute-type t back-nat-subs)) ret-types-template))
         (define deferred-arg-refines (box '()))
         (define any-arg-dead?
           (parameterize ([current-deferred-refines (cons back-nat-set deferred-arg-refines)])
             (for/fold ([dead? #f])
                       ([arg (in-list args)] [want (in-list back-param-types)] [index (in-naturals 1)])
               (define context (format "~a argument ~a" (loop-binding-name lb) index))
               (define arg-live? (and reachable? (not dead?)))
               (define arg-res (infer-single-result arg context want arg-live? gamma))
               (when (result-has-shape? arg-res)
                 (check-subtype! ctx want (car (check-result-types arg-res)) arg gamma arg-live?
                                 (expression-source arg) context))
               (or dead? (result-dead? arg-res)))))
         (when (and reachable? (not any-arg-dead?))
           (for ([want (in-list body-ret-types)] [got (in-list back-ret-types)])
             (unify! ctx want got source (format "~a back-edge return type" (loop-binding-name lb)) gamma reachable?)))
         (when reachable?
           (discharge-deferred-refines! ctx deferred-arg-refines (not any-arg-dead?)))
         (when (and reachable? (not any-arg-dead?))
           (for ([n (in-list nat-names)])
             (define resolved-nat (resolve-nat ctx (hash-ref back-nat-subs n)))
             (when (nat-unresolved? ctx resolved-nat)
               (raise-syntax-error 'pre-racket
                                   (format "~a: cannot infer Nat index parameter ~a on back-edge"
                                           (loop-binding-name lb) n)
                                   source))
             (unless (or (lin-syntactically-nonneg? resolved-nat)
                         (eq? (refine-prove gamma (pred-cmp '>= resolved-nat (lin-const 0))) 'proved))
               (raise-syntax-error 'pre-racket
                                   (format "~a: inferred Nat index ~s cannot be proved non-negative on back-edge"
                                           (loop-binding-name lb) (lin-expr->datum resolved-nat))
                                   source))))
         (dead-result)]
        [`(view ,frozen-pairs ,body)
         (define pre-view-state (unbox state-cell))
         (define-values (body-env body-state next-frozen rewritten-pairs)
           (for/fold ([e env] [st pre-view-state] [f (current-frozen)] [rp '()])
                     ([pair (in-list frozen-pairs)])
             (match-define (cons inner outer) pair)
             (when (set-member? f outer)
               (raise-syntax-error 'pre-racket
                                   (format "cannot access frozen binding inside view: ~a" (binding-name outer))
                                   (binding-source outer)))
             (define-values (outer-ver outer-ty-raw)
               (match (hash-ref pre-view-state outer #f)
                 [(bstate-acquired)
                  (raise-syntax-error 'pre-racket
                                      (format "cannot view binding ~a while it is acquired by an in-place ! operation"
                                              (binding-name outer))
                                      (binding-source outer))]
                 [(bstate-consumed _ _)
                  (raise-syntax-error 'pre-racket
                                      (format "linear binding already consumed: ~a" (binding-name outer))
                                      (binding-source outer))]
                 [(bstate-live v ty) (values v ty)]
                 [#f (values outer (hash-ref env outer))]))
             (define outer-ty (resolve ctx outer-ty-raw))
             (define proj-ty (view-project outer-ty))
             (values (hash-set (hash-remove e outer) inner proj-ty)
                     (hash-set (hash-remove st outer) inner (bstate-live inner proj-ty))
                     (set-add f outer)
                     (cons (cons inner outer-ver) rp))))
         (define frozen-pairs* (reverse rewritten-pairs))
         (when (ormap (λ (p1 p2) (not (eq? (cdr p1) (cdr p2)))) frozen-pairs frozen-pairs*)
           (hash-set! rewritten expr (expression `(view ,frozen-pairs* ,body) source)))
         (set-box! state-cell body-state)
         (define body-res
           (parameterize ([current-frozen next-frozen] [current-tail-loop #f])
             (infer body body-env expected reachable? gamma)))
         (define post-view-state (unbox state-cell))
         ;; Restore frozen outer entries and drop inner view binders, keeping legal outer updates.
         (define restored-state
           (let* ([st1 (for/fold ([st post-view-state]) ([pair (in-list frozen-pairs)])
                         (hash-remove st (car pair)))]
                  [st2 (for/fold ([st st1]) ([pair (in-list frozen-pairs)])
                         (define outer (cdr pair))
                         (if (hash-has-key? pre-view-state outer)
                             (hash-set st outer (hash-ref pre-view-state outer))
                             st))])
             st2))
         (set-box! state-cell restored-state)
         (cond
           [(result-dead? body-res) (dead-result)]
           [else
            (define body-types (check-result-types body-res))
            ;; Scan both result types and any outer binder mutated inside view for escaping Views.
            (define mutated-outer-types
              (for/list ([(b pre-bs) (in-hash pre-view-state)]
                         #:unless (set-member? next-frozen b)
                         #:when (let ([post-bs (hash-ref post-view-state b #f)])
                                  (and (bstate-live? post-bs)
                                       (or (not (bstate-live? pre-bs))
                                           (not (eq? (bstate-live-version pre-bs)
                                                     (bstate-live-version post-bs)))))))
                (define post-ty (bstate-live-type (hash-ref post-view-state b)))
                (define rt (resolve ctx post-ty))
                (when (contains-view? rt)
                  (raise-syntax-error 'pre-racket
                                      (format "view: cannot escape View through set! on outer binding ~a, got ~s"
                                              (binding-name b) (type-datum rt))
                                      source))
                post-ty))
            (add-view-exit! ctx (list expr (append body-types mutated-outer-types) source reachable?))
            (for ([t (in-list body-types)])
              (define rt (resolve ctx t))
              (when (contains-view? rt)
                (raise-syntax-error 'pre-racket
                                    (format "view: result type cannot contain View, got ~s" (type-datum rt))
                                    source)))
            (live-result body-types)])]
        [`(if ,test ,yes ,no)
         (define cond-res (infer-single-result test "if condition" 'Boolean reachable? gamma))
         (when (result-has-shape? cond-res)
           (check-subtype! ctx 'Boolean (car (check-result-types cond-res)) test gamma reachable?
                           (expression-source test) "if condition"))
         (define branch-reachable? (and reachable? (result-live? cond-res)))
         (define test-observation
           (and phase1? branch-reachable? (observe-Boolean test)))
         (define test-fact (hash-ref bool-facts test 'none))
         (define has-test-fact? (not (eq? test-fact 'none)))
         (define post-cond-state (unbox state-cell))
         (define post-cond-extra (unbox extra-gamma-cell))
         (define yes-gamma (if has-test-fact? (cons test-fact gamma) gamma))
         (define no-gamma (if has-test-fact? (cons (pred-not test-fact) gamma) gamma))
         (set-box! state-cell post-cond-state)
         (set-box! extra-gamma-cell post-cond-extra)
         (define yes-res (infer yes env expected branch-reachable? yes-gamma))
         (define yes-post-state (unbox state-cell))
         (define yes-live
           (if (result-dead? yes-res)
               'dead
               (coerce-expected-results! ctx expected (check-result-types yes-res) yes
                                         (current-gamma ctx yes-gamma) branch-reachable?
                                         (expression-source yes) "if branch result")))
         (define no-hint (combine-expected ctx expected (widen-sibling-hint ctx yes-live)))
         (set-box! state-cell post-cond-state)
         (set-box! extra-gamma-cell post-cond-extra)
         (define no-res (infer no env no-hint branch-reachable? no-gamma))
         (define no-post-state (unbox state-cell))
         (define no-live
           (if (result-dead? no-res)
               'dead
               (coerce-expected-results! ctx expected (check-result-types no-res) no
                                         (current-gamma ctx no-gamma) branch-reachable?
                                         (expression-source no) "if branch result")))
         (cond
           [(result-dead? cond-res)
            (set-box! state-cell post-cond-state)
            (set-box! extra-gamma-cell post-cond-extra)
            (dead-result)]
           [else
            (define-values (joined-state joined-extra join-decls moves-by-expr)
              (join-branch-states! ctx post-cond-state post-cond-extra
                                   (list (list yes (result-dead? yes-res) yes-post-state)
                                         (list no (result-dead? no-res) no-post-state))
                                   source "if" branch-reachable? gamma))
            (set-box! state-cell joined-state)
            (set-box! extra-gamma-cell joined-extra)
            (for ([(bexpr moves) (in-hash moves-by-expr)])
              (wrap-branch-moves! ctx bexpr moves))
            (wrap-with-locals! ctx expr join-decls)
            (define merged (merge-branch-types ctx yes-live no-live source "if branch result"))
            (when (and proof-contexts branch-reachable? (list? merged)
                       (ormap observation-sort merged))
              (define entry-ids
                (for/hasheq ([bs (in-hash-values post-cond-state)]
                             #:when (and (bstate-live? bs)
                                         (i32-observation-type? (bstate-live-type bs))))
                  (values (bstate-live-version bs) #t)))
              (define yes-observations (and (list? yes-live) (observe-results yes yes-live)))
              (define no-observations (and (list? no-live) (observe-results no no-live)))
              (define exits
                (for/list ([branch (in-list (list yes no))]
                           [observations (in-list (list yes-observations no-observations))]
                           #:when observations)
                  (word-exit observations (hash-ref proof-contexts branch))))
              (define observed
                (for/list ([t (in-list merged)] [i (in-naturals)])
                  (case (observation-sort t)
                    [(Boolean)
                     (select-Boolean test-observation
                                     (and yes-observations (list-ref yes-observations i))
                                     (and no-observations (list-ref no-observations i)))]
                    [else (fresh-observation t)])))
              (define shared (common-word-result-facts observed exits entry-ids))
              (remember-results! expr observed)
              (set-box! extra-gamma-cell (append shared (unbox extra-gamma-cell))))
            ;; For a rebinding join, choose the proposition associated with
            ;; each incoming SSA version, never the pre-split value by name.
            (when (and phase1? branch-reachable?)
              (define (branch-Boolean st b live)
                (and (list? live)
                     (let ([bs (hash-ref st b #f)])
                       (and (bstate-live? bs)
                            (boolean-observation
                             (hash-ref! binder-bool-facts (bstate-live-version bs)
                                        opaque-Boolean-fact))))))
              (for ([(b bs) (in-hash joined-state)]
                    #:when (and (bstate-live? bs)
                                (eq? (observation-sort (bstate-live-type bs)) 'Boolean)
                                (not (eq? bs (hash-ref post-cond-state b #f)))))
                (hash-set! binder-bool-facts (bstate-live-version bs)
                           (boolean-observation-proposition
                            (select-Boolean test-observation
                                            (branch-Boolean yes-post-state b yes-live)
                                            (branch-Boolean no-post-state b no-live))))))
            (when (and (not phase1?) (list? merged) (= (length merged) 1) (eq? (walk-norm ctx (car merged)) 'Boolean) has-test-fact?)
              (define py (hash-ref bool-facts yes 'none))
              (define pn (hash-ref bool-facts no 'none))
              (when (and (not (eq? py 'none)) (not (eq? pn 'none)))
                (hash-set! bool-facts expr
                           (pred-or (pred-and test-fact py)
                                    (pred-and (pred-not test-fact) pn)))))
            (if (or (and (result-dead? yes-res) (result-dead? no-res))
                    (eq? merged 'dead))
                (dead-result)
                (live-result merged))])]
        [`(match ,scrutinee ,arms)
         (define pre-scrut-state (unbox state-cell))
         (define pre-scrut-extra (unbox extra-gamma-cell))
         (define scrutinee-res (parameterize ([current-tail-loop #f]) (infer scrutinee env #f reachable? gamma)))
         (if (or (eq? (current-pre-racket-tier) 'kernel)
                 (or (null? arms) (variant-arm-tag (car arms))))
             (infer-kernel-match ctx expr scrutinee scrutinee-res arms env source expected reachable? gamma)
             (compile-base-match ctx expr scrutinee scrutinee-res arms env source expected reachable? gamma pre-scrut-state pre-scrut-extra))]
        [`(match+ ,scrutinee ,arms)
         (define pre-scrut-state (unbox state-cell))
         (define pre-scrut-extra (unbox extra-gamma-cell))
         (define scrutinee-res (parameterize ([current-tail-loop #f]) (infer scrutinee env #f reachable? gamma)))
         (define scrutinee-types (check-result-types scrutinee-res))
         (cond
           [(not (result-has-shape? scrutinee-res))
            (rewrite-dead-match! ctx expr scrutinee source expected)]
           [(and (= (length scrutinee-types) 1) (unknown? (resolve ctx (car scrutinee-types))))
            (raise-syntax-error 'pre-racket "match+: cannot infer scrutinee type; add a type annotation" source)]
           [(not (= (length scrutinee-types) 1))
            (raise-syntax-error 'pre-racket
                                (format "match+ requires a single-value scrutinee, got ~a value(s)"
                                        (length scrutinee-types))
                                source)]
           [(uninhabited-type? (resolve ctx (car scrutinee-types)))
            (unless (null? arms)
              (raise-syntax-error 'pre-racket "match+ on uninhabited type 0 requires 0 branches" source))
            (rewrite-dead-match! ctx expr scrutinee source expected)]
           [(or (match (resolve ctx (car scrutinee-types)) [`(⊕ ,_ ...) #t] [_ #f])
                (and (exact-nonnegative-integer? (resolve ctx (car scrutinee-types)))
                     (>= (resolve ctx (car scrutinee-types)) 1)))
            (define scr-t (resolve ctx (car scrutinee-types)))
            (define active-count (sum-active-count scr-t))
            (unless (= (length arms) active-count)
              (raise-syntax-error 'pre-racket
                                  (format "match+ on ~s requires ~a active branch(es), got ~a"
                                          (type-datum scr-t) active-count (length arms))
                                  source))
            (define active-tags (sum-active-tags scr-t))
            (define wrapped-arms
              (for/list ([arm (in-list arms)] [tag (in-list active-tags)])
                (match-define (variant-arm _ pats arm-body arm-src) arm)
                (variant-arm #f (list (variant-pattern tag (car pats) arm-src)) arm-body arm-src)))
            (compile-base-match ctx expr scrutinee scrutinee-res wrapped-arms env source expected reachable? gamma pre-scrut-state pre-scrut-extra)]
           [else
            (raise-syntax-error 'pre-racket
                                (format "match+ requires a sum or finite type scrutinee, got ~s"
                                        (type-datum (resolve ctx (car scrutinee-types))))
                                source)])]
        [`(let-values ,bindings ,rest-binder ,rhs ,body)
         (define split-rhs? (split-at-expr? rhs))
         (define entry-seq (check-ctx-var-seq ctx))
         (define kappa (and split-rhs? (split-id 'split)))
         (define rhs-res
           (parameterize ([current-split-kappa kappa] [current-tail-loop #f])
             (infer rhs env #f reachable? gamma)))
         (define k (length bindings))
         (cond
           [(result-dead? rhs-res)
            (define rhs-values (check-result-types rhs-res))
            (define all-binders (if rest-binder (append bindings (list rest-binder)) bindings))
            (define dead-env
              (if (and (list? rhs-values)
                       (if rest-binder (>= (length rhs-values) k) (= (length rhs-values) k)))
                  (let* ([env1 (for/fold ([env env]) ([binder (in-list bindings)] [type (in-list (take rhs-values k))])
                                 (hash-set env binder type))])
                    (if rest-binder
                        (hash-set env1 rest-binder `(List ,@(drop rhs-values k)))
                        env1))
                  (for/fold ([env env]) ([binder (in-list all-binders)])
                    (hash-set env binder (fresh-unknown! ctx)))))
            (define pre-dead-st (unbox state-cell))
            (define pre-dead-ex (unbox extra-gamma-cell))
            (set-box! state-cell
                      (for/fold ([st pre-dead-st]) ([b (in-list all-binders)])
                        (hash-set st b (bstate-live b (hash-ref dead-env b)))))
            (infer body dead-env expected #f gamma)
            (set-box! state-cell pre-dead-st)
            (set-box! extra-gamma-cell pre-dead-ex)
            (dead-result)]
           [else
            (define rhs-values (check-result-types rhs-res))
            (if rest-binder
                (unless (>= (length rhs-values) k)
                  (raise-syntax-error 'pre-racket
                                      (format "let-values pattern: expected at least ~a value(s), got ~a"
                                              k (length rhs-values))
                                      source))
                (unless (= (length rhs-values) k)
                  (raise-syntax-error 'pre-racket
                                      (format "let-values pattern: expected ~a value(s), got ~a"
                                              k (length rhs-values))
                                      source)))
            (define fixed-types (take rhs-values k))
            (define all-binders (if rest-binder (append bindings (list rest-binder)) bindings))
            (define all-types
              (if rest-binder
                  (append fixed-types (list `(List ,@(drop rhs-values k))))
                  fixed-types))
            (define body-env
              (for/fold ([env env]) ([binder (in-list all-binders)] [type (in-list all-types)])
                (hash-set env binder type)))
            (set-box! state-cell
                      (for/fold ([st (unbox state-cell)]) ([binder (in-list all-binders)] [type (in-list all-types)])
                        (hash-set st binder (bstate-live binder type))))
             (define observations (and tuple-vals (hash-ref tuple-vals rhs #f)))
             ;; Choose the initialized Boolean snapshot before reading the
             ;; binder type into gamma, so its type predicate refers to
             ;; this same value (even when that value is false).
             (cond
               [observations
                (for ([b (in-list bindings)] [value (in-list observations)]
                      #:when (boolean-observation? value))
                  (hash-set! binder-bool-facts b (boolean-observation-proposition value)))]
               [(and (not rest-binder) (= k 1))
                (define bf (hash-ref bool-facts rhs 'none))
                (unless (eq? bf 'none) (hash-set! binder-bool-facts (car bindings) bf))])
             (define body-gamma0 (gamma-add-binders ctx (current-gamma ctx gamma) all-binders all-types))
             (define body-gamma
               (cond
                 [observations
                  (for/fold ([facts body-gamma0]) ([b (in-list bindings)] [value (in-list observations)])
                    (if (lin-expr? value) (cons (pred-eq (lin-var b) value) facts) facts))]
                 [else
                  (define rv (and (not rest-binder) (= k 1) (hash-ref expr-vals rhs #f)))
                  (if rv (cons (pred-eq (lin-var (car bindings)) rv) body-gamma0) body-gamma0)]))
             (define body-res (infer body body-env expected reachable? body-gamma))
            (define post-let-gamma (current-gamma ctx body-gamma))
            (set-box! state-cell
                      (for/fold ([st (unbox state-cell)]) ([binder (in-list all-binders)])
                        (hash-remove st binder)))
            (cond
              [(result-dead? body-res)
               (when kappa
                 (check-no-split-escape! ctx kappa entry-seq 'dead expected source))
               (dead-result)]
              [else
               (define coerced
                 (coerce-expected-results! ctx expected (check-result-types body-res) body post-let-gamma reachable?
                                           (expression-source body) "let-values body"))
               (when kappa
                 (define outer-live-types
                   (for/list ([bs (in-hash-values (unbox state-cell))] #:when (bstate-live? bs))
                     (bstate-live-type bs)))
                 (check-no-split-escape! ctx kappa entry-seq (append coerced outer-live-types) expected source))
               (define bval (hash-ref expr-vals body #f))
               (when bval (hash-set! expr-vals expr bval))
                (when (and tuple-vals (hash-has-key? tuple-vals body))
                  (hash-set! tuple-vals expr (hash-ref tuple-vals body)))
               (define bbf (hash-ref bool-facts body 'none))
               (unless (eq? bbf 'none) (hash-set! bool-facts expr bbf))
               (live-result coerced)])])]))
    (when (and proof-contexts reachable? (result-live? res))
      (when (match (check-result-types res)
              [(list t) (eq? (observation-sort t) 'Boolean)]
              [_ #f])
        (void (observe-Boolean expr)))
      (hash-set! proof-contexts expr (current-gamma ctx gamma)))
    (record-synth-expr! ctx expr res expected reachable?)
    res)

  (set-check-ctx-infer-proc! ctx infer)

  ;; Body types and contract clauses must share the same rigid static
  ;; instantiation. A bare static name in a clause is not a word observation.
  (define body-signature (substitute-type arrow rigid-types))
  (define-values (inputs outputs) (signature-parts body-signature))
  (define param-types
    (if rest-param
        (let ([k (length fixed-params)])
          (append (take inputs k) (list `(List ,@(drop inputs k)))))
        inputs))
  (define env (for/hasheq ([param (in-list params)] [type (in-list param-types)])
                (values param type)))
  (set-box! state-cell
            (for/hasheq ([param (in-list params)] [type (in-list param-types)])
              (values param (bstate-live param type))))
  (define nat-gamma
    (for/fold ([g '()]) ([binding (in-list type-bindings)])
      (match-define `(,bname : ,kind) binding)
      (if (eq? kind 'Nat)
          (cons (pred-cmp '>= (lin-var (rigid bname 'Nat)) (lin-const 0)) g)
          g)))
  (define initial-facts (gamma-add-binders ctx nat-gamma params param-types))
  (define entry-values
    (and (call-contract? body-signature)
         (for/list ([t (in-list inputs)] [index (in-naturals)])
           (define id (and (< index (length fixed-params)) (list-ref fixed-params index)))
           (case (observation-sort t)
             [(Boolean)
              (if id
                  (boolean-observation (hash-ref! binder-bool-facts id opaque-Boolean-fact))
                  (fresh-boolean-observation))]
             [else (fresh-observation t (or id (gensym 'rest-word)))]))))
  (when (and rest-param entry-values)
    (set! entry-rest (drop entry-values (length fixed-params))))
  (define init-gamma
    (if (call-contract? body-signature)
        (for/fold ([facts initial-facts]) ([p (in-list (call-contract-inputs body-signature))])
          (define fact (observation-clause-fact (clause-term p) entry-values '() facts
                                                #:resolve-nat (λ (e) (resolve-nat ctx e))))
          ;; Assume only the part expressible in the sound affine abstraction.
          ;; An unrepresentable modular premise is not false; callers still
          ;; check the original word predicate at each call site.
          (if fact (cons (car fact) facts) facts))
        initial-facts))
  (define (direct-result-call? expr)
    (match (expression-form expr)
      [(or `(call ,_ ,_) `(inst-call ,_ ,_ ,_)) #t]
      [_ #f]))
  (define body-res (infer body env outputs #t init-gamma))
  (unless (result-dead? body-res)
    (define body-types (check-result-types body-res))
    ;; A direct call establishes its postconditions before handing off its
    ;; whole channel. Check each legacy word refinement against that call's
    ;; own logical result position, never against a scalar/last result alias.
    (define direct-scalar-results
      (and proof-contexts (direct-result-call? body)
           (ormap (λ (t) (refine-type? (walk-norm ctx t))) outputs)
           (observe-results body body-types)))
    (define return-gamma
      (if direct-scalar-results (hash-ref proof-contexts body) init-gamma))
    (check-subtype-results! ctx outputs body-types body return-gamma #t
                            (expression-source body) (format "~a return" name)
                            #:scalar-snapshots direct-scalar-results)
    (when (and (call-contract? body-signature) (pair? (call-contract-outputs body-signature)))
      ;; Verify normal result leaves in their local proof context. Crossing a
      ;; let-values boundary never exports its local names to a caller.
      (let verify-return ([expr body])
        (define local (hash-ref proof-contexts expr #f))
        (unless (dead-expr? ctx expr)
          (unless local
            (error 'phase1 "missing proof context on a normal return"))
          (match (expression-form expr)
            [`(if ,_ ,yes ,no) (verify-return yes) (verify-return no)]
            [`(let-values ,_ ,_ ,_ ,tail) (verify-return tail)]
            [`(ann ,tail ,_) (verify-return tail)]
            [_
             (define actual (hash-ref results expr))
             (define returned (observe-results expr actual))
             ;; Conversely, forward each ordinary word result's own
             ;; declared refinement at a direct tail call. Bool and owners
             ;; cannot supply a word proof term.
             (define return-facts
               (if (direct-result-call? expr)
                   (for/fold ([facts local]) ([t (in-list actual)] [v (in-list returned)])
                     (if (and v (refine-type? (walk-norm ctx t)))
                         (cons (value-refinement-fact ctx t
                                                     (if (boolean-observation? v)
                                                         (boolean-observation-proposition v) v))
                               facts)
                         facts))
                   local))
             (for ([q (in-list (call-contract-outputs body-signature))])
               (prove-observation-clause q entry-values returned return-facts (format "~a return" name)
                                         #:resolve-nat (λ (e) (resolve-nat ctx e))))])))))
  ;; Apply dead-path contextual layout fallbacks only to holes left unresolved by live constraints,
  ;; leaving any hole with conflicting dead-path hints unresolved so an explicit annotation is required.
  (define fallback-candidates (make-hasheq))
  (for ([fallback (in-list (reverse (check-ctx-fallbacks ctx)))])
    (collect-fallback-candidates! ctx fallback-candidates (car fallback) (cdr fallback)))
  (for ([(var candidate) (in-hash fallback-candidates)]
        #:unless (or (eq? candidate 'conflict) (occurs? ctx var candidate)))
    (hash-set! links var candidate))
  ;; Check producers before expressions that consume or forward their results.
  (for ([expr (in-list (reverse (check-ctx-expressions ctx)))])
    (define raw (hash-ref results expr))
    (unless (eq? raw 'dead)
      (define types (map (λ (t) (resolve ctx t)) raw))
      (when (and (not (dead-expr? ctx expr)) (ormap (λ (t) (unresolved? ctx t)) types))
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
  (for ([exit (in-list (reverse (check-ctx-view-exits ctx)))])
    (match-define (list view-expr body-types view-source view-reachable?) exit)
    (when (and view-reachable? (not (dead-expr? ctx view-expr)))
      (for ([t (in-list body-types)])
        (define rt (resolve ctx t))
        (when (contains-view? rt)
          (raise-syntax-error 'pre-racket
                              (format "view: result type cannot contain View, got ~s" (type-datum rt))
                              view-source)))))
  ;; Validate static capacity bounds on empty-vector and drop-empty-vector after unification,
  ;; and record the verified total byte size for lowering.
  (for ([vc (in-list (reverse (check-ctx-vector-caps ctx)))])
    (match-define (list call-expr callee cap-source elem-var cap-expr cap-reachable?) vc)
    (when (and cap-reachable? (not (dead-expr? ctx call-expr)))
      (define total-bytes (check-vector-cap! ctx callee elem-var cap-expr cap-source))
      (hash-set! vector-sizes call-expr total-bytes)))
  ;; A variable can be inferred through a handle without ever appearing by value.
  ;; Check the original instantiations after unification has resolved their links.
  (for ([instance (in-list (reverse (check-ctx-instances ctx)))])
    (match-define (list call-expr callee source variable kind inst-reachable?) instance)
    (cond
      [(eq? kind 'Nat)
       (define resolved-nat (resolve-nat ctx (lin-var variable)))
       (when (and inst-reachable? (not (dead-expr? ctx call-expr)))
         (when (nat-unresolved? ctx resolved-nat)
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
       (define resolved-prov (resolve-prov ctx variable))
       (when (and inst-reachable? (not (dead-expr? ctx call-expr)) (prov-unresolved? ctx resolved-prov))
         (raise-syntax-error 'pre-racket
                             (format "~a: cannot infer Prov provenance parameter; use inst-at or a type annotation" callee)
                             source))]
      [else
       (define type (resolve ctx variable))
       (unless (and (or (not inst-reachable?) (dead-expr? ctx call-expr))
                    (unknown? type))
         (cond
           [(eq? kind 'VectorElem) (check-vector-payload! ctx callee type source)]
           [(eq? kind 'Stack) (check-stack-payload! ctx callee variable source)]
           [(eq? kind 'BoxRef) (check-box-ref-payload! ctx type source)]
           [(eq? kind 'Peek) (check-peek-payload! type source)]
           ;; Allocation and release quantify over objects with a static layout.
           [(memq callee '(ebox debox debox!))
            (unless (type-layout type)
              (raise-syntax-error 'pre-racket (format "~a: expected an object with a static layout, got ~s"
                                                      callee (type-datum type)) source))]
           [else (check-register-instantiation! ctx callee kind type source)]))]))
  ;; Verify deferred set! writability checks after full unification.
  (for ([wc (in-list (reverse (check-ctx-set-writability-checks ctx)))])
    (match-define (list set-expr binder old-ty set-source set-reachable?) wc)
    (when (and set-reachable? (not (dead-expr? ctx set-expr)))
      (define rt (resolve ctx old-ty))
      (unless (copyable-type? rt)
        (raise-syntax-error 'pre-racket
                            (format "cannot overwrite live non-Copy binding ~a via set!; only Copy or consumed bindings may be assigned"
                                    (binding-name binder))
                            set-source))))
  ;; Verify Copy-element (box-set!/vector-set!) and unrestricted-discard (c[ad]{1,4}r)
  ;; requirements after full unification.
  (for ([cc (in-list (reverse (check-ctx-copy-checks ctx)))])
    (match-define (list* call-expr op elem-var cc-source cc-reachable? rest) cc)
    (define unrestricted? (and (pair? rest) (car rest)))
    (when (and cc-reachable? (not (dead-expr? ctx call-expr)))
      (define rt (resolve ctx elem-var))
      (if unrestricted?
          (unless (unrestricted-type? rt)
            (raise-syntax-error 'pre-racket
                                (format "~a: cannot discard non-Copy element of type ~s; use match or split-at to preserve linear elements"
                                        op (type-datum rt))
                                cc-source))
          (unless (copyable-type? rt)
            (raise-syntax-error 'pre-racket
                                (format "~a: element type must be Copy, got ~s" op (type-datum rt))
                                cc-source)))))
  (define (unwrap-loop-type t)
    (match t
      [(checked-loop-type tt) tt]
      [`(Values ,types ...) `(Values ,@(map unwrap-loop-type types))]
      [_ t]))
  (define (apply-rewrites e [seen (seteq)])
    (define e* (and (not (set-member? seen e)) (hash-ref rewritten e #f)))
    (if e*
        (let ([res (apply-rewrites e* (set-add seen e))])
          (copy-expr-metadata! ctx e res)
          res)
        (let ()
          (define (rw x) (apply-rewrites x seen))
          (match-define (expression form source) e)
          (define form*
            (match form
              [(or `(const ,_) `(bool ,_) `(var ,_)) form]
              [`(ann ,v ,t) `(ann ,(rw v) ,(unwrap-loop-type t))]
              [`(view ,pairs ,b) `(view ,pairs ,(rw b))]
              [`(set-version! ,nv ,vt ,r) `(set-version! ,nv ,(and vt (resolve ctx vt)) ,(rw r))]
              [`(bang-op ,op ,ov ,nv ,ot ,nt ,as)
               `(bang-op ,op ,ov ,nv ,(resolve ctx ot) ,(and nt (resolve ctx nt)) ,(map rw as))]
              [`(with-locals ,decls ,inner)
               `(with-locals ,(for/list ([d (in-list decls)]) (cons (car d) (resolve ctx (cdr d)))) ,(rw inner))]
              [`(branch-moves ,moves ,b)
               `(branch-moves ,moves ,(rw b))]
              [`(list->values ,a) `(list->values ,(rw a))]
              [`(variant ,k ,a) `(variant ,k ,(rw a))]
              [`(values ,as) `(values ,(map rw as))]
              [`(list ,as) `(list ,(map rw as))]
              [`(call ,c ,as) `(call ,c ,(map rw as))]
              [`(inst-call ,c ,is ,as) `(inst-call ,c ,is ,(map rw as))]
              [`(if ,t ,y ,n) `(if ,(rw t) ,(rw y) ,(rw n))]
              [`(named-let ,lb ,ns ,ps ,pts ,inits ,rt ,b)
               `(named-let ,lb ,ns ,ps ,(map unwrap-loop-type pts) ,(map rw inits) ,(unwrap-loop-type rt) ,(rw b))]
              [`(loop-call ,lb ,as) `(loop-call ,lb ,(map rw as))]
              [`(let-values ,bs ,rb ,r ,b) `(let-values ,bs ,rb ,(rw r) ,(rw b))]
              [`(match ,s ,arms)
               (define resolved-arms (hash-ref resolved-matches e arms))
               (define arms*
                 (for/list ([arm (in-list resolved-arms)])
                   (struct-copy variant-arm arm [body (rw (variant-arm-body arm))])))
               (when (hash-has-key? resolved-matches e)
                 (hash-set! resolved-matches e arms*))
               `(match ,(rw s) ,arms*)]
              [_ form]))
          (if (equal? form form*)
              e
              (let ([new-e (expression form* source)])
                (copy-expr-metadata! ctx e new-e)
                new-e)))))
  (define body* (apply-rewrites body))
  (for ([(k v) (in-hash loop-param-types)])
    (hash-set! loop-param-types k (map (λ (t) (resolve ctx t)) v)))
  (values param-types (struct-copy definition def [body body*]) loop-param-types version-owners))
