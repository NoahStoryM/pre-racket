#lang racket/base

(require racket/list
         racket/match
         "../ast.rkt"
         "../structs.rkt"
         "../refine.rkt"
         "../types.rkt"
         "../phase1-signature.rkt"
         "context.rkt"
         "unify.rkt")

(provide fixed-slot-primitives
         primitive-types
         builtin-sequence-types
         builtin-type-descriptors
         resolve-inst-arg
         call-signature
         check-ordinary-call!
         check-stack-payload!
         check-box-ref-payload!
         check-peek-payload!
         check-register-instantiation!
         check-vector-payload!
         check-vector-cap!
         extract-nat-witness
         infer-box-ref
         infer-vector-op
         infer-heap-op)

(define fixed-slot-primitives '(put take swap))

(define primitive-types
  (let ([un-i32   (normalize-scheme #'(→ i32 i32))]
        [bin-i32  (normalize-scheme #'(→ i32 i32 i32))]
        [cmp-i32  (normalize-scheme #'(→ i32 i32 Boolean))])
    (hasheq 'ebox   (normalize-scheme #'(∀ ([t : Reg]) (→ (EBox t))))
            'debox  (normalize-scheme #'(∀ ([t : Reg]) (→ (EBox t) Void)))
            'put    (normalize-scheme #'(∀ ([t : Reg]) (→ (EBox t) t (Box t))))
            'take   (normalize-scheme #'(∀ ([t : Reg]) (→ (Box t) (Values (EBox t) t))))
            'swap   (normalize-scheme #'(∀ ([t : Reg]) (→ (Box t) t (Values (Box t) t))))
            'peek   (normalize-scheme #'(∀ ([t : Copy]) (→ (Box t) (Values (Box t) t))))
            'box-ref (normalize-scheme #'(∀ ([t : Reg]) (→ (View (Box t)) (View t))))
            'empty-vector (normalize-scheme #'(∀ ([t : Reg] [cap : (Refine ([i : i32]) (s32>= i 0))]) (→ (Vectorof t 0 cap))))
            'drop-empty-vector (normalize-scheme #'(∀ ([t : Reg] [cap : (Refine ([i : i32]) (s32>= i 0))]) (→ (Vectorof t 0 cap) Void)))
            'vector-push (normalize-scheme #'(∀ ([t : Reg] [f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))] [p : Prov])
                                               (→ (Slice p t f (+ e 1))
                                                  (Refine ([k : i32]) (and (s32>= k 0) (i32= k f)))
                                                  t
                                                  (Slice p t (+ f 1) e))))
            'vector-pop (normalize-scheme #'(∀ ([t : Reg] [f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))] [p : Prov])
                                              (→ (Slice p t (+ f 1) e)
                                                 (Refine ([k : i32]) (and (s32>= k 0) (= k (+ f 1))))
                                                 (Values (Slice p t f (+ e 1)) t))))
            'vector-swap (normalize-scheme #'(∀ ([t : Reg] [f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))] [p : Prov])
                                               (→ (Slice p t f e)
                                                  (Refine ([i : i32]) (and (s32>= i 0) (s32< i f)))
                                                  t
                                                  (Values (Slice p t f e) t))))
            'vector-ref (normalize-scheme #'(∀ ([t : Reg] [f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))] [p : Prov])
                                              (→ (View (Slice p t f e))
                                                 (Refine ([i : i32]) (and (s32>= i 0) (s32< i f)))
                                                 (View t))))
            'vector-split-at (normalize-scheme #'(∀ ([m : (Refine ([i : i32]) (s32>= i 0))] [p : Prov] [t : Reg] [f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))])
                                                   (→ (Slice p t f e)
                                                      (Refine ([k : i32]) (and (s32>= k 0) (i32= k m)))
                                                      (Values (Slice p t f e) (Slice p t f e)))))
            'vector-append (normalize-scheme #'(∀ ([p : Prov] [t : Reg] [f1 : (Refine ([i : i32]) (s32>= i 0))] [e1 : (Refine ([i : i32]) (s32>= i 0))] [f2 : (Refine ([i : i32]) (s32>= i 0))] [e2 : (Refine ([i : i32]) (s32>= i 0))])
                                                 (→ (Slice p t f1 e1)
                                                    (Slice p t f2 e2)
                                                    (Slice p t (+ f1 f2) (+ e1 e2)))))
            'not    (normalize-scheme #'(→ Boolean Boolean))
            'boolean=? (normalize-scheme #'(→ Boolean Boolean Boolean))
            'i32+   bin-i32
            'i32-   bin-i32
            'i32*   bin-i32
            'i32and bin-i32
            'i32or  bin-i32
            'i32xor bin-i32
            'i32shl    bin-i32
            'i32rotl   bin-i32
            'i32rotr   bin-i32
            'i32clz    un-i32
            'i32ctz    un-i32
            'i32popcnt un-i32
            'i32=      cmp-i32
            'i32!=  cmp-i32
            's32shr bin-i32
            's32<   cmp-i32
            's32<=  cmp-i32
            's32>   cmp-i32
            's32>=  cmp-i32
            'u32shr bin-i32
            'u32<   cmp-i32
            'u32<=  cmp-i32
            'u32>   cmp-i32
            'u32>=  cmp-i32)))

;; Compiler-owned dotted type-sequence schemes for `list` and `list->values`.
;; Kept distinct from `primitive-types` so fixed-arity `call-signature` / `scheme-parts`
;; never treat dotted sequence binders as ordinary user `∀` schemes.
(define builtin-sequence-types
  (hasheq 'list
          (normalize-builtin-sequence-scheme
           '(All (A ...) (-> A ... A (List A ... A))))
          'list->values
          (normalize-builtin-sequence-scheme
           '(All (A ...) (-> (List A ... A) (Values A ... A))))))

;; Compiler-owned structured type descriptors for `append`, `append*`, `flatten`, and `apply`.
;; Kept adjacent to `builtin-sequence-types` (and separate from fixed-arity `primitive-types`)
;; so the checker instantiates them directly against existing static tuple and ordinary call rules.
(define builtin-type-descriptors
  (hasheq 'append
          (builtin-type-descriptor
           'append
           '((P . group-pack))
           (list (arg-splice (tuple-each 'P)))
           (list-of-seq (pack-concat '(P))))
          'append*
          (builtin-type-descriptor
           'append*
           '((P . group-pack) (Q . group-pack))
           (list (arg-splice (tuple-each 'P))
                 (arg-value `(List ,(tuple-each 'Q))))
           (list-of-seq (pack-concat '(P Q))))
          'flatten
          (builtin-type-descriptor
           'flatten
           '((A . pack))
           (list (arg-value (tree-shape 'A)))
           (list-of-seq (pack-ref 'A)))
          'apply
          (builtin-type-descriptor
           'apply
           '((f . static-callee) (A . pack) (B . pack))
           (list (static-callee 'f)
                 (arg-splice (pack-ref 'A))
                 (arg-value `(List ,(pack-ref 'B))))
           (call-channel 'f (pack-concat '(A B))))))

(define (resolve-inst-arg ctx raw-arg kind callee inst-source)
  (match-define (raw-inst-arg type-stx tbindings nominals aliases) raw-arg)
  (define rigid-types ((check-ctx-current-rigid-types ctx)))
  (cond
    [(eq? kind 'Nat)
     (substitute-nat-expr (normalize-nat-arg type-stx tbindings) rigid-types)]
    [(eq? kind 'Prov)
     (substitute-prov (normalize-prov-arg type-stx tbindings) rigid-types)]
    [else
     (define raw-type (normalize-inst-type type-stx tbindings nominals aliases))
     (when (lin-expr? raw-type)
       (raise-syntax-error 'pre-racket
                           (format "~a: type parameter cannot be instantiated with erased Index ~s"
                                   callee (lin-expr->datum raw-type))
                           inst-source))
     (when (prov-expr? raw-type)
       (raise-syntax-error 'pre-racket
                           (format "~a: type parameter cannot be instantiated with Prov ~s"
                                   callee (prov->datum raw-type))
                           inst-source))
     (substitute-type raw-type rigid-types)]))

(define (resolve-index-inst-arg ctx raw-type name source gamma)
  (define value (resolve-inst-arg ctx raw-type 'Nat name source))
  (define constant (lin-constant? value))
  (unless (if constant
              (<= 0 constant S32-MAX)
              (eq? (refine-prove (current-gamma ctx gamma) (index-range value)) 'proved))
    (raise-syntax-error 'pre-racket "inst-at: erased Index is not proved in the signed nonnegative i32 range"
                        source))
  value)

(define (check-ordinary-call! ctx name source)
  (when (nominal-bang-operation? (hash-ref (check-ctx-operations ctx) name #f))
    (raise-syntax-error 'pre-racket
                        (format "~a: use a direct ! operation with a local binding as its first argument" name)
                        source)))

(define (call-signature ctx expr name source reachable? gamma [insts '()]
                        #:register-instances? [register-instances? #t]
                        #:direct-bang? [direct-bang? #f])
  (when (and (eq? (current-pre-racket-tier) 'kernel) (memq name '(not boolean=?)))
    (raise-syntax-error 'pre-racket
                        (format "~a is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket" name)
                        source))
  (define op (hash-ref (check-ctx-operations ctx) name #f))
  (when (and op
             (eq? (current-pre-racket-tier) 'kernel)
             (not (memq (nominal-operation-action op) '(pack unpack))))
    (raise-syntax-error 'pre-racket
                        (format "~a is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket" name)
                        source))
  (unless direct-bang? (check-ordinary-call! ctx name source))
  (define scheme
    (hash-ref (check-ctx-schemes ctx) name
              (λ ()
                (raise-syntax-error 'pre-racket (format "unknown function: ~a" name) source))))
  (define-values (bindings arrow) (scheme-parts scheme))
  (define inferred-names (if (call-contract? arrow) (call-contract-inferred-indices arrow) '()))
  (define-values (inferred-bindings source-bindings)
    (partition (λ (b) (memq (car b) inferred-names)) bindings))
  (define-values (remaining explicit-subs)
    (for/fold ([rem source-bindings] [subs (hasheq)]) ([inst (in-list insts)])
      (match-define (list idx raw-type inst-source) inst)
      (when (null? rem)
        (raise-syntax-error 'pre-racket (format "inst-at: ~a has no remaining type parameters" name) inst-source))
      (unless (< idx (length rem))
        (raise-syntax-error 'pre-racket
                            (format "inst-at: type parameter index ~a out of range for ~a (~a remaining)"
                                    idx name (length rem))
                            inst-source))
      (match-define `(,param-name : ,kind) (list-ref rem idx))
      (define inst-val
        (cond
          [(eq? kind 'Nat)
           (resolve-index-inst-arg ctx raw-type name inst-source gamma)]
          [(eq? kind 'Prov)
           (resolve-inst-arg ctx raw-type 'Prov name inst-source)]
          [else
           (define inst-type (resolve-inst-arg ctx raw-type kind name inst-source))
           (cond
             [(memq name '(ebox debox))
              (unless (type-layout inst-type)
                (raise-syntax-error 'pre-racket
                                    (format "~a: expected an object with a static layout, got ~s"
                                            name (type-datum inst-type))
                                    inst-source))]
             [else (check-register-instantiation! ctx name kind inst-type inst-source)])
           inst-type]))
      (values (append (take rem idx) (drop rem (add1 idx)))
              (hash-set subs param-name inst-val))))
  (define all-subs
    (for/fold ([subs explicit-subs]) ([binding (in-list (append remaining inferred-bindings))])
      (match-define `(,param-name : ,kind) binding)
      (cond
        [(eq? kind 'Nat)
         (define nu (fresh-nat-unknown! ctx gamma reachable?))
         (when register-instances?
           (add-instance! ctx (list expr name source nu 'Nat reachable?)))
         (hash-set subs param-name (lin-var nu))]
        [(eq? kind 'Prov)
         (define pu (fresh-prov-unknown! ctx reachable?))
         (when register-instances?
           (add-instance! ctx (list expr name source pu 'Prov reachable?)))
         (hash-set subs param-name pu)]
        [else
         (define variable (fresh-unknown! ctx))
         (when register-instances?
           (add-instance! ctx (list expr name source variable kind reachable?)))
         (hash-set subs param-name variable)])))
  (substitute-type arrow all-subs))

(define (check-stack-payload! ctx callee payload source)
  (define type (resolve ctx payload))
  (when (contains-view? type)
    (raise-syntax-error 'pre-racket
                        (format "~a: cannot store View type ~s in a box"
                                callee (type-datum type))
                        source))
  (unless (stack-type? type)
    (raise-syntax-error 'pre-racket
                        (format "~a: requires a single-value type (Word, Void, Vector, Struct, or value-level ⊕), got ~s"
                                callee (type-datum type))
                        source)))

(define (check-box-ref-payload! ctx payload source)
  (define type (resolve ctx payload))
  (unless (stack-type? type)
    (raise-syntax-error 'pre-racket
                        (format "box-ref: unsupported box payload ~s"
                                (type-datum type))
                        source)))

(define (check-peek-payload! type source)
  (unless (and (stack-type? type) (copyable-type? type))
    (raise-syntax-error 'pre-racket
                        (format "peek: type parameter requires a Copy type, got ~s~a" (type-datum type)
                                (if (and (not (word-type? type)) (not (stack-type? type)) (type-layout type))
                                    "; use a generated structure field operation"
                                    ""))
                        source)))

(define (check-copy! callee type source)
  (unless (kind-allows? 'Copy type)
    (raise-syntax-error 'pre-racket
                        (format "~a: type parameter requires a Copy type, got ~s~a"
                                callee (type-datum type)
                                (cond [(contains-view? type) "; View cannot instantiate this parameter"]
                                      [(not (word-type? type)) "; missing Reg qualification"]
                                      [else "; missing Copy qualification"]))
                        source)))

(define (check-register-instantiation! ctx callee kind type source)
  (define (require-word! [suffix ""])
    (unless (word-type? type)
      (raise-syntax-error 'pre-racket
                          (format "~a: type parameter requires a Word, got ~s~a"
                                  callee (type-datum type) suffix)
                          source)))
  (cond
    ;; Builtins and generated nominal operations have their own
    ;; representation/ownership policy; don't relabel those diagnostics here.
    [(or (hash-has-key? primitive-types callee)
         (hash-has-key? (check-ctx-operations ctx) callee))
     (if (eq? kind 'Copy) (check-copy! callee type source) (require-word!))]
    [else
     (when (contains-view? type)
       (raise-syntax-error 'pre-racket
                           (format "~a: View cannot instantiate a direct function type parameter, got ~s"
                                   callee (type-datum type))
                           source))
     (require-word! "; missing Reg transport for the direct calling protocol")
     (when (and (eq? kind 'Copy) (not (copyable-type? type)))
       (raise-syntax-error 'pre-racket
                           (format "~a: type parameter requires a Copy type, got ~s; missing Copy qualification"
                                   callee (type-datum type))
                           source))]))

(define (check-vector-payload! ctx callee payload source)
  (define type (resolve ctx payload))
  (when (contains-view? type)
    (raise-syntax-error 'pre-racket
                        (format "~a: cannot store View type ~s in a vector"
                                callee (type-datum type))
                        source))
  (unless (stack-type? type)
    (raise-syntax-error 'pre-racket
                        (format "~a: requires a stack-passable element type, got ~s"
                                callee (type-datum type))
                        source)))

(define (check-vector-cap! ctx callee elem-type cap-expr source)
  (define type (resolve ctx elem-type))
  (check-vector-payload! ctx callee type source)
  (define cap-res (resolve-nat ctx cap-expr))
  (define cap-val (lin-constant? cap-res))
  (unless (and cap-val (>= cap-val 0))
    (raise-syntax-error 'pre-racket
                        (format "~a: capacity must be a compile-time non-negative integer constant, got ~s"
                                callee (lin-expr->datum cap-res))
                        source))
  (define lay (type-layout type))
  (unless lay
    (raise-syntax-error 'pre-racket
                        (format "~a: element type ~s has no static layout"
                                callee (type-datum type))
                        source))
  (define stride (layout-size lay))
  (cond
    [(> stride 0)
     (define total-bytes (* cap-val stride))
     (when (> total-bytes 65532)
       (raise-syntax-error 'pre-racket
                           (format "~a: static capacity ~a with element stride ~a bytes exceeds maximum 65532 bytes (~a bytes)"
                                   callee cap-val stride total-bytes)
                           source))
     total-bytes]
    [else
     (when (> cap-val S32-MAX)
       (raise-syntax-error 'pre-racket
                           (format "~a: ZST capacity ~a exceeds maximum signed 32-bit cursor limit ~a"
                                   callee cap-val S32-MAX)
                           source))
     0]))

;; Extract a static Nat affine expression M equated to m-arg under gamma / m-type.
(define (extract-nat-witness ctx m-arg m-type gamma)
  (define m-val (hash-ref (check-ctx-expr-vals ctx) m-arg #f))
  (cond
    [(and m-val (lin-constant? m-val) (>= (lin-constant? m-val) 0))
     (lin-const (lin-constant? m-val))]
    [else
     ;; Prefer the existing unconditional extraction. If no witness can be
     ;; read from it, a bounded second pass may select an arm of an affine conditional only when gamma proves its guard.
     ;; These are candidates, not new facts: the caller still checks the
     ;; signed cursor equality and the independent slice bounds/provenance.
     (define remaining-guard-queries 16)
     (define (collect-le-atoms p acc [select? #f])
       (match p
         [`(and ,ps ...) (for/fold ([a acc]) ([q (in-list ps)]) (collect-le-atoms q a select?))]
         [`(le ,e) (cons e acc)]
         [`(if ,guard ,yes ,no)
          #:when (and select? (positive? remaining-guard-queries))
          (set! remaining-guard-queries (- remaining-guard-queries 2))
          (define yes? (eq? (refine-prove gamma guard) 'proved))
          (define no? (eq? (refine-prove gamma (pred-not guard)) 'proved))
          (cond
            [(and yes? (not no?)) (collect-le-atoms yes acc #t)]
            [(and no? (not yes?)) (collect-le-atoms no acc #t)]
            [else acc])]
         [_ acc]))
     (define (extract select?)
       (define atoms
         (for/fold ([acc '()]) ([p (in-list gamma)])
           (collect-le-atoms p acc select?)))
       (define atom-set (for/hash ([e (in-list atoms)]) (values e #t)))
       ;; Build s32-var -> nat-lin-expr map from equalities e <= 0 and -e <= 0 in gamma.
       (define eq-map
         (for/fold ([mp (hash)]) ([e (in-list atoms)])
           (if (hash-has-key? atom-set (lin-neg e))
               (let ([s32-vars (for/list ([(v k) (in-hash (lin-expr-terms e))]
                                          #:when (not (or (nat-unknown? v)
                                                          (and (rigid? v) (eq? (rigid-kind v) 'Nat)))))
                                 (cons v k))])
                 (match s32-vars
                   [(list (cons v k))
                    #:when (or (= k 1) (= k -1))
                    (define rest (lin-expr (lin-expr-const e) (hash-remove (lin-expr-terms e) v)))
                    (define rhs (if (= k 1) (lin-neg rest) rest))
                    (if (and (nat-only-lin? rhs) (not (hash-has-key? mp v)))
                        (hash-set mp v rhs)
                        mp)]
                   [_ mp]))
               mp)))
       (define (subst-s32-vars e)
         (for/fold ([acc (lin-const (lin-expr-const e))]) ([(v k) (in-hash (lin-expr-terms e))])
           (define repl (hash-ref eq-map v (lin-var v)))
           (lin-add acc (lin-scale k repl))))
       (define from-val
         (and m-val
              (let ([substituted (resolve-nat ctx (subst-s32-vars m-val))])
                (and (nat-only-lin? substituted) substituted))))
       (or from-val
           (match (walk-norm ctx m-type)
             [(and refinement `(Refine i32 ,_ ,_))
              (define self-sym (gensym 'split-m))
              (define sp (value-refinement-fact ctx refinement (lin-var self-sym)))
              (define patoms (collect-le-atoms sp '()))
              (define pset (for/hash ([e (in-list patoms)]) (values e #t)))
              (for/or ([e (in-list patoms)])
                (and (hash-has-key? pset (lin-neg e))
                     (let ([coeff (hash-ref (lin-expr-terms e) self-sym #f)])
                       (and coeff (or (= coeff 1) (= coeff -1))
                            (let* ([rest (lin-expr (lin-expr-const e) (hash-remove (lin-expr-terms e) self-sym))]
                                   [rhs (resolve-nat ctx (subst-s32-vars (if (= coeff 1) (lin-neg rest) rest)))])
                              (and (nat-only-lin? rhs) rhs))))))]
             [_ #f])))
     (or (extract #f) (extract #t))]))

(define (infer-box-ref ctx expr args env source expected reachable? [insts '()] [gamma '()])
  (define current-tail-loop (check-ctx-current-tail-loop ctx))
  (define dead (check-ctx-dead ctx))
  (define (infer-single arg context [want #f] [arg-reachable? reachable?])
    (define res (parameterize ([current-tail-loop #f]) (ctx-infer ctx arg env (and want (list want)) arg-reachable? gamma)))
    (cond
      [(not (result-has-shape? res)) 'dead]
      [(= (length (check-result-types res)) 1) (car (check-result-types res))]
      [else (raise-syntax-error 'pre-racket
                                (format "~a: expected 1 value, got ~a" context (length (check-result-types res)))
                                (expression-source arg))]))
  (unless (= (length args) 1)
    (raise-syntax-error 'pre-racket (format "box-ref: expected 1 argument(s), got ~a" (length args)) source))
  (define elem-var (fresh-unknown! ctx))
  (define remaining-params 1)
  (for ([inst (in-list insts)])
    (match-define (list idx raw-type inst-source) inst)
    (when (zero? remaining-params)
      (raise-syntax-error 'pre-racket "inst-at: box-ref has no remaining type parameters" inst-source))
    (unless (< idx remaining-params)
      (raise-syntax-error 'pre-racket
                          (format "inst-at: type parameter index ~a out of range for box-ref (~a remaining)"
                                  idx remaining-params)
                          inst-source))
    (define inst-type (resolve-inst-arg ctx raw-type 'BoxRef 'box-ref inst-source))
    (check-box-ref-payload! ctx inst-type inst-source)
    (unify! ctx elem-var inst-type inst-source "box-ref inst-at")
    (set! remaining-params (sub1 remaining-params)))
  (define handle-arg (car args))
  (define handle-type (infer-single handle-arg "box-ref argument 1" #f reachable?))
  (define handle-dead? (dead-expr? ctx handle-arg))
  (unless (eq? handle-type 'dead)
    (define resolved-handle (resolve ctx handle-type))
    (match resolved-handle
      [`(View (EBox ,_))
       (raise-syntax-error 'pre-racket
                           (format "box-ref: cannot dereference View of Empty-Boxof ~s"
                                   (type-datum resolved-handle))
                           (expression-source handle-arg))]
      [_ (void)])
    (unify! ctx `(View (Box ,elem-var)) handle-type (expression-source handle-arg) "box-ref argument 1"))
  (define resolved-elem (resolve ctx elem-var))
  (when (and (not handle-dead?) (not (unknown? resolved-elem)))
    (check-box-ref-payload! ctx resolved-elem source))
  (add-instance! ctx (list expr 'box-ref source elem-var 'BoxRef reachable?))
  (cond
    [handle-dead?
     (hash-set! dead expr #t)
     'dead]
    [else
     (list (view-project resolved-elem))]))

(define (infer-vector-op ctx expr name args env source expected reachable? [insts '()] [gamma '()])
  (define current-split-kappa (check-ctx-current-split-kappa ctx))
  (define current-tail-loop (check-ctx-current-tail-loop ctx))
  (define dead (check-ctx-dead ctx))
  (define split-kappa (and (eq? name 'vector-split-at) (current-split-kappa)))
  (define (infer-single arg context [want #f] [arg-reachable? reachable?])
    (parameterize ([current-split-kappa #f])
      (define res (parameterize ([current-tail-loop #f]) (ctx-infer ctx arg env (and want (list want)) arg-reachable? gamma)))
      (cond
        [(not (result-has-shape? res)) 'dead]
        [(= (length (check-result-types res)) 1) (car (check-result-types res))]
        [else (raise-syntax-error 'pre-racket
                                  (format "~a: expected 1 value, got ~a" context (length (check-result-types res)))
                                  (expression-source arg))])))
  (define elem-var (fresh-unknown! ctx))
  (define param-specs
    (cond
      [(memq name '(empty-vector drop-empty-vector))
       (list (list 't 'Type) (list 'cap 'Nat))]
      [(eq? name 'vector-split-at)
       (list (list 'm 'Nat) (list 'p 'Prov) (list 't 'Type) (list 'f 'Nat) (list 'e 'Nat))]
      [(eq? name 'vector-append)
       (list (list 'p 'Prov) (list 't 'Type) (list 'f1 'Nat) (list 'e1 'Nat) (list 'f2 'Nat) (list 'e2 'Nat))]
      [else
       (list (list 't 'Type) (list 'f 'Nat) (list 'e 'Nat) (list 'p 'Prov))]))
  (define-values (remaining explicit-subs)
    (for/fold ([rem param-specs] [subs (hasheq)]) ([inst (in-list insts)])
      (match-define (list idx raw-type inst-source) inst)
      (when (null? rem)
        (raise-syntax-error 'pre-racket (format "inst-at: ~a has no remaining type parameters" name) inst-source))
      (unless (< idx (length rem))
        (raise-syntax-error 'pre-racket
                            (format "inst-at: type parameter index ~a out of range for ~a (~a remaining)"
                                    idx name (length rem))
                            inst-source))
      (match-define (list pname pkind) (list-ref rem idx))
      (define inst-val
        (cond
          [(eq? pkind 'Nat)
           (resolve-index-inst-arg ctx raw-type name inst-source gamma)]
          [(eq? pkind 'Prov)
           (resolve-inst-arg ctx raw-type 'Prov name inst-source)]
          [else
           (define it (resolve-inst-arg ctx raw-type pkind name inst-source))
           (check-vector-payload! ctx name it inst-source)
           it]))
      (values (append (take rem idx) (drop rem (add1 idx)))
              (hash-set subs pname inst-val))))
  (when (hash-has-key? explicit-subs 't)
    (unify! ctx elem-var (hash-ref explicit-subs 't) source (format "~a inst-at" name)))
  (define (nat-param-or-fresh pname)
    (if (hash-has-key? explicit-subs pname)
        (hash-ref explicit-subs pname)
        (lin-var (fresh-nat-unknown! ctx gamma reachable?))))
  (define (prov-param-or-fresh pname)
    (if (hash-has-key? explicit-subs pname)
        (hash-ref explicit-subs pname)
        (fresh-prov-unknown! ctx reachable?)))
  (define (record-vec-elem!)
    (add-instance! ctx (list expr name source elem-var 'VectorElem reachable?)))
  (case name
    [(empty-vector)
     (unless (null? args)
       (raise-syntax-error 'pre-racket (format "empty-vector: expected 0 argument(s), got ~a" (length args)) source))
     (define cap-lin (nat-param-or-fresh 'cap))
     (record-vec-elem!)
     (add-vector-cap! ctx (list expr name source elem-var cap-lin reachable?))
     (list `(Slice ,(prov-root) ,elem-var ,(lin-const 0) ,cap-lin))]
    [(drop-empty-vector)
     (unless (= (length args) 1)
       (raise-syntax-error 'pre-racket (format "drop-empty-vector: expected 1 argument(s), got ~a" (length args)) source))
     (define cap-lin (nat-param-or-fresh 'cap))
     (define handle-arg (car args))
     (define handle-type (infer-single handle-arg "drop-empty-vector argument 1" #f reachable?))
     (define handle-dead? (dead-expr? ctx handle-arg))
     (unless (eq? handle-type 'dead)
       (match (walk-norm ctx handle-type)
         [`(Slice ,p-got ,a-got ,f-got ,e-got)
          (unify-prov! ctx (prov-root) p-got (expression-source handle-arg)
                       "drop-empty-vector (cannot free a slice; only Root vectors can be freed)" reachable?)
          (unify! ctx elem-var a-got (expression-source handle-arg) "drop-empty-vector argument 1" gamma reachable?)
          (unify-nat! ctx (lin-const 0) f-got (expression-source handle-arg)
                      "drop-empty-vector (vector must be empty, filled = 0)" gamma reachable?)
          (unify-nat! ctx cap-lin e-got (expression-source handle-arg) "drop-empty-vector argument 1" gamma reachable?)]
         [other
          (raise-syntax-error 'pre-racket
                              (format "drop-empty-vector argument 1: expected (Vectorof ~s 0 ~s), got ~s"
                                      (type-datum (resolve ctx elem-var)) (lin-expr->datum (resolve-nat ctx cap-lin))
                                      (type-datum (resolve ctx other)))
                              (expression-source handle-arg))]))
     (record-vec-elem!)
     (add-vector-cap! ctx (list expr name source elem-var cap-lin reachable?))
     (if handle-dead?
         (begin (hash-set! dead expr #t) 'dead)
         (list void-type))]
    [(vector-push vector-swap)
     (unless (= (length args) 3)
       (raise-syntax-error 'pre-racket (format "~a: expected 3 argument(s), got ~a" name (length args)) source))
     (define f-param (nat-param-or-fresh 'f))
     (define e-param (nat-param-or-fresh 'e))
     (define p-param (prov-param-or-fresh 'p))
     (define expected-elem
       (match expected
         [(cons `(Slice ,_ ,t ,_ ,_) _) (resolve ctx t)]
         [_ #f]))
     (define handle-arg (car args))
     (define idx-arg (cadr args))
     (define val-arg (caddr args))
     (define handle-type (infer-single handle-arg (format "~a argument 1" name) #f reachable?))
     (define handle-dead? (dead-expr? ctx handle-arg))
     (define-values (p-actual f-actual e-actual e-next)
       (if (eq? handle-type 'dead)
           (values p-param f-param e-param e-param)
           (match (walk-norm ctx handle-type)
             [`(Slice ,p-got ,a-got ,f-got ,e-got)
              (unify-prov! ctx p-param p-got (expression-source handle-arg) (format "~a argument 1" name) reachable?)
              (unify! ctx elem-var a-got (expression-source handle-arg) (format "~a argument 1" name) gamma reachable?)
              (unify-nat! ctx f-param f-got (expression-source handle-arg) (format "~a argument 1" name) gamma reachable?)
              (define e-got* (resolve-nat ctx e-got))
              (cond
                [(eq? name 'vector-push)
                 (when (and reachable? (not handle-dead?))
                   (unless (eq? (refine-prove gamma (pred-cmp '>= e-got* (lin-const 1))) 'proved)
                     (raise-syntax-error 'pre-racket
                                         (format "vector-push: cannot prove remaining capacity (empty >= 1) for ~s"
                                                 (type-datum (resolve ctx handle-type)))
                                         source)))
                 (define e-dec (lin-sub e-got* (lin-const 1)))
                 (unify-nat! ctx e-param e-dec (expression-source handle-arg) "vector-push argument 1" gamma reachable?)
                 (values (resolve-prov ctx p-got) (resolve-nat ctx f-got) e-got* e-dec)]
                [else
                 (unify-nat! ctx e-param e-got* (expression-source handle-arg) "vector-swap argument 1" gamma reachable?)
                 (values (resolve-prov ctx p-got) (resolve-nat ctx f-got) e-got* e-got*)])]
             [other
              #:when (and (not reachable?) (unknown? other))
              (values p-param f-param e-param e-param)]
             [other
              (raise-syntax-error 'pre-racket
                                  (format "~a argument 1: expected a Vectorof or Slice, got ~s"
                                          name (type-datum (resolve ctx other)))
                                  (expression-source handle-arg))])))
     (define resolved-elem (resolve ctx elem-var))
     (when (and (not handle-dead?) (not (unknown? resolved-elem)))
       (check-vector-payload! ctx name resolved-elem source))
     (define idx-want
       (if (eq? name 'vector-push)
           `(Refine i32 k (= ,(refine-self) ,(refine-idx f-actual)))
           `(Refine i32 i (and (>= ,(refine-self) 0) (< ,(refine-self) ,(refine-idx f-actual))))))
     (define idx-live? (and reachable? (not handle-dead?)))
     (define idx-type (infer-single idx-arg (format "~a argument 2" name) idx-want idx-live?))
     (unless (eq? idx-type 'dead)
       (check-subtype! ctx idx-want idx-type idx-arg gamma idx-live? (expression-source idx-arg)
                       (format "~a argument 2" name)))
     (define idx-dead? (or handle-dead? (dead-expr? ctx idx-arg)))
     (define val-live? (and reachable? (not idx-dead?)))
     (define val-context (format "~a argument 3" name))
     (define valid-expected-elem
       (and expected-elem (not (unknown? expected-elem)) (stack-type? expected-elem) expected-elem))
     (define val-hint
       (if (not (unknown? resolved-elem))
           (car (combine-expected ctx (list resolved-elem) (and valid-expected-elem (list valid-expected-elem))))
           valid-expected-elem))
     (define val-got (infer-single val-arg val-context val-hint val-live?))
     (unless (eq? val-got 'dead)
       (cond
         [(not (unknown? resolved-elem))
          (check-subtype! ctx resolved-elem val-got val-arg gamma val-live? (expression-source val-arg) val-context)]
         [else
          (define hw (and valid-expected-elem (walk-norm ctx valid-expected-elem)))
          (define gw (walk-norm ctx val-got))
          (define selected
            (if (and (eq? name 'vector-push) (not handle-dead?) hw
                     (or (word-refine-type? hw) (eq? hw 'i32))
                     (or (word-refine-type? gw) (eq? gw 'i32)))
                (begin
                  (check-subtype! ctx valid-expected-elem val-got val-arg gamma val-live?
                                  (expression-source val-arg) val-context)
                  valid-expected-elem)
                val-got))
          (unify! ctx elem-var selected (expression-source val-arg) val-context)]))
     (define any-dead? (or idx-dead? (dead-expr? ctx val-arg)))
     (record-vec-elem!)
     (cond
       [any-dead?
        (hash-set! dead expr #t)
        'dead]
       [(eq? name 'vector-push)
        (list `(Slice ,(resolve-prov ctx p-actual) ,elem-var ,(lin-add (resolve-nat ctx f-actual) (lin-const 1)) ,(resolve-nat ctx e-next)))]
       [else
        (list `(Slice ,(resolve-prov ctx p-actual) ,elem-var ,(resolve-nat ctx f-actual) ,(resolve-nat ctx e-actual))
              (resolve ctx elem-var))])]
    [(vector-pop)
     (unless (= (length args) 2)
       (raise-syntax-error 'pre-racket (format "vector-pop: expected 2 argument(s), got ~a" (length args)) source))
     (define f-param (nat-param-or-fresh 'f))
     (define e-param (nat-param-or-fresh 'e))
     (define p-param (prov-param-or-fresh 'p))
     (define handle-arg (car args))
     (define idx-arg (cadr args))
     (define handle-type (infer-single handle-arg "vector-pop argument 1" #f reachable?))
     (define handle-dead? (dead-expr? ctx handle-arg))
     (define-values (p-actual f-actual f-next e-actual)
       (if (eq? handle-type 'dead)
           (values p-param (lin-add f-param (lin-const 1)) f-param e-param)
           (match (walk-norm ctx handle-type)
             [`(Slice ,p-got ,a-got ,f-got ,e-got)
              (unify-prov! ctx p-param p-got (expression-source handle-arg) "vector-pop argument 1" reachable?)
              (unify! ctx elem-var a-got (expression-source handle-arg) "vector-pop argument 1" gamma reachable?)
              (unify-nat! ctx e-param e-got (expression-source handle-arg) "vector-pop argument 1" gamma reachable?)
              (define f-got* (resolve-nat ctx f-got))
              (when (and reachable? (not handle-dead?))
                (unless (eq? (refine-prove gamma (pred-cmp '>= f-got* (lin-const 1))) 'proved)
                  (raise-syntax-error 'pre-racket
                                      (format "vector-pop: cannot prove vector is non-empty (filled >= 1) for ~s"
                                              (type-datum (resolve ctx handle-type)))
                                      source)))
              (define f-dec (lin-sub f-got* (lin-const 1)))
              (unify-nat! ctx f-param f-dec (expression-source handle-arg) "vector-pop argument 1" gamma reachable?)
              (values (resolve-prov ctx p-got) f-got* f-dec (resolve-nat ctx e-got))]
             [other
              #:when (and (not reachable?) (unknown? other))
              (values p-param (lin-add f-param (lin-const 1)) f-param e-param)]
             [other
              (raise-syntax-error 'pre-racket
                                  (format "vector-pop argument 1: expected a Vectorof or Slice, got ~s"
                                          (type-datum (resolve ctx other)))
                                  (expression-source handle-arg))])))
     (define resolved-elem (resolve ctx elem-var))
     (when (and (not handle-dead?) (not (unknown? resolved-elem)))
       (check-vector-payload! ctx 'vector-pop resolved-elem source))
     (define idx-want `(Refine i32 k (= ,(refine-self) ,(refine-idx f-actual))))
     (define idx-live? (and reachable? (not handle-dead?)))
     (define idx-type (infer-single idx-arg "vector-pop argument 2" idx-want idx-live?))
     (unless (eq? idx-type 'dead)
       (check-subtype! ctx idx-want idx-type idx-arg gamma idx-live? (expression-source idx-arg) "vector-pop argument 2"))
     (define any-dead? (or handle-dead? (dead-expr? ctx idx-arg)))
     (record-vec-elem!)
     (cond
       [any-dead?
        (hash-set! dead expr #t)
        'dead]
       [else
        (list `(Slice ,(resolve-prov ctx p-actual) ,elem-var ,(resolve-nat ctx f-next) ,(lin-add (resolve-nat ctx e-actual) (lin-const 1)))
              (resolve ctx elem-var))])]
    [(vector-ref)
     (unless (= (length args) 2)
       (raise-syntax-error 'pre-racket (format "vector-ref: expected 2 argument(s), got ~a" (length args)) source))
     (define f-param (nat-param-or-fresh 'f))
     (define e-param (nat-param-or-fresh 'e))
     (define p-param (prov-param-or-fresh 'p))
     (define handle-arg (car args))
     (define idx-arg (cadr args))
     (define handle-type (infer-single handle-arg "vector-ref argument 1" #f reachable?))
     (define handle-dead? (dead-expr? ctx handle-arg))
     (define f-actual
       (if (eq? handle-type 'dead)
           f-param
           (match (walk-norm ctx handle-type)
             [`(View (Slice ,p-got ,a-got ,f-got ,e-got))
              (unify-prov! ctx p-param p-got (expression-source handle-arg) "vector-ref argument 1" reachable?)
              (unify! ctx elem-var a-got (expression-source handle-arg) "vector-ref argument 1" gamma reachable?)
              (unify-nat! ctx f-param f-got (expression-source handle-arg) "vector-ref argument 1" gamma reachable?)
              (unify-nat! ctx e-param e-got (expression-source handle-arg) "vector-ref argument 1" gamma reachable?)
              (resolve-nat ctx f-got)]
             [other
              (raise-syntax-error 'pre-racket
                                  (format "vector-ref argument 1: expected (View (Vectorof ...)) or (View (Slice ...)), got ~s"
                                          (type-datum (resolve ctx other)))
                                  (expression-source handle-arg))])))
     (define resolved-elem (resolve ctx elem-var))
     (when (and (not handle-dead?) (not (unknown? resolved-elem)))
       (check-vector-payload! ctx 'vector-ref resolved-elem source))
     (define idx-want `(Refine i32 i (and (>= ,(refine-self) 0) (< ,(refine-self) ,(refine-idx f-actual)))))
     (define idx-live? (and reachable? (not handle-dead?)))
     (define idx-type (infer-single idx-arg "vector-ref argument 2" idx-want idx-live?))
     (unless (eq? idx-type 'dead)
       (check-subtype! ctx idx-want idx-type idx-arg gamma idx-live? (expression-source idx-arg) "vector-ref argument 2"))
     (define any-dead? (or handle-dead? (dead-expr? ctx idx-arg)))
     (record-vec-elem!)
     (cond
       [any-dead?
        (hash-set! dead expr #t)
        'dead]
       [else
        (list (view-project (resolve ctx elem-var)))])]
    [(vector-split-at)
     (unless (= (length args) 2)
       (raise-syntax-error 'pre-racket (format "vector-split-at: expected 2 argument(s), got ~a" (length args)) source))
     (unless split-kappa
       (raise-syntax-error 'pre-racket
                           "vector-split-at must be bound directly by let-values, let*-values, or match-let*-values"
                           source))
     (define p-param (prov-param-or-fresh 'p))
     (define f-param (nat-param-or-fresh 'f))
     (define e-param (nat-param-or-fresh 'e))
     (define handle-arg (car args))
     (define idx-arg (cadr args))
     (define handle-type (infer-single handle-arg "vector-split-at argument 1" #f reachable?))
     (define handle-dead? (dead-expr? ctx handle-arg))
     (define-values (p-actual f-actual e-actual)
       (if (eq? handle-type 'dead)
           (values p-param f-param e-param)
           (match (walk-norm ctx handle-type)
             [`(Slice ,p-got ,a-got ,f-got ,e-got)
              (unify-prov! ctx p-param p-got (expression-source handle-arg) "vector-split-at argument 1" reachable?)
              (unify! ctx elem-var a-got (expression-source handle-arg) "vector-split-at argument 1" gamma reachable?)
              (unify-nat! ctx f-param f-got (expression-source handle-arg) "vector-split-at argument 1" gamma reachable?)
              (unify-nat! ctx e-param e-got (expression-source handle-arg) "vector-split-at argument 1" gamma reachable?)
              (values (resolve-prov ctx p-got) (resolve-nat ctx f-got) (resolve-nat ctx e-got))]
             [other
              #:when (and (not reachable?) (unknown? other))
              (values p-param f-param e-param)]
             [other
              (raise-syntax-error 'pre-racket
                                  (format "vector-split-at argument 1: expected a Vectorof or Slice, got ~s"
                                          (type-datum (resolve ctx other)))
                                  (expression-source handle-arg))])))
     (define resolved-elem (resolve ctx elem-var))
     (when (and (not handle-dead?) (not (unknown? resolved-elem)))
       (check-vector-payload! ctx 'vector-split-at resolved-elem source))
     (define idx-live? (and reachable? (not handle-dead?)))
     (define explicit-m (hash-ref explicit-subs 'm #f))
     (define idx-hint (and explicit-m `(Refine i32 k (= ,(refine-self) ,(refine-idx explicit-m)))))
     (define idx-type (infer-single idx-arg "vector-split-at argument 2" idx-hint idx-live?))
     (define any-dead? (or handle-dead? (dead-expr? ctx idx-arg)))
     (record-vec-elem!)
     (cond
       [any-dead?
        (hash-set! dead expr #t)
        'dead]
       [else
        (define m-nat
          (or explicit-m
              (extract-nat-witness ctx idx-arg idx-type gamma)
              (if (not idx-live?)
                  (lin-const 0)
                  (raise-syntax-error 'pre-racket
                                      "vector-split-at argument 2: cannot determine static split Index; use a non-negative literal, a Refine witness (= m M), or inst-at"
                                      (expression-source idx-arg)))))
        (define idx-want `(Refine i32 k (= ,(refine-self) ,(refine-idx m-nat))))
        (check-subtype! ctx idx-want idx-type idx-arg gamma idx-live? (expression-source idx-arg) "vector-split-at argument 2")
        (define p* (resolve-prov ctx p-actual))
        (define f* (resolve-nat ctx f-actual))
        (define e* (resolve-nat ctx e-actual))
        (define m* (resolve-nat ctx m-nat))
        (define gamma* (gamma-add-slice-bounds ctx gamma `(Slice ,p* ,elem-var ,f* ,e*)))
        (define-values (fL eL fR eR)
          (cond
            [(not idx-live?)
             (values m* (lin-const 0) (lin-sub f* m*) e*)]
            [(eq? (refine-prove gamma* (pred-and (pred-cmp '>= m* (lin-const 0))
                                                 (pred-cmp '<= m* f*)))
                  'proved)
             ;; Prefix split: 0 <= M <= f
             (values m* (lin-const 0) (lin-sub f* m*) e*)]
            [(eq? (refine-prove gamma* (pred-and (pred-cmp '>= m* f*)
                                                 (pred-cmp '<= m* (lin-add f* e*))))
                  'proved)
             ;; Suffix split: f <= M <= f + e
             (values f* (lin-sub m* f*) (lin-const 0) (lin-sub (lin-add f* e*) m*))]
            [else
             (raise-syntax-error 'pre-racket
                                 (format "vector-split-at: cannot prove split index ~s is within prefix [0, ~s] or suffix [~s, ~s]"
                                         (lin-expr->datum m*) (lin-expr->datum f*)
                                         (lin-expr->datum f*) (lin-expr->datum (lin-add f* e*)))
                                 source)]))
        (list `(Slice ,(prov-left split-kappa p*) ,elem-var ,fL ,eL)
              `(Slice ,(prov-right split-kappa p*) ,elem-var ,fR ,eR))])]
    [(vector-append)
     (unless (= (length args) 2)
       (raise-syntax-error 'pre-racket (format "vector-append: expected 2 argument(s), got ~a" (length args)) source))
     (define p-param (prov-param-or-fresh 'p))
     (define f1-param (nat-param-or-fresh 'f1))
     (define e1-param (nat-param-or-fresh 'e1))
     (define f2-param (nat-param-or-fresh 'f2))
     (define e2-param (nat-param-or-fresh 'e2))
     (define left-arg (car args))
     (define right-arg (cadr args))
     (define left-type (infer-single left-arg "vector-append argument 1" #f reachable?))
     (define left-dead? (dead-expr? ctx left-arg))
     (define right-live? (and reachable? (not left-dead?)))
     (define right-type (infer-single right-arg "vector-append argument 2" #f right-live?))
     (define any-dead? (or left-dead? (dead-expr? ctx right-arg)))
     (record-vec-elem!)
     (cond
       [any-dead?
        (hash-set! dead expr #t)
        'dead]
       [else
        (match* ((walk-norm ctx left-type) (walk-norm ctx right-type))
          [(`(Slice ,pL ,aL ,fL ,eL) `(Slice ,pR ,aR ,fR ,eR))
           (define pL* (resolve-prov ctx pL))
           (define pR* (resolve-prov ctx pR))
           (define parent-prov
             (match* (pL* pR*)
               [((prov-left idL parL) (prov-right idR parR))
                (unless (eq? idL idR)
                  (raise-syntax-error 'pre-racket
                                      (format "vector-append: slices do not come from the same vector-split-at (~s vs ~s)"
                                              (prov->datum pL*) (prov->datum pR*))
                                      source))
                (unify-prov! ctx parL parR source "vector-append" reachable?)
                (unify-prov! ctx p-param parL source "vector-append" reachable?)
                (resolve-prov ctx parL)]
               [(_ _)
                (raise-syntax-error 'pre-racket
                                    (format "vector-append: expected matching (Left κ P) and (Right κ P) slices, got ~s and ~s"
                                            (prov->datum pL*) (prov->datum pR*))
                                    source)]))
           (unify! ctx elem-var aL (expression-source left-arg) "vector-append argument 1" gamma reachable?)
           (unify! ctx elem-var aR (expression-source right-arg) "vector-append argument 2" gamma reachable?)
           (unify-nat! ctx f1-param fL (expression-source left-arg) "vector-append argument 1" gamma reachable?)
           (unify-nat! ctx e1-param eL (expression-source left-arg) "vector-append argument 1" gamma reachable?)
           (unify-nat! ctx f2-param fR (expression-source right-arg) "vector-append argument 2" gamma reachable?)
           (unify-nat! ctx e2-param eR (expression-source right-arg) "vector-append argument 2" gamma reachable?)
           (define eL* (resolve-nat ctx eL))
           (define fR* (resolve-nat ctx fR))
           (when reachable?
             ;; Single disjunctive refine-prove call: eL = 0 \/ fR = 0.
             (define join-goal (pred-or (pred-eq eL* (lin-const 0)) (pred-eq fR* (lin-const 0))))
             (case (refine-prove gamma join-goal)
               [(proved) (void)]
               [(refuted)
                (raise-syntax-error 'pre-racket
                                    (format "vector-append: cannot prove contiguous prefix join condition (refuted: left empty = ~s, right filled = ~s)"
                                            (lin-expr->datum eL*) (lin-expr->datum fR*))
                                    source)]
               [(unknown)
                (raise-syntax-error 'pre-racket
                                    (format "vector-append: cannot prove contiguous prefix join condition (unknown: left empty = ~s, right filled = ~s)"
                                            (lin-expr->datum eL*) (lin-expr->datum fR*))
                                    source)]))
           (list `(Slice ,parent-prov ,elem-var ,(lin-add (resolve-nat ctx fL) fR*) ,(lin-add eL* (resolve-nat ctx eR))))]
          [(l r)
           #:when (and (not reachable?) (or (unknown? l) (unknown? r)))
           (list `(Slice ,p-param ,elem-var ,(lin-add f1-param f2-param) ,(lin-add e1-param e2-param)))]
          [(l r)
           (raise-syntax-error 'pre-racket
                               (format "vector-append: expected two Slice arguments, got ~s and ~s"
                                       (type-datum (resolve ctx l)) (type-datum (resolve ctx r)))
                               source)])])]))

(define (infer-heap-op ctx expr name args env source expected reachable? [insts '()] [gamma '()])
  (define current-tail-loop (check-ctx-current-tail-loop ctx))
  (define dead (check-ctx-dead ctx))
  (when (and (eq? (current-pre-racket-tier) 'kernel) (memq name '(swap peek)))
    (raise-syntax-error 'pre-racket
                        (format "~a is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket" name)
                        source))
  (define (infer-single arg context [want #f] [arg-reachable? reachable?])
    (define res (parameterize ([current-tail-loop #f]) (ctx-infer ctx arg env (and want (list want)) arg-reachable? gamma)))
    (cond
      [(not (result-has-shape? res)) 'dead]
      [(= (length (check-result-types res)) 1) (car (check-result-types res))]
      [else (raise-syntax-error 'pre-racket
                                (format "~a: expected 1 value, got ~a" context (length (check-result-types res)))
                                (expression-source arg))]))
  (define elem-var (fresh-unknown! ctx))
  (define remaining-params 1)
  (for ([inst (in-list insts)])
    (match-define (list idx raw-type inst-source) inst)
    (when (zero? remaining-params)
      (raise-syntax-error 'pre-racket (format "inst-at: ~a has no remaining type parameters" name) inst-source))
    (unless (< idx remaining-params)
      (raise-syntax-error 'pre-racket
                          (format "inst-at: type parameter index ~a out of range for ~a (~a remaining)"
                                  idx name remaining-params)
                          inst-source))
    (define inst-type (resolve-inst-arg ctx raw-type (if (eq? name 'peek) 'Peek 'Stack) name inst-source))
    (if (eq? name 'peek)
        (check-peek-payload! inst-type inst-source)
        (check-stack-payload! ctx name inst-type inst-source))
    (unify! ctx elem-var inst-type inst-source (format "~a inst-at" name))
    (set! remaining-params (sub1 remaining-params)))
  (define (record-heap-instance! kind)
    (add-instance! ctx (list expr name source elem-var kind reachable?)))
  (case name
    [(put swap)
     (define handle-ctor (if (eq? name 'put) 'EBox 'Box))
     (unless (= (length args) 2)
       (raise-syntax-error 'pre-racket (format "~a: expected 2 argument(s), got ~a" name (length args)) source))
     (define expected-elem
       (match expected
         [(cons `(Box ,t) _) (resolve ctx t)]
         [_ #f]))
     (define handle-arg (car args))
     (define val-arg (cadr args))
     (define handle-hint (and expected-elem `(,handle-ctor ,expected-elem)))
     (define handle-type (infer-single handle-arg (format "~a argument 1" name) handle-hint reachable?))
     (define handle-dead? (dead-expr? ctx handle-arg))
     (unless (eq? handle-type 'dead)
       (unify! ctx `(,handle-ctor ,elem-var) handle-type (expression-source handle-arg)
               (format "~a argument 1" name)))
     (define resolved-elem (resolve ctx elem-var))
     (when (and (not handle-dead?) (not (unknown? resolved-elem)))
       (check-stack-payload! ctx name resolved-elem source))
     (define val-live? (and reachable? (not handle-dead?)))
     (define val-context (format "~a argument 2" name))
     (define valid-expected-elem
       (and expected-elem (not (unknown? expected-elem)) (stack-type? expected-elem) expected-elem))
     (define val-hint
       (if (not (unknown? resolved-elem))
           (car (combine-expected ctx (list resolved-elem) (and valid-expected-elem (list valid-expected-elem))))
           valid-expected-elem))
     (define val-got (infer-single val-arg val-context val-hint val-live?))
     (unless (eq? val-got 'dead)
       (cond
         [(not (unknown? resolved-elem))
          (check-subtype! ctx resolved-elem val-got val-arg gamma val-live? (expression-source val-arg) val-context)]
         [else
          (define hw (and valid-expected-elem (walk-norm ctx valid-expected-elem)))
          (define gw (walk-norm ctx val-got))
          (define selected
            (if (and (eq? name 'put) (not handle-dead?) hw
                     (or (word-refine-type? hw) (eq? hw 'i32))
                     (or (word-refine-type? gw) (eq? gw 'i32)))
                (begin
                  (check-subtype! ctx valid-expected-elem val-got val-arg gamma val-live?
                                  (expression-source val-arg) val-context)
                  valid-expected-elem)
                val-got))
          (unify! ctx elem-var selected (expression-source val-arg) val-context)]))
     (define any-dead? (or handle-dead? (dead-expr? ctx val-arg)))
     (when (and any-dead? (not handle-dead?) valid-expected-elem)
       (add-fallback! ctx (cons elem-var valid-expected-elem)))
     (record-heap-instance! 'Stack)
     (cond
       [any-dead?
        (hash-set! dead expr #t)
        'dead]
       [(eq? name 'put)
        (list `(Box ,elem-var))]
       [else
        (list `(Box ,elem-var) (resolve ctx elem-var))])]
    [(take peek)
     (unless (= (length args) 1)
       (raise-syntax-error 'pre-racket (format "~a: expected 1 argument(s), got ~a" name (length args)) source))
     (define handle-arg (car args))
     (define expected-elem
       (match expected
         [(cons `(,(? (λ (c) (eq? c (if (eq? name 'take) 'EBox 'Box)))) ,t) _) (resolve ctx t)]
         [_ #f]))
     (define handle-type
       (infer-single handle-arg (format "~a argument 1" name)
                     (and expected-elem `(Box ,expected-elem)) reachable?))
     (define handle-dead? (dead-expr? ctx handle-arg))
     (unless (eq? handle-type 'dead)
       (unify! ctx `(Box ,elem-var) handle-type (expression-source handle-arg)
               (format "~a argument 1" name)))
     (define resolved-elem (resolve ctx elem-var))
     (when (and (not handle-dead?) (not (unknown? resolved-elem)))
       (cond
         [(eq? name 'peek)
          (when (or (not (stack-type? resolved-elem)) (not (unresolved? ctx resolved-elem)))
            (check-peek-payload! resolved-elem (expression-source handle-arg)))]
         [else
          (check-stack-payload! ctx name resolved-elem source)]))
     (record-heap-instance! (if (eq? name 'peek) 'Peek 'Stack))
     (cond
       [handle-dead?
        (hash-set! dead expr #t)
        'dead]
       [else
        (define out-handle (if (eq? name 'take) `(EBox ,elem-var) `(Box ,elem-var)))
        (list out-handle resolved-elem)])]))
