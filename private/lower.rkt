#lang racket/base

(require racket/list
         racket/match
         racket/set
         "ast.rkt"
         "check.rkt"
         "structs.rkt"
         "types.rkt"
         "wasm-ir.rkt"
         "wasm-opt.rkt")

(provide lower-to-wasm)

(define memory-size 65536)

(define (sized-name name size)
  (string->symbol (format "$~a-~a" name size)))

;; Memory index 0 has one fixed page. Offset 0 is an end-of-list sentinel.
;; Only free blocks use their first word as metadata.
(define (allocator-bucket size)
  (define head (sized-name 'free-head size))
  (define bump-code
    (if (> size (- memory-size 4))
        '((unreachable))
        `((global.get $bump)
          (local.tee $ptr)
          (i32.const ,(- memory-size size))
          (i32.gt_u)
          (if (then (unreachable)))
          (local.get $ptr)
          (i32.const ,size)
          (i32.add)
          (global.set $bump)
          (local.get $ptr))))
  (values
   (wasm-global head #t 'i32 '(i32.const 0))
   (list
    (wasm-func (sized-name 'alloc size)
               '()
               '(i32)
               '([$ptr i32])
               `((global.get ,head)
                 (local.tee $ptr)
                 (if (result i32)
                     (then
                      (local.get $ptr)
                      (i32.load)
                      (global.set ,head)
                      (local.get $ptr))
                     (else ,@bump-code))))
    (wasm-func (sized-name 'free size)
               '([$ptr i32])
               '()
               '()
               `((local.get $ptr)
                 (global.get ,head)
                 (i32.store)
                 (local.get $ptr)
                 (global.set ,head))))))

(define (memory-instruction opcode offset)
  (if offset (list opcode (string->symbol (format "offset=~a" offset))) (list opcode)))

(define scalar-ops
  '((not    . i32.eqz)
    (i32+   . i32.add)
    (i32-   . i32.sub)
    (i32*   . i32.mul)
    (i32and . i32.and)
    (i32or  . i32.or)
    (i32xor . i32.xor)
    (i32shl    . i32.shl)
    (i32rotl   . i32.rotl)
    (i32rotr   . i32.rotr)
    (i32clz    . i32.clz)
    (i32ctz    . i32.ctz)
    (i32popcnt . i32.popcnt)
    (i32=      . i32.eq)
    (i32!=  . i32.ne)
    (s32shr . i32.shr_s)
    (s32<   . i32.lt_s)
    (s32<=  . i32.le_s)
    (s32>   . i32.gt_s)
    (s32>=  . i32.ge_s)
    (u32shr . i32.shr_u)
    (u32<   . i32.lt_u)
    (u32<=  . i32.le_u)
    (u32>   . i32.gt_u)
    (u32>=  . i32.ge_u)))

(define (result-clause types [names '()])
  (if (or (eq? types 'dead) (null? types))
      '()
      (let ([slots (for/sum ([type (in-list types)]) (type-slots type names))])
        (if (zero? slots) '() `((result ,@(make-list slots 'i32)))))))

(define (field-slot-offsets base-offset count)
  (for/list ([k (in-range count)]) (+ base-offset (* 4 k))))

(define (collect-local-uses instrs)
  (define reads (make-hasheq))
  (define refs (make-hasheq))
  (let walk ([xs instrs])
    (for ([ins (in-list xs)])
      (match ins
        [`(local.get ,loc)
         (hash-set! reads loc #t)
         (hash-set! refs loc #t)]
        [(or `(local.set ,loc) `(local.tee ,loc))
         (hash-set! refs loc #t)]
        [`(if (result ,_ ...) (then ,t ...) (else ,e ...)) (walk t) (walk e)]
        [`(if (then ,t ...) (else ,e ...)) (walk t) (walk e)]
        [`(if (then ,t ...)) (walk t)]
        [`(block ,_ (result ,_ ...) ,body ...) (walk body)]
        [`(block ,_ ,body ...) (walk body)]
        [`(loop ,_ (result ,_ ...) ,body ...) (walk body)]
        [`(loop ,_ ,body ...) (walk body)]
        [_ (void)])))
  (values reads refs))

;; Remove trap-free (local.get $ptr) (i32.load [offset=...]) (local.set $dst)
;; triples when $dst is never read anywhere in the function body.
(define (elim-dead-loads instrs reads)
  (let loop ([xs instrs] [acc '()])
    (match xs
      ['() (reverse acc)]
      [(list* `(local.get ,_) (or '(i32.load) `(i32.load ,_)) `(local.set ,dst) rest)
       #:when (not (hash-has-key? reads dst))
       (loop rest acc)]
      [(cons ins rest)
       (define cleaned
         (match ins
           [`(if (result ,r ...) (then ,t ...) (else ,e ...))
            `(if (result ,@r) (then ,@(elim-dead-loads t reads)) (else ,@(elim-dead-loads e reads)))]
           [`(if (then ,t ...) (else ,e ...))
            `(if (then ,@(elim-dead-loads t reads)) (else ,@(elim-dead-loads e reads)))]
           [`(if (then ,t ...))
            `(if (then ,@(elim-dead-loads t reads)))]
           [`(block ,lbl (result ,r ...) ,body ...)
            `(block ,lbl (result ,@r) ,@(elim-dead-loads body reads))]
           [`(block ,lbl ,body ...)
            `(block ,lbl ,@(elim-dead-loads body reads))]
           [`(loop ,lbl (result ,r ...) ,body ...)
            `(loop ,lbl (result ,@r) ,@(elim-dead-loads body reads))]
           [`(loop ,lbl ,body ...)
            `(loop ,lbl ,@(elim-dead-loads body reads))]
           [_ ins]))
       (loop rest (cons cleaned acc))])))

;; WAT `idchar` subset that is also printed unescaped by Racket's `pretty-write`.
(define (safe-wat-id-char? ch)
  (define code (char->integer ch))
  (or (<= (char->integer #\a) code (char->integer #\z))
      (<= (char->integer #\A) code (char->integer #\Z))
      (<= (char->integer #\0) code (char->integer #\9))
      (and (memv ch '(#\- #\_ #\? #\! #\+ #\* #\/ #\< #\> #\= #\. #\: #\$ #\% #\& #\^ #\~ #\@)) #t)))

(define (reserved-func-id? str)
  (regexp-match? #rx"^\\$(?:alloc|free)-[0-9]+$" str))

(define (sanitize-wat-func-name name)
  (define raw (symbol->string name))
  (define cleaned
    (list->string
     (for/list ([ch (in-string raw)])
       (if (safe-wat-id-char? ch) ch #\_))))
  (if (string=? cleaned "")
      "fn"
      cleaned))

(define (make-unique-func-id name used-ids)
  (define base (string-append "$" (sanitize-wat-func-name name)))
  (define (usable? s)
    (and (not (reserved-func-id? s))
         (not (set-member? used-ids (string->symbol s)))))
  (define chosen
    (if (usable? base)
        (string->symbol base)
        (let loop ([i 1])
          (define cand (format "~a-~a" base i))
          (if (usable? cand)
              (string->symbol cand)
              (loop (add1 i))))))
  (set-add! used-ids chosen)
  chosen)

(define (memory-op-symbol? sym)
  (and (symbol? sym)
       (regexp-match? #rx"^(?:(?:i32|i64|f32|f64)\\.(?:load|store)|memory\\.)"
                      (symbol->string sym))))

(define (instrs-use-memory? instrs)
  (for/or ([ins (in-list instrs)])
    (match ins
      [`(if (result ,_ ...) (then ,t ...) (else ,e ...))
       (or (instrs-use-memory? t) (instrs-use-memory? e))]
      [`(if (then ,t ...) (else ,e ...))
       (or (instrs-use-memory? t) (instrs-use-memory? e))]
      [`(if (then ,t ...))
       (instrs-use-memory? t)]
      [`(block ,_ (result ,_ ...) ,body ...)
       (instrs-use-memory? body)]
      [`(block ,_ ,body ...)
       (instrs-use-memory? body)]
      [`(loop ,_ (result ,_ ...) ,body ...)
       (instrs-use-memory? body)]
      [`(loop ,_ ,body ...)
       (instrs-use-memory? body)]
      [(cons op _)
       (memory-op-symbol? op)]
      [_ #f])))

(define (lower-to-wasm checked #:opt? [opt? (current-wasm-opt?)])
  (unless (checked-module? checked)
    (raise-argument-error 'lower-to-wasm "checked-module?" checked))
  ;; This entry point emits default scalar exports; never discard a checked
  ;; export policy. Public linked emission filters before optimization.
  (when (checked-module-has-export-policy? checked)
    (error 'checked-ir "lower-to-wasm: default emission would discard an export policy"))
  (define definitions (checked-module-definitions checked))
  (define used-func-ids (mutable-seteq))
  (define names
    (for/hasheq ([def (in-list definitions)])
      (define name (definition-name def))
      (values name (make-unique-func-id name used-func-ids))))
  (define sizes (make-hasheqv))
  (define (allocator-call name size)
    (hash-set! sizes size #t)
    `(call ,(sized-name name size)))
  (define functions
    (for/list ([def (in-list definitions)])
      (lower-function def names checked allocator-call opt?)))
  ;; Automatic Wasm host exports are restricted to monomorphic scalar (i32) signatures.
  ;; Export names are stored as raw Racket strings; WAT serialization handles escaping.
  (define exports
    (for/list ([def (in-list definitions)]
               #:when (scalar-export-scheme? (definition-scheme def)))
      (define name (definition-name def))
      (wasm-export (symbol->string name) 'func (hash-ref names name))))
  (define-values (bucket-globals bucket-funcs)
    (for/fold ([globs '()] [funcs '()]) ([size (in-list (sort (hash-keys sizes) <))])
      (define-values (glob fns) (allocator-bucket size))
      (values (cons glob globs) (append funcs fns))))
  (define uses-memory?
    (or (pair? bucket-funcs)
        (ormap (λ (fn) (instrs-use-memory? (wasm-func-body fn))) functions)))
  (define memory (and uses-memory? (wasm-memory 1 1)))
  (define all-globals
    (if uses-memory?
        (cons (wasm-global '$bump #t 'i32 '(i32.const 4)) (reverse bucket-globals))
        '()))
  (define all-functions (append bucket-funcs functions))
  (define mod (wasm-module memory all-globals all-functions exports))
  (if opt? (optimize-wasm-module mod) mod))

(define (lower-function def names checked allocator-call [opt? #t])
  (match-define (checked-module _ operations results dead resolved-matches vector-sizes) checked)
  (match-define (definition name fixed-params rest-param scheme body _) def)
  (define params (if rest-param (append fixed-params (list rest-param)) fixed-params))
  (define-values (type-bindings arrow) (scheme-parts scheme))
  (define type-names
    (for/list ([b (in-list type-bindings)] #:when (kind? (caddr b)))
      (car b)))
  (define-values (inputs outputs) (signature-parts arrow))
  (define next-local 0)
  (define (fresh-local!)
    (begin0 (string->symbol (format "$v~a" next-local))
      (set! next-local (add1 next-local))))
  (define next-label 0)
  (define (fresh-label! prefix)
    (begin0 (string->symbol (format "$~a~a" prefix next-label))
      (set! next-label (add1 next-label))))

  (define param-local-groups
    (for/list ([type (in-list inputs)])
      (for/list ([_ (in-range (type-slots type type-names))])
        (fresh-local!))))
  (define param-locals (append* param-local-groups))

  (define locals '())
  (define (new-local!)
    (define local (fresh-local!))
    (set! locals (cons local locals))
    local)
  (define (new-locals! count)
    (for/list ([_ (in-range count)]) (new-local!)))
  (define version-locals (make-hasheq))
  (define (lookup-locs binder env)
    (hash-ref env binder (λ () (hash-ref version-locals binder))))

  ;; A result sequence is pushed in source order, so its last value is popped first.
  (define (local-sets names)
    (for/list ([name (in-list (reverse names))]) `(local.set ,name)))

  (define (slice-locals available types)
    (let loop ([remaining available] [types types] [acc '()])
      (match types
        ['() (reverse acc)]
        [(cons type rest)
         (define count (type-slots type type-names))
         (define-values (taken tail) (split-at remaining count))
         (loop tail rest (cons taken acc))])))

  (define (dead-expr? expr)
    (hash-has-key? dead expr))

  ;; Expressions that cannot allocate, free, mutate memory, or call user functions.
  ;; Cached per expression so nested bindings stay linear even when facts are live.
  (define pure-memory-cache (make-hasheq))
  (define (expr-pure-memory? expr)
    (hash-ref!
     pure-memory-cache
     expr
     (λ ()
       (match (expression-form expr)
         [(or `(const ,_) `(bool ,_) `(var ,_)) #t]
         [`(ann ,v ,_) (expr-pure-memory? v)]
         [`(set-version! ,_ ,_ ,r) (expr-pure-memory? r)]
         [`(with-locals ,_ ,inner) (expr-pure-memory? inner)]
         [`(branch-moves ,_ ,b) (expr-pure-memory? b)]
         [`(values ,args) (andmap expr-pure-memory? args)]
         [`(list ,args) (andmap expr-pure-memory? args)]
         [`(list->values ,arg) (expr-pure-memory? arg)]
         [`(variant ,_ ,arg) (expr-pure-memory? arg)]
         [`(let-values ,_ ,_ ,rhs ,body)
          (and (expr-pure-memory? rhs) (expr-pure-memory? body))]
         [`(if ,test ,yes ,no)
          (and (expr-pure-memory? test) (expr-pure-memory? yes) (expr-pure-memory? no))]
         [`(named-let ,_ ,_ ,_ ,_ ,inits ,_ ,body)
          (and (andmap expr-pure-memory? inits) (expr-pure-memory? body))]
         [`(loop-call ,_ ,args)
          (andmap expr-pure-memory? args)]
         [(or `(call ,callee ,args) `(inst-call ,callee ,_ ,args))
          (and (andmap expr-pure-memory? args)
               (or (and (assq callee scalar-ops) #t)
                   (match (hash-ref operations callee #f)
                     [(nominal-operation _ action _ _ _ _ _) (memq action '(pack unpack))]
                     [_ #f])))]
         [_ #f]))))

  (define (retain-facts facts expr)
    (if (or (hash-empty? facts) (expr-pure-memory? expr))
        facts
        (hasheq)))

  (define (unwrap-ann expr)
    (match (expression-form expr)
      [`(ann ,inner ,_) (unwrap-ann inner)]
      [_ expr]))

  (define (unwrap-var-binder expr)
    (match (expression-form expr)
      [`(var ,binder) binder]
      [`(ann ,inner ,_) (unwrap-var-binder inner)]
      [_ #f]))

  (define (expr-mentions-binder? expr target)
    (let walk ([e expr])
      (match (expression-form e)
        [`(var ,b) (eq? b target)]
        [`(ann ,inner ,_) (walk inner)]
        [`(set-version! ,_ ,_ ,r) (walk r)]
        [`(bang-op ,_ ,ov ,_ ,_ ,_ ,args) (or (eq? ov target) (ormap walk args))]
        [`(with-locals ,_ ,inner) (walk inner)]
        [`(branch-moves ,moves ,b) (or (ormap (λ (m) (eq? (cdr m) target)) moves) (walk b))]
        [`(list->values ,inner) (walk inner)]
        [`(view ,frozen-pairs ,body)
         (or (ormap (λ (p) (eq? (cdr p) target)) frozen-pairs)
             (walk body))]
        [`(variant ,_ ,arg) (walk arg)]
        [(or `(values ,args) `(list ,args) `(call ,_ ,args) `(inst-call ,_ ,_ ,args))
         (ormap walk args)]
        [`(let-values ,_ ,_ ,rhs ,body)
         (or (walk rhs) (walk body))]
        [`(if ,t ,y ,n)
         (or (walk t) (walk y) (walk n))]
        [`(named-let ,_ ,_ ,_ ,_ ,inits ,_ ,body)
         (or (ormap walk inits) (walk body))]
        [`(loop-call ,_ ,args)
         (ormap walk args)]
        [`(match ,scrut ,arms)
         (or (walk scrut)
             (ormap (λ (a) (walk (variant-arm-body a))) arms))]
        [_ #f])))

  (define (bind-pattern-locals pat group type env)
    (match pat
      [(? binding?) (hash-set env pat group)]
      [(struct-pattern _ sub-pats _)
       (define-values (viewing? inner)
         (match type
           [`(View ,inner) (values #t inner)]
           [_ (values #f type)]))
       (define raw-sub-types (nominal-instantiated-fields (car inner) (cdr inner)))
       (define sub-types (if viewing? (map view-project raw-sub-types) raw-sub-types))
       (define sub-groups (slice-locals group sub-types))
       (for/fold ([env env]) ([sp (in-list sub-pats)] [sg (in-list sub-groups)] [st (in-list sub-types)])
         (bind-pattern-locals sp sg st env))]))

  ;; Choose between a dense br_table and a compact sparse i32.eq/br_if chain
  ;; so matches with an else branch and high/sparse tags scale with the number
  ;; of explicit arms rather than the maximum tag value or Fin cardinality.
  (define (make-tag-dispatch tag-local present-tags label-by-tag else-label trap-label sum-info)
    (define count (if (list? sum-info) (length sum-info) sum-info))
    (define table-len (if else-label (if (null? present-tags) 0 (add1 (last present-tags))) count))
    (define use-sparse?
      (and else-label
           (or (null? present-tags)
               (> table-len (max 16 (* 2 (length present-tags)))))))
    (cond
      [use-sparse?
       (append
        (append*
         (for/list ([tag (in-list present-tags)])
           `((local.get ,tag-local)
             (i32.const ,tag)
             (i32.eq)
             (br_if ,(hash-ref label-by-tag tag)))))
        `((br ,else-label)))]
      [else
       (define default-target (or else-label trap-label))
       (define table-targets
         (for/list ([tag (in-range table-len)])
           (cond
             [(hash-has-key? label-by-tag tag) (hash-ref label-by-tag tag)]
             [(and else-label (not (and (list? sum-info) (uninhabited-type? (list-ref sum-info tag))))) else-label]
             [else trap-label])))
       `((local.get ,tag-local) (br_table ,@table-targets ,default-target))]))

  ;; Fused lowering for (Box (⊕ ...)) / (View (Box (⊕ ...))) with n >= 2 arms:
  ;; evaluate box-arg once into ptr-local, load ONLY the tag at offset 0, dispatch
  ;; via br_table (or sparse chain), and inside each reachable arm load ONLY that
  ;; arm's active payload slots before lowering the arm body (so put/debox on eb is safe).
  (define (lower-fused-boxed-sum-match match-expr box-arg eb-binder sum-arms arms env facts)
    (define box-code (lower box-arg env facts))
    (cond
      [(dead-expr? box-arg) box-code]
      [(null? arms) `(,@box-code (unreachable))]
      [else
       (define ptr-local (new-local!))
       (define tag-local (new-local!))
       (define base-env (if eb-binder (hash-set env eb-binder (list ptr-local)) env))
       (define arm-facts (retain-facts facts box-arg))
       (define sum-type `(⊕ ,@sum-arms))
       (define else-arm (findf (λ (a) (eq? (variant-arm-tag a) 'else)) arms))
       (define arm-by-tag
         (for/hasheqv ([arm (in-list arms)] #:when (integer? (variant-arm-tag arm)))
           (values (variant-arm-tag arm) arm)))
       (define done-label (fresh-label! 'done))
       (define trap-label (fresh-label! 'trap))
       (define else-label (and else-arm (fresh-label! 'else)))
       (define present-tags (sort (hash-keys arm-by-tag) <))
       (define label-by-tag
         (for/hasheqv ([tag (in-list present-tags)])
           (values tag (fresh-label! 'arm))))
       (define expr-types (hash-ref results match-expr))
       (define dead-result? (or (dead-expr? match-expr) (eq? expr-types 'dead)))
       (define result (if dead-result? '() (result-clause expr-types type-names)))
       (define (lower-arm tag arm arm-type)
         (match-define (variant-arm _ binders body _) arm)
         (define arm-slot-count (type-slots arm-type type-names))
         (define arm-payload-locals (new-locals! arm-slot-count))
         (define arm-loads
           (append*
            (for/list ([loc (in-list arm-payload-locals)] [i (in-naturals 1)])
              `((local.get ,ptr-local) ,(memory-instruction 'i32.load (* 4 i)) (local.set ,loc)))))
         (define arm-env (bind-pattern-locals (car binders) arm-payload-locals arm-type base-env))
         (define this-arm-facts
           (if (and opt? eb-binder)
               (let* ([total-slots (type-slots sum-type type-names)]
                      [pad-count (- total-slots 1 arm-slot-count)]
                      [slot-facts
                       (list->vector
                        (append (list (cons 'const tag))
                                (map (λ (loc) (cons 'var loc)) arm-payload-locals)
                                (make-list pad-count #f)))])
                 (hash-set arm-facts ptr-local slot-facts))
               arm-facts))
         (append arm-loads (lower body arm-env this-arm-facts)))
       (define (lower-else-arm arm)
         (match-define (variant-arm _ binders body _) arm)
         (define max-payload (sub1 (type-slots sum-type type-names)))
         (define arm-payload-locals (new-locals! max-payload))
         (define arm-loads
           (append*
            (for/list ([loc (in-list arm-payload-locals)] [i (in-naturals 1)])
              `((local.get ,ptr-local) ,(memory-instruction 'i32.load (* 4 i)) (local.set ,loc)))))
         (define arm-env (bind-pattern-locals (car binders) (cons tag-local arm-payload-locals) sum-type base-env))
         (define this-else-facts
           (if (and opt? eb-binder)
               (let ([slot-facts
                      (list->vector
                       (cons (cons 'var tag-local)
                             (map (λ (loc) (cons 'var loc)) arm-payload-locals)))])
                 (hash-set arm-facts ptr-local slot-facts))
               arm-facts))
         (append arm-loads (lower body arm-env this-else-facts)))
       (define inner (make-tag-dispatch tag-local present-tags label-by-tag else-label trap-label sum-arms))
       (define inner+else
         (if else-arm
             `((block ,else-label ,@inner)
               ,@(lower-else-arm else-arm)
               (br ,done-label))
             inner))
       (define dispatched
         (for/fold ([body inner+else])
                   ([tag (in-list present-tags)])
           (define label (hash-ref label-by-tag tag))
           (define arm (hash-ref arm-by-tag tag))
           `((block ,label ,@body)
             ,@(lower-arm tag arm (list-ref sum-arms tag))
             (br ,done-label))))
       `(,@box-code
         (local.tee ,ptr-local)
         (i32.load offset=0)
         (local.set ,tag-local)
         (block ,done-label ,@result
           (block ,trap-label ,@dispatched)
           (unreachable))
         ,@(if dead-result? '((unreachable)) '()))]))

  ;; Attempt to fuse (let-values ([(eb val) (take expr)]) (match/values[-at] val ...))
  ;; or (let-values ([(val) (box-ref expr)]) (match/values[-at] val ...))
  ;; when expr is a boxed sum with >= 2 arms and val is single-use.
  (define (try-lower-fused-let-match bindings rhs body env facts)
    (define rhs* (unwrap-ann rhs))
    (define body* (unwrap-ann body))
    (match (expression-form body*)
      [`(match ,scrutinee ,raw-arms)
       (define arms (hash-ref resolved-matches body* raw-arms))
       (define scrutinee-var (unwrap-var-binder scrutinee))
       (define scrutinee-types (hash-ref results scrutinee))
       (match* (bindings (expression-form rhs*) scrutinee-types)
         [((list eb-binder val-binder)
           (or `(call take (,box-arg)) `(inst-call take ,_ (,box-arg)))
           `((⊕ ,sum-arms ...)))
          #:when (and (eq? scrutinee-var val-binder)
                      (>= (length sum-arms) 2)
                      (not (single-inhabited-sum-arm (car scrutinee-types)))
                      (match (hash-ref results box-arg)
                        [`((Box ,raw-sum))
                         (and (match raw-sum [`(⊕ ,raw-sum-arms ...) (>= (length raw-sum-arms) 2)] [_ #f])
                              (not (single-inhabited-sum-arm raw-sum)))]
                        [_ #f])
                      (not (ormap (λ (arm) (expr-mentions-binder? (variant-arm-body arm) val-binder))
                                  arms)))
          (lower-fused-boxed-sum-match body* box-arg eb-binder sum-arms arms env facts)]
         [((list val-binder)
           (or `(call box-ref (,view-box-arg)) `(inst-call box-ref ,_ (,view-box-arg)))
           `((⊕ ,sum-arms ...)))
          #:when (and (eq? scrutinee-var val-binder)
                      (>= (length sum-arms) 2)
                      (not (single-inhabited-sum-arm (car scrutinee-types)))
                      (match (hash-ref results view-box-arg)
                        [`((View (Box ,raw-sum)))
                         (and (match raw-sum [`(⊕ ,raw-sum-arms ...) (>= (length raw-sum-arms) 2)] [_ #f])
                              (not (single-inhabited-sum-arm raw-sum)))]
                        [_ #f])
                      (not (ormap (λ (arm) (expr-mentions-binder? (variant-arm-body arm) val-binder))
                                  arms)))
          (lower-fused-boxed-sum-match body* view-box-arg #f sum-arms arms env facts)]
         [(_ _ _) #f])]
      [_ #f]))

  (define (expr-slot-count expr)
    (define ts (hash-ref results expr))
    (if (eq? ts 'dead)
        0
        (for/sum ([t (in-list ts)]) (type-slots t type-names))))

  ;; Flatten pure structural wrappers (ann, values, vector, vector->values, struct pack)
  ;; into per-slot var references or arbitrary expressions while preserving exact
  ;; left-to-right evaluation order of all non-var and 0-slot side-effecting expressions.
  (define (flatten-slot-items es env)
    (append-map
     (λ (e)
       (match (expression-form e)
         [`(ann ,inner ,_) (flatten-slot-items (list inner) env)]
         [`(values ,inner-args) (flatten-slot-items inner-args env)]
         [`(list ,inner-args) (flatten-slot-items inner-args env)]
         [`(list->values ,inner) (flatten-slot-items (list inner) env)]
         [`(variant ,tag ,inner-arg)
          #:when (match (hash-ref results e)
                   [`(,target)
                    (match (single-inhabited-sum-arm target)
                      [(cons inhabited-tag _) (= tag inhabited-tag)]
                      [_ #f])]
                   [_ #f])
          (flatten-slot-items (list inner-arg) env)]
         [`(variant ,tag ,inner-arg)
          #:when (and opt?
                      (not (dead-expr? e))
                      (not (dead-expr? inner-arg))
                      (match (hash-ref results e)
                        [`(,(and target `(⊕ ,arms ...)))
                         (and (not (single-inhabited-sum-arm target))
                              (<= 0 tag (sub1 (length arms))))]
                        [_ #f]))
          (match-define `(,(and target `(⊕ ,arms ...))) (hash-ref results e))
          (define total-payload (sub1 (type-slots target type-names)))
          (define arm-slots (type-slots (list-ref arms tag) type-names))
          (define pad (- total-payload arm-slots))
          (append (list (cons 'const tag))
                  (flatten-slot-items (list inner-arg) env)
                  (make-list pad (cons 'const 0)))]
         [`(var ,binder)
          (define locs (hash-ref env binder #f))
          (if locs
              (map (λ (loc) (cons 'var loc)) locs)
              (list (cons 'expr e)))]
         [(or `(call ,c ,inner-args) `(inst-call ,c ,_ ,inner-args))
          #:when (match (hash-ref operations c #f)
                   [(nominal-operation _ 'pack _ _ _ _ _) #t]
                   [_ #f])
          (flatten-slot-items inner-args env)]
         [_ (list (cons 'expr e))]))
     es))

  (define (lower-operands args env facts)
    (let loop ([remaining args] [acc '()] [cur-facts facts])
      (match remaining
        ['() (values (append* (reverse acc)) #f)]
        [(cons arg rest)
         (define code (lower arg env cur-facts))
         (if (dead-expr? arg)
             (values (append* (reverse (cons code acc))) #t)
             (loop rest (cons code acc)
                   (retain-facts cur-facts arg)))])))

  ;; Extract (values box-arg offsets) if rhs is a straight-line tagless take / <ctor>-take
  ;; with at least one memory slot; otherwise return (values #f #f).
  (define (extract-take-rhs rhs)
    (match (expression-form rhs)
      [(or `(call ,callee (,box-arg)) `(inst-call ,callee ,_ (,box-arg)))
       (match (hash-ref operations callee #f)
         [(nominal-operation _ 'take storage _ _ _ _)
          (define offs (layout-offsets storage))
          (if (null? offs) (values #f #f) (values box-arg offs))]
         [#f
          (if (eq? callee 'take)
              (let ([offs (slot-offsets (box-payload box-arg))])
                (if (null? offs) (values #f #f) (values box-arg offs)))
              (values #f #f))]
         [_ (values #f #f)])]
      [_ (values #f #f)]))

  (define (slot-fact-matches? fact item)
    (and fact
         (eq? (car fact) (car item))
         (equal? (cdr fact) (cdr item))))

  ;; Attempt redundant-store elision for put / tagless <ctor>-put when eb-arg is
  ;; a known EBox local from a prior take (or matched active arm) with proven
  ;; unchanged slot facts and all payload operands are memory-pure.
  ;; Returns lowered code or #f to fall back.
  (define (try-lower-elided-put callee expr args env facts)
    (define offsets
      (match (hash-ref operations callee #f)
        [(nominal-operation _ 'put storage _ _ _ _)
         (define offs (layout-offsets storage))
         (and (not (null? offs)) offs)]
        [#f
         (and (eq? callee 'put)
              (let ([offs (slot-offsets (box-payload expr))])
                (and (not (null? offs)) offs)))]
        [_ #f]))
    (and offsets
         (pair? args)
         (let ([eb-binder (unwrap-var-binder (car args))])
           (and eb-binder
                (let* ([eb-locs (hash-ref env eb-binder #f)]
                       [eb-local (and eb-locs (= (length eb-locs) 1) (car eb-locs))]
                       [orig-vec (and eb-local (hash-ref facts eb-local #f))])
                  (and orig-vec
                       (= (vector-length orig-vec) (length offsets))
                       (let ([items (flatten-slot-items (cdr args) env)])
                         (and (andmap (λ (item)
                                        (or (eq? (car item) 'var)
                                            (eq? (car item) 'const)
                                            (expr-pure-memory? (cdr item))))
                                      items)
                              (let loop ([rem items] [idx 0] [code-acc '()] [changed '()])
                                (match rem
                                  ['()
                                   (define eval-code (append* (reverse code-acc)))
                                   (define chg-offsets (reverse changed))
                                   (cond
                                     [(null? chg-offsets)
                                      (append eval-code `((local.get ,eb-local)))]
                                     [else
                                      (define vals (map (λ (_) (new-local!)) chg-offsets))
                                      `(,@eval-code
                                        ,@(local-sets vals)
                                        ,@(append*
                                           (for/list ([off (in-list chg-offsets)] [val (in-list vals)])
                                             `((local.get ,eb-local)
                                               (local.get ,val)
                                               ,(memory-instruction 'i32.store off))))
                                        (local.get ,eb-local))])]
                                  [(cons (cons 'var loc) rest)
                                   (if (slot-fact-matches? (vector-ref orig-vec idx) (cons 'var loc))
                                       (loop rest (add1 idx) code-acc changed)
                                       (loop rest (add1 idx)
                                             (cons `((local.get ,loc)) code-acc)
                                             (cons (list-ref offsets idx) changed)))]
                                  [(cons (cons 'const n) rest)
                                   (if (slot-fact-matches? (vector-ref orig-vec idx) (cons 'const n))
                                       (loop rest (add1 idx) code-acc changed)
                                       (loop rest (add1 idx)
                                             (cons `((i32.const ,n)) code-acc)
                                             (cons (list-ref offsets idx) changed)))]
                                  [(cons (cons 'expr e) rest)
                                   (define e-code (lower e env (hasheq)))
                                   (if (dead-expr? e)
                                       (append* (reverse (cons e-code code-acc)))
                                       (let ([n (expr-slot-count e)])
                                         (define new-changed
                                           (for/fold ([acc changed]) ([j (in-range n)])
                                             (cons (list-ref offsets (+ idx j)) acc)))
                                         (loop rest (+ idx n) (cons e-code code-acc) new-changed)))]))))))))))

  (define current-loop-targets (make-parameter (hasheq)))

  (define (lower expr env [facts (hasheq)])
    (match (expression-form expr)
      [`(const ,n) `((i32.const ,n))]
      [`(bool ,b) `((i32.const ,(if b 1 0)))]
      [`(var ,binder) (map (λ (local) `(local.get ,local)) (lookup-locs binder env))]
      [`(ann ,value ,_) (lower value env facts)]
      [`(set-version! ,new-ver ,val-ty ,rhs)
       (define rhs-code (lower rhs env facts))
       (cond
         [(or (dead-expr? rhs) (not new-ver)) rhs-code]
         [else
          (define new-locs (new-locals! (type-slots val-ty type-names)))
          (hash-set! version-locals new-ver new-locs)
          (append rhs-code (local-sets new-locs))])]
      [`(with-locals ,decls ,inner)
       (for ([d (in-list decls)])
         (match-define (cons v-join ty) d)
         (hash-set! version-locals v-join (new-locals! (type-slots ty type-names))))
       (lower inner env facts)]
      [`(branch-moves ,moves ,body)
       (define body-code (lower body env facts))
       (if (dead-expr? body)
           body-code
           (append
            body-code
            (append*
             (for/list ([mv (in-list moves)])
               (match-define (cons v-join v-src) mv)
               (define dst-locs (lookup-locs v-join env))
               (define src-locs (lookup-locs v-src env))
               (append*
                (for/list ([s (in-list src-locs)] [d (in-list dst-locs)])
                  `((local.get ,s) (local.set ,d))))))))]
      [`(bang-op ,op ,old-ver ,new-ver ,old-ty ,new-ty ,args)
       (lower-bang-op expr op old-ver new-ver old-ty new-ty args env facts)]
      [`(view ,frozen-pairs ,body)
       (define body-env
         (for/fold ([e env]) ([pair (in-list frozen-pairs)])
           (match-define (cons inner outer) pair)
           (hash-set e inner (lookup-locs outer env))))
       (lower body body-env (hasheq))]
      [`(named-let ,lb ,_nat-names ,params ,param-types ,inits ,_ret-type ,body)
       (define-values (inits-code any-init-dead?) (lower-operands inits env facts))
       (cond
         [any-init-dead? inits-code]
         [else
          (define param-local-groups
            (for/list ([t (in-list param-types)])
              (new-locals! (type-slots t type-names))))
          (define all-param-locals (append* param-local-groups))
          (define exit-label (fresh-label! 'exit))
          (define loop-label (fresh-label! 'loop))
          (define body-env
            (for/fold ([e env]) ([p (in-list params)] [locs (in-list param-local-groups)])
              (hash-set e p locs)))
          (define expr-types (hash-ref results expr))
          (define dead-result? (or (dead-expr? expr) (eq? expr-types 'dead)))
          (define result (if dead-result? '() (result-clause expr-types type-names)))
          (define body-code
            (parameterize ([current-loop-targets
                            (hash-set (current-loop-targets) lb (list loop-label all-param-locals))])
              (lower body body-env (hasheq))))
          `(,@inits-code
            ,@(local-sets all-param-locals)
            (block ,exit-label ,@result
              (loop ,loop-label ,@result
                ,@body-code))
            ,@(if dead-result? '((unreachable)) '()))])]
      [`(loop-call ,lb ,args)
       (match-define (list loop-label all-param-locals) (hash-ref (current-loop-targets) lb))
       (define-values (args-code any-arg-dead?) (lower-operands args env facts))
       (if any-arg-dead?
           args-code
           `(,@args-code
             ,@(local-sets all-param-locals)
             (br ,loop-label)))]
      [`(values ,args)
       (define-values (code _) (lower-operands args env facts))
       code]
      [`(list ,args)
       (define-values (code _) (lower-operands args env facts))
       code]
      [`(list->values ,arg)
       (lower arg env facts)]
      [`(variant ,tag ,arg)
       (define arg-code (lower arg env facts))
       (define dead? (dead-expr? arg))
       (cond
         [dead? arg-code]
         [else
          (match (hash-ref results expr)
            [`(,target)
             #:when (single-inhabited-sum-arm target)
             (match-define (cons inhabited-tag _) (single-inhabited-sum-arm target))
             (if (= tag inhabited-tag)
                 arg-code
                 (append arg-code '((unreachable))))]
            [`(,(and target `(⊕ ,arms ...)))
             (define total-payload (sub1 (type-slots target type-names)))
             (define arm-slots (type-slots (list-ref arms tag) type-names))
             (define pad (- total-payload arm-slots))
             `((i32.const ,tag) ,@arg-code ,@(make-list pad '(i32.const 0)))]
            [`(,(? exact-nonnegative-integer?))
             `(,@arg-code (i32.const ,tag))]
            [_ arg-code])])]
      [`(let-values ,bindings ,rest-binder ,rhs ,body)
       (define rhs-types (hash-ref results rhs))
       (define rhs-dead? (or (dead-expr? rhs) (eq? rhs-types 'dead)))
       (define (bind-let-groups env groups)
         (define k (length bindings))
         (define env1
           (for/fold ([env env]) ([binder (in-list bindings)] [group (in-list (take groups k))])
             (hash-set env binder group)))
         (if rest-binder
             (hash-set env1 rest-binder (append* (drop groups k)))
             env1))
       (define fused-code
         (and (not rhs-dead?)
              (not rest-binder)
              (try-lower-fused-let-match bindings rhs body env facts)))
       ;; Non-returning operands need not have a box layout.
       (define-values (take-box-arg take-offsets)
         (if (or rhs-dead? fused-code)
             (values #f #f)
             (extract-take-rhs rhs)))
       (cond
         [fused-code fused-code]
         [take-box-arg
          (define box-code (lower take-box-arg env facts))
          (define groups
            (for/list ([type (in-list rhs-types)])
              (new-locals! (type-slots type type-names))))
          (define ptr-local (caar groups))
          (define val-locals (append* (cdr groups)))
          (define body-env (bind-let-groups env groups))
          (define base-facts (retain-facts facts take-box-arg))
          (define body-facts
            (hash-set base-facts ptr-local
                      (list->vector (map (λ (loc) (cons 'var loc)) val-locals))))
          (define loads
            (append*
             (for/list ([offset (in-list take-offsets)] [val-local (in-list val-locals)])
               `((local.get ,ptr-local) ,(memory-instruction 'i32.load offset) (local.set ,val-local)))))
          (append box-code `((local.set ,ptr-local)) loads (lower body body-env body-facts))]
         [else
          (define alias-var
            (or (unwrap-var-binder rhs)
                (match (expression-form (unwrap-ann rhs))
                  [`(list->values ,inner) (unwrap-var-binder inner)]
                  [(or `(call ,c (,inner)) `(inst-call ,c ,_ (,inner)))
                   #:when (match (hash-ref operations c #f)
                            [(nominal-operation _ 'unpack _ _ _ _ _) #t]
                            [_ #f])
                   (unwrap-var-binder inner)]
                  [_ #f])))
          (define alias-locs (and (not rhs-dead?) alias-var (hash-ref env alias-var #f)))
          (cond
            [(and alias-locs
                  (= (length alias-locs) (for/sum ([type (in-list rhs-types)]) (type-slots type type-names))))
             (define groups
               (let loop ([ts rhs-types] [locs alias-locs] [acc '()])
                 (if (null? ts)
                     (reverse acc)
                     (let ([k (type-slots (car ts) type-names)])
                       (loop (cdr ts) (drop locs k) (cons (take locs k) acc))))))
             (define body-env (bind-let-groups env groups))
             (define base-facts (retain-facts facts rhs))
             (lower body body-env base-facts)]
            [else
             (define rhs-code (lower rhs env facts))
             (cond
               [rhs-dead? rhs-code]
               [else
                (define groups
                  (for/list ([type (in-list rhs-types)])
                    (new-locals! (type-slots type type-names))))
                (define body-env (bind-let-groups env groups))
                (define base-facts (retain-facts facts rhs))
                (append rhs-code (local-sets (append* groups)) (lower body body-env base-facts))])])])]
      [`(if ,test ,yes ,no)
       (define test-code (lower test env facts))
       (cond
         [(dead-expr? test) test-code]
         [else
          (define branch-facts (retain-facts facts test))
          (define yes-code (lower yes env branch-facts))
          (define no-code (lower no env branch-facts))
          (define expr-types (hash-ref results expr))
          (if (or (dead-expr? expr) (eq? expr-types 'dead))
              `(,@test-code
                (if (then ,@yes-code) (else ,@no-code))
                (unreachable))
              `(,@test-code
                (if ,@(result-clause expr-types type-names)
                    (then ,@yes-code)
                    (else ,@no-code))))])]
      [`(match ,scrutinee ,arms)
       (lower-match-variant expr scrutinee (hash-ref resolved-matches expr arms) env facts)]
      [(or `(call ,callee ,args) `(inst-call ,callee ,_ ,args))
       ;; A non-returning call may have the enclosing context's result type.
       (or (and (not (dead-expr? expr))
                (try-lower-elided-put callee expr args env facts))
           (and (not (dead-expr? expr))
                (memq callee '(vector-push vector-pop vector-swap vector-ref))
                (lower-vector-indexed-op callee expr args env facts))
           (and (not (dead-expr? expr))
                (eq? callee 'vector-split-at)
                (lower-vector-split-at args env facts))
           (and (not (dead-expr? expr))
                (eq? callee 'vector-append)
                (lower-vector-append args env facts))
           (let ()
             (define-values (operands dead?) (lower-operands args env facts))
             (if dead? operands (append operands (lower-call callee expr args)))))]))

  (define (load-fields offsets)
    (if (null? offsets)
        '()
        (let ([ptr (new-local!)])
          `((local.tee ,ptr)
            ,@(append-map (λ (offset) `((local.get ,ptr) ,(memory-instruction 'i32.load offset)))
                          offsets)))))

  (define (lower-match-variant expr scrutinee arms env facts)
    (define scrutinee-types (hash-ref results scrutinee))
    (define fused-box-ref
      (and (not (dead-expr? scrutinee))
           (match* ((expression-form (unwrap-ann scrutinee)) scrutinee-types)
             [((or `(call box-ref (,view-box-arg)) `(inst-call box-ref ,_ (,view-box-arg)))
               `((⊕ ,sum-arms ...)))
              #:when (and (>= (length sum-arms) 2)
                          (not (single-inhabited-sum-arm (car scrutinee-types)))
                          (match (hash-ref results view-box-arg)
                            [`((View (Box ,raw-sum)))
                             (and (match raw-sum [`(⊕ ,raw-sum-arms ...) (>= (length raw-sum-arms) 2)] [_ #f])
                                  (not (single-inhabited-sum-arm raw-sum)))]
                            [_ #f]))
              (lower-fused-boxed-sum-match expr view-box-arg #f sum-arms arms env facts)]
             [(_ _) #f])))
    (if fused-box-ref
        fused-box-ref
        (lower-match-variant-unfused expr scrutinee scrutinee-types arms env facts)))

  (define (lower-match-variant-unfused expr scrutinee scrutinee-types arms env facts)
    (define scrutinee-var (unwrap-var-binder scrutinee))
    (define single-inhabited
      (and (not (eq? scrutinee-types 'dead))
           (= (length scrutinee-types) 1)
           (single-inhabited-sum-arm (car scrutinee-types))))
    (define tagged-sum-info
      (and (not (eq? scrutinee-types 'dead))
           (not single-inhabited)
           (= (length scrutinee-types) 1)
           (let ([t (car scrutinee-types)])
             (or (match t [`(⊕ ,sum-arms ...) sum-arms] [_ #f])
                 (and (exact-nonnegative-integer? t) (>= t 2) t)))))
    (define single-var-fast?
      (and scrutinee-var
           (not (dead-expr? scrutinee))
           (not (eq? scrutinee-types 'dead))
           (not (equal? scrutinee-types '(0)))
           (not (null? arms))
           (not tagged-sum-info)))
    (define scrutinee-code (if single-var-fast? '() (lower scrutinee env facts)))
    (define arm-facts (retain-facts facts scrutinee))
    (cond
      [(or (dead-expr? scrutinee) (eq? scrutinee-types 'dead)) scrutinee-code]
      [(or (equal? scrutinee-types '(0)) (null? arms))
       `(,@scrutinee-code (unreachable))]
      [single-inhabited
       (match-define (cons inhabited-tag inhabited-arm-type) single-inhabited)
       (define arm (findf (λ (a) (= (variant-arm-tag a) inhabited-tag)) arms))
       (cond
         [(not arm) `(,@scrutinee-code (unreachable))]
         [else
          (match-define (variant-arm _ binders body _) arm)
          (cond
            [single-var-fast?
             (define payload-locals (hash-ref env scrutinee-var))
             (define arm-env (bind-pattern-locals (car binders) payload-locals inhabited-arm-type env))
             (lower body arm-env arm-facts)]
            [else
             (define payload-locals (new-locals! (type-slots inhabited-arm-type type-names)))
             (define arm-env (bind-pattern-locals (car binders) payload-locals inhabited-arm-type env))
             (append scrutinee-code (local-sets payload-locals) (lower body arm-env arm-facts))])])]
      [tagged-sum-info
       => (λ (sum-info)
            (define sum-type (car scrutinee-types))
            (define max-payload (sub1 (type-slots sum-type type-names)))
            (define tag-local (new-local!))
            (define payload-locals (new-locals! max-payload))
            (define else-arm (findf (λ (a) (eq? (variant-arm-tag a) 'else)) arms))
            (define arm-by-tag
              (for/hasheqv ([arm (in-list arms)] #:when (integer? (variant-arm-tag arm)))
                (values (variant-arm-tag arm) arm)))
            (define done-label (fresh-label! 'done))
            (define trap-label (fresh-label! 'trap))
            (define else-label (and else-arm (fresh-label! 'else)))
            (define present-tags (sort (hash-keys arm-by-tag) <))
            (define label-by-tag
              (for/hasheqv ([tag (in-list present-tags)])
                (values tag (fresh-label! 'arm))))
            (define expr-types (hash-ref results expr))
            (define dead-result? (or (dead-expr? expr) (eq? expr-types 'dead)))
            (define result (if dead-result? '() (result-clause expr-types type-names)))
            (define scrutinee-locs
              (and opt? (list? sum-info) scrutinee-var (hash-ref env scrutinee-var #f)))
            (define matching-box-ptrs
              (if scrutinee-locs
                  (let ([expected (list->vector (map (λ (l) (cons 'var l)) scrutinee-locs))])
                    (for/list ([(ptr vec) (in-hash arm-facts)]
                               #:when (equal? vec expected))
                      ptr))
                  '()))
            (define (lower-arm tag arm arm-type)
              (match-define (variant-arm _ binders body _) arm)
              (define arm-slot-count (type-slots arm-type type-names))
              (define arm-locals (take payload-locals arm-slot-count))
              (define arm-env (bind-pattern-locals (car binders) arm-locals arm-type env))
              (define this-arm-facts
                (if (null? matching-box-ptrs)
                    arm-facts
                    (let* ([pad-count (- max-payload arm-slot-count)]
                           [slot-facts
                            (list->vector
                             (append (list (cons 'const tag))
                                     (map (λ (loc) (cons 'var loc)) arm-locals)
                                     (make-list pad-count #f)))])
                      (for/fold ([f arm-facts]) ([ptr (in-list matching-box-ptrs)])
                        (hash-set f ptr slot-facts)))))
              (lower body arm-env this-arm-facts))
            (define (lower-else-arm arm)
              (match-define (variant-arm _ binders body _) arm)
              (define arm-env (bind-pattern-locals (car binders) (cons tag-local payload-locals) sum-type env))
              (define this-else-facts
                (if (null? matching-box-ptrs)
                    arm-facts
                    (let ([slot-facts
                           (list->vector
                            (cons (cons 'var tag-local)
                                  (map (λ (loc) (cons 'var loc)) payload-locals)))])
                      (for/fold ([f arm-facts]) ([ptr (in-list matching-box-ptrs)])
                        (hash-set f ptr slot-facts)))))
              (lower body arm-env this-else-facts))
            (define inner (make-tag-dispatch tag-local present-tags label-by-tag else-label trap-label sum-info))
            (define inner+else
              (if else-arm
                  `((block ,else-label ,@inner)
                    ,@(lower-else-arm else-arm)
                    (br ,done-label))
                  inner))
            (define dispatched
              (for/fold ([body inner+else])
                        ([tag (in-list present-tags)])
                (define label (hash-ref label-by-tag tag))
                (define arm (hash-ref arm-by-tag tag))
                `((block ,label ,@body)
                  ,@(lower-arm tag arm (if (list? sum-info) (list-ref sum-info tag) '(List)))
                  (br ,done-label))))
            `(,@scrutinee-code
              ,@(local-sets (cons tag-local payload-locals))
              (block ,done-label ,@result
                (block ,trap-label ,@dispatched)
                (unreachable))
              ,@(if dead-result? '((unreachable)) '())))]
      [else
       (match-define (variant-arm _ binders body _) (car arms))
       (cond
         [single-var-fast?
          (define groups (list (hash-ref env scrutinee-var)))
          (define arm-env
            (for/fold ([env env]) ([pat (in-list binders)] [group (in-list groups)] [ft (in-list scrutinee-types)])
              (bind-pattern-locals pat group ft env)))
          (lower body arm-env arm-facts)]
         [else
          (define groups
            (for/list ([type (in-list scrutinee-types)])
              (new-locals! (type-slots type type-names))))
          (define arm-env
            (for/fold ([env env]) ([pat (in-list binders)] [group (in-list groups)] [ft (in-list scrutinee-types)])
              (bind-pattern-locals pat group ft env)))
          (append scrutinee-code (local-sets (append* groups)) (lower body arm-env arm-facts))])]))

  (define (store-fields offsets allocation)
    (cond
      [(and (null? offsets) (null? allocation)) '()]
      [else
       (define values (map (λ (_) (new-local!)) offsets))
       (define ptr (new-local!))
       `(,@(local-sets values)
         ,@allocation
         (local.set ,ptr)
         ,@(append*
            (for/list ([offset (in-list offsets)] [value (in-list values)])
              `((local.get ,ptr) (local.get ,value) ,(memory-instruction 'i32.store offset))))
         (local.get ,ptr))]))

  (define (update-field-slots offsets swap?)
    ;; Evaluate both operands before reading the old field or overwriting it.
    (cond
      [(null? offsets) '()]
      [else
       (define values (map (λ (_) (new-local!)) offsets))
       (define ptr (new-local!))
       (define olds (if swap? (map (λ (_) (new-local!)) offsets) '()))
       `(,@(local-sets values)
         (local.set ,ptr)
         ,@(append*
            (for/list ([offset (in-list offsets)] [old (in-list olds)])
              `((local.get ,ptr) ,(memory-instruction 'i32.load offset) (local.set ,old))))
         ,@(append*
            (for/list ([offset (in-list offsets)] [value (in-list values)])
              `((local.get ,ptr) (local.get ,value) ,(memory-instruction 'i32.store offset))))
         (local.get ,ptr)
         ,@(map (λ (old) `(local.get ,old)) olds))]))

  (define (ebox-size expr)
    (match-define `((EBox ,payload)) (hash-ref results expr))
    (layout-size (type-layout payload type-names)))

  (define (slot-offsets payload)
    (define count (type-slots payload type-names))
    (cond
      [(zero? count) '()]
      [(= count 1) '(#f)]
      [else (for/list ([i (in-range count)]) (* 4 i))]))

  (define (put-slots offsets)
    (cond
      [(null? offsets) '()]
      [else
       (define vals (map (λ (_) (new-local!)) offsets))
       (define ptr (new-local!))
       `(,@(local-sets vals)
         (local.set ,ptr)
         ,@(append*
            (for/list ([offset (in-list offsets)] [val (in-list vals)])
              `((local.get ,ptr) (local.get ,val) ,(memory-instruction 'i32.store offset))))
         (local.get ,ptr))]))

  (define (take-slots offsets)
    (if (null? offsets) '() (load-fields offsets)))

  (define (swap-slots offsets)
    (cond
      [(null? offsets) '()]
      [else
       (define new-vals (map (λ (_) (new-local!)) offsets))
       (define ptr (new-local!))
       (define old-vals (map (λ (_) (new-local!)) offsets))
       `(,@(local-sets new-vals)
         (local.set ,ptr)
         ,@(append*
            (for/list ([offset (in-list offsets)] [old (in-list old-vals)])
              `((local.get ,ptr) ,(memory-instruction 'i32.load offset) (local.set ,old))))
         ,@(append*
            (for/list ([offset (in-list offsets)] [val (in-list new-vals)])
              `((local.get ,ptr) (local.get ,val) ,(memory-instruction 'i32.store offset))))
         (local.get ,ptr)
         ,@(map (λ (old) `(local.get ,old)) old-vals))]))

  (define (box-payload expr)
    (match-define `((Box ,payload) ,_ ...) (hash-ref results expr))
    payload)

  (define (view-box-payload expr)
    (match-define `((View (Box ,payload)) ,_ ...) (hash-ref results expr))
    payload)

  (define (box-ref-slots offsets)
    (match offsets
      ['() '((drop))]
      [(list offset) `(,(memory-instruction 'i32.load offset))]
      [_
       (define ptr (new-local!))
       `((local.set ,ptr)
         ,@(append-map (λ (offset) `((local.get ,ptr) ,(memory-instruction 'i32.load offset)))
                       offsets))]))

  (define (vector-type-parts t)
    (match t
      [`(Slice ,_ ,elem ,f ,e) (values elem f e)]
      [`(View (Slice ,_ ,elem ,f ,e)) (values elem f e)]))

  (define (lower-vector-split-at args env facts)
    (define handle-arg (car args))
    (define idx-arg (cadr args))
    (define-values (elem _f _e) (vector-expr-info handle-arg))
    (define slots (type-slots elem type-names))
    (define stride (* 4 slots))
    (define const-m (expr-const-i32 idx-arg))
    (define const-off (and const-m (* const-m stride)))
    (define foldable-const?
      (and const-off
           (not (dead-expr? idx-arg))
           (>= const-off 0)
           (<= const-off #xffffffff)))
    (cond
      [(zero? stride)
       ;; ZST element: evaluate both operands left-to-right (preserving side effects/traps),
       ;; drop m, return (values v 1). Zero memory traffic, zero allocation.
       (define-values (operands dead?) (lower-operands args env facts))
       (if dead? operands (append operands '((drop) (i32.const 1))))]
      [foldable-const?
       ;; Pure constant m with legal unsigned byte offset: left = v, right = v + const-off.
       (define v-code (lower handle-arg env facts))
       (cond
         [(dead-expr? handle-arg) v-code]
         [else
          (define ptr (new-local!))
          (if (zero? const-off)
              `(,@v-code (local.tee ,ptr) (local.get ,ptr))
              `(,@v-code (local.tee ,ptr) (local.get ,ptr) (i32.const ,const-off) (i32.add)))])]
      [else
       ;; Dynamic m (or non-foldable constant in untaken branch): evaluate both operands
       ;; left-to-right, left = v, right = v + m * stride. Zero memory traffic, zero allocation.
       (define-values (operands dead?) (lower-operands args env facts))
       (cond
         [dead? operands]
         [else
          (define m-loc (new-local!))
          (define ptr (new-local!))
          `(,@operands
            (local.set ,m-loc)
            (local.tee ,ptr)
            (local.get ,ptr)
            (local.get ,m-loc)
            (i32.const ,stride)
            (i32.mul)
            (i32.add))])]))

  (define (lower-vector-append args env facts)
    ;; Evaluate left' and right' left-to-right (preserving side effects/traps),
    ;; drop right', return left'. Zero memory loads/stores, zero allocation.
    (define-values (operands dead?) (lower-operands args env facts))
    (if dead? operands (append operands '((drop)))))

  (define (vector-expr-info expr)
    (vector-type-parts (car (hash-ref results expr))))

  (define (vector-total-size expr)
    (define-values (elem f e) (vector-expr-info expr))
    (define cap (lin-constant? (lin-add f e)))
    (if cap
        (* cap (layout-size (type-layout elem type-names)))
        0))

  (define (expr-const-i32 expr)
    (match (expression-form (unwrap-ann expr))
      [`(const ,n) n]
      [_ #f]))

  (define (lower-vector-indexed-op callee expr args env facts)
    (define handle-arg (car args))
    (define idx-arg (cadr args))
    (define payload-args (cddr args))
    (define-values (elem _f _e) (vector-expr-info handle-arg))
    (define slots (type-slots elem type-names))
    (define stride (* 4 slots))
    (define const-k (expr-const-i32 idx-arg))
    (define k-eff (and const-k (if (eq? callee 'vector-pop) (sub1 const-k) const-k)))
    (define base-off (and k-eff (* k-eff stride)))
    (define raw-slot-offs (and base-off (for/list ([j (in-range slots)]) (+ base-off (* 4 j)))))
    (define foldable-const-offsets?
      (and raw-slot-offs
           (not (dead-expr? idx-arg))
           (for/and ([off (in-list raw-slot-offs)])
             (and (>= off 0) (<= off #xffffffff)))))
    (cond
      [(zero? stride)
       ;; ZST element: evaluate all operands left-to-right, zero memory traffic.
       (define-values (operands dead?) (lower-operands args env facts))
       (cond
         [dead? operands]
         [(eq? callee 'vector-ref) (append operands '((drop) (drop)))]
         [else (append operands '((drop)))])]
      [foldable-const-offsets?
       ;; Constant index with legal unsigned mem32 offsets: fold directly into memarg offset.
       (define slot-offs (for/list ([off (in-list raw-slot-offs)])
                           (if (zero? off) #f off)))
       (define eval-args (cons handle-arg payload-args))
       (define-values (operands dead?) (lower-operands eval-args env facts))
       (cond
         [dead? operands]
         [(eq? callee 'vector-push)
          (append operands (put-slots slot-offs))]
         [(eq? callee 'vector-pop)
          (append operands (load-fields slot-offs))]
         [(eq? callee 'vector-swap)
          (append operands (swap-slots slot-offs))]
         [(eq? callee 'vector-ref)
          (append operands (box-ref-slots slot-offs))])]
      [else
       ;; Dynamic index: compute elem-ptr = base + k-eff * stride, no bounds check or header load.
       (define-values (operands dead?) (lower-operands args env facts))
       (cond
         [dead? operands]
         [else
          (define slot-offs (for/list ([j (in-range slots)]) (if (zero? j) #f (* 4 j))))
          (define (addr-code ptr idx)
            (define idx-eff
              (if (eq? callee 'vector-pop)
                  `((local.get ,idx) (i32.const 1) (i32.sub))
                  `((local.get ,idx))))
            `((local.get ,ptr)
              ,@idx-eff
              (i32.const ,stride)
              (i32.mul)
              (i32.add)))
          (case callee
            [(vector-push)
             (define vals (new-locals! slots))
             (define idx (new-local!))
             (define ptr (new-local!))
             (define ep (new-local!))
             `(,@operands
               ,@(local-sets vals)
               (local.set ,idx)
               (local.set ,ptr)
               ,@(addr-code ptr idx)
               (local.set ,ep)
               ,@(append*
                  (for/list ([off (in-list slot-offs)] [val (in-list vals)])
                    `((local.get ,ep) (local.get ,val) ,(memory-instruction 'i32.store off))))
               (local.get ,ptr))]
            [(vector-pop)
             (define idx (new-local!))
             (define ptr (new-local!))
             (define ep (new-local!))
             `(,@operands
               (local.set ,idx)
               (local.set ,ptr)
               ,@(addr-code ptr idx)
               (local.set ,ep)
               (local.get ,ptr)
               ,@(append*
                  (for/list ([off (in-list slot-offs)])
                    `((local.get ,ep) ,(memory-instruction 'i32.load off)))))]
            [(vector-swap)
             (define new-vals (new-locals! slots))
             (define idx (new-local!))
             (define ptr (new-local!))
             (define ep (new-local!))
             (define old-vals (new-locals! slots))
             `(,@operands
               ,@(local-sets new-vals)
               (local.set ,idx)
               (local.set ,ptr)
               ,@(addr-code ptr idx)
               (local.set ,ep)
               ,@(append*
                  (for/list ([off (in-list slot-offs)] [old (in-list old-vals)])
                    `((local.get ,ep) ,(memory-instruction 'i32.load off) (local.set ,old))))
               ,@(append*
                  (for/list ([off (in-list slot-offs)] [val (in-list new-vals)])
                    `((local.get ,ep) (local.get ,val) ,(memory-instruction 'i32.store off))))
               (local.get ,ptr)
               ,@(map (λ (old) `(local.get ,old)) old-vals))]
            [(vector-ref)
             (define idx (new-local!))
             (define ptr (new-local!))
             (if (= slots 1)
                 `(,@operands
                   (local.set ,idx)
                   (local.set ,ptr)
                   ,@(addr-code ptr idx)
                   (i32.load))
                 (let ([ep (new-local!)])
                   `(,@operands
                     (local.set ,idx)
                     (local.set ,ptr)
                     ,@(addr-code ptr idx)
                     (local.set ,ep)
                     ,@(append*
                        (for/list ([off (in-list slot-offs)])
                          `((local.get ,ep) ,(memory-instruction 'i32.load off)))))))])])]))

  (define (lower-bang-op expr op old-ver new-ver old-ty _new-ty args env facts)
    (define ptr-locs (lookup-locs old-ver env))
    (define ptr (car ptr-locs))
    (define ptr-get (map (λ (l) `(local.get ,l)) ptr-locs))
    (case op
      [(put! box-set!)
       (define elem (cadr old-ty))
       (define offsets (slot-offsets elem))
       (define val-arg (car args))
       (define val-code (lower val-arg env facts))
       (cond
         [(or (dead-expr? val-arg) (not new-ver)) val-code]
         [else
          (hash-set! version-locals new-ver ptr-locs)
          (cond
            [(null? offsets) val-code]
            [(= (length offsets) 1)
             `((local.get ,ptr) ,@val-code ,(memory-instruction 'i32.store (car offsets)))]
            [else
             (define val-locs (map (λ (_) (new-local!)) offsets))
             `(,@val-code
               ,@(local-sets val-locs)
               ,@(append*
                  (for/list ([offset (in-list offsets)] [vl (in-list val-locs)])
                    `((local.get ,ptr) (local.get ,vl) ,(memory-instruction 'i32.store offset)))))])])]
      [(take!)
       (define elem (cadr old-ty))
       (define offsets (slot-offsets elem))
       (hash-set! version-locals new-ver ptr-locs)
       (append ptr-get (box-ref-slots offsets))]
      [(swap!)
       (define elem (cadr old-ty))
       (define offsets (slot-offsets elem))
       (define val-arg (car args))
       (define val-code (lower val-arg env facts))
       (cond
         [(or (dead-expr? val-arg) (not new-ver)) val-code]
         [else
          (hash-set! version-locals new-ver ptr-locs)
          (cond
            [(null? offsets) val-code]
            [else
             (define val-locs (map (λ (_) (new-local!)) offsets))
             (define old-locs (map (λ (_) (new-local!)) offsets))
             `(,@val-code
               ,@(local-sets val-locs)
               ,@(append*
                  (for/list ([offset (in-list offsets)] [old (in-list old-locs)])
                    `((local.get ,ptr) ,(memory-instruction 'i32.load offset) (local.set ,old))))
               ,@(append*
                  (for/list ([offset (in-list offsets)] [val (in-list val-locs)])
                    `((local.get ,ptr) (local.get ,val) ,(memory-instruction 'i32.store offset))))
               ,@(map (λ (old) `(local.get ,old)) old-locs))])])]
      [(debox!)
       (define elem (cadr old-ty))
       (define size (layout-size (type-layout elem type-names)))
       (if (zero? size) '() `(,@ptr-get ,(allocator-call 'free size)))]
      [(drop-empty-vector!)
       (define total-bytes (checked-drop-bytes checked expr))
       (if (zero? total-bytes) '() `(,@ptr-get ,(allocator-call 'free total-bytes)))]
      [(vector-push! vector-pop! vector-swap! vector-set!)
       (define-values (elem _f _e) (vector-type-parts old-ty))
       (define slots (type-slots elem type-names))
       (define stride (* 4 slots))
       (define idx-arg (car args))
       (define payload-args (cdr args))
       (define const-k (expr-const-i32 idx-arg))
       (define k-eff (and const-k (if (eq? op 'vector-pop!) (sub1 const-k) const-k)))
       (define base-off (and k-eff (* k-eff stride)))
       (define raw-slot-offs (and base-off (for/list ([j (in-range slots)]) (+ base-off (* 4 j)))))
       (define foldable-const-offsets?
         (and raw-slot-offs
              (not (dead-expr? idx-arg))
              (for/and ([off (in-list raw-slot-offs)])
                (and (>= off 0) (<= off #xffffffff)))))
       (cond
         [(zero? stride)
          (define-values (operands dead?) (lower-operands args env facts))
          (cond
            [(or dead? (not new-ver)) operands]
            [else
             (hash-set! version-locals new-ver ptr-locs)
             (append operands '((drop)))])]
         [foldable-const-offsets?
          (define slot-offs (for/list ([off (in-list raw-slot-offs)]) (if (zero? off) #f off)))
          (define-values (val-code dead?) (lower-operands payload-args env facts))
          (cond
            [(or dead? (not new-ver)) val-code]
            [else
             (hash-set! version-locals new-ver ptr-locs)
             (case op
               [(vector-push! vector-set!)
                (if (= (length slot-offs) 1)
                    `((local.get ,ptr) ,@val-code ,(memory-instruction 'i32.store (car slot-offs)))
                    (let ([val-locs (new-locals! slots)])
                      `(,@val-code
                        ,@(local-sets val-locs)
                        ,@(append*
                           (for/list ([off (in-list slot-offs)] [vl (in-list val-locs)])
                             `((local.get ,ptr) (local.get ,vl) ,(memory-instruction 'i32.store off)))))))]
               [(vector-pop!)
                (append ptr-get (box-ref-slots slot-offs))]
               [(vector-swap!)
                (define val-locs (new-locals! slots))
                (define old-locs (new-locals! slots))
                `(,@val-code
                  ,@(local-sets val-locs)
                  ,@(append*
                     (for/list ([off (in-list slot-offs)] [old (in-list old-locs)])
                       `((local.get ,ptr) ,(memory-instruction 'i32.load off) (local.set ,old))))
                  ,@(append*
                     (for/list ([off (in-list slot-offs)] [val (in-list val-locs)])
                       `((local.get ,ptr) (local.get ,val) ,(memory-instruction 'i32.store off))))
                  ,@(map (λ (old) `(local.get ,old)) old-locs))])])]
         [else
          (define-values (operands dead?) (lower-operands args env facts))
          (cond
            [(or dead? (not new-ver)) operands]
            [else
             (hash-set! version-locals new-ver ptr-locs)
             (define slot-offs (for/list ([j (in-range slots)]) (if (zero? j) #f (* 4 j))))
             (define (addr-code ptr idx)
               (define idx-eff
                 (if (eq? op 'vector-pop!)
                     `((local.get ,idx) (i32.const 1) (i32.sub))
                     `((local.get ,idx))))
               `((local.get ,ptr)
                 ,@idx-eff
                 (i32.const ,stride)
                 (i32.mul)
                 (i32.add)))
             (case op
               [(vector-push! vector-set!)
                (define vals (new-locals! slots))
                (define idx (new-local!))
                (define ep (new-local!))
                `(,@operands
                  ,@(local-sets vals)
                  (local.set ,idx)
                  ,@(addr-code ptr idx)
                  (local.set ,ep)
                  ,@(append*
                     (for/list ([off (in-list slot-offs)] [val (in-list vals)])
                       `((local.get ,ep) (local.get ,val) ,(memory-instruction 'i32.store off)))))]
               [(vector-pop!)
                (define idx (new-local!))
                (define ep (new-local!))
                `(,@operands
                  (local.set ,idx)
                  ,@(addr-code ptr idx)
                  (local.set ,ep)
                  ,@(append*
                     (for/list ([off (in-list slot-offs)])
                       `((local.get ,ep) ,(memory-instruction 'i32.load off)))))]
               [(vector-swap!)
                (define new-vals (new-locals! slots))
                (define idx (new-local!))
                (define ep (new-local!))
                (define old-vals (new-locals! slots))
                `(,@operands
                  ,@(local-sets new-vals)
                  (local.set ,idx)
                  ,@(addr-code ptr idx)
                  (local.set ,ep)
                  ,@(append*
                     (for/list ([off (in-list slot-offs)] [old (in-list old-vals)])
                       `((local.get ,ep) ,(memory-instruction 'i32.load off) (local.set ,old))))
                  ,@(append*
                     (for/list ([off (in-list slot-offs)] [val (in-list new-vals)])
                       `((local.get ,ep) (local.get ,val) ,(memory-instruction 'i32.store off))))
                  ,@(map (λ (old) `(local.get ,old)) old-vals))])])])]
      [else
       (match (hash-ref operations op #f)
         [(nominal-operation _ action storage offset _field-index _variant-name field-slots)
          (define (norm-off off) (and (not (zero? off)) off))
          (case action
            [(put!)
             (define offsets (map norm-off (layout-offsets storage)))
             (define-values (val-code dead?) (lower-operands args env facts))
             (cond
               [(or dead? (not new-ver)) val-code]
               [else
                (hash-set! version-locals new-ver ptr-locs)
                (cond
                  [(null? offsets) val-code]
                  [(= (length offsets) 1)
                   `((local.get ,ptr) ,@val-code ,(memory-instruction 'i32.store (car offsets)))]
                  [else
                   (define val-locs (map (λ (_) (new-local!)) offsets))
                   `(,@val-code
                     ,@(local-sets val-locs)
                     ,@(append*
                        (for/list ([off (in-list offsets)] [vl (in-list val-locs)])
                          `((local.get ,ptr) (local.get ,vl) ,(memory-instruction 'i32.store off)))))])])]
            [(take!)
             (define offsets (map norm-off (layout-offsets storage)))
             (hash-set! version-locals new-ver ptr-locs)
             (append-map (λ (off) `((local.get ,ptr) ,(memory-instruction 'i32.load off)))
                         offsets)]
            [(set!)
             (define offsets (map norm-off (field-slot-offsets offset field-slots)))
             (define val-arg (car args))
             (define val-code (lower val-arg env facts))
             (cond
               [(or (dead-expr? val-arg) (not new-ver)) val-code]
               [else
                (hash-set! version-locals new-ver ptr-locs)
                (cond
                  [(null? offsets) val-code]
                  [(= (length offsets) 1)
                   `((local.get ,ptr) ,@val-code ,(memory-instruction 'i32.store (car offsets)))]
                  [else
                   (define val-locs (map (λ (_) (new-local!)) offsets))
                   `(,@val-code
                     ,@(local-sets val-locs)
                     ,@(append*
                        (for/list ([off (in-list offsets)] [vl (in-list val-locs)])
                          `((local.get ,ptr) (local.get ,vl) ,(memory-instruction 'i32.store off)))))])])]
            [(swap!)
             (define offsets (map norm-off (field-slot-offsets offset field-slots)))
             (define val-arg (car args))
             (define val-code (lower val-arg env facts))
             (cond
               [(or (dead-expr? val-arg) (not new-ver)) val-code]
               [else
                (hash-set! version-locals new-ver ptr-locs)
                (cond
                  [(null? offsets) val-code]
                  [else
                   (define val-locs (map (λ (_) (new-local!)) offsets))
                   (define old-locs (map (λ (_) (new-local!)) offsets))
                   `(,@val-code
                     ,@(local-sets val-locs)
                     ,@(append*
                        (for/list ([off (in-list offsets)] [old (in-list old-locs)])
                          `((local.get ,ptr) ,(memory-instruction 'i32.load off) (local.set ,old))))
                     ,@(append*
                        (for/list ([off (in-list offsets)] [val (in-list val-locs)])
                          `((local.get ,ptr) (local.get ,val) ,(memory-instruction 'i32.store off))))
                     ,@(map (λ (old) `(local.get ,old)) old-locs))])])]
            [else '((unreachable))])]
         [#f '((unreachable))])]))

  (define (lower-call callee expr args)
    (match (hash-ref operations callee #f)
      [(nominal-operation _ action storage offset _field-index _variant-name field-slots)
       (define offsets (layout-offsets storage))
       (case action
         [(pack unpack) '()]
         [(put) (store-fields offsets '())]
         [(take) (load-fields offsets)]
         [(ref)
          (box-ref-slots (map (λ (off) (and (not (zero? off)) off))
                              (field-slot-offsets offset field-slots)))]
         [(read) (load-fields (field-slot-offsets offset field-slots))]
         [(swap) (update-field-slots (field-slot-offsets offset field-slots) #t)]
         [(set) (update-field-slots (field-slot-offsets offset field-slots) #f)])]
      [#f
       (case callee
         [(ebox)
          (define size (ebox-size expr))
          (if (zero? size) '((i32.const 1)) (list (allocator-call 'alloc size)))]
         [(debox)
          (define size (ebox-size (car args)))
          (if (zero? size) '((drop)) (list (allocator-call 'free size)))]
         [(empty-vector)
          (define size (hash-ref vector-sizes expr (λ () (vector-total-size expr))))
          (if (zero? size) '((i32.const 1)) (list (allocator-call 'alloc size)))]
         [(drop-empty-vector)
          (define size (hash-ref vector-sizes expr (λ () (vector-total-size (car args)))))
          (if (zero? size) '((drop)) (list (allocator-call 'free size)))]
         [(take peek) (take-slots (slot-offsets (box-payload (car args))))]
         [(box-ref) (box-ref-slots (slot-offsets (view-box-payload (car args))))]
         [(put) (put-slots (slot-offsets (box-payload expr)))]
         [(swap) (swap-slots (slot-offsets (box-payload (car args))))]
         [else
          (cond
            [(assq callee scalar-ops) => (λ (pair) `((,(cdr pair))))]
            [else `((call ,(hash-ref names callee)))])])]))

  (define param-groups
    (if rest-param
        (let ([k (length fixed-params)])
          (append (take param-local-groups k)
                  (list (append* (drop param-local-groups k)))))
        param-local-groups))
  (define env (for/hasheq ([param (in-list params)] [group (in-list param-groups)])
                (values param group)))
  (define raw-code (lower body env (hasheq)))
  (define-values (reads _refs0) (collect-local-uses raw-code))
  (define code (elim-dead-loads raw-code reads))
  (define-values (_reads1 refs) (collect-local-uses code))
  (define used-locals (filter (λ (loc) (hash-has-key? refs loc)) (reverse locals)))
  (define output-slots
    (for/sum ([type (in-list outputs)]) (type-slots type type-names)))
  (wasm-func (hash-ref names name)
             (for/list ([local (in-list param-locals)]) (list local 'i32))
             (make-list output-slots 'i32)
             (for/list ([local (in-list used-locals)]) (list local 'i32))
             code))
