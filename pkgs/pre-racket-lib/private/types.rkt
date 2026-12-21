#lang racket/base

(require racket/list racket/match "phase1-signature.rkt")

(provide normalize-type normalize-value-type normalize-channel-type normalize-stack-type normalize-inst-type normalize-nat-arg normalize-prov-arg normalize-signature normalize-scheme
         phase1-observation-sort normalize-erased-domain normalize-binders type-alias-declaration? parse-type-aliases validate-type-aliases
         (struct-out type-alias)
         scheme-parts signature-parts erase-contract-scheme substitute-type substitute-nat-expr substitute-prov instantiate-signature
         (struct-out seq-splice) (struct-out builtin-sequence-scheme)
         normalize-builtin-sequence-scheme builtin-sequence-scheme->datum instantiate-builtin-sequence-scheme
         (struct-out pack-ref) (struct-out group-pack-ref) (struct-out tuple-each) (struct-out pack-concat)
         (struct-out tree-shape) (struct-out arg-splice) (struct-out arg-value)
         (struct-out static-callee) (struct-out static-callee-result)
         (struct-out list-of-seq) (struct-out call-channel)
         (struct-out builtin-type-descriptor)
         pack-of-value-types? grouped-pack-of-value-types? types->channel-type
         match-flatten-tree-shape builtin-type-descriptor->datum instantiate-builtin-type-descriptor
         (struct-out unknown) (struct-out nat-unknown) (struct-out prov-unknown) (struct-out rigid) (struct-out layout)
         (struct-out prov-root) (struct-out prov-var) (struct-out prov-left) (struct-out prov-right) (struct-out split-id)
         prov-expr? prov->datum
         (struct-out lin-expr)
         lin-const lin-var lin-add lin-sub lin-neg lin-scale lin-constant? lin-subst lin-eval lin-expr->datum
         (struct-out nominal) nominal-struct-head? nominal-instantiated-fields
         void-nominal void-type
         current-pre-racket-tier current-refine-var-scope unbound-nat-key unbound-prov-key reserved-forms reserved-name?
         list-cxr-names list-op-names cxr-steps
         (struct-out refine-self) (struct-out refine-var) (struct-out refine-nat) (struct-out refine-idx)
         refine-type? word-refine-type? refine-mother refine-alpha-equal? refine-pred-bindings
         vector-type? slice-type?
         kind? binder-kind?
         word-type? value-type? channel-type? stack-type? zero-factor? uninhabited-type? single-inhabited-sum-arm copyable-type? unrestricted-type? contains-view? view-project scalar-type? scalar-export-scheme? kind-allows?
         apply-kind-env
         type-layout zero-slot-object? fixed-slot-layout? type-slots unpack-channel-type type-datum)

;; Both forms of type variable range over Word types.
(struct unknown ())
(struct nat-unknown ())
(struct prov-unknown ())
(struct rigid (name kind))
(struct layout (size align offsets) #:transparent)

;; Erased slice provenance sort (strictly distinct from Type/Word/Copy/Nat).
;; split-id is intentionally opaque (compared by eq?) so generative split
;; identities cannot be forged or equated structurally.
(struct split-id (label))
(struct prov-root () #:transparent)
(struct prov-var (name) #:transparent)
(struct prov-left (id parent) #:transparent)
(struct prov-right (id parent) #:transparent)

(define (prov-expr? x)
  (or (prov-root? x)
      (prov-var? x)
      (prov-left? x)
      (prov-right? x)
      (prov-unknown? x)
      (and (rigid? x) (eq? (rigid-kind x) 'Prov))))

(define (prov->datum p)
  (match p
    [(prov-root) 'Root]
    [(prov-var name) name]
    [(rigid name 'Prov) name]
    [(? prov-unknown?) '?p]
    [(prov-left id parent) `(Left ,(split-id-label id) ,(prov->datum parent))]
    [(prov-right id parent) `(Right ,(split-id-label id) ,(prov->datum parent))]
    [_ p]))

;; Affine linear expression over exact integers: const + sum_{v in terms} terms[v] * v
;; Invariant: all values in terms are non-zero exact integers.
(struct lin-expr (const terms) #:transparent)

(define (lin-const k)
  (lin-expr k (hash)))

(define (lin-var v)
  (lin-expr 0 (hash v 1)))

(define (lin-constant? e)
  (and (lin-expr? e)
       (hash-empty? (lin-expr-terms e))
       (lin-expr-const e)))

(define (lin-add e1 e2)
  (define c (+ (lin-expr-const e1) (lin-expr-const e2)))
  (define t
    (for/fold ([acc (lin-expr-terms e1)]) ([(v k) (in-hash (lin-expr-terms e2))])
      (define next (+ (hash-ref acc v 0) k))
      (if (zero? next)
          (hash-remove acc v)
          (hash-set acc v next))))
  (lin-expr c t))

(define (lin-neg e)
  (lin-expr (- (lin-expr-const e))
            (for/hash ([(v k) (in-hash (lin-expr-terms e))])
              (values v (- k)))))

(define (lin-sub e1 e2)
  (lin-add e1 (lin-neg e2)))

(define (lin-scale k e)
  (if (zero? k)
      (lin-const 0)
      (lin-expr (* k (lin-expr-const e))
                (for/hash ([(v coeff) (in-hash (lin-expr-terms e))])
                  (values v (* k coeff))))))

(define (lin-subst e var replacement)
  (define coeff (hash-ref (lin-expr-terms e) var #f))
  (if coeff
      (lin-add (lin-expr (lin-expr-const e) (hash-remove (lin-expr-terms e) var))
               (lin-scale coeff replacement))
      e))

(define (lin-eval e valuation)
  (+ (lin-expr-const e)
     (for/sum ([(v k) (in-hash (lin-expr-terms e))])
       (* k (hash-ref valuation v 0)))))

(define (lin-var->datum v)
  (match v
    [(rigid name _) name]
    [(? nat-unknown?) '?n]
    [_ v]))

(define (lin-expr->datum e)
  (define c (lin-expr-const e))
  (define terms (lin-expr-terms e))
  (cond
    [(hash-empty? terms) c]
    [else
     (define parts
       (for/list ([(v k) (in-hash terms)])
         (define vd (lin-var->datum v))
         (cond
           [(= k 1) vd]
           [(= k -1) `(- ,vd)]
           [else `(* ,k ,vd)])))
     (define all-parts (if (zero? c) parts (append parts (list c))))
     (if (= (length all-parts) 1)
         (car all-parts)
         `(+ ,@all-parts))]))

;; A nominal application is a list headed by its module-local descriptor.
;; kind is 'struct (stack-passable nominal product).
;; layout and fields are populated during Pass 2 of parse-nominals so recursive
;; nominal types remain finite terms and type equality compares heads by eq?.
(struct nominal (name bindings [layout #:mutable] kind [fields #:mutable]))

(define (nominal-struct-head? head)
  (and (nominal? head) (eq? (nominal-kind head) 'struct)))

;; Built-in 0-field nominal Copy struct for Void (1 logical value, 0 Wasm slots,
;; nominally distinct from 1 / (Vector) and from the 0-value (Values) channel).
(define void-nominal (nominal 'Void '() (layout 0 4 '()) 'struct '()))
(define void-type (list void-nominal))

(define (nominal-instantiated-fields head args)
  (define fields (nominal-fields head))
  (cond
    [(not fields) '()]
    [(null? args) fields]
    [else
     (define subs
       (for/hasheq ([b (in-list (nominal-bindings head))] [a (in-list args)])
         (values (car b) a)))
     (map (λ (f) (substitute-type f subs)) fields)]))

;; A transparent parameterized type alias (non-recursive across aliases).
(struct type-alias (name params param-kinds body source) #:transparent)

(define current-pre-racket-tier (make-parameter 'main))
(define current-refine-var-scope (make-parameter #f))
(define unbound-nat-key 'pre-racket-unbound-nat)
(define unbound-prov-key 'pre-racket-unbound-prov)
(struct unbound-nat-id (name) #:transparent)
(struct unbound-prov-id (name) #:transparent)

;; Convert type/index/provenance syntax to datum while preserving lexical Nat/Prov
;; hygiene markers so normalization can reject macro-introduced free Nat/Prov
;; identifiers in Nat/Prov positions while still resolving same-spelled type
;; aliases/nominals in Type positions.
(define (stx->type-datum stx)
  (cond
    [(and (identifier? stx) (syntax-property stx unbound-nat-key))
     (unbound-nat-id (syntax-e stx))]
    [(and (identifier? stx) (syntax-property stx unbound-prov-key))
     (unbound-prov-id (syntax-e stx))]
    [(syntax? stx)
     (define d (syntax-e stx))
     (if (pair? d)
         (let loop ([p d])
           (cond
             [(pair? p) (cons (stx->type-datum (car p)) (loop (cdr p)))]
             [(null? p) '()]
             [else (stx->type-datum p)]))
         d)]
    [else stx]))

;; Reference to an immutable in-scope local variable inside a Refine predicate.
;; key is the AST binding struct (compared by eq?/equal?); name is for printing.
(struct refine-self () #:transparent)
(struct refine-var (name key) #:transparent)
(struct refine-nat (name) #:transparent)
(struct refine-idx (expr) #:transparent)

(define (refine-type? type)
  (match type [`(Refine ,(or 'i32 'Boolean) ,_ ,_) #t] [_ #f]))

(define (word-refine-type? type)
  (match type [`(Refine i32 ,_ ,_) #t] [_ #f]))

;; Forgetting a scalar refinement retains exactly its runtime mother.
(define (refine-mother type)
  (match type [`(Refine ,mother ,_ ,_) mother] [_ type]))

(define (slice-type? type)
  (match type
    [`(Slice ,_ ,_ ,_ ,_) #t]
    [_ #f]))

(define (vector-type? type)
  (slice-type? type))

(define (refine-pred-bindings pred)
  (let loop ([p pred] [acc '()])
    (match p
      [(refine-var _ key) (cons key acc)]
      [(cons a d) (loop d (loop a acc))]
      [_ acc])))

;; Value-position references to the refined binder are canonicalized to (refine-self)
;; during normalization, keeping operator symbols intact for alpha-equivalence.
(define (refine-alpha-equal? t1 t2)
  (match* (t1 t2)
    [(`(Refine ,base1 ,_ ,p1) `(Refine ,base2 ,_ ,p2))
     (and (eq? base1 base2) (equal? p1 p2))]
    [(_ _) #f]))

(define list-cxr-names
  '(car cdr
    caar cadr cdar cddr
    caaar caadr cadar caddr cdaar cdadr cddar cdddr
    caaaar caaadr caadar caaddr cadaar cadadr caddar cadddr
    cdaaar cdaadr cdadar cdaddr cddaar cddadr cdddar cddddr))

(define list-op-names
  (append '(cons split-at append append* flatten) list-cxr-names))

(define (cxr-steps sym)
  (and (memq sym list-cxr-names)
       (let* ([s (symbol->string sym)]
              [mid (substring s 1 (sub1 (string-length s)))])
         (reverse
          (for/list ([ch (in-string mid)])
            (if (char=? ch #\a) 'a 'd))))))

(define reserved-forms
  (append
   '(let let* let-values let*-values values list list->values begin if cond and or ann ⊗ ⊕ :
         define define-values match-define define/match define-syntax define-syntax-rule syntax-rules
         define-type struct match match+ match* match-let* match-let*-values
         variant tag match/values absurd apply inst-at view named-let set! set!-values
         for/fold for/foldr for/vector in-range in-vector
         put! take! swap! box-set! debox! drop-empty-vector!
         vector-push! vector-pop! vector-swap! vector-set!)
   list-op-names))

(define (reserved-name? name)
  (or (memq name reserved-forms)
      (memq name '(i32 Boolean Box Boxof EBox Empty-Boxof List Vectorof Empty-Vectorof Slice View Refine Struct Values U ⊎ Void Nothing
                   → -> ⊸ ∀ All Type Word Copy Nat Prov Root void void->values not ebox debox put take swap peek box-ref
                   empty-vector drop-empty-vector vector-push vector-pop vector-swap vector-ref
                   vector-split-at vector-append
                   i32+ i32- i32* i32and i32or i32xor i32shl i32rotl i32rotr i32clz i32ctz i32popcnt i32= i32!= boolean=?
                   s32shr s32< s32<= s32> s32>=
                   u32shr u32< u32<= u32> u32>=))))

(define (kind? kind)
  (memq kind '(Type Word Copy)))

(define (binder-kind? kind)
  (memq kind '(Type Word Copy Nat Prov)))

;; A handle's representation is independent of its pointee's layout.
;; Conservative single-Word inheritance: a 1-field nominal struct inherits Word
;; when its single instantiated field type is a Word type.
;; Additive zero 0, finite sums, multi-branch sums (⊕ ...), Vector, and Void are not Word types.
(define (word-type? type [names '()] [seen '()])
  (match type
    [(or 'i32 'Boolean (? refine-type?) `(Box ,_) `(EBox ,_) `(Slice ,_ ,_ ,_ ,_) (? unknown?) (rigid _ (? kind?))) #t]
    [(? symbol? name) (and (memq name names) #t)]
    [`(,(? nominal-struct-head? head) ,args ...)
     (and (not (member type seen))
          (let ([fields (nominal-instantiated-fields head args)])
            (and (= (length fields) 1) (word-type? (car fields) names (cons type seen)))))]
    [_ #f]))

;; First-class Value types (single bindable logical value).
;; Excludes Values channels and return-channel sums (⊕-ch ...).
(define (value-type? type [names '()])
  (match type
    [(? exact-nonnegative-integer?) #t]
    [`(View ,inner) (value-type? inner names)]
    [`(List ,parts ...) (andmap (λ (part) (value-type? part names)) parts)]
    [`(⊕ ,arms ...) (andmap (λ (arm) (value-type? arm names)) arms)]
    [`(,(? nominal-struct-head? head) ,_ ...) #t]
    [_ (word-type? type names)]))

;; Valid Return Channel types: flat (Values V1 ... Vk) or single Value shorthand V.
(define (channel-type? type [names '()])
  (match type
    [`(Values ,parts ...) (andmap (λ (part) (value-type? part names)) parts)]
    [_ (value-type? type names)]))

(define (zero-factor? type [seen '()])
  (match type
    ['0 #t]
    [`(View ,inner) (zero-factor? inner seen)]
    [`(List ,parts ...) (ormap (λ (p) (zero-factor? p seen)) parts)]
    [`(Values ,parts ...) (ormap (λ (p) (zero-factor? p seen)) parts)]
    [`(,(? nominal-struct-head? head) ,args ...)
     (and (not (member type seen))
          (ormap (λ (f) (zero-factor? f (cons type seen)))
                 (nominal-instantiated-fields head args)))]
    [_ #f]))

(define (uninhabited-type? type [seen '()])
  (match type
    ['0 #t]
    [`(View ,inner) (uninhabited-type? inner seen)]
    [`(List ,parts ...) (ormap (λ (p) (uninhabited-type? p seen)) parts)]
    [`(Values ,parts ...) (ormap (λ (p) (uninhabited-type? p seen)) parts)]
    [`(⊕ ,arms ...)
     (andmap (λ (a) (uninhabited-type? a seen)) arms)]
    [`(,(? nominal-struct-head? head) ,args ...)
     (and (not (member type seen))
          (ormap (λ (f) (uninhabited-type? f (cons type seen)))
                 (nominal-instantiated-fields head args)))]
    [_ #f]))

;; If type is an unboxed sum (⊕ T0 T1 ...) (n >= 2) with exactly one inhabited arm k*
;; (every other arm satisfies uninhabited-type?), return (cons k* Tk*). Otherwise return #f.
(define (single-inhabited-sum-arm type)
  (match type
    [1 (cons 0 '(List))]
    [`(⊕ ,arms ...)
     #:when (>= (length arms) 1)
     (let loop ([remaining arms] [idx 0] [found #f])
       (match remaining
         ['() found]
         [(cons arm rest)
          (if (uninhabited-type? arm)
              (loop rest (add1 idx) found)
              (if found
                  #f
                  (loop rest (add1 idx) (cons idx arm))))]))]
    [_ #f]))

;; Recursive predicate detecting any borrow capability (View) anywhere in a normalized type.
;; Uses a fresh traversal-local mutable hasheq of visited nominal heads (by eq?) to inspect
;; each uninstantiated field template at most once per call, while always checking explicit
;; type arguments on every occurrence so parameter-changing recursive structs and deep
;; diamond DAGs run in linear time and borrows hidden in arguments cannot evade.
(define (contains-view? type)
  (define visited (make-hasheq))
  (let loop ([t type])
    (match t
      [`(View ,_) #t]
      [`(Box ,inner) (loop inner)]
      [`(EBox ,inner) (loop inner)]
      [`(Slice ,_ ,inner ,_ ,_) (loop inner)]
      [`(List ,parts ...) (ormap loop parts)]
      [`(Values ,parts ...) (ormap loop parts)]
      [`(⊕ ,arms ...) (ormap loop arms)]
      [`(,(? nominal-struct-head? head) ,args ...)
       (or (ormap loop args)
           (and (not (hash-has-key? visited head))
                (begin
                  (hash-set! visited head #t)
                  (let ([fields (nominal-fields head)])
                    (and fields (ormap loop fields))))))]
      [_ #f])))

;; Stack-passable owned single-Value types valid for Box/EBox/Vectorof/Slice payloads
;; (excludes 0, 0-factor products/structs, Values/⊕-ch channels, and any View-containing type).
(define (stack-type? type [names '()])
  (and (value-type? type names)
       (not (zero-factor? type))
       (not (contains-view? type))))

;; Concrete copyability is separate from the Word-sized [t : Copy] quantifier
;; and separate from in-scope View unrestrictedness.
;; A Vector or nominal struct is copyable iff all of its elements/fields are copyable.
(define (copyable-type? type [seen '()])
  (match type
    [(or 'i32 'Boolean (? refine-type?) (? exact-nonnegative-integer?) (rigid _ 'Copy)) #t]
    [`(List ,parts ...) (andmap (λ (p) (copyable-type? p seen)) parts)]
    [`(⊕ ,arms ...) (andmap (λ (a) (copyable-type? a seen)) arms)]
    [`(,(? nominal-struct-head? head) ,args ...)
     (and (not (member type seen))
          (andmap (λ (f) (copyable-type? f (cons type seen)))
                  (nominal-instantiated-fields head args)))]
    [_ #f]))

;; Types freely duplicable and droppable within lexical scope (Copy or View-projected).
;; Never implies Copy quantifier membership.
(define (unrestricted-type? type [seen '()])
  (match type
    [`(View ,_) #t]
    [(or 'i32 'Boolean (? refine-type?) (? exact-nonnegative-integer?) (rigid _ 'Copy)) #t]
    [`(List ,parts ...) (andmap (λ (p) (unrestricted-type? p seen)) parts)]
    [`(⊕ ,arms ...) (andmap (λ (a) (unrestricted-type? a seen)) arms)]
    [`(,(? nominal-struct-head? head) ,args ...)
     (and (not (member type seen))
          (andmap (λ (f) (unrestricted-type? f (cons type seen)))
                  (nominal-instantiated-fields head args)))]
    [_ #f]))

;; Modal View projection / normalization:
;;   - (View T) ≡ T for concrete Copy types (including a : Copy, Void, and copyable structs)
;;   - (View (View T)) ≡ (View T)
;;   - (View (Box U)) and (View (EBox U)) and (View (Slice ...)) stop at the handle boundary
;;   - (View (Vector A B)) ≡ (Vector (View A) (View B))
;;   - (View (⊕ A B)) ≡ (⊕ (View A) (View B))
;;   - (View S) for non-Copy nominal struct S preserves S's nominal identity
;;   - (View a) for non-Copy Word/Type variable a stays opaque (View a)
(define (view-project type [kind-env '()])
  (match type
    [`(View ,_) type]
    [(or 'i32 'Boolean (? refine-type?) (? exact-nonnegative-integer?) (rigid _ 'Copy)) type]
    [(? symbol? name)
     (define entry (assq name kind-env))
     (if (and entry (eq? (caddr entry) 'Copy)) name `(View ,name))]
    [`(Box ,_) `(View ,type)]
    [`(EBox ,_) `(View ,type)]
    [`(Slice ,_ ,_ ,_ ,_) `(View ,type)]
    [`(List ,parts ...)
     `(List ,@(map (λ (p) (view-project p kind-env)) parts))]
    [`(⊕ ,arms ...)
     (define projected (map (λ (a) (view-project a kind-env)) arms))
     (if (andmap (λ (a) (equal? a '(List))) projected)
         (length projected)
         `(⊕ ,@projected))]
    [`(,(? nominal-struct-head?) ,_ ...)
     (if (copyable-type? (apply-kind-env type kind-env))
         type
         `(View ,type))]
    [_ `(View ,type)]))

(define (apply-kind-env type kind-env)
  (if (null? kind-env)
      type
      (let ([subs (for/hasheq ([b (in-list kind-env)])
                    (match-define `(,name : ,kind) b)
                    (values name (rigid name kind)))])
        (let loop ([t type])
          (match t
            [(? refine-type?) t]
            [(? lin-expr?) t]
            [(? prov-expr?) t]
            [`(Slice ,p ,a ,f ,e) `(Slice ,p ,(loop a) ,f ,e)]
            [`(→ ,inputs ,out) `(→ ,(map loop inputs) ,(loop out))]
            [(? symbol? name) (hash-ref subs name name)]
            [`(,head ,args ...) `(,head ,@(map loop args))]
            [_ t])))))

(define (scalar-type? type)
  (eq? type 'i32))

;; Shared host-export eligibility predicate for both Path A (eval.rkt) and Path C (lower.rkt):
;; only monomorphic functions whose inputs and outputs are all bare i32 scalars are exported.
(define (scalar-export-scheme? scheme)
  (define-values (type-bindings arrow) (scheme-parts scheme))
  (define-values (inputs outputs) (signature-parts arrow))
  (and (null? type-bindings)
       (not (call-contract? arrow))
       (andmap scalar-type? (append inputs outputs))))

;; Quantifier [t : Copy] means copyable AND 1 Word; Type/Word mean 1 Word.
(define (kind-allows? kind type)
  (and (not (contains-view? type))
       (if (eq? kind 'Copy)
           (and (word-type? type) (copyable-type? type))
           (word-type? type))))

(define (refine-pred->datum pred binder)
  (match pred
    [(refine-self) binder]
    [(refine-var name _) name]
    [(refine-nat name) name]
    [(refine-idx expr) (lin-expr->datum expr)]
    [`(truth ,sub) (refine-pred->datum sub binder)]
    [(cons a d) (cons (refine-pred->datum a binder) (refine-pred->datum d binder))]
    [_ pred]))

(define (type-datum type)
  (match type
    [`(Refine ,base ,x ,pred) `(Refine ([,x : ,base]) ,(refine-pred->datum pred x))]
    [`(Slice ,(prov-root) ,a ,f ,e) `(Vectorof ,(type-datum a) ,(lin-expr->datum f) ,(lin-expr->datum e))]
    [`(Slice ,p ,a ,f ,e) `(Slice ,(prov->datum p) ,(type-datum a) ,(lin-expr->datum f) ,(lin-expr->datum e))]
    [`(→ ,inputs ,out) `(→ ,@(map type-datum inputs) ,(type-datum out))]
    [(? prov-expr? p) (prov->datum p)]
    [(? lin-expr? le) (lin-expr->datum le)]
    [(? nat-unknown?) '?n]
    [(rigid name _) name]
    [(? unknown?) '?]
    [`(,(? nominal? head)) (nominal-name head)]
    [`(,(? nominal? head) ,args ...) `(,(nominal-name head) ,@(map type-datum args))]
    [`(,head ,args ...) `(,head ,@(map type-datum args))]
    [_ type]))

(define (type-layout type [names '()])
  (if (contains-view? type)
      #f
      (match type
        [`(,(? nominal-struct-head? head) ,args ...)
         (cond
           [(zero-factor? type) #f]
           [(nominal-layout head) => values]
           [else
            (let ([slots (type-slots type names)])
              (layout (* 4 slots) 4 (for/list ([i (in-range slots)]) (* 4 i))))])]
        ['0 #f]
        [1 (layout 0 4 '())]
        [(? exact-nonnegative-integer?) (layout 4 4 '(0))]
        [`(List ,_ ...)
         (and (stack-type? type names)
              (let ([slots (type-slots type names)])
                (layout (* 4 slots) 4 (for/list ([i (in-range slots)]) (* 4 i)))))]
        [`(⊕ ,_ ...)
         (and (stack-type? type names)
              (let ([slots (type-slots type names)])
                (layout (* 4 slots) 4 (for/list ([i (in-range slots)]) (* 4 i)))))]
        [_ (and (word-type? type names) (layout 4 4 '()))])))

(define (zero-slot-object? type [names '()])
  (match (type-layout type names)
    [(layout 0 _ _) #t]
    [_ #f]))

(define (fixed-slot-layout? type)
  (match (type-layout type)
    [(layout 4 4 _) #t]
    [_ #f]))

;; Compute slot width and inhabitance in a single bottom-up traversal so deeply nested
;; single-inhabited sums (e.g. T{i+1} = (⊕ 0 Ti)) stay O(|T|) rather than quadratic.
(define (type-slots type [names '()])
  (define-values (slots _uninhabited?)
    (let loop ([t type])
      (match t
        ['0 (values 0 #t)]
        [`(View ,inner) (loop inner)]
        [1 (values 0 #f)]
        [(? exact-nonnegative-integer?) (values 1 #f)]
        [(or `(List ,parts ...) `(Values ,parts ...))
         (for/fold ([total 0] [uninhab? #f]) ([part (in-list parts)])
           (define-values (ps pu) (loop part))
           (values (+ total ps) (or uninhab? pu)))]
        [`(⊕ ,arms ...)
         (define-values (max-s inhabited-count single-slots)
           (for/fold ([m 0] [cnt 0] [single 0]) ([arm (in-list arms)])
             (define-values (as au) (loop arm))
             (if au
                 (values (max m as) cnt single)
                 (values (max m as) (add1 cnt) as))))
         (cond
           [(= inhabited-count 0) (values (add1 max-s) #t)]
           [(= inhabited-count 1) (values single-slots #f)]
           [else (values (add1 max-s) #f)])]
        [`(,(? nominal-struct-head? head) ,args ...)
         (for/fold ([total 0] [uninhab? #f])
                   ([field (in-list (nominal-instantiated-fields head args))])
           (define-values (fs fu) (loop field))
           (values (+ total fs) (or uninhab? fu)))]
        [_
         (unless (word-type? t names)
           (raise-argument-error 'type-slots "stack-passable type" t))
         (values 1 #f)])))
  slots)

;; Unpack a Channel type into its list of Value types (or 1-element list for a single Value or ⊕-ch).
(define (unpack-channel-type type)
  (match type
    [`(Values ,parts ...) parts]
    [_ (list type)]))

;; --- Parameterized define-type aliases ---

(define (type-alias-declaration? source)
  (match (syntax-e source)
    [(cons head _) (eq? (syntax-e head) 'define-type)]
    [_ #f]))

(define (parse-type-aliases forms #:tier [tier (current-pre-racket-tier)])
  (define aliases (make-hasheq))
  (for ([source (in-list forms)] #:when (type-alias-declaration? source))
    (when (eq? tier 'kernel)
      (raise-syntax-error 'pre-racket
                          "define-type is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                          source))
    (match (syntax->list source)
      [(list _ header body)
       (define-values (name-stx param-entries)
         (cond
           [(identifier? header) (values header '())]
           [(syntax->list header)
            => (λ (parts)
                 (match parts
                   [(cons (? identifier? name) (and raw-ps (cons _ _)))
                    (define entries
                      (for/list ([p-stx (in-list raw-ps)])
                        (cond
                          [(identifier? p-stx) (list (syntax-e p-stx) 'Type p-stx)]
                          [(syntax->list p-stx)
                           => (λ (ps)
                                (match ps
                                  [(list (? identifier? pn) colon pk)
                                   #:when (eq? (syntax-e colon) ':)
                                   (list (syntax-e pn) pk pn)]
                                  [_ (raise-syntax-error
                                      'pre-racket
                                      "expected (define-type Name Body) or (define-type (Name param ...+) Body)"
                                      header)]))]
                          [else
                           (raise-syntax-error
                            'pre-racket
                            "expected (define-type Name Body) or (define-type (Name param ...+) Body)"
                            header)])))
                    (values name entries)]
                   [_ (raise-syntax-error
                       'pre-racket
                       "expected (define-type Name Body) or (define-type (Name param ...+) Body)"
                       header)]))]
           [else
            (raise-syntax-error
             'pre-racket
             "expected (define-type Name Body) or (define-type (Name param ...+) Body)"
             header)]))
       (define name (syntax-e name-stx))
       (when (reserved-name? name)
         (raise-syntax-error 'pre-racket (format "reserved type name: ~a" name) name-stx))
       (when (hash-has-key? aliases name)
         (raise-syntax-error 'pre-racket (format "duplicate type alias: ~a" name) name-stx))
       (define params (map car param-entries))
       (define param-kinds (map cadr param-entries))
       (define dup (check-duplicates params))
       (when dup
         (raise-syntax-error 'pre-racket (format "duplicate type variable: ~a" dup) header))
       (for ([entry (in-list param-entries)] #:when (reserved-name? (car entry)))
         (raise-syntax-error 'pre-racket (format "reserved type name: ~a" (car entry)) (caddr entry)))
       (hash-set! aliases name (type-alias name params param-kinds body source))]
      [_ (raise-syntax-error
          'pre-racket
          "expected (define-type Name Body) or (define-type (Name param ...+) Body)"
          source)]))
  (for ([(name alias) (in-hash aliases)])
    (hash-set! aliases name
               (struct-copy type-alias alias
                            [param-kinds (resolved-alias-param-kinds alias aliases)])))
  aliases)

;; Type declarations are order-independent. Follow a referenced alias's raw
;; domains lazily while classifying an earlier declaration; guard domain
;; cycles separately from the existing guards for cyclic alias bodies.
(define active-alias-domains (make-parameter '()))
(define (resolved-alias-param-kinds alias aliases)
  (define kinds (type-alias-param-kinds alias))
  (cond
    [(not (ormap syntax? kinds)) kinds]
    [else
     (define name (type-alias-name alias))
     (when (memq name (active-alias-domains))
       (raise-syntax-error 'pre-racket (format "cyclic type alias binder domain: ~a" name)
                           (type-alias-source alias)))
     (parameterize ([active-alias-domains (cons name (active-alias-domains))])
       (for/list ([domain (in-list kinds)])
         (if (syntax? domain) (normalize-erased-domain domain aliases) domain)))]))

(define (bindings->type-env bindings)
  (for/hasheq ([b (in-list bindings)] #:when (kind? (caddr b)))
    (values (car b) (car b))))

(define (bindings->nat-env bindings)
  (for/hasheq ([b (in-list bindings)] #:when (eq? (caddr b) 'Nat))
    (values (car b) (lin-var (car b)))))

(define (bindings->prov-env bindings)
  (for/hasheq ([b (in-list bindings)] #:when (eq? (caddr b) 'Prov))
    (values (car b) (prov-var (car b)))))

(define (type-var-names kind-env)
  (for/list ([b (in-list kind-env)] #:when (kind? (caddr b)))
    (car b)))

;; Evaluate an alias reference in its own lexical scope (no capture from caller ∀
;; or enclosing alias parameters), after validating all supplied type arguments
;; in the caller's environment.
(define (apply-type-alias name args type-env nat-env prov-env kind-env nominals aliases source active normalize-body
                          #:defer-checks? [defer-checks? #f])
  (define alias (hash-ref aliases name))
  (when (memq name active)
    (raise-syntax-error 'pre-racket (format "cyclic type alias: ~a" name) source))
  (define params (type-alias-params alias))
  (define param-kinds (resolved-alias-param-kinds alias aliases))
  (define body-datum (syntax->datum (type-alias-body alias)))
  (cond
    [(not args)
     (unless (null? params)
       (raise-syntax-error 'pre-racket
                           (format "type alias ~a expects ~a type argument(s), got 0"
                                   name (length params))
                           source))
     (normalize-body body-datum (hasheq) (hasheq) (hasheq) (cons name active))]
    [else
     (when (null? params)
       (raise-syntax-error 'pre-racket
                           (format "write the nullary type alias ~a without parentheses" name)
                           source))
     (unless (= (length params) (length args))
       (raise-syntax-error 'pre-racket
                           (format "type alias ~a expects ~a type argument(s), got ~a"
                                   name (length params) (length args))
                           source))
     (define-values (alias-type-env alias-nat-env alias-prov-env)
       (for/fold ([te (hasheq)] [ne (hasheq)] [pe (hasheq)])
                 ([p (in-list params)] [pk (in-list param-kinds)] [arg (in-list args)])
         (cond
           [(eq? pk 'Nat)
            (define index (normalize-nat-datum arg nat-env source))
            (unless (match index
                      [(lin-expr n terms)
                       (or (and (hash-empty? terms) (<= 0 n (sub1 (expt 2 31))))
                           (and (= n 0) (= (hash-count terms) 1)
                                (= (car (hash-values terms)) 1)))])
              (raise-syntax-error 'pre-racket
                                  "type-alias Index argument must be a bounded literal or an erased Index parameter"
                                  source))
            (values te (hash-set ne p index) pe)]
           [(eq? pk 'Prov)
            (values te ne (hash-set pe p (normalize-prov-datum arg prov-env source)))]
           [else
            (values (hash-set te p
                              (normalize-inst-datum arg type-env nat-env prov-env kind-env nominals aliases source active
                                                    #:defer-checks? defer-checks?))
                    ne pe)])))
     (normalize-body body-datum alias-type-env alias-nat-env alias-prov-env (cons name active))]))

(define (validate-type-aliases aliases nominals)
  (for ([(name alias) (in-hash aliases)])
    (when (hash-has-key? nominals name)
      (raise-syntax-error 'pre-racket (format "type alias conflicts with nominal type: ~a" name)
                          (type-alias-source alias)))
    (define bindings
      (for/list ([p (in-list (type-alias-params alias))]
                 [pk (in-list (type-alias-param-kinds alias))])
        `(,p : ,(cond [(eq? pk 'Nat) 'Nat] [(eq? pk 'Prov) 'Prov] [else 'Copy]))))
    (define body-stx (type-alias-body alias))
    (normalize-inst-datum (syntax->datum body-stx)
                          (bindings->type-env bindings)
                          (bindings->nat-env bindings)
                          (bindings->prov-env bindings)
                          bindings nominals aliases body-stx (list name)
                          #:allow-channel? #f)))

;; --- Normalization ---

(define (normalize-nat-datum datum nat-env source)
  (match datum
    [(? exact-nonnegative-integer? n) (lin-const n)]
    [(? exact-integer? n)
     (raise-syntax-error 'pre-racket
                         (format "static index expression cannot be negative: ~a" n)
                         source)]
    [(unbound-nat-id s)
     (raise-syntax-error 'pre-racket
                         (format "static index expression: unbound Index variable ~a" s)
                         source)]
    [(? symbol? s)
     (hash-ref nat-env s
               (λ ()
                 (raise-syntax-error 'pre-racket
                                     (format "static index expression: unbound Index variable ~a" s)
                                     source)))]
    [`(,(or '+ (unbound-nat-id '+)) ,e1 ,e2 ,rest ...)
     (for/fold ([acc (lin-add (normalize-nat-datum e1 nat-env source)
                              (normalize-nat-datum e2 nat-env source))])
               ([e (in-list rest)])
       (lin-add acc (normalize-nat-datum e nat-env source)))]
    [`(,(or '- (unbound-nat-id '-)) ,_ ...)
     (raise-syntax-error 'pre-racket
                         "static index expression cannot use subtraction (-)"
                         source)]
    [_
     (raise-syntax-error 'pre-racket
                         (format "expected a static index expression (non-negative integer, Nat variable, or (+ ...)), got ~s" datum)
                         source)]))

(define (normalize-prov-datum datum prov-env source)
  (match datum
    ['Root (prov-root)]
    [(unbound-prov-id s)
     (raise-syntax-error 'pre-racket
                         (format "Prov expression: unbound Prov variable ~a" s)
                         source)]
    [(? symbol? s)
     (hash-ref prov-env s
               (λ ()
                 (raise-syntax-error 'pre-racket
                                     (format "Prov expression: unbound Prov variable ~a" s)
                                     source)))]
    [_
     (raise-syntax-error 'pre-racket
                         (format "expected a Prov expression (Root or a bound Prov variable), got ~s" datum)
                         source)]))

;; Project an already parsed modern predicate into the ordinary subset-type
;; representation. A signature may do this only for a pure-local clause.
(define (parsed->value-predicate term [self #f])
  (define (walk p)
    (match p
      [(? position? pos)
       (unless (equal? pos self)
         (error 'parsed->value-predicate "non-local position: ~s" pos))
       (if (eq? (position-sort pos) 'Boolean) `(truth ,(refine-self)) (refine-self))]
      [`(nat-cmp ,op ,a ,b) `(,op ,(walk a) ,(walk b))]
      [`(static-nat ,e) (refine-idx e)]
      [`(,op ,a ,b) #:when (word-comparison->operator op)
       `(,(word-comparison->operator op) ,(walk a) ,(walk b))]
      [(? list?) (map walk p)]
      [_ p]))
  (walk term))

(define (refine-value parent name predicate)
  (define base (refine-mother parent))
  (match parent
    [`(Refine ,_ ,_ ,inherited)
     ;; The two local binders are already abstracted to the same self.
     ;; Lexical free-variable keys and Nat variables stay untouched.
     `(Refine ,base ,name (and ,inherited ,predicate))]
    [_ `(Refine ,base ,name ,predicate)]))

(define (normalize-modern-refinement parent name pred-datum nat-env source)
  (define base (refine-mother parent))
  (when (reserved-name? name)
    (raise-syntax-error 'pre-racket (format "Refine: reserved binder name: ~a" name) source))
  (define var-scope (current-refine-var-scope))
  (define (captured? id) (and var-scope (hash-has-key? var-scope id)))
  (define (observe stx sort)
    (define id (syntax-e stx))
    (define ref
      (cond
        [(eq? id name)
         (unless (eq? base sort)
           (raise-syntax-error 'pre-racket
                               (format "Refine predicate: self is not a~a ~a observation"
                                       (if (eq? sort 'i32) "n" "") sort)
                               source))
         (refine-self)]
        [(captured? id) (refine-var id (hash-ref var-scope id))]
        [else
         (raise-syntax-error 'pre-racket
                             (format "Refine predicate: unbound ~avariable ~a"
                                     (if (eq? sort 'Boolean) "Boolean " "") id)
                             source)]))
    (if (eq? sort 'Boolean) `(truth ,ref) ref))
  (define parsed
    (parse-refine-predicate (datum->syntax source pred-datum source)
                            observe
                            (lambda (stx) (define id (syntax-e stx))
                              (or (eq? id name) (captured? id)))
                            (lambda (stx) (normalize-nat-datum (syntax->datum stx) nat-env source))
                            #:static-word? (lambda (stx) (hash-has-key? nat-env (syntax-e stx)))))
  (refine-value parent name (parsed->value-predicate parsed)))

;; Normalize a single-Value type (rejecting Values channels and return-channel sums).
(define (normalize-value-datum datum type-env nat-env prov-env kind-env nominals aliases source [active '()]
                               #:defer-checks? [defer-checks? #f])
  (define (norm d [te type-env] [ne nat-env] [pe prov-env] [act active])
    (normalize-value-datum d te ne pe kind-env nominals aliases source act #:defer-checks? defer-checks?))
  (define (nominal-instance head args)
    (define parameters (nominal-bindings head))
    (unless (= (length parameters) (length args))
      (raise-syntax-error 'pre-racket
                          (format "~a expects ~a type argument(s), got ~a"
                                  (nominal-name head) (length parameters) (length args)) source))
    (unless defer-checks?
      (for ([arg (in-list args)] [parameter (in-list parameters)])
        (match-define `(,_ : ,kind) parameter)
        (define kind-type (apply-kind-env arg kind-env))
        (unless (kind-allows? kind kind-type)
          (raise-syntax-error 'pre-racket
                              (format "~a requires a ~a type argument, got ~s"
                                      (nominal-name head) (if (eq? kind 'Type) 'Word kind) (type-datum arg))
                              source))))
    (cons head args))
  (match datum
    [(or (unbound-nat-id name) (unbound-prov-id name))
     (norm name)]
    [`(,(or (unbound-nat-id name) (unbound-prov-id name)) ,args ...)
     (norm (cons name args))]
    ['i32 'i32]
    ['Boolean 'Boolean]
    ['Void void-type]
    ['Nothing '0]
    [(? exact-nonnegative-integer? n)
     (cond
       [(= n 0) '0]
       [else
        (when (eq? (current-pre-racket-tier) 'kernel)
          (raise-syntax-error 'pre-racket
                              (format "finite type literal ~a is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket" n)
                              source))
        (when (> n (expt 2 32))
          (raise-syntax-error 'pre-racket
                              "finite type literal exceeds 32-bit tag limit (max 4294967296)"
                              source))
        n])]
    [`(Values ,_ ...)
     (raise-syntax-error 'pre-racket
                         "Values is only allowed in top-level return-channel positions; use (List ...) for a first-class product value"
                         source)]
    [`(,head ,parts ...) #:when (memq head '(List ⊗))
     `(List ,@(map norm parts))]
    [`(,head) #:when (memq head '(⊕ ⊎ U)) '0]
    [`(,head ,arms ...) #:when (memq head '(⊕ ⊎ U))
     (define normalized-arms (map norm arms))
     (if (andmap (λ (arm) (equal? arm '(List))) normalized-arms)
         (length normalized-arms)
         `(⊕ ,@normalized-arms))]
    [`(View ,inner)
     (view-project (norm inner) kind-env)]
    [`(View ,_ ...)
     (raise-syntax-error 'pre-racket "View expects exactly 1 type argument" source)]
    [`(Refine ((,(? symbol? name) : ,mother)) ,pred-datum)
     (define parent (norm mother))
     (define base (refine-mother parent))
     (unless (memq base '(i32 Boolean))
       (raise-syntax-error 'pre-racket "Refine: expected an i32 or Boolean mother type" source))
     (normalize-modern-refinement parent name pred-datum nat-env source)]
    [`(Refine ,_ ...)
     (raise-syntax-error 'pre-racket "expected (Refine ([x : Scalar]) P)" source)]
    [`(Empty-Vectorof ,element ,cap)
     `(Slice ,(prov-root)
             ,(normalize-object-datum element type-env nat-env prov-env kind-env nominals aliases source active
                                      #:defer-checks? defer-checks?)
             ,(lin-const 0)
             ,(normalize-nat-datum cap nat-env source))]
    [`(Empty-Vectorof ,_ ...)
     (raise-syntax-error 'pre-racket "expected (Empty-Vectorof A cap)" source)]
    [`(Vectorof ,element ,filled ,empty)
     `(Slice ,(prov-root)
             ,(normalize-object-datum element type-env nat-env prov-env kind-env nominals aliases source active
                                      #:defer-checks? defer-checks?)
             ,(normalize-nat-datum filled nat-env source)
             ,(normalize-nat-datum empty nat-env source))]
    [`(Vectorof ,_ ...)
     (raise-syntax-error 'pre-racket "expected (Vectorof A filled empty)" source)]
    [`(Slice ,prov ,element ,filled ,empty)
     `(Slice ,(normalize-prov-datum prov prov-env source)
             ,(normalize-object-datum element type-env nat-env prov-env kind-env nominals aliases source active
                                      #:defer-checks? defer-checks?)
             ,(normalize-nat-datum filled nat-env source)
             ,(normalize-nat-datum empty nat-env source))]
    [`(Slice ,_ ...)
     (raise-syntax-error 'pre-racket "expected (Slice P A filled empty)" source)]
    [(? symbol? name) #:when (hash-has-key? type-env name)
     (define val (hash-ref type-env name))
     (unless (value-type? val (type-var-names kind-env))
       (raise-syntax-error 'pre-racket (format "expected a Value type, got ~s" (type-datum val)) source))
     val]
    [(? symbol? name) #:when (hash-has-key? aliases name)
     (apply-type-alias name #f type-env nat-env prov-env kind-env nominals aliases source active norm
                       #:defer-checks? defer-checks?)]
    [`(,(? symbol? name) ,args ...)
     #:when (and (not (hash-has-key? type-env name)) (hash-has-key? aliases name))
     (apply-type-alias name args type-env nat-env prov-env kind-env nominals aliases source active norm
                       #:defer-checks? defer-checks?)]
    [`(,constructor ,element) #:when (memq constructor '(Box Boxof EBox Empty-Boxof))
     (define canonical (if (memq constructor '(Box Boxof)) 'Box 'EBox))
     `(,canonical ,(normalize-object-datum element type-env nat-env prov-env kind-env nominals aliases source active
                                           #:defer-checks? defer-checks?))]
    [(? symbol? name) #:when (hash-has-key? nominals name)
     (nominal-instance (hash-ref nominals name) '())]
    [`(,name ,args ...)
     #:when (and (not (hash-has-key? type-env name)) (hash-has-key? nominals name))
     (define head (hash-ref nominals name))
     (when (null? (nominal-bindings head))
       (raise-syntax-error 'pre-racket (format "write the monomorphic type ~a without parentheses" name) source))
     (nominal-instance head (map norm args))]
    [_ (raise-syntax-error 'pre-racket
                           "expected i32, Boolean, Void, (List ...), (⊕ ...), (Box T), (EBox T), (Vectorof A f e), (Slice P A f e), a declared structure type, or a bound type variable"
                           source)]))

(define (normalize-word-type datum type-env nat-env prov-env kind-env nominals aliases source [active '()])
  (define type (normalize-value-datum datum type-env nat-env prov-env kind-env nominals aliases source active))
  (unless (word-type? type (type-var-names kind-env))
    (raise-syntax-error 'pre-racket (format "expected a Word type, got ~s; pass aggregates by handle" (type-datum type))
                        source))
  type)

;; Normalize a top-level Return Channel type:
;;   - flat (Values V1 ... Vk) (k = 0 or k >= 2; k = 1 collapses to V1)
;;   - single Value shorthand V (including unified value-level ⊕)
;; Values never nests and never appears inside ⊕ or any Value position.
(define (normalize-channel-datum datum type-env nat-env prov-env kind-env nominals aliases source [active '()]
                                 #:defer-checks? [defer-checks? #f])
  (define (norm-val d)
    (normalize-value-datum d type-env nat-env prov-env kind-env nominals aliases source active #:defer-checks? defer-checks?))
  (match datum
    [`(Values) '(Values)]
    [`(Values ,single) (norm-val single)]
    [`(Values ,parts ...)
     `(Values ,@(map norm-val parts))]
    [_ (norm-val datum)]))

(define (normalize-inst-datum datum type-env nat-env prov-env kind-env nominals aliases source [active '()]
                              #:defer-checks? [defer-checks? #f]
                              #:allow-channel? [allow-channel? #f])
  (define (norm d [te type-env] [ne nat-env] [pe prov-env] [act active])
    (normalize-inst-datum d te ne pe kind-env nominals aliases source act
                          #:defer-checks? defer-checks? #:allow-channel? allow-channel?))
  (define (norm-type d)
    (if allow-channel?
        (normalize-channel-datum d type-env nat-env prov-env kind-env nominals aliases source active
                                 #:defer-checks? defer-checks?)
        (normalize-value-datum d type-env nat-env prov-env kind-env nominals aliases source active
                               #:defer-checks? defer-checks?)))
  (match datum
    [(or (unbound-nat-id name) (unbound-prov-id name))
     ;; Lexically NOT a Nat/Prov variable: resolve only in Type/alias/nominal namespaces.
     (norm-type name)]
    [`(,(or '+ (unbound-nat-id '+)) ,_ ...) (normalize-nat-datum datum nat-env source)]
    [`(,(or '- (unbound-nat-id '-)) ,_ ...) (normalize-nat-datum datum nat-env source)]
    [`(,(or (unbound-nat-id name) (unbound-prov-id name)) ,args ...)
     (norm-type (cons name args))]
    ['Root (prov-root)]
    [(? symbol? name) #:when (hash-has-key? prov-env name)
     (hash-ref prov-env name)]
    [(? symbol? name) #:when (hash-has-key? nat-env name)
     (hash-ref nat-env name)]
    [(? symbol? name) #:when (hash-has-key? type-env name)
     (hash-ref type-env name)]
    [(? symbol? name) #:when (hash-has-key? aliases name)
     (apply-type-alias name #f type-env nat-env prov-env kind-env nominals aliases source active norm
                       #:defer-checks? defer-checks?)]
    [`(,(? symbol? name) ,args ...)
     #:when (and (not (hash-has-key? type-env name)) (hash-has-key? aliases name))
     (apply-type-alias name args type-env nat-env prov-env kind-env nominals aliases source active norm
                       #:defer-checks? defer-checks?)]
    [_ (norm-type datum)]))

(define (normalize-object-datum datum type-env nat-env prov-env kind-env nominals aliases source [active '()]
                                #:defer-checks? [defer-checks? #f])
  (define normalized (normalize-inst-datum datum type-env nat-env prov-env kind-env nominals aliases source active
                                           #:defer-checks? defer-checks? #:allow-channel? #f))
  (when (lin-expr? normalized)
    (raise-syntax-error 'pre-racket
                        (format "expected a type, got static index expression ~s" (type-datum normalized))
                        source))
  (when (prov-expr? normalized)
    (raise-syntax-error 'pre-racket
                        (format "expected a type, got Prov expression ~s" (prov->datum normalized))
                        source))
  (unless defer-checks?
    (when (zero-factor? normalized)
      (raise-syntax-error 'pre-racket
                          (format "Box and EBox cannot contain uninhabited type ~s" (type-datum normalized))
                          source))
    (when (contains-view? normalized)
      (raise-syntax-error 'pre-racket
                          (format "Box and EBox cannot contain View type ~s" (type-datum normalized))
                          source)))
  normalized)

(define (normalize-type source [bindings '()] [nominals (hasheq)] [aliases (hasheq)])
  (normalize-word-type (syntax->datum source) (bindings->type-env bindings) (bindings->nat-env bindings) (bindings->prov-env bindings) bindings nominals aliases source))

(define (normalize-value-type source [bindings '()] [nominals (hasheq)] [aliases (hasheq)]
                              #:defer-checks? [defer-checks? #f])
  (normalize-value-datum (stx->type-datum source) (bindings->type-env bindings) (bindings->nat-env bindings) (bindings->prov-env bindings) bindings nominals aliases source
                         #:defer-checks? defer-checks?))

(define (normalize-channel-type source [bindings '()] [nominals (hasheq)] [aliases (hasheq)]
                                #:defer-checks? [defer-checks? #f])
  (normalize-channel-datum (stx->type-datum source) (bindings->type-env bindings) (bindings->nat-env bindings) (bindings->prov-env bindings) bindings nominals aliases source
                           #:defer-checks? defer-checks?))

(define (normalize-stack-type source [bindings '()] [nominals (hasheq)] [aliases (hasheq)]
                              #:defer-checks? [defer-checks? #f])
  (normalize-value-datum (stx->type-datum source) (bindings->type-env bindings) (bindings->nat-env bindings) (bindings->prov-env bindings) bindings nominals aliases source
                         #:defer-checks? defer-checks?))

(define (normalize-inst-type source [bindings '()] [nominals (hasheq)] [aliases (hasheq)])
  (normalize-inst-datum (stx->type-datum source) (bindings->type-env bindings) (bindings->nat-env bindings) (bindings->prov-env bindings) bindings nominals aliases source
                        #:allow-channel? #f))

(define (normalize-nat-arg source [bindings '()])
  (normalize-nat-datum (stx->type-datum source) (bindings->nat-env bindings) source))

(define (normalize-prov-arg source [bindings '()])
  (normalize-prov-datum (stx->type-datum source) (bindings->prov-env bindings) source))

;; Function signature normalization:
;;   - Inputs normalize directly to a flat list of single Value types [V1 ... Vn].
;;   - Output normalizes to a Channel type (single Value, flat Values, value-level ⊕, or ⊕-ch).
;; The same sorted observation applies to a scalar and a subset of it.
(define (phase1-observation-sort type)
  (case (refine-mother type)
    [(Boolean) 'Boolean]
    [(i32) 'i32]
    [else #f]))

(define (normalize-signature source [bindings '()] [nominals (hasheq)] [aliases (hasheq)])
  (define type-env (bindings->type-env bindings))
  (define nat-env (bindings->nat-env bindings))
  (define prov-env (bindings->prov-env bindings))
  (define (parse-static-nat stx)
    (normalize-nat-datum (syntax->datum stx) nat-env stx))
  (define (static-word? stx) (hash-has-key? nat-env (syntax-e stx)))
  (define (norm-val stx [indices nat-env])
    (normalize-value-datum (syntax->datum stx) type-env indices prov-env bindings nominals aliases stx))
  (define (norm-ch stx)
    (normalize-channel-datum (syntax->datum stx) type-env nat-env prov-env bindings nominals aliases stx))
  (define (named-slot stx #:local? [local? #f])
    (match (syntax->list stx)
      [(list id colon type)
       #:when (and (identifier? id)
                   (eq? (syntax-e colon) ':)
                   (not (reserved-name? (syntax-e id)))
                   (or local? (not (eq? (syntax-e id) '_))))
       (values id type)]
      [_ (raise-syntax-error 'pre-racket "expected [name : Type]" stx)]))
  (define (check-distinct ids)
    (when (check-duplicates ids bound-identifier=?)
      (raise-syntax-error 'pre-racket "duplicate signature binder" source)))
  (define (input-refinement stx i env)
    (match-define (list _ specs pred) (syntax->list stx))
    (define slots (syntax->list specs))
    (unless (= (length slots) 1)
      (raise-syntax-error 'pre-racket
                          "function parameter: exactly one value is required, not a result-channel Refine"
                          stx))
    (define-values (local mother) (named-slot (car slots) #:local? #t))
    (define parent (norm-val mother))
    (define sort (phase1-observation-sort parent))
    (unless sort
      (raise-syntax-error 'pre-racket "Phase 1 relationship requires an i32 or Boolean observation" mother))
    (define self (position 'in i sort))
    (values parent (syntax-e local) self
            (parse-phase1-clause pred (cons (cons local self) env) #:nat parse-static-nat
                                 #:static-word? static-word?)))
  ;; A pure local scalar clause uses the ordinary tagged value
  ;; representation. Relations that bind other signature positions or
  ;; use the direct clause's modular word dialect stay as scoped clauses.
  (define (local-value-clause? term self)
    (define (local-nat? n)
      (match n
        [`(static-nat ,_) #t]
        [`(+ ,a ,b) (and (local-nat? a) (local-nat? b))]
        [_ (plain-word? n)]))
    (define (plain-word? x)
      (match x
        [`(static-nat ,_) #t]
        [`(if ,c ,a ,b) (and (loop c) (plain-word? a) (plain-word? b))]
        [_ (or (exact-integer? x) (and (eq? (position-sort self) 'i32) (equal? x self)))]))
    (define (loop p)
      (match p
        [(? boolean?) #t]
        [(? position?) (and (eq? (position-sort self) 'Boolean) (equal? p self))]
        [`(not ,q) (loop q)]
        [`(nat-cmp ,_ ,a ,b)
         (and (not (eq? (current-pre-racket-tier) 'kernel)) (local-nat? a) (local-nat? b))]
        [`(,(or 'and 'or 'boolean=? 'if) ,qs ...) (andmap loop qs)]
        [`(,(or 'i32= 'i32!= 's32< 's32<= 's32> 's32>=) ,x ,y)
         (and (plain-word? x) (plain-word? y))]
        [_ #f]))
    (loop term))
  (define (signature-input arg i env)
    (cond
      ;; Kernel keeps its existing value-type input grammar; Π surface
      ;; syntax and the richer scoped domain grammar belong to Base/Main.
      [(or (eq? (current-pre-racket-tier) 'kernel) (not (phase1-result-refine? arg)))
       (values (norm-val arg) #f)]
      [else
       (define-values (parent name self c) (input-refinement arg i env))
       (define term (clause-term c))
       ;; Count a direct bridge for the existing quantified-contract gate
       ;; even if its own clause now lowers to a local value refinement.
       (cond
         [(local-value-clause? term self)
          (values (refine-value parent name (parsed->value-predicate term self)) #f)]
         [(eq? name '_)
          (raise-syntax-error 'pre-racket "expected a named binder in a scoped input refinement" arg)]
         [else (values parent c)])]))
  (define (normalized-result stx env)
    (cond
      [(phase1-result-refine? stx)
       (match-define (list _ specs pred) (syntax->list stx))
       ;; A result may have both a component refinement and a channel
       ;; clause. Keep the former in its component's ordinary result type;
       ;; the existing result checker discharges it independently.
       (define outputs
         (for/list ([spec (in-list (syntax->list specs))])
           (define-values (id type-stx) (named-slot spec))
           (cons id (norm-val type-stx))))
       (when (and (= (length outputs) 1) (not (phase1-observation-sort (cdar outputs))))
         (raise-syntax-error 'pre-racket
                             "single-result Refine requires an i32 observation or a Boolean observation; mixed Refine requires at least two results"
                             stx))
       (define output-names (map car outputs))
       (check-distinct output-names)
       ;; Layout and ownership are handled by the ordinary result channel.
       ;; Every result shadows a matching input name, even if it has no
       ;; observation. Count logical result positions, not physical slots.
       (define out-env
         (for/list ([output (in-list outputs)] [i (in-naturals)]
                    #:do [(define sort (phase1-observation-sort (cdr output)))])
           (cons (car output) (and sort (position 'out i sort)))))
       (define c (parse-phase1-clause pred (append out-env env) #:nat parse-static-nat
                                     #:static-word? static-word?))
       (define self (cdar out-env))
       (cond
         [(and (= (length outputs) 1)
               (local-value-clause? (clause-term c) self))
          (values (refine-value (cdar outputs) (syntax-e (caar outputs))
                                (parsed->value-predicate (clause-term c) self))
                  '())]
         ;; A positional result clause may constrain an already refined
         ;; channel independently. Positional references cannot be absorbed
         ;; into the ordinary component type.
         [else (values (types->channel-type (map cdr outputs)) (list c))])]
      [else (values (norm-ch stx) '())]))
  ;; Both spellings elaborate the same telescope. Anonymous arrow slots
  ;; have no source identifier, so their positions can never be captured.
  (define-values (ids params result)
    (match (syntax->list source)
      [(list head args ... result) #:when (memq (syntax-e head) '(→ ->))
       (values (make-list (length args) #f) args result)]
      [(list head inputs-stx result) #:when (eq? (syntax-e head) 'Π)
       (when (eq? (current-pre-racket-tier) 'kernel)
         (raise-syntax-error 'pre-racket "Π surface signatures require pre-racket/base" source))
       (define rows (syntax->list inputs-stx))
       (unless rows
         (raise-syntax-error 'pre-racket "expected a list of Π input binders" inputs-stx))
       (define-values (ids params) (for/lists (names types) ([row (in-list rows)]) (named-slot row)))
       (check-distinct ids)
       (values ids params result)]
      [(cons head _) #:when (eq? (syntax-e head) 'Π)
       (raise-syntax-error 'pre-racket "expected (Π ([id : Type] ...) Ret)" source)]
      [_ (raise-syntax-error 'pre-racket "expected (→ Arg ... Ret) or (-> Arg ... Ret)" source)]))
  ;; The resource shape and the immutable entry word meet in a scoped
  ;; predicate. The inferred witness never enters the runtime ABI.
  (define bounded-formals (make-hasheqv))
  (define witnesses (make-hasheqv))
  (define (dependent-input arg i env)
    (define indices nat-env)
    (define (rewrite-count count)
      (define entry (and (identifier? count) (assoc count env bound-identifier=?)))
      (cond
        [(not entry) count]
        [else
         (define pos (cdr entry))
         (unless (and (position? pos) (hash-ref bounded-formals (position-index pos) #f))
           (raise-syntax-error 'pre-racket
                               "dependent input vector count requires an earlier Index parameter"
                               source count))
         (unless (null? bindings)
           (raise-syntax-error 'pre-racket
                               "dependent input vector counts currently require a monomorphic signature"
                               source count))
         (define witness (hash-ref! witnesses (position-index pos) (λ () (gensym 'entry-index))))
         (set! indices (hash-set indices witness (lin-var witness)))
         (datum->syntax count witness count)]))
    (define (rewrite-vector stx)
      (match (syntax->list stx)
        [(list head element filled empty) #:when (eq? (syntax-e head) 'Vectorof)
         (datum->syntax stx (list head element (rewrite-count filled) (rewrite-count empty)) stx)]
        [(list head element capacity) #:when (eq? (syntax-e head) 'Empty-Vectorof)
         (datum->syntax stx (list head element (rewrite-count capacity)) stx)]
        [_ stx]))
    (define rewritten
      (match (syntax->list arg)
        [(list head payload) #:when (eq? (syntax-e head) 'View)
         (datum->syntax arg (list head (rewrite-vector payload)) arg)]
        [_ (rewrite-vector arg)]))
    (if (eq? indices nat-env)
        (signature-input arg i env)
        (values (norm-val rewritten indices) #f)))
  (define-values (reversed-inputs reversed-clauses env)
    (for/fold ([types '()] [predicates '()] [env '()])
              ([arg (in-list params)] [id (in-list ids)] [i (in-naturals)])
      (define-values (type predicate) (if id (dependent-input arg i env) (signature-input arg i env)))
      (define sort (phase1-observation-sort type))
      (when (and id (bounded-index-domain? type)) (hash-set! bounded-formals i #t))
      (values (cons type types)
              (if predicate (cons predicate predicates) predicates)
              (if id (cons (cons id (and sort (position 'in i sort))) env) env))))
  (define indices-by-position (sort (hash-keys witnesses) <))
  (define inferred-indices (map (λ (i) (hash-ref witnesses i)) indices-by-position))
  (define dependent-clauses
    (for/list ([i (in-list indices-by-position)] [name (in-list inferred-indices)])
      (clause `(i32= ,(position 'in i 'i32) (static-nat ,(lin-var name)))
              (list-ref ids i))))
  (define inputs (reverse reversed-inputs))
  (define in-clauses (append (reverse reversed-clauses) dependent-clauses))
  (define labels (for/list ([id (in-list ids)] [i (in-naturals 1)]) (if id (syntax-e id) i)))
  (define-values (out out-clauses) (normalized-result result env))
  (for ([arg-type (in-list inputs)])
    (when (zero-factor? arg-type)
      (raise-syntax-error 'pre-racket
                          (format "function parameter cannot have uninhabited type ~s"
                                  (type-datum arg-type))
                          source)))
  (define arrow `(→ ,inputs ,out))
  (cond
    [(and (null? in-clauses) (null? out-clauses)) arrow]
    [else
     (unless (or (null? bindings)
                 (andmap (λ (b) (memq (caddr b) '(Nat Prov))) bindings))
       (raise-syntax-error 'pre-racket "Phase 1 dependent contracts may quantify only erased Index and Prov parameters" source))
     (call-contract arrow in-clauses out-clauses labels inferred-indices)]))

(define (normalize-qualification source)
  ;; Fold all well-sorted operands before choosing the existing calling
  ;; convention. Bit 0 records Reg; bit 1 records Copy; Type is the unit.
  (define (normalize stx)
    (case (syntax-e stx)
      [(Type) 0]
      [(Reg) 1]
      [(Copy) 2]
      [else
       (define head (syntax-e stx))
       (cond
         [(and (pair? head) (eq? (syntax-e (car head)) '∩))
          (define form (syntax->list stx))
          (unless form
            (raise-syntax-error 'pre-racket "qualification intersection requires a proper operand list"
                                source stx))
          (for/fold ([bits 0]) ([part (in-list (cdr form))])
            (bitwise-ior bits (normalize part)))]
         [else
          (raise-syntax-error 'pre-racket "expected Type, Reg, Copy, or ∩ qualification"
                              source stx)])]))
  (case (normalize source)
    [(0) 'Type]
    [(1) 'Word]
    ;; The static predicates remain distinct, but the current one-word
    ;; representation is independently required in both binding contexts.
    [(2 3) 'Copy]))

(define (bounded-index-domain? domain)
  (match domain
    [(or `(Refine i32 ,_ (>= ,(? refine-self?) 0))
         `(Refine i32 ,_ (<= 0 ,(? refine-self?)))) #t]
    [_ #f]))

(define (normalize-erased-domain source aliases [nominals (hasheq)])
  (cond
    [(eq? (syntax-e source) 'Prov) 'Prov]
    [(eq? (syntax-e source) 'Nat)
     (raise-syntax-error 'pre-racket
                         "Nat is no longer a source classification; use a nonnegative i32 refinement" source)]
    [else
     (define domain (normalize-value-type source '() nominals aliases))
     (if (bounded-index-domain? domain)
         'Nat
         (raise-syntax-error 'pre-racket
                             "erased index binder requires the nonnegative i32 refinement"
                             source))]))

(define (normalize-binders parameters #:allow-nat? [allow-nat? #f]
                           #:aliases [aliases (hasheq)] #:nominals [nominals (hasheq)])
  (define binders (syntax->list parameters))
  (unless binders (raise-syntax-error 'pre-racket "expected a list of type parameters" parameters))
  (for ([binder (in-list binders)])
    (when (eq? (syntax->datum binder) '...)
      (raise-syntax-error
       'pre-racket
       (if allow-nat?
           "dotted type sequence binders (A ...) are reserved for builtin list and list->values signatures and are not supported in user-defined schemes"
           "dotted type sequence binders (A ...) are not supported in user-defined struct type parameters")
       parameters)))
  (define bindings
    (for/list ([binder (in-list binders)])
      (match (syntax->datum binder)
        [(? symbol? name)
         (raise-syntax-error
          'pre-racket
          (if allow-nat?
              (format "missing kind annotation on type parameter ~a; write [~a : Reg], [~a : Copy], [~a : Index], or [~a : Prov]"
                      name name name name name)
              (format "missing kind annotation on type parameter ~a; write [~a : Reg] or [~a : Copy]"
                      name name name))
          binder)]
        ;; The old Word spelling normalized exactly like Reg; Nat and Prov are
        ;; separate sorts available only on function schemes.
        [`(,name : Word)
         (raise-syntax-error 'pre-racket
                             (format "Word is no longer a source qualification; use [~a : Reg]" name)
                             binder)]
        [`(,(? symbol? name) : ,(or 'Type 'Reg 'Copy (cons '∩ _)))
         `(,name : ,(normalize-qualification (caddr (syntax->list binder))))]
        [`(,(? symbol? name) : ,_) #:when allow-nat?
         `(,name : ,(normalize-erased-domain (caddr (syntax->list binder)) aliases nominals))]
        [_ (raise-syntax-error 'pre-racket
                               (if allow-nat?
                                   "expected an explicit kind binding [a : Reg], [a : Copy], [a : Type], [n : Index], or [p : Prov]"
                                   "expected an explicit kind binding [a : Reg], [a : Copy], or [a : Type]")
                               binder)])))
  (define names (map car bindings))
  (define duplicate (check-duplicates names))
  (when duplicate
    (raise-syntax-error 'pre-racket (format "duplicate type variable: ~a" duplicate) parameters))
  (for ([name (in-list names)] #:when (reserved-name? name))
    (raise-syntax-error 'pre-racket (format "reserved type name: ~a" name) parameters))
  bindings)

;; Auto-flatten nested (∀ ([a : Reg] ...) (∀ ([b : Reg] ...) body)) schemes into a single binder list.
(define (normalize-scheme source [nominals (hasheq)] [aliases (hasheq)])
  (let loop ([stx source] [acc '()])
    (match (syntax->list stx)
      [`(,head ,parameters ,body) #:when (memq (syntax-e head) '(∀ All))
       (define more (normalize-binders parameters #:allow-nat? #t #:aliases aliases #:nominals nominals))
       (define combined (append acc more))
       (define duplicate (check-duplicates (map car combined)))
       (when duplicate
         (raise-syntax-error 'pre-racket (format "duplicate type variable: ~a" duplicate) parameters))
       (loop body combined)]
      [_
       (define sig (normalize-signature stx acc nominals aliases))
       (define inferred
         (if (call-contract? sig)
             (for/list ([name (in-list (call-contract-inferred-indices sig))])
               `(,name : Nat))
             '()))
       `(∀ ,(append acc inferred) ,sig)])))

(define (signature-parts type)
  (match (if (call-contract? type) (call-contract-arrow type) type)
    [`(→ ,(? list? inputs) ,out-ch)
     (values inputs (unpack-channel-type out-ch))]
    [_ (raise-argument-error 'signature-parts "(→ (Value ...) Channel)" type)]))

;; Keep a sealed source-eligibility marker for Path A while removing all
;; predicates and diagnostic syntax from the checked program.
(define (erase-contract-scheme scheme)
  (define-values (bindings arrow) (scheme-parts scheme))
  (if (call-contract? arrow)
      `(∀ ,bindings ,(call-contract (call-contract-arrow arrow) '() '() '() '()))
      scheme))

(define (scheme-parts scheme)
  (match scheme
    [`(∀ ,(and bindings (list `(,(? symbol?) : ,(? binder-kind?)) ...)) ,arrow)
     (values bindings arrow)]
    [_ (raise-argument-error 'scheme-parts
                             "(∀ ([variable : kind] ...) (→ (Value ...) Channel))" scheme)]))

(define (substitute-nat-expr expr substitutions)
  (for/fold ([acc (lin-const (lin-expr-const expr))]) ([(v k) (in-hash (lin-expr-terms expr))])
    (define repl
      (if (symbol? v)
          (hash-ref substitutions v
                    (λ ()
                      (raise-arguments-error 'substitute-nat-expr "unbound Index variable"
                                             "variable" v)))
          (lin-var v)))
    (define repl-lin
      (cond
        [(lin-expr? repl) repl]
        [(exact-nonnegative-integer? repl) (lin-const repl)]
        [else (lin-var repl)]))
    (lin-add acc (lin-scale k repl-lin))))

(define (substitute-refine-pred pred substitutions)
  (let loop ([p pred])
    (match p
      [(refine-nat name)
       (define repl (hash-ref substitutions name (λ () (lin-var name))))
       (refine-idx (if (lin-expr? repl) repl (lin-var repl)))]
      [(refine-idx expr)
       (refine-idx (substitute-nat-expr expr substitutions))]
      [(cons a d) (cons (loop a) (loop d))]
      [_ p])))

(define (substitute-prov p substitutions)
  (match p
    [(prov-root) p]
    [(? prov-unknown?) p]
    [(rigid _ 'Prov) p]
    [(prov-var name)
     (hash-ref substitutions name
               (λ ()
                 (raise-arguments-error 'substitute-prov "unbound Prov variable"
                                        "variable" name)))]
    [(prov-left id parent) (prov-left id (substitute-prov parent substitutions))]
    [(prov-right id parent) (prov-right id (substitute-prov parent substitutions))]))

(define (substitute-type type substitutions)
  (define (rewrite-clause c)
    (define (rewrite term)
      (match term
        [`(static-nat ,e) `(static-nat ,(substitute-nat-expr e substitutions))]
        [(cons a b) (cons (rewrite a) (rewrite b))]
        [_ term]))
    (struct-copy clause c [term (rewrite (clause-term c))]))
  (let substitute ([type type])
    (match type
      [(? call-contract?)
       ;; Position observations remain positional; only static Nat terms and
       ;; types see scheme substitutions.
       (struct-copy call-contract type
                    [arrow (substitute (call-contract-arrow type))]
                    [inputs (map rewrite-clause (call-contract-inputs type))]
                    [outputs (map rewrite-clause (call-contract-outputs type))])]
      [(or 'i32 'Boolean (? exact-nonnegative-integer?) (? unknown?) (? nat-unknown?) (? prov-unknown?) (? rigid?)) type]
      [(? lin-expr? le) (substitute-nat-expr le substitutions)]
      [(? prov-expr? p) (substitute-prov p substitutions)]
      [`(Refine ,base ,x ,pred) `(Refine ,base ,x ,(substitute-refine-pred pred substitutions))]
      [`(Slice ,p ,a ,f ,e)
       `(Slice ,(substitute-prov p substitutions)
               ,(substitute a)
               ,(substitute-nat-expr f substitutions)
               ,(substitute-nat-expr e substitutions))]
      [`(→ ,inputs ,out)
       `(→ ,(map substitute inputs) ,(substitute out))]
      [(? symbol? name)
       (hash-ref substitutions name
                 (λ ()
                   (raise-arguments-error 'substitute-type "unbound type variable"
                                          "variable" name)))]
      [`(View ,inner) (view-project (substitute inner))]
      [`(,constructor ,types ...) `(,constructor ,@(map substitute types))])))

(define (instantiate-signature scheme fresh-type)
  (define-values (bindings arrow) (scheme-parts scheme))
  (define-values (_inputs _outputs) (signature-parts arrow))
  (substitute-type arrow (for/hasheq ([binding (in-list bindings)])
                           (match-define `(,name : ,kind) binding)
                           (values name (fresh-type kind)))))

;; --- Builtin-only dotted type-sequence schemes ---
;; Used exclusively to describe the compiler-owned builtins `list` and `list->values`:
;;   list         : (All (A ...) (-> A ... A (List A ... A)))
;;   list->values : (All (A ...) (-> (List A ... A) (Values A ... A)))
;; `A ...` binds a sequence of admissible single-value types (Value), not an ordinary
;; unkinded type variable, and is never accepted by user-facing `normalize-scheme`.
(struct seq-splice (var) #:transparent)
(struct builtin-sequence-scheme (var inputs output) #:transparent)

(define (normalize-builtin-sequence-scheme source)
  (define stx (if (syntax? source) source (datum->syntax #f source)))
  (match (syntax->datum stx)
    [(list quant (list var (== '...)) (list arrow args ... ret))
     #:when (and (memq quant '(∀ All))
                 (memq arrow '(→ ->))
                 (symbol? var)
                 (not (reserved-name? var)))
     (define inputs
       (match args
         [(list v1 (== '...) v2)
          #:when (and (eq? v1 var) (eq? v2 var))
          (list (seq-splice var))]
         [(list (list 'List v1 (== '...) v2))
          #:when (and (eq? v1 var) (eq? v2 var))
          (list `(List ,(seq-splice var)))]
         [_ (raise-syntax-error 'pre-racket
                                "unsupported builtin sequence parameter pattern"
                                stx)]))
     (define output
       (match ret
         [(list 'List v1 (== '...) v2)
          #:when (and (eq? v1 var) (eq? v2 var))
          `(List ,(seq-splice var))]
         [(list 'Values v1 (== '...) v2)
          #:when (and (eq? v1 var) (eq? v2 var))
          `(Values ,(seq-splice var))]
         [_ (raise-syntax-error 'pre-racket
                                "unsupported builtin sequence return pattern"
                                stx)]))
     (builtin-sequence-scheme var inputs output)]
    [_ (raise-syntax-error 'pre-racket
                           "expected a builtin dotted type-sequence scheme (All (A ...) (-> ...))"
                           stx)]))

(define (builtin-sequence-scheme->datum scheme #:unicode? [unicode? #f])
  (unless (builtin-sequence-scheme? scheme)
    (raise-argument-error 'builtin-sequence-scheme->datum "builtin-sequence-scheme?" scheme))
  (define quant (if unicode? '∀ 'All))
  (define arrow (if unicode? '→ '->))
  (define var (builtin-sequence-scheme-var scheme))
  (define (render-item item)
    (match item
      [(seq-splice v) (list v '... v)]
      [`(List ,(seq-splice v)) (list `(List ,v ... ,v))]
      [`(Values ,(seq-splice v)) (list `(Values ,v ... ,v))]))
  (define rendered-inputs
    (apply append (map render-item (builtin-sequence-scheme-inputs scheme))))
  (define rendered-output
    (car (render-item (builtin-sequence-scheme-output scheme))))
  `(,quant (,var ...) (,arrow ,@rendered-inputs ,rendered-output)))

(define (instantiate-builtin-sequence-scheme scheme elem-types [names '()])
  (unless (builtin-sequence-scheme? scheme)
    (raise-argument-error 'instantiate-builtin-sequence-scheme "builtin-sequence-scheme?" scheme))
  (unless (list? elem-types)
    (raise-argument-error 'instantiate-builtin-sequence-scheme "list?" elem-types))
  (for ([t (in-list elem-types)])
    (unless (value-type? t names)
      (raise-argument-error 'instantiate-builtin-sequence-scheme
                            "list of admissible single-value types"
                            elem-types)))
  (define var (builtin-sequence-scheme-var scheme))
  (define inst-inputs
    (apply append
           (for/list ([item (in-list (builtin-sequence-scheme-inputs scheme))])
             (match item
               [(seq-splice v) #:when (eq? v var) elem-types]
               [`(List ,(seq-splice v)) #:when (eq? v var) (list `(List ,@elem-types))]))))
  (define inst-output
    (match (builtin-sequence-scheme-output scheme)
      [`(List ,(seq-splice v)) #:when (eq? v var) `(List ,@elem-types)]
      [`(Values ,(seq-splice v))
       #:when (eq? v var)
       (match elem-types
         ['() '(Values)]
         [(list single) single]
         [_ `(Values ,@elem-types)])]))
  `(→ ,inst-inputs ,inst-output))

;; --- Builtin-only structured type descriptors (append, append*, flatten, apply) ---
;; A pack `A` is an ordered static sequence of admissible single-value types (`value-type?`).
;; A grouped pack `P` is a static sequence of independently inferred packs.
;; `TupleEach(P)` maps each group to a `(List ...)`; `Concat(P)` concatenates groups in order.
;; `arg-splice` vs `arg-value` explicitly distinguishes spliced arguments from one `List` value.
;; `tree-shape` (`Tree(A)`) is a static shape matcher over visible normalized `List` branches,
;; never a PreRacket value type (`value-type?` returns #f).
;; `static-callee` is a statically resolved eligible callee, never a first-class function value.
(struct pack-ref (var) #:transparent)
(struct group-pack-ref (var) #:transparent)
(struct tuple-each (group) #:transparent)
(struct pack-concat (vars) #:transparent)
(struct tree-shape (var) #:transparent)
(struct arg-splice (seq) #:transparent)
(struct arg-value (type) #:transparent)
(struct static-callee (var) #:transparent)
(struct static-callee-result (name return-channel) #:transparent)
(struct list-of-seq (seq) #:transparent)
(struct call-channel (callee arg-seq) #:transparent)
(struct builtin-type-descriptor (name binders inputs output) #:transparent)

(define (pack-of-value-types? xs [names '()])
  (and (list? xs)
       (andmap (λ (t) (value-type? t names)) xs)))

(define (grouped-pack-of-value-types? groups [names '()])
  (and (list? groups)
       (andmap (λ (g) (pack-of-value-types? g names)) groups)))

(define (types->channel-type types)
  (match types
    ['() '(Values)]
    [(list single) single]
    [_ `(Values ,@types)]))

(define (default-flatten-normalize type)
  (match type
    [`(View ,inner) (view-project inner)]
    [_ type]))

(define (match-flatten-tree-shape type
                                  #:normalize [norm default-flatten-normalize]
                                  #:on-unknown [on-unknown
                                                (λ (t)
                                                  (raise-argument-error 'match-flatten-tree-shape
                                                                        "resolved type (not unknown?)"
                                                                        t))])
  (let loop ([t type])
    (define nt (norm t))
    (cond
      [(unknown? nt) (on-unknown nt)]
      [(match nt [`(List ,es ...) es] [_ #f])
       => (λ (es) (apply append (map loop es)))]
      [else (list t)])))

(define (builtin-type-descriptor->datum desc)
  (unless (builtin-type-descriptor? desc)
    (raise-argument-error 'builtin-type-descriptor->datum "builtin-type-descriptor?" desc))
  (define (render-binder b)
    (match-define (cons name kind) b)
    (define kind-label
      (case kind
        [(pack) 'Pack]
        [(group-pack) 'GroupPack]
        [(static-callee) 'StaticCallee]
        [else kind]))
    `(,name : ,kind-label))
  (define (render-seq s)
    (match s
      [(pack-ref v) v]
      [(group-pack-ref v) v]
      [(tuple-each g) `(TupleEach ,g)]
      [(pack-concat vs) `(Concat ,@vs)]))
  (define (render-type t)
    (match t
      [`(List ,inner) `(List ,(render-seq inner))]
      [(tree-shape v) `(Tree ,v)]
      [_ t]))
  (define (render-input inp)
    (match inp
      [(arg-splice seq) `(splice ,(render-seq seq))]
      [(arg-value t) `(value ,(render-type t))]
      [(static-callee v) `(static-callee ,v)]))
  (define (render-output out)
    (match out
      [(list-of-seq seq) `(List ,(render-seq seq))]
      [(call-channel callee seq) `(Call ,callee ,(render-seq seq))]))
  `(builtin-descriptor
    ,(builtin-type-descriptor-name desc)
    ,(map render-binder (builtin-type-descriptor-binders desc))
    (inputs ,@(map render-input (builtin-type-descriptor-inputs desc)))
    (output ,(render-output (builtin-type-descriptor-output desc)))))

(define (instantiate-builtin-type-descriptor desc bindings [names '()]
                                             #:normalize [norm default-flatten-normalize]
                                             #:on-unknown [on-unknown
                                                           (λ (t)
                                                             (raise-argument-error 'instantiate-builtin-type-descriptor
                                                                                   "resolved type (not unknown?)"
                                                                                   t))])
  (unless (builtin-type-descriptor? desc)
    (raise-argument-error 'instantiate-builtin-type-descriptor "builtin-type-descriptor?" desc))
  (unless (hash? bindings)
    (raise-argument-error 'instantiate-builtin-type-descriptor "hash?" bindings))
  (define binder-kinds (make-hasheq (builtin-type-descriptor-binders desc)))
  ;; Validate tree-shape inputs (if any) and resolve/verify the matched leaf pack.
  (define has-tree-input?
    (ormap (λ (inp) (and (arg-value? inp) (tree-shape? (arg-value-type inp))))
           (builtin-type-descriptor-inputs desc)))
  (define tree-ty
    (and has-tree-input?
         (let ([t (hash-ref bindings 'tree
                            (λ ()
                              (raise-argument-error 'instantiate-builtin-type-descriptor
                                                    "bindings hash containing 'tree for Tree shape descriptor"
                                                    bindings)))])
           (unless (value-type? t names)
             (raise-argument-error 'instantiate-builtin-type-descriptor
                                   "admissible single-value type for 'tree"
                                   t))
           t)))
  (define resolved-bindings
    (if has-tree-input?
        (let* ([tree-var (for/first ([inp (in-list (builtin-type-descriptor-inputs desc))]
                                     #:when (and (arg-value? inp) (tree-shape? (arg-value-type inp))))
                           (tree-shape-var (arg-value-type inp)))]
               [matched (match-flatten-tree-shape tree-ty #:normalize norm #:on-unknown on-unknown)])
          (when (hash-has-key? bindings tree-var)
            (unless (equal? (hash-ref bindings tree-var) matched)
              (raise-argument-error 'instantiate-builtin-type-descriptor
                                    "pack matching Tree(A) shape of 'tree"
                                    (hash-ref bindings tree-var))))
          (hash-set bindings tree-var matched))
        bindings))
  ;; Validate every declared binder in the descriptor.
  (for ([b (in-list (builtin-type-descriptor-binders desc))])
    (match-define (cons bname bkind) b)
    (define val
      (hash-ref resolved-bindings bname
                (λ ()
                  (raise-argument-error 'instantiate-builtin-type-descriptor
                                        (format "bindings hash containing ~a" bname)
                                        bindings))))
    (case bkind
      [(pack)
       (unless (pack-of-value-types? val names)
         (raise-argument-error 'instantiate-builtin-type-descriptor
                               "pack of admissible single-value types"
                               val))]
      [(group-pack)
       (unless (grouped-pack-of-value-types? val names)
         (raise-argument-error 'instantiate-builtin-type-descriptor
                               "grouped pack (list of packs of admissible single-value types)"
                               val))]
      [(static-callee)
       (unless (and (static-callee-result? val)
                    (symbol? (static-callee-result-name val))
                    (channel-type? (static-callee-result-return-channel val) names))
         (raise-argument-error 'instantiate-builtin-type-descriptor
                               "static-callee-result with symbol callee name and valid return channel"
                               val))]))
  (define (eval-seq s)
    (match s
      [(pack-ref v) (hash-ref resolved-bindings v)]
      [(tuple-each g)
       (for/list ([grp (in-list (hash-ref resolved-bindings g))])
         `(List ,@grp))]
      [(pack-concat vs)
       (apply append
              (for/list ([v (in-list vs)])
                (if (eq? (hash-ref binder-kinds v) 'group-pack)
                    (apply append (hash-ref resolved-bindings v))
                    (hash-ref resolved-bindings v))))]))
  (define inst-inputs
    (apply append
           (for/list ([inp (in-list (builtin-type-descriptor-inputs desc))])
             (match inp
               [(static-callee _) '()]
               [(arg-splice seq) (eval-seq seq)]
               [(arg-value `(List ,seq)) (list `(List ,@(eval-seq seq)))]
               [(arg-value (tree-shape _)) (list tree-ty)]))))
  (define inst-output
    (match (builtin-type-descriptor-output desc)
      [(list-of-seq seq) `(List ,@(eval-seq seq))]
      [(call-channel callee-var arg-seq)
       (define spliced-call-args (eval-seq arg-seq))
       (unless (pack-of-value-types? spliced-call-args names)
         (raise-argument-error 'instantiate-builtin-type-descriptor
                               "valid spliced call argument pack"
                               spliced-call-args))
       (static-callee-result-return-channel (hash-ref resolved-bindings callee-var))]))
  `(→ ,inst-inputs ,inst-output))
