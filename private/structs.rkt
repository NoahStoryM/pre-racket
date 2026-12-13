#lang racket/base

(require racket/list racket/match "types.rkt")

(provide nominal-declaration? parse-nominals (struct-out nominal-operation)
         nominal-bang-operation? struct-field-slot-offsets)

(struct nominal-operation (scheme action layout offset field-index variant-name field-slots) #:transparent)
(struct declaration (ctor head members source))

(define (nominal-bang-operation? op)
  (and op (memq (nominal-operation-action op) '(put! take! swap! set!))))

;; Prefix-sum byte offsets for each field of a struct (a list of slot-offset lists).
(define (struct-field-slot-offsets field-types [names '()])
  (let loop ([remaining field-types] [byte-offset 0] [acc '()])
    (match remaining
      ['() (reverse acc)]
      [(cons type rest)
       (define slots (type-slots type names))
       (define offsets (for/list ([k (in-range slots)]) (+ byte-offset (* 4 k))))
       (loop rest (+ byte-offset (* 4 slots)) (cons offsets acc))])))

(define (nominal-declaration? source)
  (match (syntax-e source)
    [(cons head _) (eq? (syntax-e head) 'struct)]
    [_ #f]))

(define (declaration-name source)
  (unless (identifier? source)
    (raise-syntax-error 'pre-racket "expected a nominal declaration identifier" source))
  (define name (syntax-e source))
  (when (reserved-name? name)
    (raise-syntax-error 'pre-racket "reserved structure identifier" source))
  name)

(define (parse-header source)
  (define form (syntax->list source))
  (define (invalid)
    (raise-syntax-error 'pre-racket "expected a struct declaration with a name"
                        source))
  (define-values (bindings tail)
    (match form
      [(cons _ (and tail (cons (? identifier?) _))) (values '() tail)]
      [(list* _ parameters rest) (values (normalize-binders parameters) rest)]
      [_ (invalid)]))
  (parse-struct-header source bindings tail))

(define (parse-struct-header source bindings tail)
  (define-values (ctor raw-fields type-name)
    (match tail
      [(list ctor fields) (values ctor fields ctor)]
      [(list ctor fields (app syntax-e '#:type-name) type-name) (values ctor fields type-name)]
      [_ (raise-syntax-error 'pre-racket "expected (struct [parameters] name ([field : type] ...) [#:type-name TypeName])"
                             source)]))
  (define fields (syntax->list raw-fields))
  (unless fields
    (raise-syntax-error 'pre-racket "expected a list of structure fields" raw-fields))
  ;; Struct layout and fields are populated after all headers are registered and
  ;; inline layout dependencies are proven acyclic.
  (declaration (declaration-name ctor)
               (nominal (declaration-name type-name) bindings #f 'struct #f)
               fields source))

;; Check inline layout dependencies across struct fields, Vector, and ⊕ arms,
;; stopping at Box/EBox/Slice (fixed 1-Word handles). Rejects any pure-inline cycle,
;; including direct, mutual, through aliases, through ⊕ arms, and parameterized
;; declaration-level inline recursion (e.g. F(a) → F(Box a)).
(define (check-inline-cycles! struct-decls)
  (define visited (make-hasheq))
  (define (walk-type type visiting source)
    (match type
      [`(Box ,_) (void)]
      [`(EBox ,_) (void)]
      [`(Slice ,_ ,_ ,_ ,_) (void)]
      [`(,(? nominal-struct-head? head) ,args ...)
       (when (memq head visiting)
         (raise-syntax-error 'pre-racket
                             (format "cyclic inline struct layout: ~a" (nominal-name head))
                             source))
       (walk-struct head visiting source)
       (for ([arg (in-list args)])
         (walk-type arg visiting source))]
      [`(List ,parts ...)
       (for ([part (in-list parts)]) (walk-type part visiting source))]
      [`(⊕ ,arms ...)
       (for ([arm (in-list arms)]) (walk-type arm visiting source))]
      [_ (void)]))
  (define (walk-struct head visiting source)
    (unless (hash-has-key? visited head)
      (define next-visiting (cons head visiting))
      (for ([field-type (in-list (nominal-fields head))])
        (walk-type field-type next-visiting source))
      (hash-set! visited head #t)))
  (for ([decl (in-list struct-decls)])
    (walk-struct (declaration-head decl) '() (declaration-source decl))))

;; When requested, record the owning declaration for user-defined names.
;; Built-in operations do not have a source declaration.
(define (parse-nominals forms [aliases (hasheq)] #:tier [tier (current-pre-racket-tier)]
                        #:sources [sources #f])
  (parameterize ([current-pre-racket-tier tier])
  ;; Pass 1: Register all nominal struct headers before expanding any fields.
  (define declarations
    (for/list ([form (in-list forms)] #:when (nominal-declaration? form))
      (parse-header form)))
  (define nominals
    (for/fold ([types (hasheq)]) ([decl (in-list declarations)])
      (define head (declaration-head decl))
      (define name (nominal-name head))
      (when (hash-has-key? types name)
        (raise-syntax-error 'pre-racket (format "duplicate nominal type: ~a" name) (declaration-source decl)))
      (when sources (hash-set! sources name (declaration-source decl)))
      (hash-set types name head)))

  ;; Pass 2a: Parse and normalize struct fields (0+ single-Value fields)
  ;; with deferred inhabitedness and nominal kind checks until all struct fields are
  ;; populated and proven acyclic.
  (define struct-decls declarations)
  (define struct-parsed-fields (make-hasheq))
  (define struct-field-sources (make-hasheq))
  (for ([decl (in-list struct-decls)])
    (match-define (declaration _ctor head raw-fields source) decl)
    (define bindings (nominal-bindings head))
    (define fields+stx
      (for/list ([field (in-list raw-fields)])
        (match (syntax->list field)
          [(list name (app syntax-e ':) type-stx)
           (define fname (declaration-name name))
           (define ftype (normalize-value-type type-stx bindings nominals aliases #:defer-checks? #t))
           (list fname ftype type-stx)]
          [_ (raise-syntax-error 'pre-racket "expected [field : type]" field)])))
    (define fields (map (λ (entry) (cons (car entry) (cadr entry))) fields+stx))
    (define duplicate (check-duplicates (map car fields)))
    (when duplicate
      (raise-syntax-error 'pre-racket (format "duplicate structure field: ~a" duplicate) source))
    (hash-set! struct-parsed-fields head fields)
    (hash-set! struct-field-sources head fields+stx)
    (set-nominal-fields! head (map cdr fields)))

  ;; Pass 2b: Reject pure-inline cycles across structs, aliases, Vector, and ⊕.
  (check-inline-cycles! struct-decls)

  ;; Pass 2c: Now that all struct fields are populated and acyclic, run deferred
  ;; inhabitedness and nominal kind checks (independent of declaration order), then
  ;; compute static heap layouts (prefix-sum slot offsets; 0-byte ZST layout for 0-slot structs).
  (for ([decl (in-list struct-decls)])
    (define head (declaration-head decl))
    (define bindings (nominal-bindings head))
    (for ([entry (in-list (hash-ref struct-field-sources head))])
      (match-define (list _fname _ftype type-stx) entry)
      (define ftype (normalize-value-type type-stx bindings nominals aliases))
      (when (zero-factor? ftype)
        (raise-syntax-error 'pre-racket
                            (format "struct field cannot have uninhabited type ~s" (type-datum ftype))
                            type-stx))
      (when (contains-view? ftype)
        (raise-syntax-error 'pre-racket
                            (format "struct field cannot contain View type ~s" (type-datum ftype))
                            type-stx)))
    (define type-names (map car bindings))
    (define field-types (nominal-fields head))
    (define total-slots (for/sum ([t (in-list field-types)]) (type-slots t type-names)))
    (define offsets (for/list ([i (in-range total-slots)]) (* 4 i)))
    (set-nominal-layout! head (layout (* 4 total-slots) 4 offsets)))

  ;; Validate define-type aliases now that all struct fields and layouts are known.
  (validate-type-aliases aliases nominals)

  ;; Pass 3: Register built-in Void operations and generated nominal struct operations.
  (define operations (make-hasheq))
  (hash-set! operations 'void
             (nominal-operation `(∀ () (→ () ,void-type)) 'pack (layout 0 4 '()) #f #f 'void #f))
  (hash-set! operations 'void->values
             (nominal-operation `(∀ () (→ (,void-type) (Values))) 'unpack (layout 0 4 '()) #f #f 'void #f))
  (for ([decl (in-list declarations)])
    (match-define (declaration ctor head _members source) decl)
    (define bindings (nominal-bindings head))
    (define storage (nominal-layout head))
    (define object (cons head (map car bindings)))
    (define box `(Box ,object))
    (define ebox `(EBox ,object))
    (define (register! name action inputs outputs #:offset [offset #f]
                       #:bindings [parameters bindings]
                       #:field-index [field-index #f] #:variant-name [variant-name #f]
                       #:field-slots [field-slots #f])
      (when (or (reserved-name? name) (hash-has-key? operations name)
                (hash-has-key? aliases name)
                (and (hash-has-key? nominals name)
                     (not (and (eq? name ctor) (eq? (hash-ref nominals name) head)))))
        (raise-syntax-error 'pre-racket (format "conflicting nominal operation name: ~a" name) source))
      (define out-ch (match outputs [(list single) single] [_ `(Values ,@outputs)]))
      (define scheme `(∀ ,parameters (→ ,inputs ,out-ch)))
      (hash-set! operations name
                 (nominal-operation scheme action storage offset field-index variant-name field-slots))
      (when sources (hash-set! sources name source)))
    (register-structure! decl (hash-ref struct-parsed-fields head)
                         object box ebox register!))
  (values nominals operations)))

(define (suffix-name name suffix)
  (string->symbol (format "~a-~a" name suffix)))

(define (register-structure! decl fields object box ebox register!)
  (match-define (declaration ctor head _raw-fields _source) decl)
  (define bindings (nominal-bindings head))
  (define type-names (map car bindings))
  (define field-types (map cdr fields))
  (define (operation-name suffix) (suffix-name ctor suffix))
  ;; Stack constructor and unpack: bare <ctor> constructs S, <ctor>->values unpacks S.
  (register! ctor 'pack field-types (list object) #:variant-name ctor)
  (register! (string->symbol (format "~a->values" ctor)) 'unpack (list object) field-types #:variant-name ctor)
  ;; Explicit heap operations on Box S / EBox S (registered in all tiers for consistent
  ;; collision rules; call-site availability in pre-racket/kernel is gated in expand.rkt/check.rkt).
  (register! (operation-name "put") 'put (cons ebox field-types) (list box) #:variant-name ctor)
  (register! (operation-name "take") 'take (list box) (cons ebox field-types))
  (register! (operation-name "put!") 'put! (cons ebox field-types) (list void-type) #:variant-name ctor)
  (register! (operation-name "take!") 'take! (list box)
             (if (null? field-types) (list void-type) field-types))
  ;; Field-level operations using prefix-sum byte offsets and slot counts.
  (define field-offset-groups (struct-field-slot-offsets field-types type-names))
  (for ([field (in-list fields)] [offsets (in-list field-offset-groups)] [idx (in-naturals)])
    (define field-name (car field))
    (define type (cdr field))
    (define fslots (length offsets))
    (define start-offset (if (null? offsets) 0 (car offsets)))
    (register! (operation-name (format "~a-ref" field-name)) 'ref
               (list `(View ,box)) (list (view-project type bindings))
               #:offset start-offset #:field-index idx #:field-slots fslots)
    (register! (operation-name (format "swap-~a" field-name)) 'swap (list box type) (list box type)
               #:offset start-offset #:field-index idx #:field-slots fslots)
    (register! (operation-name (format "swap-~a!" field-name)) 'swap! (list box type) (list type)
               #:offset start-offset #:field-index idx #:field-slots fslots)
    (cond
      [(and (symbol? type) (assq type bindings))
       ;; Type-parameter field: read/set require Copy on that parameter.
       (define parameters
         (for/list ([binding (in-list bindings)])
           (if (eq? (car binding) type) `(,type : Copy) binding)))
       (register! (operation-name field-name) 'read (list box) (list box type)
                  #:offset start-offset #:bindings parameters #:field-index idx #:field-slots fslots)
       (register! (operation-name (format "set-~a" field-name)) 'set (list box type) (list box)
                  #:offset start-offset #:bindings parameters #:field-index idx #:field-slots fslots)
       (register! (string->symbol (format "set-~a-~a!" ctor field-name)) 'set! (list box type) (list void-type)
                  #:offset start-offset #:bindings parameters #:field-index idx #:field-slots fslots)]
      [(copyable-type? (apply-kind-env type bindings))
       ;; Concrete copyable field (e.g. i32, Nil, Point, Bool, Copy Vector): allow read/set.
       (register! (operation-name field-name) 'read (list box) (list box type)
                  #:offset start-offset #:field-index idx #:field-slots fslots)
       (register! (operation-name (format "set-~a" field-name)) 'set (list box type) (list box)
                  #:offset start-offset #:field-index idx #:field-slots fslots)
       (register! (string->symbol (format "set-~a-~a!" ctor field-name)) 'set! (list box type) (list void-type)
                  #:offset start-offset #:field-index idx #:field-slots fslots)]))
  (void))
