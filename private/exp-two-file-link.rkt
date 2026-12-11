#lang racket/base

;; Isolated, experimental vertical prototype for whole-program linking of two
;; relative PreRacket source files (entry -> one library) into a single
;; self-contained Wasm module with zero runtime imports.
;;
;; Scope (experimental, NOT a public require/provide API or ABI):
;; - Two relative PreRacket files only (no transitive graphs, no cycles).
;; - Exported library functions are restricted to monomorphic i32 signatures.
;; - Phase-0 paths are validated as PreRacket source headers before reading and
;;   are NEVER loaded, compiled, or evaluated as host Racket modules.
;; - Host Racket code executes only through existing (require (for-syntax ...)).
;; - Binding identity is preserved via fresh uninterned (non-source-representable)
;;   per-module internal symbols with deterministic Wasm names; library visibility
;;   is enforced via explicit (provide ...), and Wasm exports are restricted
;;   strictly to the entry module's own exports.

(require racket/list
         racket/match
         racket/path
         racket/port
         racket/runtime-path
         racket/set
         racket/string
         syntax/parse
         syntax/strip-context
         (only-in syntax/parse)
         "ast.rkt"
         "check.rkt"
         (only-in "check/primitives.rkt" primitive-types)
         "lower.rkt"
         "structs.rkt"
         "types.rkt"
         "wasm-ir.rkt"
         "wasm-opt.rkt"
         "wat.rkt"
         (only-in "language.rkt")
         (only-in (submod "language.rkt" expand-lang))
         (only-in (submod "language.rkt" expand-kernel-lang))
         (only-in (submod "language.rkt" expand-base-lang))
         (only-in (submod "language.rkt" expand-with-imports-lang))
         (only-in (submod "language.rkt" expand-kernel-with-imports-lang))
         (only-in (submod "language.rkt" expand-base-with-imports-lang))
         (only-in "../kernel.rkt")
         (only-in "../base.rkt"))

(provide (struct-out imported-binding)
         compile-exp-two-file-checked
         compile-exp-two-file-wasm
         compile-exp-two-file-wat)

;; Explicit internal record for a resolved, checked phase-0 imported binding,
;; retaining its local name, fresh uninterned internal identity, checked type
;; scheme, source file path, provide site, and definition source for linking.
(struct imported-binding (local-name internal-id scheme source-path provide-stx def-source)
  #:transparent)

(define-runtime-path language-path "language.rkt")
(define-runtime-path kernel-path "../kernel.rkt")
(define-runtime-path base-path "../base.rkt")
(define-runtime-path wasm-ir-path "wasm-ir.rkt")
(define-runtime-path wasm-opt-path "wasm-opt.rkt")

(define base-namespace (current-namespace))

(define expand-namespace
  (let ([ns (make-base-empty-namespace)])
    (namespace-attach-module base-namespace 'racket/base ns)
    (namespace-attach-module base-namespace 'syntax/parse ns)
    (namespace-attach-module base-namespace wasm-ir-path ns)
    (namespace-attach-module base-namespace wasm-opt-path ns)
    (namespace-attach-module base-namespace language-path ns)
    (namespace-attach-module base-namespace `(submod ,language-path expand-lang) ns)
    (namespace-attach-module base-namespace `(submod ,language-path expand-kernel-lang) ns)
    (namespace-attach-module base-namespace `(submod ,language-path expand-base-lang) ns)
    (namespace-attach-module base-namespace `(submod ,language-path expand-with-imports-lang) ns)
    (namespace-attach-module base-namespace `(submod ,language-path expand-kernel-with-imports-lang) ns)
    (namespace-attach-module base-namespace `(submod ,language-path expand-base-with-imports-lang) ns)
    (namespace-attach-module base-namespace kernel-path ns)
    (namespace-attach-module base-namespace base-path ns)
    ns))

(define (tier-expand-lang tier #:with-imports? [with-imports? #f])
  (case tier
    [(kernel)
     `(submod (file ,(path->string language-path))
              ,(if with-imports? 'expand-kernel-with-imports-lang 'expand-kernel-lang))]
    [(base)
     `(submod (file ,(path->string language-path))
              ,(if with-imports? 'expand-base-with-imports-lang 'expand-base-lang))]
    [(main)
     `(submod (file ,(path->string language-path))
              ,(if with-imports? 'expand-with-imports-lang 'expand-lang))]
    [else (raise-argument-error 'compile-exp-two-file "(or/c 'kernel 'base 'main)" tier)]))

;; Read a PreRacket source file safely as plain syntax WITHOUT invoking Racket's
;; module loader, reader extensions, or any host Racket phase-0/phase-1 code.
(define (read-pre-racket-source-file path [err-stx #f])
  (unless (file-exists? path)
    (raise-syntax-error 'pre-racket-exp-link
                        (format "PreRacket source file not found: ~a" path)
                        err-stx))
  (call-with-input-file path
    (λ (in)
      (port-count-lines! in)
      (define raw-first (read-line in 'any))
      (define first-line (if (eof-object? raw-first) "" (string-trim raw-first)))
      (define tier
        (cond
          [(equal? first-line "#lang pre-racket/base") 'base]
          [(equal? first-line "#lang pre-racket") 'main]
          [(equal? first-line "#lang pre-racket/kernel") 'kernel]
          [else
           (raise-syntax-error
            'pre-racket-exp-link
            (format (string-append
                     "phase-0 import target must be a PreRacket module "
                     "(#lang pre-racket, #lang pre-racket/base, or #lang pre-racket/kernel); "
                     "refusing to load host module (~a). "
                     "If this is a compile-time Racket helper, import it with (require (for-syntax ...))")
                    first-line)
            err-stx)]))
      (define forms
        (parameterize ([read-accept-reader #f])
          (port->list (λ (p) (read-syntax path p)) in)))
      (values tier forms))))

(define (expand-pre-racket-forms forms tier source-dir #:imported-names [imported-names '()])
  ;; Pass visible imported function names explicitly into `expand-module` via
  ;; the private `expand-*-with-imports-lang` seam (no synthetic `define` stubs
  ;; and no positional `drop`), so local/named-let α-renaming never captures them.
  (parameterize ([current-namespace expand-namespace]
                 [current-load-relative-directory source-dir])
    (define mod-name (gensym 'pre-racket-exp-mod))
    (define stripped (map strip-context forms))
    (define body-stx
      (if (null? imported-names)
          stripped
          (cons (datum->syntax #f imported-names) stripped)))
    (define lang (tier-expand-lang tier #:with-imports? (not (null? imported-names))))
    (eval (datum->syntax #f (list* #'module mod-name lang body-stx)))
    (dynamic-require `',mod-name 'expanded-forms)))

;; Separate experimental phase-0 (require "rel.rkt") and (provide id ...)
;; directives from standard PreRacket body forms (including (require (for-syntax ...))).
(define (partition-module-forms forms tier role)
  (define phase0-reqs '())
  (define provided-ids '())
  (define seen-provided '())
  (define body-forms '())
  (for ([form (in-list forms)])
    (syntax-parse form
      #:datum-literals (require for-syntax provide)
      [(require clause ...)
       (when (eq? tier 'kernel)
         (raise-syntax-error 'pre-racket-exp-link
                             "require is not available in pre-racket/kernel"
                             form))
       (define clauses (syntax->list #'(clause ...)))
       (when (null? clauses)
         (raise-syntax-error 'pre-racket-exp-link "empty require form" form))
       (define for-syntax-clauses '())
       (for ([c (in-list clauses)])
         (syntax-parse c
           #:datum-literals (for-syntax)
           [(for-syntax . _)
            (set! for-syntax-clauses (cons c for-syntax-clauses))]
           [p:str
            (when (eq? role 'library)
              (raise-syntax-error
               'pre-racket-exp-link
               "transitive phase-0 imports are out of scope in the experimental two-file prototype"
               c))
            (define p-str (syntax-e #'p))
            (when (or (string=? p-str "") (not (relative-path? (string->path p-str))))
              (raise-syntax-error
               'pre-racket-exp-link
               "experimental phase-0 require only accepts a relative file path string"
               c))
            (set! phase0-reqs (cons #'p phase0-reqs))]
           [_
            (raise-syntax-error
             'pre-racket-exp-link
             "experimental require only supports (for-syntax ...) or a relative PreRacket file path string"
             c)]))
       (unless (null? for-syntax-clauses)
         (define req-stx
           (datum->syntax form (cons (car (syntax-e form)) (reverse for-syntax-clauses)) form form))
         (set! body-forms (cons req-stx body-forms)))]
      [(provide id ...)
       (define ids (syntax->list #'(id ...)))
       (when (null? ids)
         (raise-syntax-error 'pre-racket-exp-link "provide requires at least one identifier" form))
       (for ([id (in-list ids)])
         (unless (identifier? id)
           (raise-syntax-error 'pre-racket-exp-link "provide expects bare function identifiers" id))
         (when (ormap (λ (prev) (bound-identifier=? prev id)) seen-provided)
           (raise-syntax-error 'pre-racket-exp-link
                               (format "duplicate provide identifier: ~a" (syntax-e id))
                               id))
         (set! seen-provided (cons id seen-provided))
         (set! provided-ids (cons id provided-ids)))]
      [_
       (set! body-forms (cons form body-forms))]))
  (define reqs (reverse phase0-reqs))
  (when (> (length reqs) 1)
    (raise-syntax-error
     'pre-racket-exp-link
     "experimental two-file prototype supports at most one phase-0 PreRacket import"
     (cadr reqs)))
  (values reqs (reverse provided-ids) (reverse body-forms)))

;; Rewrite top-level function call targets in a parsed expression AST according
;; to `call-map : (hash/c symbol? symbol?)`. Local lexical bindings are represented
;; as `(var binder)` in the AST and are never affected.
(define (rewrite-seq-clause clause call-map)
  (match clause
    [(seq-range start end step src)
     (seq-range (and start (rewrite-expr start call-map))
                (and end (rewrite-expr end call-map))
                (and step (rewrite-expr step call-map))
                src)]
    [(seq-in-vector vec start stop src)
     (seq-in-vector (rewrite-expr vec call-map)
                    (and start (rewrite-expr start call-map))
                    (and stop (rewrite-expr stop call-map))
                    src)]
    [(seq-expr expr src)
     (seq-expr (rewrite-expr expr call-map) src)]))

(define (rewrite-expr expr call-map)
  (match-define (expression form source) expr)
  (define (rw e) (rewrite-expr e call-map))
  (define new-form
    (match form
      [(or `(const ,_) `(bool ,_) `(var ,_)) form]
      [`(if ,t ,y ,n) `(if ,(rw t) ,(rw y) ,(rw n))]
      [`(let-values ,bs ,rb ,rhs ,body) `(let-values ,bs ,rb ,(rw rhs) ,(rw body))]
      [`(variant ,tag ,arg) `(variant ,tag ,(rw arg))]
      [(or `(match ,scrut ,arms) `(match+ ,scrut ,arms))
       `(,(car form) ,(rw scrut)
          ,(for/list ([arm (in-list arms)])
             (match-define (variant-arm tag binders body src) arm)
             (variant-arm tag binders (rw body) src)))]
      [`(apply ,callee ,insts ,args ,last)
       `(apply ,(hash-ref call-map callee callee) ,insts ,(map rw args) ,(rw last))]
      [`(ann ,v ,ty) `(ann ,(rw v) ,ty)]
      [`(view ,frozen ,body) `(view ,frozen ,(rw body))]
      [`(values ,args) `(values ,(map rw args))]
      [`(list ,args) `(list ,(map rw args))]
      [`(list->values ,arg) `(list->values ,(rw arg))]
      [`(list-cons ,x ,xs) `(list-cons ,(rw x) ,(rw xs))]
      [`(list-split-at ,xs ,k) `(list-split-at ,(rw xs) ,k)]
      [`(list-append ,args) `(list-append ,(map rw args))]
      [`(list-append* ,args) `(list-append* ,(map rw args))]
      [`(list-flatten ,x) `(list-flatten ,(rw x))]
      [`(list-cxr ,op ,x) `(list-cxr ,op ,(rw x))]
      [`(inst-call ,callee ,insts ,args)
       `(inst-call ,(hash-ref call-map callee callee) ,insts ,(map rw args))]
      [`(named-let ,lb ,nats ,pbs ,ptys ,inits ,rty ,body)
       `(named-let ,lb ,nats ,pbs ,ptys ,(map rw inits) ,rty ,(rw body))]
      [`(set! ,b ,rhs) `(set! ,b ,(rw rhs))]
      [`(bang-op ,op ,b ,args) `(bang-op ,op ,b ,(map rw args))]
      [`(for-vector ,len ,seqs ,body)
       `(for-vector ,(and len (rw len))
                    ,(for/list ([sc (in-list seqs)])
                       (cons (car sc) (rewrite-seq-clause (cdr sc) call-map)))
                    ,(rw body))]
      [`(for-fold ,dir ,accs ,len ,seqs ,body)
       `(for-fold ,dir
                  ,(for/list ([ac (in-list accs)])
                     (cons (car ac) (rw (cdr ac))))
                  ,(and len (rw len))
                  ,(for/list ([sc (in-list seqs)])
                     (cons (car sc) (rewrite-seq-clause (cdr sc) call-map)))
                  ,(rw body))]
      [`(loop-call ,lb ,args) `(loop-call ,lb ,(map rw args))]
      [`(call ,callee ,args)
       `(call ,(hash-ref call-map callee callee) ,(map rw args))]))
  (expression new-form source))

(define (rewrite-definition def new-name call-map)
  (match-define (definition _name params rest-param scheme body source) def)
  (definition new-name params rest-param scheme (rewrite-expr body call-map) source))

;; Allocate a non-source-representable (uninterned) symbol whose print-name is
;; deterministic for Wasm `$func-id` lowering and disjoint from interned names
;; in `used-syms` so no unresolved source call (e.g. `(lib__0__secret ...)`) can
;; match a merged library binding after linking.
(define (fresh-internal-symbol orig-sym idx used-syms)
  (let loop ([n idx])
    (define spelling (format "lib__~a__~a" n orig-sym))
    (define interned-key (string->symbol spelling))
    (if (set-member? used-syms interned-key)
        (loop (add1 n))
        (begin
          (set-add! used-syms interned-key)
          (string->uninterned-symbol spelling)))))

;; Compile an entry PreRacket file (with at most one relative PreRacket phase-0
;; library import) into a merged checked-module plus the set of entry-owned
;; export names (strings) eligible for Wasm export.
(define (compile-exp-two-file-checked entry-path-in)
  (define entry-path (simplify-path (path->complete-path entry-path-in)))
  (define entry-dir (or (path-only entry-path) (current-directory)))
  (define-values (entry-tier entry-raw-forms) (read-pre-racket-source-file entry-path))
  (define-values (phase0-reqs entry-provided-ids entry-body-forms)
    (partition-module-forms entry-raw-forms entry-tier 'entry))

  (define (prepare-entry imported-names)
    (define entry-expanded
      (expand-pre-racket-forms entry-body-forms entry-tier entry-dir
                               #:imported-names imported-names))
    (for ([f (in-list entry-expanded)] #:when (nominal-declaration? f))
      (raise-syntax-error
       'pre-racket-exp-link
       "entry nominal/struct declarations are out of scope in the experimental monomorphic i32 prototype"
       f))
    (define entry-prog
      (parse-module entry-expanded #:tier entry-tier #:imported-names imported-names))
    (define entry-defs (program-definitions entry-prog))
    (define entry-def-table
      (for/hasheq ([d (in-list entry-defs)])
        (values (definition-name d) d)))
    ;; Validate optional (provide ...) on entry module: only entry-owned definitions.
    (for ([id (in-list entry-provided-ids)])
      (define sym (syntax-e id))
      (unless (hash-has-key? entry-def-table sym)
        (raise-syntax-error 'pre-racket-exp-link
                            (format "entry provide refers to undefined local function: ~a" sym)
                            id)))
    (define entry-export-name-set
      (if (null? entry-provided-ids)
          (for/set ([d (in-list entry-defs)]
                    #:when (scalar-export-scheme? (definition-scheme d)))
            (symbol->string (definition-name d)))
          (for/set ([id (in-list entry-provided-ids)])
            (define sym (syntax-e id))
            (define def (hash-ref entry-def-table sym))
            (unless (scalar-export-scheme? (definition-scheme def))
              (raise-syntax-error
               'pre-racket-exp-link
               (format "entry exported function ~a must have a monomorphic i32 signature" sym)
               id))
            (symbol->string sym))))
    (values entry-prog entry-defs entry-export-name-set))

  (cond
    [(null? phase0-reqs)
     (define-values (entry-prog _entry-defs entry-export-name-set) (prepare-entry '()))
     (values (check-module entry-prog #:tier entry-tier) entry-export-name-set)]
    [else
     (define req-stx (car phase0-reqs))
     (define lib-path (simplify-path (build-path entry-dir (syntax-e req-stx))))
     (when (equal? lib-path entry-path)
       (raise-syntax-error 'pre-racket-exp-link
                           "self-import cycle is out of scope in the experimental two-file prototype"
                           req-stx))
     (define lib-dir (or (path-only lib-path) entry-dir))
     (define-values (lib-tier lib-raw-forms) (read-pre-racket-source-file lib-path req-stx))
     (define-values (_lib-reqs lib-provided-ids lib-body-forms)
       (partition-module-forms lib-raw-forms lib-tier 'library))

     ;; Expand, parse, and type-check the library module independently first so
     ;; its visible exports participate in entry α-renaming.
     (define lib-expanded (expand-pre-racket-forms lib-body-forms lib-tier lib-dir))
     (define lib-prog (parse-module lib-expanded #:tier lib-tier))
     (for ([f (in-list lib-expanded)] #:when (nominal-declaration? f))
       (raise-syntax-error
        'pre-racket-exp-link
        "library nominal/struct declarations are out of scope in the experimental monomorphic i32 prototype"
        f))
     (check-module lib-prog #:tier lib-tier)

     (define lib-defs (program-definitions lib-prog))
     (define lib-def-table
       (for/hasheq ([d (in-list lib-defs)])
         (values (definition-name d) d)))

     ;; Validate library visibility: every provided identifier must exist in lib
     ;; and have a monomorphic i32 signature. Record provide syntax alongside the
     ;; checked library definition.
     (define lib-provided-records (make-hasheq))
     (for ([id (in-list lib-provided-ids)])
       (define sym (syntax-e id))
       (define def
         (hash-ref lib-def-table sym
                   (λ ()
                     (raise-syntax-error
                      'pre-racket-exp-link
                      (format "library provide refers to undefined function: ~a" sym)
                      id))))
       (unless (scalar-export-scheme? (definition-scheme def))
         (raise-syntax-error
          'pre-racket-exp-link
          (format "experimental two-file prototype only allows monomorphic i32 exports from library: ~a"
                  sym)
          id))
       (hash-set! lib-provided-records sym (cons id def)))

     (define imported-names (sort (hash-keys lib-provided-records) symbol<?))
     (define-values (entry-prog entry-defs entry-export-name-set)
       (prepare-entry imported-names))

     ;; Collision check: entry module cannot define a top-level function with the
     ;; same name as an imported library export.
     (for ([def (in-list entry-defs)])
       (define sym (definition-name def))
       (when (hash-has-key? lib-provided-records sym)
         (raise-syntax-error
          'pre-racket-exp-link
          (format "imported function ~a conflicts with local definition in entry module" sym)
          (definition-source def))))

     ;; Allocate fresh internal symbols for every library definition (exported and
     ;; unexported) so library internals can never collide with entry definitions.
     (define used-syms (mutable-seteq))
     (for ([d (in-list entry-defs)]) (set-add! used-syms (definition-name d)))
     (for ([d (in-list lib-defs)]) (set-add! used-syms (definition-name d)))
     (for ([k (in-hash-keys primitive-types)]) (set-add! used-syms k))

     (define lib-internal-map
       (for/hasheq ([d (in-list lib-defs)] [idx (in-naturals)])
         (define orig (definition-name d))
         (values orig (fresh-internal-symbol orig idx used-syms))))

     ;; Build explicit internal imported binding table: local-name -> imported-binding,
     ;; preserving source path, uninterned internal identity, and checked type scheme.
     (define imported-bindings
       (for/hasheq ([sym (in-list imported-names)])
         (define rec (hash-ref lib-provided-records sym))
         (define prov-stx (car rec))
         (define def (cdr rec))
         (values sym
                 (imported-binding sym
                                   (hash-ref lib-internal-map sym)
                                   (definition-scheme def)
                                   lib-path
                                   prov-stx
                                   (definition-source def)))))

     ;; Check entry module independently against the explicit imported binding
     ;; schemes BEFORE rewriting calls to internal identities and merging.
     (define imported-schemes
       (for/hasheq ([(sym b) (in-hash imported-bindings)])
         (values sym (imported-binding-scheme b))))
     (check-module entry-prog #:tier entry-tier #:imported-schemes imported-schemes)

     ;; Entry module sees ONLY explicitly provided library functions.
     (define entry-import-map
       (for/hasheq ([(sym b) (in-hash imported-bindings)])
         (values sym (imported-binding-internal-id b))))

     (define renamed-lib-defs
       (for/list ([d (in-list lib-defs)])
         (define orig (definition-name d))
         (rewrite-definition d (hash-ref lib-internal-map orig) lib-internal-map)))

     (define rewritten-entry-defs
       (for/list ([d (in-list entry-defs)])
         (rewrite-definition d (definition-name d) entry-import-map)))

     (define merged-prog
       (program (append renamed-lib-defs rewritten-entry-defs)
                (program-operations entry-prog)))
     (define merged-checked (check-module merged-prog #:tier entry-tier))
     (values merged-checked entry-export-name-set)]))

(define (compile-exp-two-file-wasm entry-path #:opt? [opt? (current-wasm-opt?)])
  (define-values (checked allowed-exports) (compile-exp-two-file-checked entry-path))
  (define raw-wasm (lower-to-wasm checked #:opt? #f))
  (match-define (wasm-module memory globals functions exports) raw-wasm)
  (define filtered-exports
    (for/list ([e (in-list exports)]
               #:when (set-member? allowed-exports (wasm-export-name e)))
      e))
  (define final-wasm (wasm-module memory globals functions filtered-exports))
  (if opt? (optimize-wasm-module final-wasm) final-wasm))

(define (compile-exp-two-file-wat entry-path #:opt? [opt? (current-wasm-opt?)])
  (wasm-module->wat (compile-exp-two-file-wasm entry-path #:opt? opt?)))
