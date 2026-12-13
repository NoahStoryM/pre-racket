#lang racket/base

;; Shared internal linking core for PreRacket's public entry points
;; (#lang pre-racket* and main.rkt compiler API).
;;
;; Scope:
;; - One entry module -> direct, independent relative PreRacket libraries.
;; - Entry-local structs stay private; libraries have no nominal declarations.
;; - Library exports: monomorphic i32 or the exact unary Box i32 witness.
;; - Phase-0 paths are validated as PreRacket source headers before reading and
;;   are NEVER loaded, compiled, or evaluated as host Racket modules.
;; - Binding identity is preserved via fresh uninterned (non-source-representable)
;;   per-module internal symbols with deterministic Wasm names.

(require compiler/cm-accomplice
         racket/list
         racket/match
         racket/path
         racket/port
         racket/set
         racket/string
         syntax/parse
         "ast.rkt"
         "check.rkt"
         (only-in "check/primitives.rkt" primitive-types)
         "lower.rkt"
         "structs.rkt"
         "types.rkt"
         "wasm-ir.rkt"
         "wasm-opt.rkt")

(provide (struct-out imported-binding)
         source-path-from-syntax
         source-dir-from-syntax
         read-pre-racket-source-file
         parse-phase0-require
         collect-provided-ids
         partition-module-forms
         rewrite-expr
         rewrite-definition
         fresh-internal-symbol
         validate-entry-exports
         prepare-library-imports
         call-with-source-module-loads
         link-expanded-entry-with-libraries
         lower-linked-wasm)

;; An isolated expansion namespace cannot rely on the outer compilation
;; manager to validate a helper's bytecode against its transitive inputs.
;; Prefer available source while preserving fallback for modules distributed
;; without source. Observe loads, not artificial dependency imports.
(define (call-with-source-module-loads thunk [observe void])
  (define original-loader (current-load/use-compiled))
  (define original-load (current-load))
  (define original-modes (use-compiled-file-paths))
  (define (source-aware-load path name)
    (define source? (and (path? path) name (file-exists? path)))
    (parameterize ([use-compiled-file-paths (if source? '() original-modes)])
      (original-loader path name)))
  (define (observe-loaded-file path name)
    ;; The resolver names the source even when only bytecode exists. At
    ;; this lower hook, Racket supplies the actual source or .zo it chose.
    (when (and (path? path) name (file-exists? path))
      (observe (simplify-path (path->complete-path path))))
    (original-load path name))
  (parameterize ([current-load/use-compiled source-aware-load]
                 [current-load observe-loaded-file])
    (thunk)))

;; Explicit internal record for a resolved, checked phase-0 imported binding,
;; retaining its local name, fresh uninterned internal identity, checked type
;; scheme, source file path, provide site, and definition source for linking.
(struct imported-binding (local-name internal-id scheme source-path provide-stx def-source)
  #:transparent)

(define (syntax-source->path src)
  (cond
    [(path? src) (simplify-path (path->complete-path src))]
    [(and (string? src) (not (string=? src "")) (file-exists? src))
     (simplify-path (path->complete-path (string->path src)))]
    [else #f]))

(define (source-path-from-syntax stx-or-list)
  (cond
    [(list? stx-or-list)
     (for/or ([s (in-list stx-or-list)])
       (source-path-from-syntax s))]
    [(syntax? stx-or-list)
     (or (syntax-source->path (syntax-source stx-or-list))
         (let ([d (syntax-e stx-or-list)])
           (and (pair? d) (source-path-from-syntax (car d)))))]
    [else #f]))

(define (source-dir-from-syntax stx-or-list)
  (define p (source-path-from-syntax stx-or-list))
  (and p (path-only p)))

;; Read a PreRacket source file safely as plain syntax WITHOUT invoking Racket's
;; module loader, reader extensions, or any host Racket phase-0/phase-1 code.
(define (read-pre-racket-source-file path [err-stx #f] #:who [who 'pre-racket])
  (unless (file-exists? path)
    (raise-syntax-error who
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
            who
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

;; Share individual checks, not the scan order. #lang checks requires and
;; macros before provides; the API and libraries partition in source order.
;; Each caller first handles its own phase-1 clauses.
(define (parse-phase0-require clause role #:who [who 'pre-racket])
  (define path (syntax-e clause))
  (unless (string? path)
    (raise-syntax-error
     who
     "require in PreRacket only supports phase-1 compile-time imports via (require (for-syntax module-path ...+)) or a relative PreRacket file path string"
     clause))
  (when (eq? role 'library)
    (raise-syntax-error
     who
     "transitive phase-0 imports are out of scope in direct library imports"
     clause))
  (when (or (string=? path "") (not (relative-path? (string->path path))))
    (raise-syntax-error who "phase-0 require only accepts a relative file path string" clause))
  clause)

;; Accumulate in reverse order across provide forms, retaining syntax scopes.
(define (collect-provided-ids form ids previous #:who [who 'pre-racket])
  (when (null? ids)
    (raise-syntax-error who "provide requires at least one identifier" form))
  (for/fold ([seen previous]) ([id (in-list ids)])
    (unless (identifier? id)
      (raise-syntax-error who "provide expects bare function identifiers" id))
    (when (ormap (λ (prev) (bound-identifier=? prev id)) seen)
      (raise-syntax-error who (format "duplicate provide identifier: ~a" (syntax-e id)) id))
    (cons id seen)))

;; Separate phase-0 (require "rel.rkt") and (provide id ...) directives from
;; standard PreRacket body forms (including (require (for-syntax ...))).
(define (partition-module-forms forms tier role #:who [who 'pre-racket])
  (define phase0-reqs '())
  (define provided-ids '())
  (define body-forms '())
  (for ([form (in-list forms)])
    (syntax-parse form
      #:datum-literals (require for-syntax provide)
      [(require clause ...)
       (when (eq? tier 'kernel)
         (raise-syntax-error who
                             "require is not available in pre-racket/kernel; use #lang pre-racket/base or #lang pre-racket"
                             form))
       (define clauses (syntax->list #'(clause ...)))
       (when (null? clauses)
         (raise-syntax-error who "empty require form" form))
       (define for-syntax-clauses '())
       (for ([c (in-list clauses)])
         (syntax-parse c
           #:datum-literals (for-syntax)
           [(for-syntax . _)
            (set! for-syntax-clauses (cons c for-syntax-clauses))]
           [_
            (set! phase0-reqs (cons (parse-phase0-require c role #:who who) phase0-reqs))]))
       (unless (null? for-syntax-clauses)
         (define req-stx
           (datum->syntax form (cons (car (syntax-e form)) (reverse for-syntax-clauses)) form form))
         (set! body-forms (cons req-stx body-forms)))]
      [(provide id ...)
       (define ids (syntax->list #'(id ...)))
       (set! provided-ids (collect-provided-ids form ids provided-ids #:who who))]
      [_
       (set! body-forms (cons form body-forms))]))
  (values (reverse phase0-reqs) (reverse provided-ids) (reverse body-forms)))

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

;; Validate optional (provide ...) on entry module and return the set of
;; entry-owned Wasm export names (strings). Library provides never become
;; entry Wasm exports.
(define (validate-entry-exports entry-defs entry-provided-ids #:who [who 'pre-racket])
  (define entry-def-table
    (for/hasheq ([d (in-list entry-defs)])
      (values (definition-name d) d)))
  (for ([id (in-list entry-provided-ids)])
    (define sym (syntax-e id))
    (unless (hash-has-key? entry-def-table sym)
      (raise-syntax-error who
                          (format "entry provide refers to undefined local function: ~a" sym)
                          id)))
  (if (null? entry-provided-ids)
      (for/set ([d (in-list entry-defs)]
                #:when (scalar-export-scheme? (definition-scheme d)))
        (symbol->string (definition-name d)))
      (for/set ([id (in-list entry-provided-ids)])
        (define sym (syntax-e id))
        (define def (hash-ref entry-def-table sym))
        (unless (scalar-export-scheme? (definition-scheme def))
          (raise-syntax-error
           who
           (format "entry exported function ~a must have a monomorphic i32 signature" sym)
           id))
        (symbol->string sym))))

(define (box-i32-unary-def? def)
  (define-values (type-bindings arrow) (scheme-parts (definition-scheme def)))
  (define-values (inputs outputs) (signature-parts arrow))
  (and (null? type-bindings)
       (not (definition-rest-param def))
       (equal? inputs '((Box i32)))
       (equal? outputs '((Box i32)))))

(define (library-export-def? def)
  (or (scalar-export-scheme? (definition-scheme def))
      (box-i32-unary-def? def)))

;; Keep definitions grouped by owner until each library has its own call map.
(struct checked-library (path defs provided) #:transparent)

;; Only explicit for-syntax helpers run on the host. Each library is checked
;; in isolation, without access to either the entry or any sibling.
(define (check-library lib-path req-stx entry-dir expand-forms-fn who)
  (define lib-dir (or (path-only lib-path) entry-dir))
  (define-values (lib-tier lib-raw-forms) (read-pre-racket-source-file lib-path req-stx #:who who))
  (register-external-file lib-path)
  (define-values (_lib-reqs lib-provided-ids lib-body-forms)
    (partition-module-forms lib-raw-forms lib-tier 'library #:who who))

  (define lib-expanded (expand-forms-fn lib-body-forms lib-tier lib-dir))
  (for ([f (in-list lib-expanded)] #:when (nominal-declaration? f))
    (raise-syntax-error
     who
     "library nominal/struct declarations are out of scope in direct library imports"
     f))
  (define lib-prog (parse-module lib-expanded #:tier lib-tier))
  (check-module lib-prog #:tier lib-tier)

  (define lib-defs (program-definitions lib-prog))
  (define lib-def-table
    (for/hasheq ([d (in-list lib-defs)])
      (values (definition-name d) d)))

  (define lib-provided-records (make-hasheq))
  (for ([id (in-list lib-provided-ids)])
    (define sym (syntax-e id))
    (define def
      (hash-ref lib-def-table sym
                (λ ()
                  (raise-syntax-error
                   who
                   (format "library provide refers to undefined function: ~a" sym)
                   id))))
    (unless (library-export-def? def)
      (raise-syntax-error
       who
       (format "linking only allows monomorphic i32 exports from library (or exact (-> (Box i32) (Box i32))): ~a" sym)
       id))
    (hash-set! lib-provided-records sym (cons id def)))

  (checked-library lib-path lib-defs lib-provided-records))

(define (prepare-library-imports reqs entry-path entry-dir expand-forms-fn #:who [who 'pre-racket])
  ;; Validate path identities before expanding any library or its helpers.
  (define seen (make-hash))
  (define paths
    (for/list ([req (in-list reqs)])
      (define path (simplify-path (path->complete-path (build-path entry-dir (syntax-e req)))))
      (when (equal? path entry-path)
        (raise-syntax-error who "self-import cycle is out of scope in direct library imports" req))
      (when (hash-has-key? seen path)
        (raise-syntax-error who (format "duplicate phase-0 import: ~a" path) req))
      (hash-set! seen path #t)
      path))
  (define owners (make-hasheq))
  (define libraries
    (for/list ([req (in-list reqs)] [path (in-list paths)])
      (define lib (check-library path req entry-dir expand-forms-fn who))
      (for ([name (in-list (sort (hash-keys (checked-library-provided lib)) symbol<?))])
        (define prev (hash-ref owners name #f))
        (when prev
          (raise-syntax-error
           who (format "duplicate imported function ~a provided by ~s and ~s"
                       name (syntax-e prev) (syntax-e req))
           req))
        (hash-set! owners name req))
      lib))
  (values libraries (sort (hash-keys owners) symbol<?)))

;; Parse and validate the expanded linked entry, independently check it against
;; explicit imported schemes, then link and check the merged whole program.
(define (link-expanded-entry-with-libraries entry-expanded entry-tier entry-provided-ids
                                            libraries imported-names #:who [who 'pre-racket])
  (define entry-prog
    (parse-module entry-expanded #:tier entry-tier #:imported-names imported-names))
  (define entry-defs (program-definitions entry-prog))
  (define entry-export-name-set
    (validate-entry-exports entry-defs entry-provided-ids #:who who))

  (for ([def (in-list entry-defs)])
    (define sym (definition-name def))
    (when (memq sym imported-names)
      (raise-syntax-error
       who
       (format "imported function ~a conflicts with local definition in entry module" sym)
       (definition-source def))))

  (define used-syms (mutable-seteq))
  (for ([d (in-list entry-defs)]) (set-add! used-syms (definition-name d)))
  (for* ([lib (in-list libraries)] [d (in-list (checked-library-defs lib))])
    (set-add! used-syms (definition-name d)))
  (for ([k (in-hash-keys primitive-types)]) (set-add! used-syms k))

  ;; Share only the Wasm spelling guard. Never merge the source-name maps:
  ;; even a private helper spelling a sibling's public name stays local.
  (define imported-bindings (make-hasheq))
  (define (rename-library lib)
    (match-define (checked-library path defs provided) lib)
    (define internals
      (for/hasheq ([d (in-list defs)] [idx (in-naturals)])
        (define orig (definition-name d))
        (values orig (fresh-internal-symbol orig idx used-syms))))
    (for ([(sym rec) (in-hash provided)])
      (define def (cdr rec))
      (hash-set! imported-bindings sym
                 (imported-binding sym (hash-ref internals sym) (definition-scheme def)
                                   path (car rec) (definition-source def))))
    (for/list ([d (in-list defs)])
      (rewrite-definition d (hash-ref internals (definition-name d)) internals)))
  (define renamed-lib-defs (append-map rename-library libraries))

  (define imported-schemes
    (for/hasheq ([(sym b) (in-hash imported-bindings)])
      (values sym (imported-binding-scheme b))))
  (check-module entry-prog #:tier entry-tier #:imported-schemes imported-schemes)

  (define entry-import-map
    (for/hasheq ([(sym b) (in-hash imported-bindings)])
      (values sym (imported-binding-internal-id b))))

  (define rewritten-entry-defs
    (for/list ([d (in-list entry-defs)])
      (rewrite-definition d (definition-name d) entry-import-map)))

  (define merged-prog
    (program (append renamed-lib-defs rewritten-entry-defs)
             (program-operations entry-prog)))
  (define merged-checked (check-module merged-prog #:tier entry-tier))
  (values merged-checked entry-export-name-set))

(define (lower-linked-wasm checked allowed-exports #:opt? [opt? (current-wasm-opt?)])
  (define raw-wasm (lower-to-wasm checked #:opt? #f))
  (match-define (wasm-module memory globals functions exports) raw-wasm)
  (define filtered-exports
    (for/list ([e (in-list exports)]
               #:when (set-member? allowed-exports (wasm-export-name e)))
      e))
  (define final-wasm (wasm-module memory globals functions filtered-exports))
  (if opt? (optimize-wasm-module final-wasm) final-wasm))
