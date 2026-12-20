#lang racket/base

(require racket/match
         racket/port
         pre-racket/private/wasm-ir
         racket/runtime-path
         racket/string
         rackunit
         pre-racket
         "support.rkt")

(define language-path (collection-file-path "language.rkt" "pre-racket" "private"))

;; Expand and compile a #lang pre-racket source string with reader source locations.
(define (compile-pre-racket-source source [source-name 'macro-example])
  (define in (open-input-string source))
  (port-count-lines! in)
  (define first-line (read-line in))
  (unless (equal? (string-trim first-line) "#lang pre-racket")
    (raise-argument-error 'compile-pre-racket-source "#lang pre-racket header" first-line))
  (compile-pre-racket (port->list (λ (p) (read-syntax source-name p)) in)))

(define (compile-pre-racket-source-wasm source [source-name 'macro-example])
  (define in (open-input-string source))
  (port-count-lines! in)
  (define first-line (read-line in))
  (unless (equal? (string-trim first-line) "#lang pre-racket")
    (raise-argument-error 'compile-pre-racket-source-wasm "#lang pre-racket header" first-line))
  (compile-pre-racket-wasm (port->list (λ (p) (read-syntax source-name p)) in)))

(module+ test
  (test-case "Built-in prelude macros handle linear resources and multi-expression bodies"
    (define wat
      (compile-pre-racket-source
       #<<SOURCE
#lang pre-racket
(: box (∀ ([t : Word]) (→ t (Box t))))
(define (box v) (put (ebox) v))

(: unbox (∀ ([t : Word]) (→ (Box t) t)))
(define (unbox b)
  (let*-values ([(eb v) (take b)])
    (debox eb)
    v))

(: multi-body (→ (Box i32) i32))
(define (multi-body b)
  (let-values ([(eb v) (take b)])
    (begin
      (debox eb)
      (i32+ v 1))))

(: prelude-demo (→ i32))
(define (prelude-demo)
  (let* ([a (box 10)]
         [b (let ([c (box 20)]) c)])
    (debox (ann (ebox) (EBox i32)))
    (i32+ (multi-body a) (unbox b))))
SOURCE
       ))
    (check-regexp-match #rx"prelude-demo" wat))

  (test-case "Local value bindings stay separate from core-form and macro-head namespaces"
    (define wat
      (compile-pre-racket-source
       #<<SOURCE
#lang pre-racket
(: core-probe (→ i32))
(define (core-probe) (let ([if #t]) (if if 42 0)))

(: prelude-probe (→ i32))
(define (prelude-probe) (let ([let 41]) (let ([x let]) (i32+ x 1))))
SOURCE
       ))
    (check-regexp-match #rx"core-probe" wat)
    (check-regexp-match #rx"prelude-probe" wat))

  (test-case "User macro named wat does not collide with the module wat export"
    (define wat
      (compile-pre-racket-source
       #<<SOURCE
#lang pre-racket
(define-syntax wat (syntax-rules () [(_) 42]))
(: probe (→ i32))
(define (probe) (wat))
SOURCE
       ))
    (check-regexp-match #rx"probe" wat)
    (check-regexp-match #rx"i32[.]const 42" wat))

  (test-case "Macro hygiene prevents variable capture and separates repeated invocations"
    (define wat
      (compile-pre-racket-source
       #<<SOURCE
#lang pre-racket
(define-syntax with-box
  (syntax-rules ()
    [(_ val body)
     (let ([tmp (put (ebox) val)])
       (let*-values ([(eb v) (take tmp)])
         (debox eb)
         (i32+ v body)))]))

(: box (∀ ([t : Word]) (→ t (Box t))))
(define (box v) (put (ebox) v))

(: unbox (∀ ([t : Word]) (→ (Box t) t)))
(define (unbox b)
  (let*-values ([(eb v) (take b)])
    (debox eb)
    v))

(: hygiene-demo (→ i32))
(define (hygiene-demo)
  (let ([tmp (box 100)])
    (let ([a (with-box 10 (with-box 20 (unbox tmp)))])
      a)))
SOURCE
       ))
    (check-regexp-match #rx"hygiene-demo" wat))

  (test-case "Nested macros, forward references, ellipses, repeated wildcards, and literals work"
    (define wat
      (compile-pre-racket-source
       #<<SOURCE
#lang pre-racket
(define-syntax step
  (syntax-rules ()
    [(_ id rhs) (let ([id rhs]) id)]))

(define-syntax pipeline
  (syntax-rules ()
    [(_ a b extra ...)
     (begin
       extra ...
       (choose keep a b))]))

(define-syntax ignore-two
  (syntax-rules ()
    [(_ _ _ result) result]))

(: combined (→ i32 i32 i32))
(define (combined x y)
  (ignore-two (ignored 1) (ignored 2)
    (step z (pipeline x y (debox (ann (ebox) (EBox i32)))))))

;; Forward-referenced by pipeline above.
(define-syntax choose
  (syntax-rules (keep)
    [(_ keep a b) a]
    [(_ other a b) b]))
SOURCE
       ))
    (check-regexp-match #rx"combined" wat))

  (test-case "Local bindings shadow syntax-rules literals hygienically"
    (define wat
      (compile-pre-racket-source
       #<<SOURCE
#lang pre-racket
(define-syntax pick
  (syntax-rules (yes)
    [(_ yes a b) a]
    [(_ other a b) b]))

;; Here 'yes' is bound as a parameter, so the literal clause must NOT match.
(: shadowed-literal (→ i32 (Box i32) i32))
(define (shadowed-literal yes linear-box)
  (let*-values ([(eb v) (take linear-box)])
    (debox eb)
    (pick yes (values 1 2) (i32+ v yes))))
SOURCE
       ))
    (check-regexp-match #rx"i32[.]add" wat))

  (test-case "A free identifier in a macro template cannot capture a caller binding"
    (check-exn
     (λ (e) (and (exn:fail:syntax? e) (regexp-match? #rx"unbound variable" (exn-message e))))
     (λ ()
       (compile-pre-racket-source
        #<<SOURCE
#lang pre-racket
(define-syntax leak-ref
  (syntax-rules ()
    [(_) x]))

(: bad (→ i32 i32))
(define (bad x) (leak-ref))
SOURCE
        ))))

  (test-case "Errors in macro arguments, improper lists, and templates preserve source locations"
    (define (check-location source expected-line expected-col expected-msg)
      (check-exn
       (λ (e)
         (and (exn:fail:syntax? e)
              (regexp-match? expected-msg (exn-message e))
              (pair? (exn:fail:syntax-exprs e))
              (let ([site (car (exn:fail:syntax-exprs e))])
                (and (eq? (syntax-source site) 'macro-example)
                     (= (syntax-line site) expected-line)
                     (= (syntax-column site) expected-col)))))
       (λ () (compile-pre-racket-source source))))
    ;; Error inside a macro argument: (i32+ x y) at line 5, column 8 (arg y is Box i32 at col 13).
    (check-location
     (string-append "#lang pre-racket\n"
                    "(define-syntax wrap (syntax-rules () [(_ e) (let ([t e]) t)]))\n"
                    "(: bad (→ i32 (Box i32) i32))\n"
                    "(define (bad x y)\n"
                    "  (wrap (i32+ x y)))")
     5 16 #rx"i32[+] argument 2: expected i32, got [(]Box i32[)]")
    ;; Error inside an improper-list macro argument: unknown at line 5, column 16.
    (check-location
     (string-append "#lang pre-racket\n"
                    "(define-syntax unpack (syntax-rules () [(_ (e . tail)) e]))\n"
                    "(: bad (→ i32))\n"
                    "(define (bad)\n"
                    "  (unpack ((i32+ 1 unknown) . ignored)))")
     5 19 #rx"unbound variable")
    ;; Error inside a macro template: leaked EBox introduced by template points to call site (line 5, col 2).
    (check-location
     (string-append "#lang pre-racket\n"
                    "(define-syntax leak-slot (syntax-rules () [(_ v) (let ([eb (ann (ebox) (EBox i32))]) v)]))\n"
                    "(: bad (→ i32 i32))\n"
                    "(define (bad x)\n"
                    "  (leak-slot x))")
     5 2 #rx"unused linear binding: eb"))

  (test-case "Reserved macro names and malformed define-syntax forms are rejected"
    (for ([name (in-list '(if cond not and or void let begin ebox match match-let* match-let*-values define-syntax define-syntax-rule))])
      (check-exn
       (λ (e) (and (exn:fail:syntax? e) (regexp-match? #rx"reserved macro name" (exn-message e))))
       (λ ()
         (compile-datums
          `((define-syntax ,name (syntax-rules () [(_) 0]))
            (: f (→ i32))
            (define (f) 0))))))
    (for ([bad-form (in-list '((define-syntax bad)
                               (define-syntax (bad) 0)
                               (define-syntax 123 (λ (stx) stx))))])
      (check-exn
       (λ (e) (and (exn:fail:syntax? e) (regexp-match? #rx"expected [(]define-syntax" (exn-message e))))
       (λ ()
         (compile-datums
          `(,bad-form
            (: f (→ i32))
            (define (f) 0)))))))
  (test-case "Prelude absurd and hygienic macros wrapping match/values-at work"
    (define wat
      (compile-pre-racket-source
       #<<SOURCE
#lang pre-racket
(define-syntax unwrap-or
  (syntax-rules ()
    [(_ expr fallback)
     (match expr
       [(variant 0 v) v]
       [(variant 1 _) fallback])]))

(: test-macros (→ i32 i32))
(define (test-macros v)
  (let ([s (ann (variant 1 (list)) (⊕ i32 (List)))])
    (unwrap-or s (i32+ v 1))))

(: test-absurd (→ (⊕ 0 i32) i32))
(define (test-absurd s)
  (match s
    [(variant 1 x) x]))
SOURCE
       ))
    (check-regexp-match #rx"test-macros" wat)
    (check-regexp-match #rx"br_table" wat))

  (test-case "Hygienic macros can emit inst-at and coexist with define-type"
    (define wat
      (compile-pre-racket-source
       #<<SOURCE
#lang pre-racket
(define-type (Option a) (⊕ a (List)))
(define-syntax alloc-box
  (syntax-rules ()
    [(_ T) ((inst-at ebox 0 T))]))

(: probe (→ i32))
(define (probe)
  (let*-values ([(eb) (alloc-box (Option i32))]
                [(b) (put eb (variant 0 42))]
                [(eb2 s) (take b)])
    (debox eb2)
    (match s [(variant 0 n) n] [(variant 1 _) 0])))
SOURCE
       ))
    (check-regexp-match #rx"probe" wat)
    (check-regexp-match #rx"call \\$alloc-8" wat))
  (test-case "Hygienic macros wrapping match/values preserve hygiene and nested struct patterns"
    (define wat
      (compile-pre-racket-source
       #<<SOURCE
#lang pre-racket
(struct false () #:type-name False)
(struct true () #:type-name True)
(define-type Bool (⊕ False True))
(struct point ([x : i32] [y : i32]) #:type-name Point)

(define-syntax if-bool
  (syntax-rules ()
    [(_ b then-e else-e)
     (match+ b
       [(false) else-e]
       [(true) then-e])]))

(define-syntax with-point
  (syntax-rules ()
    [(_ p-expr px body)
     (match/values p-expr
       [((point px tmp)) (i32+ body tmp)])]))

(: probe (→ i32))
(define (probe)
  (let ([tmp 100])
    (i32+ tmp
       (if-bool (ann (variant 1 (true)) Bool)
                (with-point (point 10 20) x (i32+ x 5))
                0))))
SOURCE
       ))
    (check-regexp-match #rx"probe" wat)
    (check-regexp-match #rx"br_table" wat))

  (test-case "Hygienic macros wrapping single-value match preserve hygiene and nested struct patterns"
    (define wat
      (compile-pre-racket-source
       #<<SOURCE
#lang pre-racket
(struct false () #:type-name False)
(struct true () #:type-name True)
(define-type Bool (⊕ False True))
(struct point ([x : i32] [y : i32]) #:type-name Point)

(define-syntax if-bool
  (syntax-rules ()
    [(_ b then-e else-e)
     (match+ b
       [(false) else-e]
       [(true) then-e])]))

(define-syntax with-point
  (syntax-rules ()
    [(_ p-expr px body)
     (match p-expr
       [(point px tmp) (i32+ body tmp)])]))

(: make-bool (→ i32 Bool))
(define (make-bool n)
  (if (i32!= n 0) (variant 1 (true)) (variant 0 (false))))

(: probe (→ i32))
(define (probe)
  (let ([tmp 100])
    (i32+ tmp
       (if-bool (make-bool 1)
                (with-point (point 10 20) x (i32+ x 5))
                0))))
SOURCE
       ))
    (check-regexp-match #rx"probe" wat)
    (check-regexp-match #rx"br_table" wat))

  (test-case "User-defined 2-line define-syntax-rule match/box stays hygienic and triggers asymmetric-sum fusion"
    (define src
      #<<SOURCE
#lang pre-racket
(define-syntax-rule (match/box [eb expr] [pat body1 body ...] ...)
  (let-values ([(eb val) (take expr)])
    (match val [pat body1 body ...] ...)))

(struct point ([x : i32] [y : i32]) #:type-name Point)
(struct empty () #:type-name Empty)
(struct quad ([a : i32] [b : i32] [c : i32] [d : i32]) #:type-name Quad)
(define-type Asym (Box (⊕ Empty Quad)))

(: outer-val (→ (Box Point) i32))
(define (outer-val p)
  (let ([val 100])
    (match/box [eb p]
      [(point x y) (debox eb) (i32+ val (i32+ x y))])))

(: eb-named-val (→ (Box Point) i32))
(define (eb-named-val p)
  (match/box [val p]
    [(point x y) (debox val) (i32+ x y)]))

(: pat-named-val (→ (Box Point) i32))
(define (pat-named-val p)
  (match/box [eb p]
    [(point val y) (debox eb) (i32+ val y)]))

;; $f3: asymmetric sum via user-defined match/box -> must fuse to 1 tag + 0 Empty + 4 Quad = 5 loads, 0 stores.
(: sum-asym (→ Asym i32))
(define (sum-asym x)
  (match/box [eb x]
    [(variant 0 (empty)) (debox eb) 0]
    [(variant 1 (quad a b c d)) (debox eb) (i32+ (i32+ a b) (i32+ c d))]))

(: probe (→ i32))
(define (probe)
  (i32+ (i32+ (outer-val (put (ebox) (point 1 2)))
              (i32+ (eb-named-val (put (ebox) (point 3 4)))
                    (pat-named-val (put (ebox) (point 5 6)))))
        (sum-asym (put (ebox) (variant 1 (quad 1 2 3 4))))))
SOURCE
      )
    (define wat (compile-pre-racket-source src))
    (check-regexp-match #rx"probe" wat)
    (check-regexp-match #rx"br_table" wat)
    (define mod (compile-pre-racket-source-wasm src))
    (define (count-ops instrs op)
      (for/sum ([ins (in-list instrs)])
        (match ins
          [`(,head ,_ ...) #:when (eq? head op) 1]
          [`(if ,_ ... (then ,t ...) (else ,e ...)) (+ (count-ops t op) (count-ops e op))]
          [`(if ,_ ... (then ,t ...)) (count-ops t op)]
          [`(block ,_ (result ,_ ...) ,body ...) (count-ops body op)]
          [`(block ,_ ,body ...) (count-ops body op)]
          [_ 0])))
    (define sum-asym-body
      (wasm-func-body
       (findf (λ (f) (eq? (wasm-func-id f) '$sum-asym)) (wasm-module-functions mod))))
    (check-equal? (count-ops sum-asym-body 'i32.load) 5)
    (check-equal? (count-ops sum-asym-body 'i32.store) 0))

  (test-case "Hygienic macros wrapping match-let* and match-let*-values preserve hygiene"
    (define wat
      (compile-pre-racket-source
       #<<SOURCE
#lang pre-racket
(struct point ([x : i32] [y : i32]) #:type-name Point)

(define-syntax with-unboxed-point
  (syntax-rules ()
    [(_ bp x-id body)
     (match-let*-values ([(eb (point x-id tmp)) (take bp)]
                         [(_) (debox eb)])
       (i32+ body tmp))]))

(define-syntax shift-point-sum
  (syntax-rules ()
    [(_ p-expr dx body)
     (match-let* ([(point tmp y) p-expr]
                  [shifted (i32+ tmp dx)])
       (i32+ body (i32+ shifted y)))]))

(: probe (→ i32))
(define (probe)
  (let ([tmp 100])
    (i32+ (with-unboxed-point (put (ebox) (point 3 4)) px (i32+ px tmp))
       (shift-point-sum (point 10 20) 5 tmp))))
SOURCE
       ))
    (check-regexp-match #rx"probe" wat))

  (test-case "Prelude cond supports multi-branch, linear consistency, and hygienic else shadowing"
    (define wat
      (compile-pre-racket-source
       #<<SOURCE
#lang pre-racket
(define-syntax classify-sign
  (syntax-rules ()
    [(_ x)
     (cond
       [(s32< x 0) -1]
       [(i32= x 0) 0]
       [else 1])]))

(: linear-cond (→ i32 (Box i32) i32))
(define (linear-cond n b)
  (cond
    [(s32< n 0)
     (match-let*-values ([(eb v) (take b)])
       (debox eb)
       (i32- 0 v))]
    [(i32= n 0)
     (match-let*-values ([(eb v) (take b)])
       (debox eb)
       v)]
    [else
     (match-let*-values ([(eb v) (take b)])
       (debox eb)
       (i32+ v 10))]))

(: probe (→ i32))
(define (probe)
  (let ([else #f])
    (i32+ (if else 100 (classify-sign 5))
          (linear-cond 1 (put (ebox) 31)))))
SOURCE
       ))
    (check-regexp-match #rx"probe" wat))

  (test-case "Locally shadowing else prevents it from matching cond's else literal"
    (check-exn
     #rx"bad syntax"
     (λ ()
       (compile-pre-racket-source
        #<<SOURCE
#lang pre-racket
(: bad (→ i32))
(define (bad)
  (let ([else #t])
    (cond
      [else 1])))
SOURCE
        ))))

  (test-case "define-syntax-rule supports hygiene, forward references, and rejects malformed forms"
    (define wat
      (compile-pre-racket-source
       #<<SOURCE
#lang pre-racket
(define-syntax-rule (add-with-box x body)
  (let ([tmp (put (ebox) x)])
    (match-let*-values ([(eb v) (take tmp)]
                        [(_) (debox eb)])
      (i32+ v (double-it body)))))

(define-syntax-rule (double-it y)
  (i32+ y y))

(: probe (→ i32))
(define (probe)
  (let ([tmp 10])
    (add-with-box 22 tmp)))
SOURCE
       ))
    (check-regexp-match #rx"probe" wat)
    (check-exn
     (λ (e) (and (exn:fail:syntax? e)
                 (regexp-match? #rx"expected [(]define-syntax-rule [(]name pattern ...[)] template[)]"
                                (exn-message e))))
     (λ ()
       (compile-datums
        '((define-syntax-rule bad 1)
          (: f (→ i32))
          (define (f) 0))))))

  (test-case "Prelude not, and, and or work across 0, 1, and multi-arg clauses"
    (define wat
      (compile-pre-racket-source
       #<<SOURCE
#lang pre-racket
(: probe (→ i32))
(define (probe)
  (if (and (and)
           (not (or))
           (and #t)
           (or #f #t)
           (not (and #t #f)))
      42
      0))
SOURCE
       ))
    (check-regexp-match #rx"probe" wat))

  (test-case "Primitive void accepts 0 arguments (returning Void) and rejects extra arguments or redefinition"
    (define wat
      (compile-pre-racket-source
       #<<SOURCE
#lang pre-racket
(: noop (-> Void))
(define (noop) (void))
(: probe (-> i32))
(define (probe)
  (begin
    (void)
    (noop)
    42))
SOURCE
       ))
    (check-regexp-match #rx"probe" wat)
    (check-exn
     #rx"void: expected 0 argument[(]s[)], got 1"
     (λ ()
       (compile-pre-racket-source
        #<<SOURCE
#lang pre-racket
(: bad (-> Void))
(define (bad) (void 1))
SOURCE
        )))
    (check-exn
     #rx"function name conflicts with a nominal operation"
     (λ ()
       (compile-pre-racket-source
        #<<SOURCE
#lang pre-racket
(: void (-> Void))
(define (void) (values))
SOURCE
        ))))

)
