#lang racket/base

(require racket/file
         racket/match
         racket/port
         racket/runtime-path
         racket/string
         racket/system
         rackunit
         pre-racket
         pre-racket/eval
         (only-in "support.rkt" require-or-find-wabt))

(define repo-root (collection-path "pre-racket"))

(define-values (wat2wasm wasm-validate wasm-interp)
  (require-or-find-wabt "internal-define Path C checks"))

(define (compile-datums forms #:tier [tier 'main] #:opt? [opt? #t])
  (compile-pre-racket (map (λ (f) (datum->syntax #f f)) forms) #:tier tier #:opt? opt?))

(define (compile-datums-checked forms #:tier [tier 'main])
  (compile-pre-racket-checked (map (λ (f) (datum->syntax #f f)) forms) #:tier tier))

(define (compile-source src)
  (define in (open-input-string src))
  (port-count-lines! in)
  (define stx
    (parameterize ([read-accept-reader #t])
      (read-syntax 'internal-define-test in)))
  (define ns (make-base-namespace))
  (parameterize ([current-namespace ns]
                 [current-load-relative-directory repo-root])
    (eval stx)))

(define (run-process exe args)
  (define out (open-output-string))
  (define err (open-output-string))
  (define ok?
    (parameterize ([current-output-port out]
                   [current-error-port err]
                   [current-input-port (open-input-string "")])
      (apply system* exe args)))
  (values ok? (get-output-string out) (get-output-string err)))

(define (parse-wabt-output text)
  (for/hash ([line (in-list (string-split text "\n"))]
             #:when (regexp-match? #rx"^[^()]+\\(\\) =>" line))
    (match-define (list _ name rhs) (regexp-match #rx"^([^()]+)\\(\\) =>(.*)$" line))
    (define rhs* (string-trim rhs))
    (cond
      [(string=? rhs* "") (values name (eval-ok '()))]
      [(regexp-match? #rx"^error:" rhs*) (values name 'trap)]
      [else
       (define vals
         (for/list ([part (in-list (string-split rhs* ","))])
           (define m (regexp-match #rx"i32:(-?[0-9]+)" (string-trim part)))
           (string->number (cadr m))))
       (values name (eval-ok vals))])))

(define (check-path-a-and-c! forms expected-alist #:tier [tier 'main])
  (define checked (compile-datums-checked forms #:tier tier))
  (define actual-a (eval-pre-racket-exports checked))
  (for ([entry (in-list expected-alist)])
    (match-define (cons fn-name want) entry)
    (check-equal? (cdr (assoc fn-name actual-a)) want
                  (format "Path A mismatch for ~a" fn-name)))
  (when (and wat2wasm wasm-validate wasm-interp)
    (for ([opt? (in-list '(#f #t))])
      (define wat (compile-datums forms #:tier tier #:opt? opt?))
      (define tmp-dir (make-temporary-file "pre-racket-idef-~a" 'directory))
      (dynamic-wind
        void
        (λ ()
          (define wat-path (build-path tmp-dir "m.wat"))
          (define wasm-path (build-path tmp-dir "m.wasm"))
          (call-with-output-file wat-path #:exists 'replace (λ (p) (display wat p)))
          (define-values (ok1 _o1 e1) (run-process wat2wasm (list (path->string wat-path) "-o" (path->string wasm-path))))
          (check-true ok1 (format "wat2wasm failed (opt?=~a): ~a" opt? e1))
          (define-values (ok2 _o2 e2) (run-process wasm-validate (list (path->string wasm-path))))
          (check-true ok2 (format "wasm-validate failed (opt?=~a): ~a" opt? e2))
          (define-values (ok3 o3 e3) (run-process wasm-interp (list (path->string wasm-path) "--run-all-exports")))
          (check-true ok3 (format "wasm-interp failed (opt?=~a): ~a" opt? e3))
          (define table (parse-wabt-output o3))
          (for ([entry (in-list expected-alist)])
            (match-define (cons fn-name want) entry)
            (check-equal? (hash-ref table fn-name) want
                          (format "WABT mismatch (opt?=~a) for ~a" opt? fn-name))))
        (λ () (delete-directory/files tmp-dir))))))

(define (reject label rx forms #:tier [tier 'main])
  (test-case label
    (check-exn
     (λ (e) (and (exn:fail:syntax? e) (regexp-match? rx (exn-message e))))
     (λ () (compile-datums forms #:tier tier)))))

(define (wat-has-import? wat)
  (regexp-match? #px"\\(import\\b" wat))

(module+ test
  ;; ------------------------------------------------------------------
  ;; Positive differential tests (Path A <-> WABT opt?=#f/#t)
  ;; ------------------------------------------------------------------
  (test-case "sequential internal define, define-values (with . rest), and match-define across body forms"
    (define prog
      '((struct pair ([a : i32] [b : i32]) #:type-name Pair)
        (struct owner ([b : (Box i32)] [k : i32]) #:type-name Owner)

        (: pair-sum (→ i32 i32 i32))
        (define (pair-sum x y)
          (define a (i32+ x 1))
          (define b (i32+ a y))
          b)

        (: split-channel (→ i32 (Values i32 i32 i32)))
        (define (split-channel n)
          (values n (i32+ n 1) (i32+ n 2)))

        (: use-define-values (→ i32 i32))
        (define (use-define-values n)
          (define-values (h . tail) (split-channel n))
          (match-define (list m t) tail)
          (define-values packed (split-channel h))
          (match-define (list _ _ last) packed)
          (i32+ (i32+ h m) (i32+ t last)))

        (: use-match-define-struct-and-variant (→ i32))
        (define (use-match-define-struct-and-variant)
          (define p (pair 10 20))
          (match-define (pair x y) p)
          (define wrapped (ann (variant 0 (i32+ x y)) (⊕ i32)))
          (match-define (variant 0 z) wrapped)
          z)

        (: use-linear-and-view (→ i32))
        (define (use-linear-and-view)
          (define o (owner (put (ebox) 33) 9))
          (define peeked
            (view (o)
              (match-define (owner vb vk) o)
              (define v (box-ref vb))
              (i32+ v vk)))
          (match-define (owner b _k) o)
          (define-values (eb val) (take b))
          (debox eb)
          (i32+ peeked val))

        (: across-body-forms (→ Boolean i32))
        (define (across-body-forms flag)
          (let ([x 1])
            (define y (i32+ x 2))
            (define c
              (cond
                [flag
                 (define t (i32+ y 10))
                 t]
                [else
                 (define f (i32+ y 20))
                 f]))
            (match (list y c)
              [(list a b)
               (define s (i32+ a b))
               s])))

        (: nested-shadowing (→ i32 i32))
        (define (nested-shadowing x)
          (define x (i32+ x 10))
          (let ([y 5])
            (define x (i32+ x y))
            x))

        (: multiple-wildcards-and-outer-underscore (→ i32 i32))
        (define (multiple-wildcards-and-outer-underscore _)
          (match-define (list _ a) (list 1 2))
          (match-define (list _ b) (list 3 4))
          100
          (i32+ (i32+ a b) _))

        (: run (→ (Values i32 i32 i32 i32 i32 i32 i32 i32)))
        (define (run)
          (values (pair-sum 3 4)
                  (use-define-values 5)
                  (use-match-define-struct-and-variant)
                  (use-linear-and-view)
                  (across-body-forms #t)
                  (across-body-forms #f)
                  (nested-shadowing 1)
                  (multiple-wildcards-and-outer-underscore 10)))))
    (check-path-a-and-c! prog `(("run" . ,(eval-ok '(8 25 30 75 16 26 16 16))))))

  (test-case "kernel tier supports sequential internal define and define-values"
    (define prog
      '((: kfn (→ i32 i32))
        (define (kfn x)
          (define a (i32+ x 1))
          (define-values (b c) (values a (i32+ a 2)))
          (i32+ b c))
        (: run (→ i32))
        (define (run) (kfn 4))))
    (check-path-a-and-c! prog `(("run" . ,(eval-ok '(12)))) #:tier 'kernel))

  ;; ------------------------------------------------------------------
  ;; Negative tests
  ;; ------------------------------------------------------------------
  (reject "sequential visibility: (define x x) does not bind recursively"
          #rx"unbound variable"
          '((: bad (→ i32))
            (define (bad)
              (define x x)
              x)))

  (reject "duplicate define in same body is rejected"
          #rx"duplicate definition in body: x"
          '((: bad (→ i32))
            (define (bad)
              (define x 1)
              (define x 2)
              x)))

  (reject "duplicate across define and intermediate expression is rejected"
          #rx"duplicate definition in body: x"
          '((: bad (→ i32))
            (define (bad)
              (define x 1)
              42
              (define x 2)
              x)))

  (reject "duplicate across define and define-values fixed formal is rejected"
          #rx"duplicate definition in body: x"
          '((: bad (→ i32))
            (define (bad)
              (define x 1)
              (define-values (a x) (values 2 3))
              (i32+ a x))))

  (reject "duplicate across define and define-values . rest formal is rejected"
          #rx"duplicate definition in body: x"
          '((: bad (→ i32))
            (define (bad)
              (define x 1)
              (define-values (a . x) (values 2 3))
              a)))

  (reject "duplicate across define and nested match-define pattern leaf is rejected"
          #rx"duplicate definition in body: x"
          '((struct pair ([a : i32] [b : i32]) #:type-name Pair)
            (: bad (→ i32))
            (define (bad)
              (define x 1)
              (match-define (pair _ x) (pair 2 3))
              x)))

  (reject "duplicate across define and match-define list . rest binder is rejected"
          #rx"duplicate definition in body: xs"
          '((: bad (→ i32))
            (define (bad)
              (define xs 1)
              (match-define (list a . xs) (list 2 3))
              a)))

  (reject "duplicate across match-define followed by define is rejected"
          #rx"duplicate definition in body: y"
          '((: bad (→ i32))
            (define (bad)
              (match-define (list x y) (list 1 2))
              (define y 3)
              (i32+ x y))))

  (reject "top-level define body cannot end with a definition"
          #rx"body cannot end with a definition"
          '((: bad (→ i32))
            (define (bad)
              (define x 1))))

  (reject "let body cannot end with a definition"
          #rx"body cannot end with a definition"
          '((: bad (→ i32))
            (define (bad)
              (let ([a 1])
                (define b (i32+ a 1))))))

  (reject "body cannot end with define-values"
          #rx"body cannot end with a definition"
          '((: bad (→ i32))
            (define (bad)
              (define-values (a b) (values 1 2)))))

  (reject "body cannot end with match-define"
          #rx"body cannot end with a definition"
          '((: bad (→ i32))
            (define (bad)
              (match-define (list a b) (list 1 2)))))

  (reject "local function definition (define (f x) ...) is rejected"
          #rx"local function definitions are not supported"
          '((: bad (→ i32))
            (define (bad)
              (define (g x) x)
              1)))

  (reject "define in non-body expression position is rejected"
          #rx"define is only allowed as an internal definition"
          '((: bad (→ i32))
            (define (bad)
              (i32+ (define x 1) 2))))

  (reject "non-exhaustive match-define is rejected"
          #rx"non-exhaustive match"
          '((: bad (→ (⊕ i32 Boolean) i32))
            (define (bad s)
              (match-define (variant 0 n) s)
              n)))

  (reject "unconsumed linear binding from internal define is rejected"
          #rx"unused linear binding"
          '((: bad (→ i32))
            (define (bad)
              (define eb (ann (ebox) (EBox i32)))
              1)))

  (reject "unconsumed linear binding from match-define is rejected"
          #rx"unused linear binding"
          '((: bad (→ i32))
            (define (bad)
              (match-define (list eb n) (list (ann (ebox) (EBox i32)) 7))
              n)))

  (test-case "kernel tier rejects match-define"
    (check-exn
     (λ (e)
       (and (exn:fail:syntax? e)
            (regexp-match? #rx"match-define is not available in pre-racket/kernel" (exn-message e))))
     (λ ()
       (compile-source
        (string-append
         "#lang pre-racket/kernel\n"
         "(: bad (→ i32))\n"
         "(define (bad)\n"
         "  (match-define (list a b) (list 1 2))\n"
         "  (i32+ a b))\n")))))

  (test-case "A3 hygiene still prevents unbound `_` from capturing intermediate linear expression alongside internal define"
    (check-exn
     (λ (e) (and (exn:fail:syntax? e) (regexp-match? #rx"unbound variable" (exn-message e))))
     (λ ()
       (compile-source
        (string-append
         "#lang pre-racket\n"
         "(: bad (→ i32))\n"
         "(define (bad)\n"
         "  (define n 1)\n"
         "  (ann (ebox) (EBox i32))\n"
         "  (match _ [(list b) (debox b) n]))\n")))))

  (reject "duplicate ordinary `_` binding across define and define-values is rejected"
          #rx"duplicate definition in body: _"
          '((: probe (→ i32))
            (define (probe)
              (define _ 3)
              (define-values (_) 4)
              _)))

  (reject "duplicate ordinary `_` binding via define-values . rest is rejected"
          #rx"duplicate definition in body: _"
          '((: probe (→ i32))
            (define (probe)
              (define _ 3)
              (define-values (a . _) (values 1 2))
              a)))

  (test-case "macro expanding to internal define or define-values works in body position"
    (define prog-src
      (string-append
       "#lang pre-racket\n"
       "(define-syntax-rule (bind id rhs) (define id rhs))\n"
       "(define-syntax-rule (bind2 a b rhs) (define-values (a b) rhs))\n"
       "(: probe (→ i32))\n"
       "(define (probe)\n"
       "  (bind x 3)\n"
       "  (bind2 y z (values (i32+ x 4) 10))\n"
       "  (i32+ y z))\n"))
    (define ns (make-base-namespace))
    (define in (open-input-string prog-src))
    (port-count-lines! in)
    (define stx
      (parameterize ([read-accept-reader #t])
        (read-syntax 'macro-internal-define-test in)))
    (parameterize ([current-namespace ns]
                   [current-load-relative-directory repo-root])
      (eval stx)
      (define mod-name (syntax-e (cadr (syntax->list stx))))
      (define wat (dynamic-require `',mod-name 'wat))
      (check-true (string? wat))
      (when (and wat2wasm wasm-validate wasm-interp)
        (define tmp-dir (make-temporary-file "pre-racket-midef-~a" 'directory))
        (dynamic-wind
          void
          (λ ()
            (define wat-path (build-path tmp-dir "m.wat"))
            (define wasm-path (build-path tmp-dir "m.wasm"))
            (call-with-output-file wat-path #:exists 'replace (λ (p) (display wat p)))
            (define-values (ok1 _o1 e1) (run-process wat2wasm (list (path->string wat-path) "-o" (path->string wasm-path))))
            (check-true ok1 e1)
            (define-values (ok2 _o2 e2) (run-process wasm-validate (list (path->string wasm-path))))
            (check-true ok2 e2)
            (define-values (ok3 o3 e3) (run-process wasm-interp (list (path->string wasm-path) "--run-all-exports")))
            (check-true ok3 e3)
            (check-equal? (hash-ref (parse-wabt-output o3) "probe") (eval-ok '(17))))
          (λ () (delete-directory/files tmp-dir))))))

  (test-case "duplicate across direct define and macro-produced define is rejected"
    (check-exn
     (λ (e) (and (exn:fail:syntax? e) (regexp-match? #rx"duplicate definition in body: x" (exn-message e))))
     (λ ()
       (compile-source
        (string-append
         "#lang pre-racket\n"
         "(define-syntax-rule (bind id rhs) (define id rhs))\n"
         "(: bad (→ i32))\n"
         "(define (bad)\n"
         "  (define x 1)\n"
         "  (bind x 2)\n"
         "  x)\n")))))

  ;; ------------------------------------------------------------------
  ;; Local type annotation sugar (Path A <-> WABT opt?=#f/#t)
  ;; ------------------------------------------------------------------
  (test-case "local (: id T), grouped (: a T1) (: b T2), (define id : T expr), let/let* [id : T expr], and for/fold(r) [acc : T init]"
    (define prog
      '((define-type OptI32 (⊕ Void i32))

        (: test-local-colon-and-inline (→ (Refine ([n : i32]) (and (s32>= n 0) (s32<= n 100))) i32))
        (define (test-local-colon-and-inline base)
          (: eb (EBox i32))
          (define eb (ebox))
          (put! eb base)
          (define v (take! eb))
          (debox! eb)

          (: vec (Empty-Vectorof i32 2))
          (define vec (empty-vector))
          (vector-push! vec 0 v)
          (vector-push! vec 1 (i32+ v 1))
          (define-values (empty-vec acc-sum)
            (for/foldr ([acc : i32 0]) ([x vec])
              (i32+ acc x)))
          (drop-empty-vector! empty-vec)

          (define bound : i32 (i32+ base 5))
          (: refined (Refine ([r : i32]) (s32< r bound)))
          (define refined (i32+ base 2))

          (: opt OptI32)
          (define opt (variant 1 refined))
          (define from-opt : i32
            (match opt
              [(variant 0 _) 0]
              [(variant 1 x) x]))

          (i32+ acc-sum from-opt))

        (: test-grouped-annotations (→ i32 i32))
        (define (test-grouped-annotations n)
          (: eb1 (EBox i32))
          (: eb2 (EBox i32))
          (define eb1 (ebox))
          (define eb2 (ebox))
          (put! eb1 n)
          (put! eb2 (i32+ n 5))
          (define x (take! eb1))
          (define y (take! eb2))
          (debox! eb1)
          (debox! eb2)
          (i32+ x y))

        (: test-let-and-let-star-and-fold (→ i32))
        (define (test-let-and-let-star-and-fold)
          (define a
            (let ([eb : (EBox i32) (ebox)])
              (put! eb 10)
              (define v (take! eb))
              (debox! eb)
              v))
          (define b
            (let* ([x : i32 3]
                   [y 4]
                   [opt : OptI32 (variant 1 (i32+ x y))])
              (match opt
                [(variant 0 _) 0]
                [(variant 1 z) z])))
          (define c
            (let loop : i32 ([i : i32 0] [acc : i32 0])
              (if (s32< i 4)
                  (loop (i32+ i 1) (i32+ acc i))
                  acc)))
          (define-values (d cnt)
            (for/fold ([sum : i32 0] [cnt 0]) ([i (in-range 1 4)])
              (values (i32+ sum i) (i32+ cnt 1))))
          (define-values (ebv) : (EBox i32) (ebox))
          (put! ebv 2)
          (define e-val (take! ebv))
          (debox! ebv)
          (define lv-val
            (let*-values ([(opt-v) : OptI32 (variant 1 3)]
                          [(k1 k2) (values 4 1)])
              (i32+ (match opt-v [(variant 0 _) 0] [(variant 1 z) z]) (i32+ k1 k2))))
          (i32+ (i32+ (i32+ a b) (i32+ c (i32+ d cnt))) (i32+ e-val lv-val)))

        (: run (→ (Values i32 i32 i32)))
        (define (run)
          (values (test-local-colon-and-inline 10)
                  (test-grouped-annotations 7)
                  (test-let-and-let-star-and-fold)))))
    (check-path-a-and-c! prog `(("run" . ,(eval-ok '(33 19 42))))))

  (reject "dangling internal (: id T) at tail of body is rejected"
          #rx"dangling internal type annotation"
          '((: bad (→ i32))
            (define (bad)
              (: x i32))))

  (reject "unconsumed internal (: id T) followed by non-define expression is rejected"
          #rx"dangling internal type annotation"
          '((: bad (→ i32))
            (define (bad)
              (: x i32)
              42)))

  (reject "unconsumed internal (: id1 T) when only (define id2 expr) appears is rejected"
          #rx"dangling internal type annotation"
          '((: bad (→ i32))
            (define (bad)
              (: x i32)
              (define y 1)
              y)))

  (reject "duplicate internal (: id T) annotations for the same id are rejected"
          #rx"duplicate internal type annotation"
          '((: bad (→ i32))
            (define (bad)
              (: x i32)
              (: x i32)
              (define x 1)
              x)))

  (reject "duplicate (: id T1) and (define id : T2 expr) are rejected"
          #rx"duplicate type annotation"
          '((: bad (→ i32))
            (define (bad)
              (: x i32)
              (define x : i32 1)
              x)))

  (reject "internal (: id T) is rejected in pre-racket/kernel"
          #rx"not available in pre-racket/kernel"
          '((: bad (→ i32))
            (define (bad)
              (: x i32)
              (define x 1)
              x))
          #:tier 'kernel)

  (reject "inline (define id : T expr) is rejected in pre-racket/kernel"
          #rx"not available in pre-racket/kernel"
          '((: bad (→ i32))
            (define (bad)
              (define x : i32 1)
              x))
          #:tier 'kernel)

  (reject "inline (define-values formals : T expr) is rejected in pre-racket/kernel"
          #rx"not available in pre-racket/kernel"
          '((: bad (→ i32))
            (define (bad)
              (define-values (x) : i32 1)
              x))
          #:tier 'kernel)

  (reject "inline (define-values (x y) : (Values ...) ...) inherits ann Values restriction"
          #rx"Values is only allowed in top-level return-channel positions"
          '((: bad (→ i32))
            (define (bad)
              (define-values (x y) : (Values i32 i32) (values 1 2))
              (i32+ x y))))

  ;; ------------------------------------------------------------------
  ;; RFC #101 Slice C: syntax-parse lowering of unannotated `(define x rhs)`
  ;; ------------------------------------------------------------------
  (test-case "Slice C: real #lang (base/main/kernel) + programmatic Path A & WABT opt off/on for shadowing, linear Box, once-only order, hygiene, and grouped pending annotations"
    (define body-src
      (string-append
       "(define-syntax (with-temp stx)\n"
       "  (syntax-parse stx\n"
       "    [(_ e body)\n"
       "     #'(begin\n"
       "         (define tmp e)\n"
       "         (i32+ tmp body))]))\n"
       "(: shadow-chain (-> i32 i32))\n"
       "(define (shadow-chain x)\n"
       "  (define x (i32+ x 1))\n"
       "  (let ([y (i32+ x 2)])\n"
       "    (define x (i32+ x y))\n"
       "    (begin\n"
       "      (define x (i32+ x 10))\n"
       "      x)))\n"
       "(: linear-box-chain (-> i32 i32))\n"
       "(define (linear-box-chain init)\n"
       "  (define b1 (put (ebox) init))\n"
       "  (define b2\n"
       "    (let-values ([(eb v) (take b1)])\n"
       "      (put eb (i32+ v 5))))\n"
       "  (define out\n"
       "    (let-values ([(eb v) (take b2)])\n"
       "      (begin (debox eb) v)))\n"
       "  out)\n"
       "(: hygienic-macro-define (-> i32))\n"
       "(define (hygienic-macro-define)\n"
       "  (define tmp 100)\n"
       "  (with-temp 7 tmp))\n"
       "(: pending-across-unannotated (-> i32))\n"
       "(define (pending-across-unannotated)\n"
       "  (: y i32)\n"
       "  (define x 10)\n"
       "  (define y (i32+ x 5))\n"
       "  y)\n"
       "(: run (-> (Values i32 i32 i32 i32)))\n"
       "(define (run)\n"
       "  (values (shadow-chain 5)\n"
       "          (linear-box-chain 37)\n"
       "          (hygienic-macro-define)\n"
       "          (pending-across-unannotated)))\n"))
    (for ([lang-line (in-list '("#lang pre-racket/base\n" "#lang pre-racket\n"))])
      (define full-src (string-append lang-line body-src))
      (define in (open-input-string full-src))
      (port-count-lines! in)
      (define stx
        (parameterize ([read-accept-reader #t])
          (read-syntax 'slice-c-lang-test in)))
      (define ns (make-base-namespace))
      (parameterize ([current-namespace ns]
                     [current-load-relative-directory repo-root])
        (eval stx)
        (define mod-name (syntax-e (cadr (syntax->list stx))))
        (define wat (dynamic-require `',mod-name 'wat))
        (check-true (string? wat))
        (check-false (wat-has-import? wat)
                     "Slice C #lang output must have zero runtime imports")
        (when (and wat2wasm wasm-validate wasm-interp)
          (define tmp-dir (make-temporary-file "pre-racket-slicec-~a" 'directory))
          (dynamic-wind
            void
            (λ ()
              (define wat-path (build-path tmp-dir "m.wat"))
              (define wasm-path (build-path tmp-dir "m.wasm"))
              (call-with-output-file wat-path #:exists 'replace (λ (p) (display wat p)))
              (define-values (ok1 _o1 e1) (run-process wat2wasm (list (path->string wat-path) "-o" (path->string wasm-path))))
              (check-true ok1 e1)
              (define-values (ok2 _o2 e2) (run-process wasm-validate (list (path->string wasm-path))))
              (check-true ok2 e2)
              (define-values (ok3 o3 e3) (run-process wasm-interp (list (path->string wasm-path) "--run-all-exports")))
              (check-true ok3 e3)
              (check-equal? (hash-ref (parse-wabt-output o3) "run") (eval-ok '(24 42 107 15))))
            (λ () (delete-directory/files tmp-dir))))))
    ;; Programmatic compilation (Path A <-> WABT opt?=#f and opt?=#t)
    (define prog-forms
      '((: shadow-chain (-> i32 i32))
        (define (shadow-chain x)
          (define x (i32+ x 1))
          (let ([y (i32+ x 2)])
            (define x (i32+ x y))
            (begin
              (define x (i32+ x 10))
              x)))
        (: linear-box-chain (-> i32 i32))
        (define (linear-box-chain init)
          (define b1 (put (ebox) init))
          (define b2
            (let-values ([(eb v) (take b1)])
              (put eb (i32+ v 5))))
          (define out
            (let-values ([(eb v) (take b2)])
              (begin (debox eb) v)))
          out)
        (: pending-across-unannotated (-> i32))
        (define (pending-across-unannotated)
          (: y i32)
          (define x 10)
          (define y (i32+ x 5))
          y)
        (: run (-> (Values i32 i32 i32)))
        (define (run)
          (values (shadow-chain 5)
                  (linear-box-chain 37)
                  (pending-across-unannotated)))))
    (check-path-a-and-c! prog-forms `(("run" . ,(eval-ok '(24 42 15)))) #:tier 'base)
    (check-path-a-and-c! prog-forms `(("run" . ,(eval-ok '(24 42 15)))) #:tier 'main))

  (test-case "Slice C: diagnostics preserve original source spans for malformed internal define and linear Box double-use"
    (define (capture-syntax-exn src)
      (define in (open-input-string src))
      (port-count-lines! in)
      (define stx
        (parameterize ([read-accept-reader #t])
          (read-syntax 'slice-c-diag.rkt in)))
      (define ns (make-base-namespace))
      (with-handlers ([exn:fail:syntax? values])
        (parameterize ([current-namespace ns]
                       [current-load-relative-directory repo-root])
          (eval stx))
        #f))
    ;; 1a. Handwritten malformed binder keeps primary blame on exact token `123`
    (define e-bad-binder
      (capture-syntax-exn
       (string-append
        "#lang pre-racket/base\n"
        "(: bad (-> i32))\n"
        "(define (bad)\n"
        "  (define 123 456)\n"
        "  1)\n")))
    (check-true (exn:fail:syntax? e-bad-binder))
    (check-regexp-match #rx"define:.*binding identifier" (exn-message e-bad-binder))
    (define bad-binder-exprs (exn:fail:syntax-exprs e-bad-binder))
    (check-equal? (length bad-binder-exprs) 1)
    (define bad-binder-stx (car bad-binder-exprs))
    (check-equal? (syntax->datum bad-binder-stx) 123)
    (check-equal? (syntax-source bad-binder-stx) 'slice-c-diag.rkt)
    (check-equal? (syntax-line bad-binder-stx) 4)
    (check-equal? (syntax-column bad-binder-stx) 10)
    (check-equal? (syntax-span bad-binder-stx) 3)

    ;; 1b. Macro-forwarded malformed binder keeps primary blame on exact argument token `123`
    (define e-forwarded-binder
      (capture-syntax-exn
       (string-append
        "#lang pre-racket/base\n"
        "(define-syntax-rule (bad-bind b v)\n"
        "  (define b v))\n"
        "(: bad (-> i32))\n"
        "(define (bad)\n"
        "  (bad-bind 123 456)\n"
        "  1)\n")))
    (check-true (exn:fail:syntax? e-forwarded-binder))
    (check-regexp-match #rx"define:.*binding identifier" (exn-message e-forwarded-binder))
    (define forwarded-exprs (exn:fail:syntax-exprs e-forwarded-binder))
    (check-equal? (length forwarded-exprs) 1)
    (define forwarded-stx (car forwarded-exprs))
    (check-equal? (syntax->datum forwarded-stx) 123)
    (check-equal? (syntax-source forwarded-stx) 'slice-c-diag.rkt)
    (check-equal? (syntax-line forwarded-stx) 6)
    (check-equal? (syntax-column forwarded-stx) 12)
    (check-equal? (syntax-span forwarded-stx) 3)

    ;; 1c. Macro-template-synthesized malformed binder blames call site `(bad-def)` as primary
    ;;     (with template token `123` as secondary span)
    (define e-template-binder
      (capture-syntax-exn
       (string-append
        "#lang pre-racket/base\n"
        "(define-syntax-rule (bad-def)\n"
        "  (define 123 456))\n"
        "(: bad (-> i32))\n"
        "(define (bad)\n"
        "  (bad-def)\n"
        "  1)\n")))
    (check-true (exn:fail:syntax? e-template-binder))
    (check-regexp-match #rx"define:.*binding identifier" (exn-message e-template-binder))
    (define template-exprs (exn:fail:syntax-exprs e-template-binder))
    (check-equal? (length template-exprs) 2)
    (define template-primary (car template-exprs))
    (define template-secondary (cadr template-exprs))
    (check-equal? (syntax->datum template-primary) '(bad-def))
    (check-equal? (syntax-source template-primary) 'slice-c-diag.rkt)
    (check-equal? (syntax-line template-primary) 6)
    (check-equal? (syntax-column template-primary) 2)
    (check-equal? (syntax-span template-primary) 9)
    (check-equal? (syntax->datum template-secondary) 123)
    (check-equal? (syntax-line template-secondary) 3)
    (check-equal? (syntax-column template-secondary) 10)
    (check-equal? (syntax-span template-secondary) 3)

    ;; 1d. Procedural syntax-parse macro-template-synthesized malformed binder also blames call site
    (define e-proc-template-binder
      (capture-syntax-exn
       (string-append
        "#lang pre-racket/base\n"
        "(define-syntax (bad-proc-def stx)\n"
        "  (syntax-parse stx\n"
        "    [(_) #'(define 123 456)]))\n"
        "(: bad (-> i32))\n"
        "(define (bad)\n"
        "  (bad-proc-def)\n"
        "  1)\n")))
    (check-true (exn:fail:syntax? e-proc-template-binder))
    (check-regexp-match #rx"define:.*binding identifier" (exn-message e-proc-template-binder))
    (define proc-template-exprs (exn:fail:syntax-exprs e-proc-template-binder))
    (check-equal? (length proc-template-exprs) 2)
    (check-equal? (syntax->datum (car proc-template-exprs)) '(bad-proc-def))
    (check-equal? (syntax-line (car proc-template-exprs)) 7)
    (check-equal? (syntax-column (car proc-template-exprs)) 2)
    (check-equal? (syntax-span (car proc-template-exprs)) 14)
    (check-equal? (syntax->datum (cadr proc-template-exprs)) 123)
    (check-equal? (syntax-line (cadr proc-template-exprs)) 4)

    ;; 1e. Macro-template-synthesized missing RHS blames call site without duplicate span
    (define e-template-missing-rhs
      (capture-syntax-exn
       (string-append
        "#lang pre-racket/base\n"
        "(define-syntax-rule (bad-def2)\n"
        "  (define x))\n"
        "(: bad (-> i32))\n"
        "(define (bad)\n"
        "  (bad-def2)\n"
        "  1)\n")))
    (check-true (exn:fail:syntax? e-template-missing-rhs))
    (check-regexp-match #rx"define:" (exn-message e-template-missing-rhs))
    (define tmpl-missing-exprs (exn:fail:syntax-exprs e-template-missing-rhs))
    (check-equal? (length tmpl-missing-exprs) 1)
    (check-equal? (syntax->datum (car tmpl-missing-exprs)) '(bad-def2))
    (check-equal? (syntax-line (car tmpl-missing-exprs)) 6)
    (check-equal? (syntax-column (car tmpl-missing-exprs)) 2)
    (check-equal? (syntax-span (car tmpl-missing-exprs)) 10)

    ;; 2. Missing RHS points at `(define x)`
    (define e-missing-rhs
      (capture-syntax-exn
       (string-append
        "#lang pre-racket/base\n"
        "(: bad (-> i32))\n"
        "(define (bad)\n"
        "  (define x)\n"
        "  1)\n")))
    (check-true (exn:fail:syntax? e-missing-rhs))
    (check-regexp-match #rx"define:" (exn-message e-missing-rhs))
    (define missing-rhs-stx (car (exn:fail:syntax-exprs e-missing-rhs)))
    (check-equal? (syntax-source missing-rhs-stx) 'slice-c-diag.rkt)
    (check-equal? (syntax-line missing-rhs-stx) 4)
    (check-equal? (syntax-column missing-rhs-stx) 2)

    ;; 3. Linear Box double-use preserves primary (2nd use) and related (1st use) spans
    (define e-double-box
      (capture-syntax-exn
       (string-append
        "#lang pre-racket/base\n"
        "(: bad (-> i32))\n"
        "(define (bad)\n"
        "  (define b (put (ebox) 42))\n"
        "  (define-values (eb1 v1) (take b))\n"
        "  (debox eb1)\n"
        "  (define-values (eb2 v2) (take b))\n"
        "  (debox eb2)\n"
        "  (i32+ v1 v2))\n")))
    (check-true (exn:fail:syntax? e-double-box))
    (check-regexp-match #rx"linear binding already consumed: b" (exn-message e-double-box))
    (define box-spans (exn:fail:syntax-exprs e-double-box))
    (check-equal? (length box-spans) 2)
    (check-equal? (syntax-line (car box-spans)) 7)
    (check-equal? (syntax-column (car box-spans)) 32)
    (check-equal? (syntax-line (cadr box-spans)) 5)
    (check-equal? (syntax-column (cadr box-spans)) 32)

    ;; 4. Host Racket phase-0 `define` emitted by a macro is rejected
    (define e-host-define
      (capture-syntax-exn
       (string-append
        "#lang pre-racket/base\n"
        "(define-syntax (emit-host-def stx)\n"
        "  (syntax-parse stx\n"
        "    [(_)\n"
        "     (define host-def (syntax-shift-phase-level #'define -1))\n"
        "     #`(#,host-def x 1)]))\n"
        "(: bad (-> i32))\n"
        "(define (bad)\n"
        "  (emit-host-def)\n"
        "  1)\n")))
    (check-true (exn:fail:syntax? e-host-define))
    (check-regexp-match #rx"host Racket runtime binding define cannot be used in PreRacket code"
                        (exn-message e-host-define))

    ;; 5. Ordinary let-values keeps RHS-before-formals ordering: when both binder
    ;;    and RHS are bad, unresolved-rhs is reported first at its own span.
    (define e-lv-order
      (capture-syntax-exn
       (string-append
        "#lang pre-racket/base\n"
        "(: bad (-> i32))\n"
        "(define (bad)\n"
        "  (let-values ([(123) unresolved-rhs]) 0))\n")))
    (check-true (exn:fail:syntax? e-lv-order))
    (check-regexp-match #rx"unbound variable" (exn-message e-lv-order))
    (define lv-order-stx (car (exn:fail:syntax-exprs e-lv-order)))
    (check-equal? (syntax->datum lv-order-stx) 'unresolved-rhs)
    (check-equal? (syntax-source lv-order-stx) 'slice-c-diag.rkt)
    (check-equal? (syntax-line lv-order-stx) 4)
    (check-equal? (syntax-column lv-order-stx) 22)

    ;; 6. Internal define still checks same-body duplicates before expanding the second RHS
    (define e-dup-before-rhs
      (capture-syntax-exn
       (string-append
        "#lang pre-racket/base\n"
        "(: bad (-> i32))\n"
        "(define (bad)\n"
        "  (define x 1)\n"
        "  (define x unresolved-rhs)\n"
        "  x)\n")))
    (check-true (exn:fail:syntax? e-dup-before-rhs))
    (check-regexp-match #rx"duplicate definition in body: x" (exn-message e-dup-before-rhs))
    (define dup-rhs-stx (car (exn:fail:syntax-exprs e-dup-before-rhs)))
    (check-equal? (syntax->datum dup-rhs-stx) 'x)
    (check-equal? (syntax-line dup-rhs-stx) 5)
    (check-equal? (syntax-column dup-rhs-stx) 10))

  ;; ------------------------------------------------------------------
  ;; RFC #101: shared let-values binding construction for internal define-values
  ;; ------------------------------------------------------------------
  (test-case "define-values shared binder: real #lang (base/main/kernel) + Path A & WABT opt off/on for zero-binder, multi-value, dot-rest, inline/pending annotations, hygiene, and linear transfer"
    (define body-src
      (string-append
       "(define-syntax (with-pair stx)\n"
       "  (syntax-parse stx\n"
       "    [(_ e1 e2 body)\n"
       "     #'(begin\n"
       "         (define-values (tmp1 tmp2) (values e1 e2))\n"
       "         (i32+ (i32+ tmp1 tmp2) body))]))\n"
       "(: dv-zero-and-effects (-> i32 i32))\n"
       "(define (dv-zero-and-effects init)\n"
       "  (define-values (eb) : (EBox i32) (ebox))\n"
       "  (define-values () (values))\n"
       "  (define-values () (void->values (put! eb init)))\n"
       "  (define-values (v) (values (take! eb)))\n"
       "  (define-values () (void->values (debox! eb)))\n"
       "  v)\n"
       "(: dv-linear-and-rest (-> i32 i32))\n"
       "(define (dv-linear-and-rest init)\n"
       "  (define b0 (put (ebox) init))\n"
       "  (define-values (eb0 v0) (take b0))\n"
       "  (define-values (b1 . tail) (values (put eb0 (i32+ v0 5)) 10 20))\n"
       "  (match-define (list a b) tail)\n"
       "  (define-values (eb1 v1) (take b1))\n"
       "  (debox eb1)\n"
       "  (i32+ v1 (i32+ a b)))\n"
       "(: dv-hygiene-and-pending (-> i32))\n"
       "(define (dv-hygiene-and-pending)\n"
       "  (: y i32)\n"
       "  (define tmp1 100)\n"
       "  (define-values (p q) (values 3 4))\n"
       "  (define y (i32+ p q))\n"
       "  (with-pair 10 20 (i32+ tmp1 y)))\n"
       "(: run (-> (Values i32 i32 i32)))\n"
       "(define (run)\n"
       "  (values (dv-zero-and-effects 11)\n"
       "          (dv-linear-and-rest 7)\n"
       "          (dv-hygiene-and-pending)))\n"))
    (for ([lang-line (in-list '("#lang pre-racket/base\n" "#lang pre-racket\n"))])
      (define full-src (string-append lang-line body-src))
      (define in (open-input-string full-src))
      (port-count-lines! in)
      (define stx
        (parameterize ([read-accept-reader #t])
          (read-syntax 'dv-shared-lang-test in)))
      (define ns (make-base-namespace))
      (parameterize ([current-namespace ns]
                     [current-load-relative-directory repo-root])
        (eval stx)
        (define mod-name (syntax-e (cadr (syntax->list stx))))
        (define wat (dynamic-require `',mod-name 'wat))
        (check-true (string? wat))
        (check-false (wat-has-import? wat)
                     "define-values #lang output must have zero runtime imports")
        (when (and wat2wasm wasm-validate wasm-interp)
          (define tmp-dir (make-temporary-file "pre-racket-dv-~a" 'directory))
          (dynamic-wind
            void
            (λ ()
              (define wat-path (build-path tmp-dir "m.wat"))
              (define wasm-path (build-path tmp-dir "m.wasm"))
              (call-with-output-file wat-path #:exists 'replace (λ (p) (display wat p)))
              (define-values (ok1 _o1 e1) (run-process wat2wasm (list (path->string wat-path) "-o" (path->string wasm-path))))
              (check-true ok1 e1)
              (define-values (ok2 _o2 e2) (run-process wasm-validate (list (path->string wasm-path))))
              (check-true ok2 e2)
              (define-values (ok3 o3 e3) (run-process wasm-interp (list (path->string wasm-path) "--run-all-exports")))
              (check-true ok3 e3)
              (check-equal? (hash-ref (parse-wabt-output o3) "run") (eval-ok '(11 42 137))))
            (λ () (delete-directory/files tmp-dir))))))
    ;; Kernel tier real #lang reader check (zero-binder + linear Box transfer)
    (define kernel-src
      (string-append
       "#lang pre-racket/kernel\n"
       "(: kdv (→ i32 i32))\n"
       "(define (kdv x)\n"
       "  (define-values () (values))\n"
       "  (define-values (b) (put (ebox) x))\n"
       "  (define-values (eb v) (take b))\n"
       "  (define-values () (void->values (debox eb)))\n"
       "  (i32+ v 3))\n"
       "(: run (→ i32))\n"
       "(define (run) (kdv 39))\n"))
    (let ()
      (define in (open-input-string kernel-src))
      (port-count-lines! in)
      (define stx
        (parameterize ([read-accept-reader #t])
          (read-syntax 'dv-shared-kernel-test in)))
      (define ns (make-base-namespace))
      (parameterize ([current-namespace ns]
                     [current-load-relative-directory repo-root])
        (eval stx)
        (define mod-name (syntax-e (cadr (syntax->list stx))))
        (define wat (dynamic-require `',mod-name 'wat))
        (check-true (string? wat))
        (check-false (wat-has-import? wat))
        (when (and wat2wasm wasm-validate wasm-interp)
          (define tmp-dir (make-temporary-file "pre-racket-dvk-~a" 'directory))
          (dynamic-wind
            void
            (λ ()
              (define wat-path (build-path tmp-dir "m.wat"))
              (define wasm-path (build-path tmp-dir "m.wasm"))
              (call-with-output-file wat-path #:exists 'replace (λ (p) (display wat p)))
              (define-values (ok1 _o1 e1) (run-process wat2wasm (list (path->string wat-path) "-o" (path->string wasm-path))))
              (check-true ok1 e1)
              (define-values (ok2 _o2 e2) (run-process wasm-validate (list (path->string wasm-path))))
              (check-true ok2 e2)
              (define-values (ok3 o3 e3) (run-process wasm-interp (list (path->string wasm-path) "--run-all-exports")))
              (check-true ok3 e3)
              (check-equal? (hash-ref (parse-wabt-output o3) "run") (eval-ok '(42))))
            (λ () (delete-directory/files tmp-dir))))))
    ;; Programmatic compile API (Path A <-> WABT opt?=#f and opt?=#t)
    (define prog-forms
      '((: dv-zero-and-effects (-> i32 i32))
        (define (dv-zero-and-effects init)
          (define-values (eb) : (EBox i32) (ebox))
          (define-values () (values))
          (define-values () (void->values (put! eb init)))
          (define-values (v) (values (take! eb)))
          (define-values () (void->values (debox! eb)))
          v)
        (: dv-linear-and-rest (-> i32 i32))
        (define (dv-linear-and-rest init)
          (define b0 (put (ebox) init))
          (define-values (eb0 v0) (take b0))
          (define-values (b1 . tail) (values (put eb0 (i32+ v0 5)) 10 20))
          (match-define (list a b) tail)
          (define-values (eb1 v1) (take b1))
          (debox eb1)
          (i32+ v1 (i32+ a b)))
        (: dv-pending (-> i32))
        (define (dv-pending)
          (: y i32)
          (define-values (p q) (values 3 4))
          (define y (i32+ p q))
          y)
        (: run (-> (Values i32 i32 i32)))
        (define (run)
          (values (dv-zero-and-effects 11)
                  (dv-linear-and-rest 7)
                  (dv-pending)))))
    (check-path-a-and-c! prog-forms `(("run" . ,(eval-ok '(11 42 7)))) #:tier 'base)
    (check-path-a-and-c! prog-forms `(("run" . ,(eval-ok '(11 42 7)))) #:tier 'main))

  (test-case "define-values shared binder: mixed-invalid precedence, multi-value arity, kernel restriction, and linear double-use spans"
    (define (capture-syntax-exn src)
      (define in (open-input-string src))
      (port-count-lines! in)
      (define stx
        (parameterize ([read-accept-reader #t])
          (read-syntax 'dv-diag.rkt in)))
      (define ns (make-base-namespace))
      (with-handlers ([exn:fail:syntax? values])
        (parameterize ([current-namespace ns]
                       [current-load-relative-directory repo-root])
          (eval stx))
        #f))

    ;; 1. Unannotated define-values: malformed binder is reported BEFORE unresolved RHS
    (define e-unann-formals
      (capture-syntax-exn
       (string-append
        "#lang pre-racket/base\n"
        "(: bad (-> i32))\n"
        "(define (bad)\n"
        "  (define-values (123) unresolved-rhs)\n"
        "  0)\n")))
    (check-true (exn:fail:syntax? e-unann-formals))
    (check-regexp-match #rx"expected binding identifiers" (exn-message e-unann-formals))
    (define unann-formals-stx (car (exn:fail:syntax-exprs e-unann-formals)))
    (check-equal? (syntax->datum unann-formals-stx) 123)
    (check-equal? (syntax-source unann-formals-stx) 'dv-diag.rkt)
    (check-equal? (syntax-line unann-formals-stx) 4)
    (check-equal? (syntax-column unann-formals-stx) 18)

    ;; 2. Annotated define-values: malformed binder is reported BEFORE unresolved RHS
    (define e-ann-formals
      (capture-syntax-exn
       (string-append
        "#lang pre-racket/base\n"
        "(: bad (-> i32))\n"
        "(define (bad)\n"
        "  (define-values (123) : i32 unresolved-rhs)\n"
        "  0)\n")))
    (check-true (exn:fail:syntax? e-ann-formals))
    (check-regexp-match #rx"expected binding identifiers" (exn-message e-ann-formals))
    (define ann-formals-stx (car (exn:fail:syntax-exprs e-ann-formals)))
    (check-equal? (syntax->datum ann-formals-stx) 123)
    (check-equal? (syntax-line ann-formals-stx) 4)
    (check-equal? (syntax-column ann-formals-stx) 18)

    ;; 3. Unannotated define-values: duplicate body name is reported BEFORE unresolved RHS
    (define e-unann-dup
      (capture-syntax-exn
       (string-append
        "#lang pre-racket/base\n"
        "(: bad (-> i32))\n"
        "(define (bad)\n"
        "  (define x 1)\n"
        "  (define-values (a x) unresolved-rhs)\n"
        "  a)\n")))
    (check-true (exn:fail:syntax? e-unann-dup))
    (check-regexp-match #rx"duplicate definition in body: x" (exn-message e-unann-dup))
    (define unann-dup-stx (car (exn:fail:syntax-exprs e-unann-dup)))
    (check-equal? (syntax->datum unann-dup-stx) 'x)
    (check-equal? (syntax-line unann-dup-stx) 5)
    (check-equal? (syntax-column unann-dup-stx) 20)

    ;; 4. Annotated define-values: duplicate body name is reported BEFORE unresolved RHS
    (define e-ann-dup
      (capture-syntax-exn
       (string-append
        "#lang pre-racket/base\n"
        "(: bad (-> i32))\n"
        "(define (bad)\n"
        "  (define x 1)\n"
        "  (define-values (x) : i32 unresolved-rhs)\n"
        "  x)\n")))
    (check-true (exn:fail:syntax? e-ann-dup))
    (check-regexp-match #rx"duplicate definition in body: x" (exn-message e-ann-dup))
    (define ann-dup-stx (car (exn:fail:syntax-exprs e-ann-dup)))
    (check-equal? (syntax->datum ann-dup-stx) 'x)
    (check-equal? (syntax-line ann-dup-stx) 5)
    (check-equal? (syntax-column ann-dup-stx) 18)

    ;; 5. Kernel tier rejects inline annotated define-values before formals/RHS checks
    (define e-kernel-ann
      (capture-syntax-exn
       (string-append
        "#lang pre-racket/kernel\n"
        "(: bad (→ i32))\n"
        "(define (bad)\n"
        "  (define-values (123) : i32 unresolved-rhs))\n")))
    (check-true (exn:fail:syntax? e-kernel-ann))
    (check-regexp-match #rx"not available in pre-racket/kernel" (exn-message e-kernel-ann))

    ;; 6. Multi-value arity mismatch on define-values is still rejected
    (define e-arity
      (capture-syntax-exn
       (string-append
        "#lang pre-racket/base\n"
        "(: bad (-> i32))\n"
        "(define (bad)\n"
        "  (define-values (a b c) (values 1 2))\n"
        "  a)\n")))
    (check-true (exn:fail:syntax? e-arity))
    (check-regexp-match #rx"expected 3|arity|values" (exn-message e-arity))

    ;; 7. Linear Box double-consumption across define-values preserves both source spans
    (define e-dv-double-box
      (capture-syntax-exn
       (string-append
        "#lang pre-racket/base\n"
        "(: bad (-> i32))\n"
        "(define (bad)\n"
        "  (define-values (b k) (values (put (ebox) 42) 1))\n"
        "  (define-values (eb1 v1) (take b))\n"
        "  (debox eb1)\n"
        "  (define-values (eb2 v2) (take b))\n"
        "  (debox eb2)\n"
        "  (i32+ (i32+ v1 v2) k))\n")))
    (check-true (exn:fail:syntax? e-dv-double-box))
    (check-regexp-match #rx"linear binding already consumed: b" (exn-message e-dv-double-box))
    (define dv-box-spans (exn:fail:syntax-exprs e-dv-double-box))
    (check-equal? (length dv-box-spans) 2)
    (check-equal? (syntax-line (car dv-box-spans)) 7)
    (check-equal? (syntax-column (car dv-box-spans)) 32)
    (check-equal? (syntax-line (cadr dv-box-spans)) 5)
    (check-equal? (syntax-column (cadr dv-box-spans)) 32))

  (test-case "wat-has-import? positive and negative controls with valid WAT modules"
    (define wat-with-import "(module (import \"env\" \"f\" (func)))")
    (define wat-without-import "(module (func (export \"import_helper\") (result i32) (i32.const 1)))")
    (check-true (wat-has-import? wat-with-import)
                "must detect a real WAT import declaration")
    (check-false (wat-has-import? wat-without-import)
                 "must not false-positive on valid WAT without imports")
    (when (and wat2wasm wasm-validate)
      (for ([wat-src (in-list (list wat-with-import wat-without-import))])
        (define tmp-dir (make-temporary-file "pre-racket-impctl-~a" 'directory))
        (dynamic-wind
          void
          (λ ()
            (define wat-path (build-path tmp-dir "c.wat"))
            (define wasm-path (build-path tmp-dir "c.wasm"))
            (call-with-output-file wat-path #:exists 'replace (λ (p) (display wat-src p)))
            (define-values (ok1 _o1 e1) (run-process wat2wasm (list (path->string wat-path) "-o" (path->string wasm-path))))
            (check-true ok1 e1)
            (define-values (ok2 _o2 e2) (run-process wasm-validate (list (path->string wasm-path))))
            (check-true ok2 e2))
          (λ () (delete-directory/files tmp-dir))))))
)
