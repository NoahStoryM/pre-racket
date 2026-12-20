#lang racket/base

(require racket/file
         racket/path
         racket/port
         racket/runtime-path
         racket/string
         racket/system
         rackunit
         pre-racket
         pre-racket/wasm-ir
         pre-racket/eval
         pre-racket/wat
         (only-in "support.rkt" require-or-find-wabt))

(define repo-root (collection-path "pre-racket"))

(define (run-tool tool . args)
  (define out (open-output-string))
  (define ok?
    (parameterize ([current-output-port out] [current-error-port out])
      (apply system* tool args)))
  (define output (get-output-string out))
  (unless ok?
    (fail-check (format "~a failed: ~a" tool output)))
  output)

(define (eval-lang-module source [source-name 'layer-test])
  (define links-path (make-temporary-file "pre-racket-links-~a.rktd"))
  (dynamic-wind
    void
    (λ ()
      (write-to-file (list (list "pre-racket" (path->string (simplify-path repo-root))))
                     links-path #:exists 'truncate)
      (parameterize ([current-library-collection-links
                      (cons links-path (current-library-collection-links))]
                     [current-namespace (make-base-namespace)]
                     [read-accept-reader #t])
        (define in (open-input-string source))
        (port-count-lines! in)
        (eval (read-syntax source-name in))
        (dynamic-require ''anonymous-module 'wat)))
    (λ () (delete-file links-path))))

(define (compile-and-run wat2wasm wasm-validate wasm-interp wat)
  (define dir (make-temporary-file "pre-racket-layer-wasm-~a" 'directory))
  (define text-path (build-path dir "program.wat"))
  (define binary-path (build-path dir "program.wasm"))
  (dynamic-wind
    void
    (λ ()
      (display-to-file wat text-path)
      (run-tool wat2wasm text-path "-o" binary-path)
      (when wasm-validate (run-tool wasm-validate binary-path))
      (string-split (run-tool wasm-interp "-V" "200000" "--run-all-exports" binary-path) "\n"))
    (λ () (delete-directory/files dir))))

(define kernel-source
  #<<SOURCE
#lang pre-racket/kernel

(struct false () #:type-name False)
(struct true () #:type-name True)
(struct point ([x : i32] [y : i32]) #:type-name Point)

(: bool->i32 (→ (⊕ False True) i32))
(define (bool->i32 b)
  (match b
    [(variant 0 f) (let-values ([() (false->values f)]) 0)]
    [(variant 1 t) (let-values ([() (true->values t)]) 1)]))

(: unwrap-sparse (-> (⊕ Nothing 0 i32) i32))
(define (unwrap-sparse s)
  (match s
    [(variant 2 n) n]))

(: kernel-probe (→ (Values i32 i32 i32)))
(define (kernel-probe)
  (let-values ([(eb) (ann (ebox) (EBox Point))])
    (let-values ([(b) (put eb (point 19 23))])
      (let-values ([(eb2 p) (take b)])
        (let-values ([(_) (debox eb2)])
          (let-values ([(x y) (point->values p)])
            (values (i32+ x y)
                    (if (s32< -1 0) (bool->i32 (variant 1 (true))) 0)
                    (unwrap-sparse (variant 2 7)))))))))
SOURCE
  )

(define base-source
  #<<SOURCE
#lang pre-racket/base

(define-type Bool (⊕ False True))
(struct false () #:type-name False)
(struct true () #:type-name True)
(struct point ([x : i32] [y : i32]) #:type-name Point)

(define-syntax-rule (inc-box b)
  (let*-values ([(eb v) (take b)])
    (put eb (i32+ v 1))))

(: bool->i32 (→ Bool i32))
(define (bool->i32 b)
  (match+ b
    [(false) 0]
    [(true) 1]))

(: fin->i32 (→ 3 i32))
(define (fin->i32 t)
  (match+ t
    [u 10]
    [u 20]
    [u 30]))

(: sum-boxed-point (→ (Box Point) i32))
(define (sum-boxed-point bp)
  (let ([val 10])
    (let-values ([(eb p) (take bp)])
      (match p
        [(point x y) (debox eb) (i32+ val (i32+ x y))]))))

(: sum-via-match-let (→ (Box Point) i32))
(define (sum-via-match-let bp)
  (match-let*-values ([(eb (point x y)) (take bp)]
                      [(_) (debox eb)])
    (match-let* ([(point a b) (point x y)])
      (cond
        [(or (s32< a 0) (not (and (i32= a 19) (s32> b 0)))) 0]
        [(and (i32= a 19) (i32= b 23)) (i32+ a b)]
        [else 999]))))

(: base-probe (→ (Values i32 i32 i32 i32 i32)))
(define (base-probe)
  (let*-values ([(p) (point-put (ebox) 3 4)]
                [(p old-x) (point-swap-x p 10)]
                [(p cur-x) (point-x p)]
                [(p) (point-set-y p 20)]
                [(eb fx fy) (point-take p)]
                [(_) (debox eb)]
                [(b) (inc-box (put (ebox) 41))]
                [(b v1) (peek b)]
                [(b v2) (swap b 99)]
                [(eb2 v3) (take b)])
    (void)
    (debox eb2)
    (values (i32+ (i32+ old-x cur-x) (i32+ fx fy))
            (i32+ v1 (i32+ v2 v3))
            (i32+ (bool->i32 (variant 1 (true)))
               (fin->i32 (variant 2 (list))))
            (sum-boxed-point (put (ebox) (point 11 21)))
            (sum-via-match-let (put (ebox) (point 19 23))))))
SOURCE
  )

(define main-source
  #<<SOURCE
#lang pre-racket

(struct none () #:type-name None)
(struct ([a : Word]) some ([value : a]) #:type-name Some)
(define-type (Option a) (Box (⊕ None (Some a))))

(: main-probe (→ i32))
(define (main-probe)
  (let-values ([(eb v) (take (ann (put (ebox) (variant 1 (some 42))) (Option i32)))])
    (match+ v
      [(none) (debox eb) 0]
      [(some x) (debox eb) x])))
SOURCE
  )

(module+ test
  (define-values (wat2wasm wasm-validate wasm-interp)
    (require-or-find-wabt "layers Path C checks"))

  (test-case "#lang pre-racket/kernel compiles pure kernel programs and runs via WABT when available"
    (define wat (eval-lang-module kernel-source))
    (check-regexp-match #rx"export \"kernel-probe\"" wat)
    (when (and wat2wasm wasm-interp)
      (check-equal? (compile-and-run wat2wasm wasm-validate wasm-interp wat)
                    '("kernel-probe() => i32:42, i32:1, i32:7"))))

  (test-case "#lang pre-racket/kernel rejects base-only and main-only forms with clear tier diagnostics"
    (define (reject-kernel label pattern source)
      (check-exn (λ (exn)
                   (and (exn:fail:syntax? exn)
                        (regexp-match? pattern (exn-message exn))))
                 (λ () (eval-lang-module source))
                 label))
    (reject-kernel "let in kernel" #rx"let is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(: f (→ i32))\n(define (f) (let ([x 1]) x))")
    (reject-kernel "let* in kernel" #rx"let[*] is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(: f (→ i32))\n(define (f) (let* ([x 1]) x))")
    (reject-kernel "let*-values in kernel" #rx"let[*]-values is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(: f (→ i32))\n(define (f) (let*-values ([(x) 1]) x))")
    (reject-kernel "begin in kernel" #rx"begin is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(: f (→ i32))\n(define (f) (begin (values) 1))")
    (reject-kernel "cond in kernel" #rx"cond is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(: f (→ i32))\n(define (f) (cond [else 1]))")
    ;; void and void->values are kernel primitives in v0.3
    (reject-kernel "not in kernel" #rx"not is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(: f (→ Boolean))\n(define (f) (not #f))")
    (reject-kernel "and in kernel" #rx"and is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(: f (→ Boolean))\n(define (f) (and #t #f))")
    (reject-kernel "or in kernel" #rx"or is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(: f (→ Boolean))\n(define (f) (or #f #t))")
    (reject-kernel "define-syntax-rule in kernel" #rx"define-syntax-rule is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(define-syntax-rule (m x) x)\n(: f (→ i32))\n(define (f) 1)")
    (reject-kernel "absurd in kernel" #rx"absurd is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(: f (→ (⊕ 0 i32) i32))\n(define (f s) (match s [(variant 0 z) (absurd z)] [(variant 1 x) x]))")
    (reject-kernel "match/values in kernel" #rx"match/values is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(: f (→ (⊕ i32 1) i32))\n(define (f s) (match/values s [(x) x] [(u) 0]))")
    (reject-kernel "define-syntax in kernel" #rx"define-syntax is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(define-syntax m (syntax-rules () [(_) 1]))\n(: f (→ i32))\n(define (f) 1)")
    (reject-kernel "define-type in kernel" #rx"define-type is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(define-type Int i32)\n(: f (→ Int))\n(define (f) 1)")
    (reject-kernel "finite type literal in kernel" #rx"finite type literal 2 is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(: f (→ 2))\n(define (f) (variant 0 (list)))")
    (reject-kernel "swap in kernel" #rx"swap is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(: f (→ (Box i32) (Values (Box i32) i32)))\n(define (f b) (swap b 1))")
    (reject-kernel "peek in kernel" #rx"peek is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(: f (→ (Box i32) (Values (Box i32) i32)))\n(define (f b) (peek b))")
    (reject-kernel "struct-put in kernel" #rx"point-put is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(struct point ([x : i32] [y : i32]) #:type-name Point)\n(: f (→ (Box Point)))\n(define (f) (point-put (ebox) 1 2))")
    (reject-kernel "struct field read in kernel" #rx"point-x is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(struct point ([x : i32] [y : i32]) #:type-name Point)\n(: f (→ (Box Point) (Values (Box Point) i32)))\n(define (f p) (point-x p))")
    (reject-kernel "struct field name collision is enforced in kernel for source compatibility" #rx"function name conflicts with a nominal operation"
                   "#lang pre-racket/kernel\n(struct point ([x : i32] [y : i32]) #:type-name Point)\n(: point-x (→ Point i32))\n(define (point-x p) (let-values ([(x y) (point->values p)]) x))")
    (reject-kernel "match in kernel" #rx"in pre-racket/kernel, match clauses must be"
                   "#lang pre-racket/kernel\n(struct p ([x : i32]))\n(: f (→ p i32))\n(define (f v) (match v [(p x) x]))")
    (reject-kernel "match-let* in kernel" #rx"match-let[*] is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(struct p ([x : i32]))\n(: f (→ p i32))\n(define (f v) (match-let* ([(p x) v]) x))")
    (reject-kernel "match-let*-values in kernel" #rx"match-let[*]-values is not available in pre-racket/kernel"
                   "#lang pre-racket/kernel\n(struct p ([x : i32]))\n(: f (→ (Box p) i32))\n(define (f b) (match-let*-values ([(eb (p x)) (take b)]) (debox eb) x))"))

  (test-case "#lang pre-racket/base compiles base programs and runs via WABT when available"
    (define wat (eval-lang-module base-source))
    (check-regexp-match #rx"export \"base-probe\"" wat)
    (when (and wat2wasm wasm-interp)
      (check-equal? (compile-and-run wat2wasm wasm-validate wasm-interp wat)
                    '("base-probe() => i32:43, i32:183, i32:31, i32:42, i32:42"))))

  (test-case "Retired enum, match/enum, and built-in match/box are no longer recognized forms"
    (define (reject-retired label source)
      (check-exn exn:fail:syntax?
                 (λ () (eval-lang-module source))
                 label))
    (for ([lang (in-list '("#lang pre-racket/kernel" "#lang pre-racket/base" "#lang pre-racket"))])
      (reject-retired (format "enum in ~a" lang)
                      (format "~a\n(enum Option (none) (some i32))\n(: f (→ i32))\n(define (f) 0)" lang))
      (reject-retired (format "match/enum in ~a" lang)
                      (format "~a\n(struct point ([x : i32] [y : i32]) #:type-name Point)\n(: f (→ (Box Point) i32))\n(define (f p) (match/enum [eb p] [(point x y) (debox eb) (i32+ x y)]))" lang))
      (reject-retired (format "built-in match/box in ~a" lang)
                      (format "~a\n(struct point ([x : i32] [y : i32]) #:type-name Point)\n(: f (→ (Box Point) i32))\n(define (f p) (match/box [eb p] [(point x y) (debox eb) (i32+ x y)]))" lang))))

  (test-case "#lang pre-racket accepts full tower including struct + Box (⊕ ...) + match"
    (define wat (eval-lang-module main-source))
    (check-regexp-match #rx"export \"main-probe\"" wat)
    (when (and wat2wasm wasm-interp)
      (check-equal? (compile-and-run wat2wasm wasm-validate wasm-interp wat)
                    '("main-probe() => i32:42"))))

  (test-case "Programmatic compile-pre-racket-checked supports #:tier 'kernel and #:tier 'base"
    (define kernel-checked
      (compile-pre-racket-checked
       (map (λ (f) (datum->syntax #f f))
            '((struct point ([x : i32] [y : i32]) #:type-name Point)
              (: probe (→ i32))
              (define (probe)
                (let-values ([(x y) (point->values (point 20 22))])
                  (i32+ x y)))))
       #:tier 'kernel))
    (check-equal? (eval-pre-racket-export kernel-checked 'probe)
                  (eval-ok '(42)))
    (define kernel-wasm
      (compile-pre-racket-wasm
       (map (λ (f) (datum->syntax #f f))
            '((struct point ([x : i32] [y : i32]) #:type-name Point)
              (: probe (→ i32))
              (define (probe)
                (let-values ([(x y) (point->values (point 20 22))])
                  (i32+ x y)))))
       #:tier 'kernel))
    (check-true (wasm-module? kernel-wasm))
    (check-regexp-match #rx"export \"probe\"" (wasm-module->wat kernel-wasm)))

  (test-case "#lang pre-racket/kernel accepts i32 bit-manipulation primitives and reserves their names"
    (define kernel-bits-source
      #<<SOURCE
#lang pre-racket/kernel

(: kernel-bits-probe (→ (Values i32 i32 i32 i32 i32)))
(define (kernel-bits-probe)
  (values (i32clz 1)
          (i32ctz -2147483648)
          (i32popcnt -1)
          (i32rotl 1 -1)
          (i32rotr -2147483648 -1)))
SOURCE
      )
    (define wat (eval-lang-module kernel-bits-source))
    (for ([op (in-list '("i32.clz" "i32.ctz" "i32.popcnt" "i32.rotl" "i32.rotr"))])
      (check-true (string-contains? wat op) (format "expected ~a in kernel WAT" op)))
    (when (and wat2wasm wasm-interp)
      (check-equal? (compile-and-run wat2wasm wasm-validate wasm-interp wat)
                    '("kernel-bits-probe() => i32:31, i32:31, i32:32, i32:2147483648, i32:1")))
    (for ([reserved (in-list '(i32clz i32ctz i32popcnt i32rotl i32rotr))])
      (check-exn #rx"cannot redefine a primitive"
                 (λ ()
                   (eval-lang-module
                    (format "#lang pre-racket/kernel\n(: ~a (→ i32))\n(define (~a) 0)"
                            reserved reserved)))
                 (format "kernel rejects defining reserved primitive ~a" reserved))
      (check-exn #rx"reserved structure identifier"
                 (λ ()
                   (eval-lang-module
                    (format "#lang pre-racket/kernel\n(struct ~a ([x : i32]))\n(: f (→ i32))\n(define (f) 0)"
                            reserved)))
                 (format "kernel rejects struct named ~a" reserved)))))
