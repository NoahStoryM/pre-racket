#lang racket/base

(require racket/file
         racket/list
         racket/match
         racket/port
         racket/runtime-path
         racket/string
         racket/system
         rackunit
         pre-racket/eval
         pre-racket
         pre-racket/private/lower
         pre-racket/private/wasm-ir
         pre-racket/private/wat
         "support.rkt")

(define (collect-mem-offsets instrs op)
  (let walk ([xs instrs])
    (append*
     (for/list ([ins (in-list xs)])
       (match ins
         [`(,head) #:when (eq? head op) (list 0)]
         [`(,head ,off-sym)
          #:when (and (eq? head op) (symbol? off-sym))
          (define m (regexp-match #rx"^offset=([0-9]+)$" (symbol->string off-sym)))
          (list (if m (string->number (cadr m)) 0))]
         [`(if ,_ ... (then ,t ...) (else ,e ...)) (append (walk t) (walk e))]
         [`(if ,_ ... (then ,t ...)) (walk t)]
         [`(block ,_ (result ,_ ...) ,body ...) (walk body)]
         [`(block ,_ ,body ...) (walk body)]
         [`(loop ,_ (result ,_ ...) ,body ...) (walk body)]
         [`(loop ,_ ,body ...) (walk body)]
         [_ '()])))))

(define (func-body-by-id mod id)
  (wasm-func-body
   (findf (λ (f) (eq? (wasm-func-id f) id)) (wasm-module-functions mod))))

(define (run-wabt-exports wat2wasm wasm-validate wasm-interp mod)
  (define dir (make-temporary-file "pre-racket-mw-~a" 'directory))
  (define wat-path (build-path dir "prog.wat"))
  (define wasm-path (build-path dir "prog.wasm"))
  (dynamic-wind
    void
    (λ ()
      (display-to-file (wasm-module->wat mod) wat-path #:exists 'truncate)
      (define (run exe . args)
        (define out (open-output-string))
        (define ok?
          (parameterize ([current-output-port out]
                         [current-error-port out]
                         [current-input-port (open-input-string "")])
            (apply system* exe args)))
        (unless ok? (fail-check (format "~a failed: ~a" exe (get-output-string out))))
        (get-output-string out))
      (run wat2wasm (path->string wat-path) "-o" (path->string wasm-path))
      (run wasm-validate (path->string wasm-path))
      (define out (run wasm-interp "--run-all-exports" (path->string wasm-path)))
      (for/hash ([line (in-list (string-split out "\n"))]
                 #:when (regexp-match? #rx"^[^()]+\\(\\) =>" line))
        (match-define (list _ name rhs) (regexp-match #rx"^([^()]+)\\(\\) =>(.*)$" line))
        (define rhs* (string-trim rhs))
        (define vals
          (if (string=? rhs* "")
              '()
              (for/list ([p (in-list (string-split rhs* ","))])
                (define m (regexp-match #rx"i32:(-?[0-9]+)" (string-trim p)))
                (define n (string->number (cadr m)))
                (if (>= n #x80000000) (- n #x100000000) n))))
        (values name (eval-ok vals))))
    (λ () (delete-directory/files dir))))

(module+ test
  (test-case "Tagged match->put writeback elision (Issue #46): opt-on elides proven unchanged tag/fields, opt-off unchanged, conservative fallbacks"
    (define prog
      '((struct nil () #:type-name Nil)
        (struct ([a : Word]) lcons ([head : a] [tail : (Listof a)]) #:type-name Cons)
        (define-type (Listof a) (Box (⊕ Nil (Cons a))))
        (struct pair ([x : i32] [y : i32]) #:type-name Pair)
        (struct triple ([x : i32] [y : i32] [z : i32]) #:type-name Triple)
        (define-type Wide (Box (⊕ Nil Pair Triple)))
        (struct box-a ([x : i32] [y : i32]) #:type-name BoxA)
        (struct box-b ([x : i32] [y : i32]) #:type-name BoxB)
        (define-type SameWidth (Box (⊕ BoxA BoxB)))

        (: helper-i32 (→ i32 i32))
        (define (helper-i32 n) (i32+ n 1))

        (: helper-list (→ (Listof i32) (Listof i32)))
        (define (helper-list xs) xs)

        (: drain-list (→ (Listof i32) i32))
        (define (drain-list xs)
          (let-values ([(eb v) (take xs)])
            (match+ v
              [(nil) (debox eb) 0]
              [(lcons _h t) (debox eb) (drain-list t)])))

        ;; Positive 1: Arena rev_onto pattern -> opt-on: 2 loads (0, 8), 1 store (8); opt-off: 3 loads, 3 stores.
        (: rev-onto (→ (Listof i32) (Listof i32) (Listof i32)))
        (define (rev-onto xs acc)
          (let-values ([(eb v) (take xs)])
            (match+ v
              [(nil) (debox eb) acc]
              [(lcons h t) (rev-onto t (put eb (variant 1 (lcons h acc))))])))

        ;; Positive 2: full identity writeback -> Cons arm emits 0 stores; Nil arm conservatively writes padding (4, 8).
        (: identity-cons (→ (Listof i32) (Listof i32)))
        (define (identity-cons xs)
          (let-values ([(eb v) (take xs)])
            (match+ v
              [(nil) (put eb (variant 0 (nil)))]
              [(lcons h t) (put eb (variant 1 (lcons h t)))])))

        ;; Positive 3: update head only -> opt-on: Cons arm writes only offset 4 (loads 0, 4).
        (: bump-head (→ (Listof i32) (Listof i32)))
        (define (bump-head xs)
          (let-values ([(eb v) (take xs)])
            (match+ v
              [(nil) (debox eb) (put (ann (ebox) (Empty-Boxof (⊕ Nil (Cons i32)))) (variant 0 (nil)))]
              [(lcons h t) (put eb (variant 1 (lcons (i32+ h 1) t)))])))

        ;; Positive 4: unfused take + pure let + match -> opt-on elides tag & tail in Cons arm; opt-off keeps all 6 stores.
        (: unfused-pure-update (→ (Listof i32) i32 (Listof i32)))
        (define (unfused-pure-update xs n)
          (let-values ([(eb v) (take xs)])
            (let ([k (i32+ n 1)])
              (match+ v
                [(nil) (put eb (variant 0 (nil)))]
                [(lcons h t) (put eb (variant 1 (lcons (i32+ h k) t)))]))))

        ;; Positive 5: narrow arm in 3-arm sum with padding slot -> elides tag & x, keeps y (8) AND conservative padding (12).
        (: bump-pair-y-wide (→ Wide Wide))
        (define (bump-pair-y-wide w)
          (let-values ([(eb v) (take w)])
            (match+ v
              [(nil) (debox eb) (put (ann (ebox) (Empty-Boxof (⊕ Nil Pair Triple))) (variant 0 (nil)))]
              [(pair x y) (put eb (variant 1 (pair x (i32+ y 1))))]
              [(triple x y z) (put eb (variant 2 (triple x y z)))])))

        ;; Negative 1: tag change to narrower variant (Pair -> Nil) -> must write all 3 slots (0, 4, 8).
        (: switch-pair-to-nil (→ (Box (⊕ Nil Pair)) (Box (⊕ Nil Pair))))
        (define (switch-pair-to-nil b)
          (let-values ([(eb v) (take b)])
            (match+ v
              [(nil) (debox eb) (put (ann (ebox) (Empty-Boxof (⊕ Nil Pair))) (variant 0 (nil)))]
              [(pair _x _y) (put eb (variant 0 (nil)))])))

        ;; Negative 2: tag change across same-width variants (BoxA -> BoxB) -> tag store (offset 0) MUST be kept.
        (: switch-a-to-b-same-fields (→ SameWidth SameWidth))
        (define (switch-a-to-b-same-fields s)
          (let-values ([(eb v) (take s)])
            (match+ v
              [(box-a x y) (put eb (variant 1 (box-b x y)))]
              [(box-b x y) (put eb (variant 1 (box-b x y)))])))

        ;; Negative 3: tag change + field swap (BoxA(x,y) -> BoxB(y,x)) -> all 3 stores (0, 4, 8).
        (: switch-a-to-b-swap (→ SameWidth SameWidth))
        (define (switch-a-to-b-swap s)
          (let-values ([(eb v) (take s)])
            (match+ v
              [(box-a x y) (put eb (variant 1 (box-b y x)))]
              [(box-b x y) (put eb (variant 1 (box-b x y)))])))

        ;; Negative 4: same tag, swapped fields (BoxA(x,y) -> BoxA(y,x)) -> tag elided, both fields stored (4, 8).
        (: swap-a-fields (→ SameWidth SameWidth))
        (define (swap-a-fields s)
          (let-values ([(eb v) (take s)])
            (match+ v
              [(box-a x y) (put eb (variant 0 (box-a y x)))]
              [(box-b x y) (put eb (variant 1 (box-b x y)))])))

        ;; Negative 5: unknown destination EBox (different box parameter) -> all 3 stores (0, 4, 8) in both arms.
        (: write-to-other-ebox (→ SameWidth (Empty-Boxof (⊕ BoxA BoxB)) SameWidth))
        (define (write-to-other-ebox s other-eb)
          (let-values ([(eb v) (take s)])
            (match+ v
              [(box-a x y) (debox eb) (put other-eb (variant 0 (box-a x y)))]
              [(box-b x y) (debox eb) (put other-eb (variant 1 (box-b x y)))])))

        ;; Negative 6: debox + fresh ebox reallocation -> all 3 stores (0, 4, 8).
        (: realloc-in-arm (→ SameWidth SameWidth))
        (define (realloc-in-arm s)
          (let-values ([(eb v) (take s)])
            (match+ v
              [(box-a x y) (debox eb) (put (ann (ebox) (Empty-Boxof (⊕ BoxA BoxB))) (variant 0 (box-a x y)))]
              [(box-b x y) (put eb (variant 1 (box-b x y)))])))

        ;; Negative 7: intervening user call before put -> facts invalidated, all 3 stores (0, 4, 8).
        (: call-before-put (→ SameWidth SameWidth))
        (define (call-before-put s)
          (let-values ([(eb v) (take s)])
            (match+ v
              [(box-a x y)
               (let ([_z (helper-i32 x)])
                 (put eb (variant 0 (box-a x y))))]
              [(box-b x y) (put eb (variant 1 (box-b x y)))])))

        ;; Negative 8: impure call inside put operand -> bails out of elision, all 3 stores (0, 4, 8).
        (: impure-operand-put (→ (Listof i32) (Listof i32)))
        (define (impure-operand-put xs)
          (let-values ([(eb v) (take xs)])
            (match+ v
              [(nil) (debox eb) (put (ann (ebox) (Empty-Boxof (⊕ Nil (Cons i32)))) (variant 0 (nil)))]
              [(lcons h t) (put eb (variant 1 (lcons h (helper-list t))))])))

        ;; Negative 9: intervening user call between take and unfused match -> facts wiped, all 3 stores (0, 4, 8).
        (: call-between-take-and-match (→ SameWidth SameWidth))
        (define (call-between-take-and-match s)
          (let-values ([(eb v) (take s)])
            (let ([_z (helper-i32 0)])
              (match+ v
                [(box-a x y) (put eb (variant 0 (box-a x y)))]
                [(box-b x y) (put eb (variant 1 (box-b x y)))]))))

        ;; Negative 10: unfused take + pure let + match with impure call in arm before put -> all 3 stores (0, 4, 8).
        (: unfused-impure-arm (→ (Listof i32) (Listof i32) i32 (Listof i32)))
        (define (unfused-impure-arm xs acc n)
          (let-values ([(eb v) (take xs)])
            (let ([_k (i32+ n 1)])
              (match+ v
                [(nil) (debox eb) acc]
                [(lcons h t)
                 (let ([_d (drain-list t)])
                   (put eb (variant 1 (lcons h acc))))]))))

        ;; SSA / set! 1: set! updates a Copy binder before tagged-shell reconstruction ->
        ;; tag (0) and unchanged y (8) elided, updated x (4) stored via version-locals.
        (: set-bang-before-put (→ (Box (⊕ Nil Pair)) (Box (⊕ Nil Pair))))
        (define (set-bang-before-put b)
          (let-values ([(eb v) (take b)])
            (match+ v
              [(nil) (debox eb) (put (ann (ebox) (Empty-Boxof (⊕ Nil Pair))) (variant 0 (nil)))]
              [(pair x y)
               (set! x (i32+ x 10))
               (put eb (variant 1 (pair x y)))])))

        ;; SSA / set! 2: earlier payload operand advances Copy binder via set!, later payload reads bare var x ->
        ;; tag (0) elided, both payload slots (4, 8) lowered left-to-right and stored.
        (: set-bang-in-earlier-arg (→ (Box (⊕ Nil Pair)) (Box (⊕ Nil Pair))))
        (define (set-bang-in-earlier-arg b)
          (let-values ([(eb v) (take b)])
            (match+ v
              [(nil) (debox eb) (put (ann (ebox) (Empty-Boxof (⊕ Nil Pair))) (variant 0 (nil)))]
              [(pair x y)
               (put eb (variant 1 (pair (begin (set! x (i32+ x 10)) (i32+ y 1)) x)))])))))

    (define checked (compile-datums-checked prog))
    (define mod-on (lower-to-wasm checked #:opt? #t))
    (define mod-off (lower-to-wasm checked #:opt? #f))

    ;; Arena rev-onto: opt-on -> 2 loads (0, 8), 1 store (8); opt-off -> 3 loads (0, 4, 8), 3 stores (0, 4, 8).
    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$rev-onto) 'i32.load) '(0 8))
    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$rev-onto) 'i32.store) '(8))
    (check-equal? (collect-mem-offsets (func-body-by-id mod-off '$rev-onto) 'i32.load) '(0 4 8))
    (check-equal? (collect-mem-offsets (func-body-by-id mod-off '$rev-onto) 'i32.store) '(0 4 8))

    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$identity-cons) 'i32.load) '(0))
    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$identity-cons) 'i32.store) '(4 8))

    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$bump-head) 'i32.load) '(0 4))
    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$bump-head) 'i32.store) '(0 4 8 4))

    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$unfused-pure-update) 'i32.store) '(4 8 4))
    (check-equal? (collect-mem-offsets (func-body-by-id mod-off '$unfused-pure-update) 'i32.store) '(0 4 8 0 4 8))

    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$bump-pair-y-wide) 'i32.store)
                  '(0 4 8 12 8 12))

    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$switch-pair-to-nil) 'i32.store) '(0 4 8 0 4 8))
    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$switch-a-to-b-same-fields) 'i32.store) '(0))
    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$switch-a-to-b-swap) 'i32.store) '(0 4 8))
    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$swap-a-fields) 'i32.store) '(4 8))
    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$write-to-other-ebox) 'i32.store) '(0 4 8 0 4 8))
    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$realloc-in-arm) 'i32.store) '(0 4 8))
    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$call-before-put) 'i32.store) '(0 4 8))
    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$impure-operand-put) 'i32.store) '(0 4 8 0 4 8))
    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$call-between-take-and-match) 'i32.store) '(0 4 8 0 4 8))
    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$unfused-impure-arm) 'i32.store) '(0 4 8))
    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$set-bang-before-put) 'i32.store) '(0 4 8 4))
    (check-equal? (collect-mem-offsets (func-body-by-id mod-off '$set-bang-before-put) 'i32.store) '(0 4 8 0 4 8))
    (check-equal? (collect-mem-offsets (func-body-by-id mod-on '$set-bang-in-earlier-arg) 'i32.store) '(0 4 8 4 8))
    (check-equal? (collect-mem-offsets (func-body-by-id mod-off '$set-bang-in-earlier-arg) 'i32.store) '(0 4 8 0 4 8)))

  (test-case "Path A ↔ Path C WABT equivalence (opt-off & opt-on) for tagged match->put writeback elision"
    (define-values (wat2wasm wasm-validate wasm-interp)
      (require-or-find-wabt "match-writeback Path C WABT checks"))
    (define checked
      (compile-datums-checked
       '((struct nil () #:type-name Nil)
         (struct ([a : Word]) lcons ([head : a] [tail : (Listof a)]) #:type-name Cons)
         (define-type (Listof a) (Box (⊕ Nil (Cons a))))
         (struct box-a ([x : i32] [y : i32]) #:type-name BoxA)
         (struct box-b ([x : i32] [y : i32]) #:type-name BoxB)
         (define-type SameWidth (Box (⊕ BoxA BoxB)))

         (: mk-nil (→ (Listof i32)))
         (define (mk-nil)
           (put (ann (ebox) (Empty-Boxof (⊕ Nil (Cons i32)))) (variant 0 (nil))))

         (: mk-cons (→ i32 (Listof i32) (Listof i32)))
         (define (mk-cons h t)
           (put (ann (ebox) (Empty-Boxof (⊕ Nil (Cons i32)))) (variant 1 (lcons h t))))

         (: rev-onto (→ (Listof i32) (Listof i32) (Listof i32)))
         (define (rev-onto xs acc)
           (let-values ([(eb v) (take xs)])
             (match+ v
               [(nil) (debox eb) acc]
               [(lcons h t) (rev-onto t (put eb (variant 1 (lcons h acc))))])))

         (: drain-base10 (→ (Listof i32) i32 i32))
         (define (drain-base10 xs acc)
           (let-values ([(eb v) (take xs)])
             (match+ v
               [(nil) (debox eb) acc]
               [(lcons h t) (debox eb) (drain-base10 t (i32+ (i32* acc 10) h))])))

         (: switch-and-swap (→ SameWidth SameWidth))
         (define (switch-and-swap s)
           (let-values ([(eb v) (take s)])
             (match+ v
               [(box-a x y) (put eb (variant 1 (box-b y x)))]
               [(box-b x y) (put eb (variant 0 (box-a (i32+ x 1) y)))])))

         (: read-same-width (→ SameWidth (Values i32 i32 i32)))
         (define (read-same-width s)
           (let-values ([(eb v) (take s)])
             (match+ v
               [(box-a x y) (debox eb) (values 0 x y)]
               [(box-b x y) (debox eb) (values 1 x y)])))

         (: writeback-probe (→ (Values i32 i32 i32 i32)))
         (define (writeback-probe)
           (let* ([xs (mk-cons 1 (mk-cons 2 (mk-cons 3 (mk-nil))))]
                  [rev-num (drain-base10 (rev-onto xs (mk-nil)) 0)]
                  [s0 (put (ann (ebox) (Empty-Boxof (⊕ BoxA BoxB))) (variant 0 (box-a 10 20)))]
                  [s1 (switch-and-swap s0)]
                  [s2 (switch-and-swap s1)])
             (let-values ([(tag x y) (read-same-width s2)])
               (values rev-num tag x y))))

         (: unfused-probe (→ (Values i32 i32 i32)))
         (define (unfused-probe)
           (let ([s0 (put (ann (ebox) (Empty-Boxof (⊕ BoxA BoxB))) (variant 0 (box-a 10 20)))])
             (let-values ([(eb v) (take s0)])
               (let ([k (i32+ 5 6)])
                 (let ([s1 (match+ v
                             [(box-a x y) (put eb (variant 0 (box-a x (i32+ y k))))]
                             [(box-b x y) (put eb (variant 1 (box-b x y)))])])
                   (read-same-width s1))))))

         (: set-bang-before-put-probe (→ (Values i32 i32 i32)))
         (define (set-bang-before-put-probe)
           (let ([s0 (put (ann (ebox) (Empty-Boxof (⊕ BoxA BoxB))) (variant 0 (box-a 3 7)))])
             (let-values ([(eb v) (take s0)])
               (let ([s1 (match+ v
                           [(box-a x y)
                            (set! x (i32+ x 10))
                            (put eb (variant 0 (box-a x y)))]
                           [(box-b x y) (put eb (variant 1 (box-b x y)))])])
                 (read-same-width s1)))))

         (: set-bang-in-arg-probe (→ (Values i32 i32 i32)))
         (define (set-bang-in-arg-probe)
           (let ([s0 (put (ann (ebox) (Empty-Boxof (⊕ BoxA BoxB))) (variant 0 (box-a 3 7)))])
             (let-values ([(eb v) (take s0)])
               (let ([s1 (match+ v
                           [(box-a x y)
                            (put eb (variant 0 (box-a (begin (set! x (i32+ x 10)) (i32+ y 1)) x)))]
                           [(box-b x y) (put eb (variant 1 (box-b x y)))])])
                 (read-same-width s1))))))))

    (define path-a (eval-pre-racket-exports checked))
    (check-equal? (cdr (assoc "writeback-probe" path-a)) (eval-ok '(321 0 21 10)))
    (check-equal? (cdr (assoc "unfused-probe" path-a)) (eval-ok '(0 10 31)))
    (check-equal? (cdr (assoc "set-bang-before-put-probe" path-a)) (eval-ok '(0 13 7)))
    (check-equal? (cdr (assoc "set-bang-in-arg-probe" path-a)) (eval-ok '(0 8 13)))

    (when (and wat2wasm wasm-validate wasm-interp)
      (for ([opt? (in-list '(#f #t))])
        (define mod (lower-to-wasm checked #:opt? opt?))
        (define path-c (run-wabt-exports wat2wasm wasm-validate wasm-interp mod))
        (for ([entry (in-list path-a)])
          (check-equal? (hash-ref path-c (car entry) 'missing)
                        (cdr entry)
                        (format "opt?=~a Path A ↔ Path C mismatch for ~a" opt? (car entry))))))))

(define mw-repo-root (collection-path "pre-racket"))

(define (eval-lang-source src)
  (define in (open-input-string src))
  (port-count-lines! in)
  (define stx
    (parameterize ([read-accept-reader #t])
      (read-syntax 'match-shared-test in)))
  (define ns (make-base-namespace))
  (parameterize ([current-namespace ns]
                 [current-load-relative-directory mw-repo-root])
    (eval stx)))

(define (compile-lang-source-wat src #:opt? [opt? #t])
  ;; Exercise the real #lang module entry point first.
  (eval-lang-source src)
  (define in (open-input-string src))
  (port-count-lines! in)
  (define first-line (string-trim (read-line in)))
  (define tier
    (cond
      [(equal? first-line "#lang pre-racket/base") 'base]
      [(equal? first-line "#lang pre-racket") 'main]
      [(equal? first-line "#lang pre-racket/kernel") 'kernel]
      [else (error 'compile-lang-source-wat "unexpected header: ~a" first-line)]))
  (define forms (port->list (λ (p) (read-syntax 'match-shared-test p)) in))
  (compile-pre-racket forms #:tier tier #:opt? opt?))

(define (check-lang-syntax-error! label src msg-rx expected-datum expected-line)
  (test-case label
    (define caught #f)
    (with-handlers ([exn:fail:syntax? (λ (e) (set! caught e))])
      (eval-lang-source src))
    (check-true (exn:fail:syntax? caught) (format "expected syntax error for ~a" label))
    (check-regexp-match msg-rx (exn-message caught))
    (define exprs (exn:fail:syntax-exprs caught))
    (check-true (pair? exprs) "expected non-empty exn:fail:syntax-exprs")
    (define primary (car exprs))
    (check-equal? (syntax->datum primary) expected-datum)
    (check-equal? (syntax-line primary) expected-line)))

(define (check-wat-wabt! wat wat2wasm wasm-validate wasm-interp expected-alist)
  ;; Positive control for PCRE zero-import regex before asserting zero imports on WAT.
  (check-regexp-match #px"\\(import\\b" "(module (import \"env\" \"f\" (func)))")
  (check-false (regexp-match? #px"\\(import\\b" wat) "generated WAT must have zero runtime imports")
  (when (and wat2wasm wasm-validate wasm-interp)
    (define dir (make-temporary-file "pre-racket-ms-~a" 'directory))
    (define wat-path (build-path dir "prog.wat"))
    (define wasm-path (build-path dir "prog.wasm"))
    (dynamic-wind
      void
      (λ ()
        (display-to-file wat wat-path #:exists 'truncate)
        (define (run exe . args)
          (define out (open-output-string))
          (define ok?
            (parameterize ([current-output-port out]
                           [current-error-port out]
                           [current-input-port (open-input-string "")])
              (apply system* exe args)))
          (unless ok? (fail-check (format "~a failed: ~a" exe (get-output-string out))))
          (get-output-string out))
        (run wat2wasm (path->string wat-path) "-o" (path->string wasm-path))
        (run wasm-validate (path->string wasm-path))
        (define out (run wasm-interp "--run-all-exports" (path->string wasm-path)))
        (define results
          (for/hash ([line (in-list (string-split out "\n"))]
                     #:when (regexp-match? #rx"^[^()]+\\(\\) =>" line))
            (match-define (list _ name rhs) (regexp-match #rx"^([^()]+)\\(\\) =>(.*)$" line))
            (define rhs* (string-trim rhs))
            (define vals
              (if (string=? rhs* "")
                  '()
                  (for/list ([p (in-list (string-split rhs* ","))])
                    (define m (regexp-match #rx"i32:(-?[0-9]+)" (string-trim p)))
                    (define n (string->number (cadr m)))
                    (if (>= n #x80000000) (- n #x100000000) n))))
            (values name (eval-ok vals))))
        (for ([entry (in-list expected-alist)])
          (check-equal? (hash-ref results (car entry) 'missing)
                        (cdr entry)
                        (format "WABT mismatch for ~a" (car entry)))))
      (λ () (delete-directory/files dir)))))

(module+ test
  (define-values (wat2wasm* wasm-validate* wasm-interp*)
    (require-or-find-wabt "shared match/match+ arm expansion checks"))

  ;; 1. Malformed and empty arms via real #lang pre-racket/base reader (exact spans) and compile API
  (check-lang-syntax-error!
   "real reader: (match) missing scrutinee preserves match diagnostic and span"
   "#lang pre-racket/base\n(: f (→ i32 i32))\n(define (f x)\n  (match))\n"
   #rx"expected \\(match expr \\[pattern body \\.\\.\\.\\+\\] \\.\\.\\.\\)"
   '(match)
   4)

  (check-lang-syntax-error!
   "real reader: (match+) missing scrutinee preserves match+ diagnostic and span"
   "#lang pre-racket/base\n(: f (→ i32 i32))\n(define (f x)\n  (match+))\n"
   #rx"expected \\(match\\+ expr \\[pattern body \\.\\.\\.\\+\\] \\.\\.\\.\\)"
   '(match+)
   4)

  (check-lang-syntax-error!
   "real reader: empty match arm preserves match diagnostic and arm span"
   "#lang pre-racket/base\n(: f (→ i32 i32))\n(define (f x)\n  (match x\n    [a]))\n"
   #rx"match branch requires at least one body expression"
   '(a)
   5)

  (check-lang-syntax-error!
   "real reader: empty match+ arm preserves match+ diagnostic and arm span"
   "#lang pre-racket/base\n(: f (→ i32 i32))\n(define (f x)\n  (match+ x\n    [a]))\n"
   #rx"match\\+ branch requires at least one body expression"
   '(a)
   5)

  (check-lang-syntax-error!
   "real reader: malformed non-list match arm blames the arm"
   "#lang pre-racket/base\n(: f (→ i32 i32))\n(define (f x)\n  (match x\n    123))\n"
   #rx"expected \\[pattern body \\.\\.\\.\\+\\]"
   123
   5)

  (check-lang-syntax-error!
   "real reader: malformed non-list match+ arm blames the arm"
   "#lang pre-racket/base\n(: f (→ i32 i32))\n(define (f x)\n  (match+ x\n    123))\n"
   #rx"expected \\[pattern body \\.\\.\\.\\+\\]"
   123
   5)

  ;; 2. Mixed-invalid precedence (scrutinee-before-arm, first-failing-arm, kernel restrictions)
  (check-lang-syntax-error!
   "real reader: match scrutinee error beats malformed arm"
   "#lang pre-racket/base\n(: f (→ i32 i32))\n(define (f x)\n  (match missing-scrut\n    123))\n"
   #rx"unbound variable"
   'missing-scrut
   4)

  (check-lang-syntax-error!
   "real reader: match+ scrutinee error beats empty arm"
   "#lang pre-racket/base\n(: f (→ i32 i32))\n(define (f x)\n  (match+ missing-scrut\n    [a]))\n"
   #rx"unbound variable"
   'missing-scrut
   4)

  (check-lang-syntax-error!
   "real reader: match reports first failing arm before later malformed arm"
   "#lang pre-racket/base\n(: f (→ i32 i32))\n(define (f x)\n  (match x\n    [a]\n    123))\n"
   #rx"match branch requires at least one body expression"
   '(a)
   5)

  (check-lang-syntax-error!
   "real reader: match+ reports first failing arm before later empty arm"
   "#lang pre-racket/base\n(: f (→ i32 i32))\n(define (f x)\n  (match+ x\n    123\n    [a]))\n"
   #rx"expected \\[pattern body \\.\\.\\.\\+\\]"
   123
   5)

  (check-lang-syntax-error!
   "real reader: pre-racket/kernel rejects match+"
   "#lang pre-racket/kernel\n(: f (→ (⊕ i32 i32) i32))\n(define (f x)\n  (match+ x\n    [(variant 0 a) a]\n    [(variant 1 b) b]))\n"
   #rx"match\\+ is not available in pre-racket/kernel"
   '(match+ x ((variant 0 a) a) ((variant 1 b) b))
   4)

  (check-lang-syntax-error!
   "real reader: pre-racket/kernel match rejects non-variant pattern with pattern span"
   "#lang pre-racket/kernel\n(: f (→ (⊕ i32 i32) i32))\n(define (f x)\n  (match x\n    [a a]))\n"
   #rx"in pre-racket/kernel, match clauses must be \\[\\(variant k id\\) body \\.\\.\\.\\]"
   'a
   5)

  (check-lang-syntax-error!
   "real reader: pre-racket/kernel match rejects wildcard variant binder"
   "#lang pre-racket/kernel\n(: f (→ (⊕ i32 i32) i32))\n(define (f x)\n  (match x\n    [(variant 0 _) 1]\n    [(variant 1 b) b]))\n"
   #rx"in pre-racket/kernel, match clauses must be \\[\\(variant k id\\) body \\.\\.\\.\\]"
   '(variant 0 _)
   5)

  (check-lang-syntax-error!
   "real reader: pre-racket/kernel match scrutinee error still precedes kernel pattern check"
   "#lang pre-racket/kernel\n(: f (→ (⊕ i32 i32) i32))\n(define (f x)\n  (match missing-scrut\n    [a a]))\n"
   #rx"unbound variable"
   'missing-scrut
   4)

  (test-case "programmatic compile API: match/match+ malformed arms, precedence, and kernel checks"
    (define (reject-api rx forms #:tier [tier 'main])
      (check-exn
       (λ (e) (and (exn:fail:syntax? e) (regexp-match? rx (exn-message e))))
       (λ () (compile-pre-racket (map (λ (f) (datum->syntax #f f)) forms) #:tier tier))))
    (reject-api #rx"match branch requires at least one body expression"
                '((: f (→ i32 i32)) (define (f x) (match x [a]))))
    (reject-api #rx"match\\+ branch requires at least one body expression"
                '((: f (→ i32 i32)) (define (f x) (match+ x [a]))))
    (reject-api #rx"unbound variable"
                '((: f (→ i32 i32)) (define (f x) (match nope [a]))))
    (reject-api #rx"unbound variable"
                '((: f (→ i32 i32)) (define (f x) (match+ nope 99))))
    (reject-api #rx"match\\+ is not available in pre-racket/kernel"
                '((: f (→ (⊕ i32 i32) i32))
                  (define (f x) (match+ x [(variant 0 a) a] [(variant 1 b) b])))
                #:tier 'kernel)
    (reject-api #rx"in pre-racket/kernel, match clauses must be"
                '((: f (→ (⊕ i32 i32) i32))
                  (define (f x) (match x [(variant 0 _) 0] [(variant 1 b) b])))
                #:tier 'kernel)

    ;; Valid kernel match compiles and validates on both opt?=#f and opt?=#t
    (define kernel-forms
      '((: k-pick (→ (⊕ i32 i32) i32))
        (define (k-pick x)
          (match x
            [(variant 0 a) (i32+ a 10)]
            [(variant 1 b) (i32+ b 20)]))
        (: main-k (→ i32))
        (define (main-k)
          (i32+ (k-pick (variant 0 5)) (k-pick (variant 1 7))))))
    (define checked-k (compile-pre-racket-checked (map (λ (f) (datum->syntax #f f)) kernel-forms) #:tier 'kernel))
    (check-equal? (cdr (assoc "main-k" (eval-pre-racket-exports checked-k))) (eval-ok '(42)))
    (for ([opt? (in-list '(#f #t))])
      (check-wat-wabt! (compile-pre-racket (map (λ (f) (datum->syntax #f f)) kernel-forms) #:tier 'kernel #:opt? opt?)
                       wat2wasm* wasm-validate* wasm-interp*
                       (list (cons "main-k" (eval-ok '(42)))))))

  ;; 3. Macro-introduced patterns & hygiene in both match and match+ via real #lang pre-racket/base
  (test-case "real reader: procedural syntax-parse macro-introduced patterns & hygiene in match and match+"
    (define src
      (string-join
       '("#lang pre-racket/base"
         "(require (for-syntax racket/base syntax/parse))"
         "(struct box-a ([x : i32] [y : i32]) #:type-name BoxA)"
         "(struct box-b ([x : i32] [y : i32]) #:type-name BoxB)"
         "(define-type PairSum (⊕ BoxA BoxB))"
         "(define-syntax (match-bump stx)"
         "  (syntax-parse stx"
         "    [(_ scrut:expr extra:expr)"
         "     #'(match scrut"
         "         [(variant 0 (box-a tmp y)) (i32+ (i32+ tmp y) extra)]"
         "         [(variant 1 (box-b tmp y)) (i32+ (i32- tmp y) extra)])]))"
         "(define-syntax (match+-bump stx)"
         "  (syntax-parse stx"
         "    [(_ eb:expr scrut:expr extra:expr)"
         "     #'(match+ scrut"
         "         [(box-a tmp y) (put eb (variant 0 (box-a tmp (i32+ y extra))))]"
         "         [(box-b tmp y) (put eb (variant 1 (box-b (i32+ tmp extra) y)))])]))"
         "(: test-match-hygiene (→ i32))"
         "(define (test-match-hygiene)"
         "  (let ([tmp 100])"
         "    (i32+ (match-bump (ann (variant 0 (box-a 3 4)) PairSum) tmp)"
         "          (match-bump (ann (variant 1 (box-b 9 2)) PairSum) tmp))))"
         "(: test-match+-hygiene (→ i32))"
         "(define (test-match+-hygiene)"
         "  (let* ([tmp 50]"
         "         [b0 (put (ann (ebox) (Empty-Boxof PairSum)) (variant 0 (box-a 10 20)))])"
         "    (let-values ([(eb v) (take b0)])"
         "      (let ([b1 (match+-bump eb v tmp)])"
         "        (let-values ([(eb2 v2) (take b1)])"
         "          (begin"
         "            (debox eb2)"
         "            (match v2"
         "              [(variant 0 (box-a x y)) (i32+ x y)]"
         "              [(variant 1 (box-b x y)) (i32+ x y)])))))))")
       "\n"))
    (for ([opt? (in-list '(#f #t))])
      (define wat (compile-lang-source-wat src #:opt? opt?))
      (check-wat-wabt! wat wat2wasm* wasm-validate* wasm-interp*
                       (list (cons "test-match-hygiene" (eval-ok '(214)))
                             (cons "test-match+-hygiene" (eval-ok '(80)))))))

  (check-lang-syntax-error!
   "real reader: macro-generated empty match+ arm blames macro call site"
   (string-join
    '("#lang pre-racket/base"
      "(require (for-syntax racket/base syntax/parse))"
      "(define-syntax (bad-match+ stx)"
      "  (syntax-parse stx"
      "    [(_ e) #'(match+ e [a])]))"
      "(: f (→ i32 i32))"
      "(define (f x)"
      "  (bad-match+ x))")
    "\n")
   #rx"match\\+ branch requires at least one body expression"
   '(bad-match+ x)
   8)

  ;; 4. Owned/linear matching + existing match vs. match+ writeback distinction
  (test-case "owned/linear matching preserves match vs. match+ writeback distinction across opt-off/on"
    (define forms
      '((struct box-a ([x : i32] [y : i32]) #:type-name BoxA)
        (struct box-b ([x : i32] [y : i32]) #:type-name BoxB)
        (define-type SameWidth (Box (⊕ BoxA BoxB)))

        (: read-sw (→ SameWidth (Values i32 i32 i32)))
        (define (read-sw s)
          (let-values ([(eb v) (take s)])
            (begin
              (debox eb)
              (match v
                [(variant 0 (box-a x y)) (values 0 x y)]
                [(variant 1 (box-b x y)) (values 1 x y)]))))

        (: update-via-match (→ SameWidth SameWidth))
        (define (update-via-match s)
          (let-values ([(eb v) (take s)])
            (match v
              [(variant 0 (box-a x y)) (put eb (variant 0 (box-a x (i32+ y 1))))]
              [(variant 1 (box-b x y)) (put eb (variant 1 (box-b x y)))])))

        (: update-via-match+ (→ SameWidth SameWidth))
        (define (update-via-match+ s)
          (let-values ([(eb v) (take s)])
            (match+ v
              [(box-a x y) (put eb (variant 0 (box-a x (i32+ y 1))))]
              [(box-b x y) (put eb (variant 1 (box-b x y)))])))

        (: run-match (→ (Values i32 i32 i32)))
        (define (run-match)
          (read-sw (update-via-match (put (ann (ebox) (Empty-Boxof (⊕ BoxA BoxB))) (variant 0 (box-a 10 20))))))

        (: run-match+ (→ (Values i32 i32 i32)))
        (define (run-match+)
          (read-sw (update-via-match+ (put (ann (ebox) (Empty-Boxof (⊕ BoxA BoxB))) (variant 0 (box-a 10 20))))))))

    (define checked (compile-pre-racket-checked (map (λ (f) (datum->syntax #f f)) forms)))
    (define path-a (eval-pre-racket-exports checked))
    (check-equal? (cdr (assoc "run-match" path-a)) (eval-ok '(0 10 21)))
    (check-equal? (cdr (assoc "run-match+" path-a)) (eval-ok '(0 10 21)))

    (define mod-off (lower-to-wasm checked #:opt? #f))
    (define mod-on  (lower-to-wasm checked #:opt? #t))
    (define match-stores-off  (collect-mem-offsets (func-body-by-id mod-off '$update-via-match) 'i32.store))
    (define match-stores-on   (collect-mem-offsets (func-body-by-id mod-on  '$update-via-match) 'i32.store))
    (define match+-stores-off (collect-mem-offsets (func-body-by-id mod-off '$update-via-match+) 'i32.store))
    (define match+-stores-on  (collect-mem-offsets (func-body-by-id mod-on  '$update-via-match+) 'i32.store))

    ;; Both match (with explicit variant patterns) and match+ (positional sum arms)
    ;; preserve writeback elision under opt-on (6 stores -> 1 store at offset 8).
    (check-equal? match-stores-off '(0 4 8 0 4 8))
    (check-equal? match-stores-on '(8))
    (check-equal? match+-stores-off '(0 4 8 0 4 8))
    (check-equal? match+-stores-on '(8))

    ;; Distinct emitted operators are preserved (neither translated into the other):
    ;; 1) match on a sum type rejects bare positional struct patterns.
    (check-exn
     (λ (e) (and (exn:fail:syntax? e)
                 (regexp-match? #rx"expected variant or tag pattern for sum type" (exn-message e))))
     (λ ()
       (compile-pre-racket
        (map (λ (f) (datum->syntax #f f))
             '((struct box-a ([x : i32] [y : i32]) #:type-name BoxA)
               (struct box-b ([x : i32] [y : i32]) #:type-name BoxB)
               (: bad-match (→ (⊕ BoxA BoxB) i32))
               (define (bad-match v)
                 (match v
                   [(box-a x y) x]
                   [(box-b x y) y])))))))
    ;; 2) match+ rejects a non-sum scrutinee (i32), while match accepts it.
    (check-exn
     (λ (e) (and (exn:fail:syntax? e)
                 (regexp-match? #rx"match\\+ requires a sum or finite type scrutinee" (exn-message e))))
     (λ ()
       (compile-pre-racket
        (map (λ (f) (datum->syntax #f f))
             '((: bad-match+ (→ i32 i32))
               (define (bad-match+ x)
                 (match+ x [n n])))))))
    (check-equal?
     (cdr (assoc "ok-match"
                 (eval-pre-racket-exports
                  (compile-pre-racket-checked
                   (map (λ (f) (datum->syntax #f f))
                        '((: ok-match (→ i32))
                          (define (ok-match) (match 7 [n (i32+ n 1)]))))))))
     (eval-ok '(8)))

    (for ([opt? (in-list '(#f #t))])
      (define wat (wasm-module->wat (if opt? mod-on mod-off)))
      (check-wat-wabt! wat wat2wasm* wasm-validate* wasm-interp*
                       (list (cons "run-match" (eval-ok '(0 10 21)))
                             (cons "run-match+" (eval-ok '(0 10 21))))))

    ;; Duplicate consumption of linear Empty-Box in a match+ arm is still rejected
    (check-exn
     exn:fail:syntax?
     (λ ()
       (compile-pre-racket
        (map (λ (f) (datum->syntax #f f))
             '((struct box-a ([x : i32] [y : i32]) #:type-name BoxA)
               (struct box-b ([x : i32] [y : i32]) #:type-name BoxB)
               (define-type SameWidth (Box (⊕ BoxA BoxB)))
               (: bad (→ SameWidth SameWidth))
               (define (bad s)
                 (let-values ([(eb v) (take s)])
                   (match+ v
                     [(box-a x y) (debox eb) (put eb (variant 0 (box-a x y)))]
                     [(box-b x y) (put eb (variant 1 (box-b x y)))]))))))))))
