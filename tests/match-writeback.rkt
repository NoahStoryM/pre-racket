#lang racket/base

(require racket/file
         racket/list
         racket/match
         racket/port
         racket/string
         racket/system
         rackunit
         "../eval.rkt"
         "../main.rkt"
         "../private/lower.rkt"
         "../private/wasm-ir.rkt"
         "../private/wat.rkt"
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
