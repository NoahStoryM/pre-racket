#lang racket/base

(require racket/file
         racket/path
         racket/port
         racket/runtime-path
         racket/string
         racket/system
         rackunit
         pre-racket
         pre-racket/eval
         (only-in "support.rkt" compile-datums-checked require-or-find-wabt))

(define repo-root (collection-path "pre-racket"))

(define (datums->syntaxes datums)
  (for/list ([d (in-list datums)])
    (datum->syntax #f d)))

(define (compile-datums datums #:tier [tier 'main] #:opt? [opt? #t])
  (compile-pre-racket (datums->syntaxes datums) #:tier tier #:opt? opt?))

(define (eval-datums datums export-name [args '()])
  (eval-pre-racket-export (compile-datums-checked datums) export-name args))

(define (run-tool tool . args)
  (define out (open-output-string))
  (define ok?
    (parameterize ([current-output-port out] [current-error-port out])
      (apply system* tool args)))
  (define output (get-output-string out))
  (unless ok?
    (fail-check (format "~a failed: ~a" tool output)))
  output)

(define (run-wat-with-wabt wat)
  (define-values (wat2wasm wasm-validate wasm-interp) (require-or-find-wabt "tests/apply-append.rkt"))
  (and wat2wasm wasm-interp
       (let ([dir (make-temporary-file "pre-racket-apply-append-~a" 'directory)])
         (dynamic-wind
           void
           (λ ()
             (define wat-path (build-path dir "program.wat"))
             (define wasm-path (build-path dir "program.wasm"))
             (display-to-file wat wat-path)
             (run-tool wat2wasm wat-path "-o" wasm-path)
             (when wasm-validate (run-tool wasm-validate wasm-path))
             (run-tool wasm-interp "-V" "200000" "--run-all-exports" wasm-path))
           (λ () (delete-directory/files dir))))))

(define (eval-lang-module source [source-name 'apply-append-lang-test])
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

(module+ test
  (test-case "Actual #lang pre-racket/base and #lang pre-racket support (apply append ...); #lang pre-racket/kernel rejects it"
    (define base-source
      #<<SOURCE
#lang pre-racket/base

(: concat-groups (-> (List (List i32 Boolean) (List) (List i32)) (List i32 Boolean i32)))
(define (concat-groups groups)
  (apply append groups))

(: run-base (-> i32))
(define (run-base)
  (define groups (list (list 10 #t) (list) (list 32)))
  (define flat-gen (concat-groups groups))
  (define flat-lit (apply append (list 1) (list (list) (list 2 3))))
  (let-values ([(a flag b) (list->values flat-gen)])
    (let-values ([(x y z) (list->values flat-lit)])
      (if flag (i32+ (i32+ a b) (i32+ x (i32+ y z))) 0))))
SOURCE
      )
    (define main-source
      #<<SOURCE
#lang pre-racket

(struct unit () #:type-name Unit)
(struct pair ([x : i32] [y : i32]) #:type-name Pair)

(: run-main (-> i32))
(define (run-main)
  (define groups (list (list (unit) (pair 3 4)) (list) (list 10)))
  (match-define (list _u (pair px py) n) (apply append (list) groups))
  (i32+ n (i32+ px py)))
SOURCE
      )
    (define kernel-source
      #<<SOURCE
#lang pre-racket/kernel

(: bad (-> (List i32)))
(define (bad)
  (apply append (list (list 1))))
SOURCE
      )
    (define base-wat (eval-lang-module base-source 'apply-append-base))
    (define main-wat (eval-lang-module main-source 'apply-append-main))
    (check-exn #rx"apply is not available in pre-racket/kernel"
               (λ () (eval-lang-module kernel-source 'apply-append-kernel)))
    (define base-out (run-wat-with-wabt base-wat))
    (when base-out
      (check-regexp-match #rx"run-base\\(\\) => i32:48" base-out))
    (define main-out (run-wat-with-wabt main-wat))
    (when main-out
      (check-regexp-match #rx"run-main\\(\\) => i32:17" main-out)))

  (test-case "End-to-end (apply append ...) across literal/general tails, single outer unpack, eval order, empty/zero-slot/multi-slot, linear Box/EBox, View, Refine, Dead"
    (define prog
      '((struct unit () #:type-name Unit)
        (struct pair ([x : i32] [y : i32]) #:type-name Pair)

        (: diverge (-> Nothing))
        (define (diverge) (diverge))

        ;; 1. Empty outer List and empty groups: result channel is ALWAYS 1 empty (List)
        (: test-empty-and-channel (-> i32))
        (define (test-empty-and-channel)
          (define empty-outer (ann (list) (List)))
          (define empty-groups (list (list) (list)))
          ;; Single-value binding proves result channel is 1 (List), not 0 (Values)
          (define r1 (apply append (list)))
          (define r2 (apply append empty-outer))
          (define r3 (apply append empty-groups))
          (define r4 (apply append (list) empty-outer))
          (define r5 (apply append (list) (list (list))))
          (let*-values ([() (list->values r1)]
                        [() (list->values r2)]
                        [() (list->values r3)]
                        [() (list->values r4)]
                        [() (list->values r5)])
            19))

        ;; 2. Outer List unpacked ONCE: nested List elements stay intact as List values
        (: test-outer-unpack-once (-> i32))
        (define (test-outer-unpack-once)
          (define nested-groups (list (list (list 2 3)) (list) (list (list #t 5))))
          ;; General tail
          (match-define (list inner1 inner2) (apply append nested-groups))
          (match-define (list a b) inner1)
          (match-define (list flag c) inner2)
          ;; Literal tail
          (match-define (list lit1 lit2)
            (apply append (list (list 7)) (list (list (list 8 9)))))
          (match-define (list p) lit1)
          (match-define (list q r) lit2)
          (if flag
              (i32+ (i32+ a (i32+ b c)) (i32+ p (i32+ q r)))
              0))

        ;; 3. Left-to-right evaluate-once order on literal tail, general tail, and empty general tail
        (: test-eval-order (-> i32))
        (define (test-eval-order)
          ;; Literal tail with prefix
          (define log1 0)
          (match-define (list l1 l2 l3)
            (apply append
                   (begin (set! log1 (i32+ (i32* log1 10) 1)) (list 10))
                   (list (begin (set! log1 (i32+ (i32* log1 10) 2)) (list 20))
                         (begin (set! log1 (i32+ (i32* log1 10) 3)) (list 30)))))
          ;; General tail with two prefixes
          (define log2 0)
          (define g2 (list (list 3) (list 4)))
          (match-define (list g1v g2v g3v g4v)
            (apply append
                   (begin (set! log2 (i32+ (i32* log2 10) 1)) (list 1))
                   (begin (set! log2 (i32+ (i32* log2 10) 2)) (list 2))
                   (begin (set! log2 (i32+ (i32* log2 10) 3)) g2)))
          ;; General empty tail still evaluates once
          (define log3 0)
          (define empty-g (ann (list) (List)))
          (define r-empty (apply append (begin (set! log3 (i32+ log3 7)) empty-g)))
          (let-values ([() (list->values r-empty)])
            (if (and (i32= log1 123) (i32= log2 123) (i32= log3 7))
                (i32+ (i32+ l1 (i32+ l2 l3))
                      (i32+ g1v (i32+ g2v (i32+ g3v g4v))))
                -1)))

        ;; 4. Heterogeneous, zero-slot Unit, multi-slot Pair, linear Box & EBox (literal & general tail)
        (: test-linear-and-slots (-> i32))
        (define (test-linear-and-slots)
          ;; General tail with prefix
          (define b1 (put (ebox) 11))
          (define eb1 (ebox))
          (define prefix-g (list b1 (unit)))
          (define groups (list (list) (list (pair 2 3) #t) (list eb1)))
          (match-define (list b1* _u1 (pair px py) flag eb1*)
            (apply append prefix-g groups))
          ;; Literal tail with prefix
          (define-values (eb2 v1) (take b1*))
          (define b2 (put eb1* (i32+ v1 (i32+ px py))))
          (match-define (list b2* eb2* _u2)
            (apply append (list b2) (list (list) (list eb2 (unit)))))
          (define-values (eb3 v2) (take b2*))
          (debox eb2*)
          (debox eb3)
          (if flag v2 0))

        ;; 5. View projection through (apply append ...)
        (: test-view (-> i32))
        (define (test-view)
          (define b1 (put (ebox) 20))
          (define b2 (put (ebox) 22))
          (define groups (list (list b1) (list) (list b2)))
          (define vsum
            (view (groups)
              (match-define (list vb1 vb2) (apply append groups))
              (i32+ (box-ref vb1) (box-ref vb2))))
          (match-define (list b1* b2*) (apply append groups))
          (define-values (eb1 x1) (take b1*))
          (define-values (eb2 x2) (take b2*))
          (debox eb1)
          (debox eb2)
          (i32+ vsum (i32+ x1 x2)))

        ;; 6. Refine and Dead paths through (apply append ...)
        (: positive-list (-> (List (List (Refine ([x : i32]) (s32> x 0)))
                                   (List (Refine ([y : i32]) (s32> y 0))))
                             (List (Refine ([a : i32]) (s32> a 0))
                                   (Refine ([b : i32]) (s32> b 0)))))
        (define (positive-list gs)
          (apply append gs))

        (: test-refine-and-dead (-> i32))
        (define (test-refine-and-dead)
          (define pos-gs (list (list (ann 4 (Refine ([x : i32]) (s32> x 0))))
                               (list (ann 5 (Refine ([y : i32]) (s32> y 0))))))
          (match-define (list p1 p2) (positive-list pos-gs))
          ;; Unannotated dead tail (0 prefixes & valid prefix)
          (define d1 (if #f (apply append (absurd (diverge))) (list 1)))
          (define d2 (if #f (apply append (list 1) (absurd (diverge))) (list 2)))
          ;; Unannotated dead prefix with valid general tail
          (define d3 (if #f (apply append (absurd (diverge)) pos-gs) (list 3)))
          ;; Annotated dead tail
          (define d4 (if #f (apply append (ann (absurd (diverge)) (List (List i32)))) (list 4)))
          (match-define (list k1 k2 k3 k4) (apply append (list d1 d2 d3 d4)))
          (i32+ (i32+ p1 p2) (i32+ k1 (i32+ k2 (i32+ k3 k4)))))))

    ;; Path A verification
    (check-equal? (eval-datums prog 'test-empty-and-channel) (eval-ok '(19)))
    (check-equal? (eval-datums prog 'test-outer-unpack-once) (eval-ok '(34)))
    (check-equal? (eval-datums prog 'test-eval-order) (eval-ok '(70)))
    (check-equal? (eval-datums prog 'test-linear-and-slots) (eval-ok '(16)))
    (check-equal? (eval-datums prog 'test-view) (eval-ok '(84)))
    (check-equal? (eval-datums prog 'test-refine-and-dead) (eval-ok '(19)))

    ;; Path C verification: both opt-off and opt-on, validated with wasm-validate
    (for ([opt? (in-list '(#f #t))])
      (define out (run-wat-with-wabt (compile-datums prog #:opt? opt?)))
      (when out
        (check-regexp-match #rx"test-empty-and-channel\\(\\) => i32:19" out)
        (check-regexp-match #rx"test-outer-unpack-once\\(\\) => i32:34" out)
        (check-regexp-match #rx"test-eval-order\\(\\) => i32:70" out)
        (check-regexp-match #rx"test-linear-and-slots\\(\\) => i32:16" out)
        (check-regexp-match #rx"test-view\\(\\) => i32:84" out)
        (check-regexp-match #rx"test-refine-and-dead\\(\\) => i32:19" out))))

  (test-case "(apply append ...) rejects non-List tails/groups/prefixes, wrong arity, result-channel mismatch, linear reuse/leak, and preserves existing bans"
    ;; Missing trailing argument
    (check-exn #rx"expected \\(apply f arg \\.\\.\\. xs\\)"
               (λ ()
                 (compile-datums
                  '((: bad (-> (List)))
                    (define (bad) (apply append))))))
    ;; Non-List general tail
    (check-exn #rx"apply: last argument must have a \\(List \\.\\.\\.\\) type, got i32"
               (λ ()
                 (compile-datums
                  '((: bad (-> i32 (List i32)))
                    (define (bad x) (apply append x))))))
    ;; Non-List element inside literal tail
    (check-exn #rx"append: argument 1 must be a \\(List \\.\\.\\.\\) type, got i32"
               (λ ()
                 (compile-datums
                  '((: bad (-> (List i32)))
                    (define (bad) (apply append (list 1)))))))
    ;; Non-List element inside general tail
    (check-exn #rx"append: argument 2 must be a \\(List \\.\\.\\.\\) type, got i32"
               (λ ()
                 (compile-datums
                  '((: bad (-> (List (List i32) i32) (List i32)))
                    (define (bad gs) (apply append gs))))))
    ;; Non-List prefix with general tail
    (check-exn #rx"append: argument 1 must be a \\(List \\.\\.\\.\\) type, got i32"
               (λ ()
                 (compile-datums
                  '((: bad (-> i32 (List (List i32)) (List i32)))
                    (define (bad x gs) (apply append x gs))))))
    ;; Dead tail still rejects shaped non-List prefix
    (check-exn #rx"append: argument 1 must be a \\(List \\.\\.\\.\\) type, got i32"
               (λ ()
                 (compile-datums
                  '((: diverge (-> Nothing))
                    (define (diverge) (diverge))
                    (: bad (-> (List i32)))
                    (define (bad) (apply append 1 (absurd (diverge))))))))
    ;; Dead prefix still rejects non-List tail
    (check-exn #rx"apply: last argument must have a \\(List \\.\\.\\.\\) type, got i32"
               (λ ()
                 (compile-datums
                  '((: diverge (-> Nothing))
                    (define (diverge) (diverge))
                    (: bad (-> i32 (List i32)))
                    (define (bad x) (apply append (absurd (diverge)) x))))))
    ;; Dead prefix still rejects non-List group inside general tail
    (check-exn #rx"append: argument 2 must be a \\(List \\.\\.\\.\\) type, got i32"
               (λ ()
                 (compile-datums
                  '((: diverge (-> Nothing))
                    (define (diverge) (diverge))
                    (: bad (-> (List i32) (List i32)))
                    (define (bad gs) (apply append (absurd (diverge)) gs))))))
    ;; Empty result channel is 1 (List), NOT 0 values
    (check-exn exn:fail:syntax?
               (λ ()
                 (compile-datums
                  '((: bad (-> (List) i32))
                    (define (bad empty-gs)
                      (let-values ([() (apply append empty-gs)]) 0))))))
    ;; Linear reuse across prefix and general tail
    (check-exn #rx"linear binding already consumed"
               (λ ()
                 (compile-datums
                  '((: bad (-> (Box i32) (List (Box i32) (Box i32))))
                    (define (bad b)
                      (define gs (list (list b)))
                      (apply append (list b) gs))))))
    ;; Linear reuse inside literal tail
    (check-exn #rx"linear binding already consumed"
               (λ ()
                 (compile-datums
                  '((: bad (-> (Box i32) (List (Box i32) (Box i32))))
                    (define (bad b)
                      (apply append (list (list b) (list b))))))))
    ;; Linear leak (unused result)
    (check-exn #rx"unused linear binding"
               (λ ()
                 (compile-datums
                  '((: bad (-> (List (List (Box i32))) i32))
                    (define (bad gs)
                      (define xs (apply append gs))
                      0)))))
    ;; Binding rules unchanged: cannot define function named append
    (check-exn #rx"reserved function name"
               (λ ()
                 (compile-datums
                  '((: append (-> i32 i32))
                    (define (append x) x)))))
    ;; inst-at on append still rejected both directly and under apply
    (check-exn #rx"inst-at: cannot instantiate reserved form append"
               (λ ()
                 (compile-datums
                  '((: bad (-> (List i32)))
                    (define (bad) (apply (inst-at append 0 i32) (list (list 1))))))))
    ;; Other reserved forms still rejected under apply
    (for ([reserved (in-list '(append* flatten apply list list->values cons car cdr if let))])
      (check-exn (regexp (format "apply: cannot call reserved form ~a" (regexp-quote (symbol->string reserved))))
                 (λ ()
                   (compile-datums
                    `((: bad (-> (List i32)))
                      (define (bad) (apply ,reserved (list (list 1)))))))))
    ;; Kernel tier still rejects apply even with append
    (check-exn #rx"apply is not available in pre-racket/kernel"
               (λ ()
                 (compile-datums
                  '((: bad (-> (List i32)))
                    (define (bad) (apply append (list (list 1)))))
                  #:tier 'kernel))))

  (test-case "annotated Dead prefix/tail preserves inferred append List shape and Dead status consistently"
    ;; Acceptance controls: direct append, literal-tail apply, and computed-tail apply
    ;; all preserve known non-empty & empty List shapes AND Dead status (usable under
    ;; unrelated expected return types and guarded branches in Path A and Wasm opt-off/on).
    (define prog
      '((: stop (-> i32 Nothing))
        (define (stop k) (stop k))
        ;; Astra repro #1: annotated Dead prefix (List i32) with direct, literal, and computed empty tail
        (: prefix-direct (-> i32 (List i32)))
        (define (prefix-direct k)
          (let-values ([(xs) (append (ann (absurd (stop k)) (List i32)))])
            (flatten xs)))
        (: prefix-literal (-> i32 (List i32)))
        (define (prefix-literal k)
          (let-values ([(xs) (apply append (ann (absurd (stop k)) (List i32)) (list))])
            (flatten xs)))
        (: prefix-computed (-> i32 (List) (List i32)))
        (define (prefix-computed k groups)
          (let-values ([(xs) (apply append (ann (absurd (stop k)) (List i32)) groups)])
            (flatten xs)))
        (: prefix-computed-nonempty (-> i32 (List (List i32)) (List i32 i32)))
        (define (prefix-computed-nonempty k groups)
          (let-values ([(xs) (apply append (ann (absurd (stop k)) (List i32)) groups)])
            (flatten xs)))
        ;; Preserves Dead: can satisfy an unrelated return type (Boolean)
        (: prefix-computed-dead (-> i32 (List) Boolean))
        (define (prefix-computed-dead k groups)
          (let-values ([(xs) (apply append (ann (absurd (stop k)) (List i32)) groups)])
            (let-values ([(_ys) (flatten xs)])
              (car xs))))
        ;; Annotated Dead tail with known non-empty group shape
        (: tail-annotated-nonempty (-> i32 (List i32)))
        (define (tail-annotated-nonempty k)
          (let-values ([(xs) (apply append (ann (absurd (stop k)) (List (List i32))))])
            (flatten xs)))
        (: tail-annotated-with-prefix (-> i32 (List i32 i32)))
        (define (tail-annotated-with-prefix k)
          (let-values ([(xs) (apply append (list 1) (ann (absurd (stop k)) (List (List i32))))])
            (flatten xs)))
        (: tail-annotated-dead (-> i32 Boolean))
        (define (tail-annotated-dead k)
          (let-values ([(xs) (apply append (ann (absurd (stop k)) (List (List i32))))])
            (flatten xs)))
        ;; Annotated Dead prefix/tail with known empty (List) shape: flatten accepted
        (: prefix-empty-flatten (-> i32 (List) (List)))
        (define (prefix-empty-flatten k groups)
          (let-values ([(xs) (apply append (ann (absurd (stop k)) (List)) groups)])
            (flatten xs)))
        (: tail-empty-flatten (-> i32 (List)))
        (define (tail-empty-flatten k)
          (let-values ([(xs) (apply append (ann (absurd (stop k)) (List)))])
            (flatten xs)))
        (: tail-empty-group-flatten (-> i32 (List)))
        (define (tail-empty-group-flatten k)
          (let-values ([(xs) (apply append (ann (absurd (stop k)) (List (List))))])
            (flatten xs)))
        ;; Truly unshaped Dead prefix/tail: direct car is accepted (unshaped Dead, not assumed empty)
        (: unshaped-prefix-car (-> i32 (List) i32))
        (define (unshaped-prefix-car k groups)
          (car (apply append (absurd (stop k)) groups)))
        (: unshaped-tail-car (-> i32 i32))
        (define (unshaped-tail-car k)
          (car (apply append (list 1) (absurd (stop k)))))
        ;; Ordinary apply callee remains unchanged (unshaped Dead)
        (: id-empty (-> (List) (List)))
        (define (id-empty xs) xs)
        (: ordinary-apply-dead-unchanged (-> i32 i32))
        (define (ordinary-apply-dead-unchanged k)
          (car (apply id-empty (ann (absurd (stop k)) (List (List))))))
        ;; Guarded runtime smoke test on Path A and Wasm opt-off/on
        (: test-guarded (-> i32))
        (define (test-guarded)
          (define empty-gs (list))
          (define a
            (if #f
                (let-values ([(xs) (apply append (ann (absurd (stop 0)) (List i32)) empty-gs)])
                  (car (flatten xs)))
                20))
          (define b
            (if #f
                (let-values ([(xs) (apply append (ann (absurd (stop 0)) (List (List i32))))])
                  (car (flatten xs)))
                22))
          (i32+ a b))))

    (check-equal? (eval-datums prog 'test-guarded) (eval-ok '(42)))
    (for ([opt? (in-list '(#f #t))])
      (define out (run-wat-with-wabt (compile-datums prog #:opt? opt?)))
      (when out
        (check-regexp-match #rx"test-guarded\\(\\) => i32:42" out)))

    ;; Rejection controls: known empty (List) result rejects car consistently across
    ;; direct append, literal-tail apply, computed-tail apply, and annotated Dead tail
    (for ([body (in-list
                 '((append (ann (absurd (stop)) (List)))
                   (apply append (ann (absurd (stop)) (List)) (list))
                   (apply append (ann (absurd (stop)) (List)) groups)
                   (apply append (ann (absurd (stop)) (List)))
                   (apply append (ann (absurd (stop)) (List (List))))))])
      ;; Direct car rejection
      (check-exn #rx"car: cannot apply to empty \\(List\\)"
                 (λ ()
                   (compile-datums
                    `((: stop (-> Nothing))
                      (define (stop) (stop))
                      (: bad (-> (List) i32))
                      (define (bad groups)
                        (car ,body))))))
      ;; Bound via let-values car rejection
      (check-exn #rx"car: cannot apply to empty \\(List\\)"
                 (λ ()
                   (compile-datums
                    `((: stop (-> Nothing))
                      (define (stop) (stop))
                      (: bad (-> (List) i32))
                      (define (bad groups)
                        (let-values ([(xs) ,body])
                          (car xs))))))))

    ;; Rejection controls: truly unshaped Dead prefix/tail stays unshaped (flatten rejected)
    (for ([body (in-list
                 '((append (absurd (stop)))
                   (apply append (absurd (stop)) (list))
                   (apply append (absurd (stop)) groups)
                   (apply append (list 1) (absurd (stop)))))])
      (check-exn #rx"flatten: cannot determine whether type is a List"
                 (λ ()
                   (compile-datums
                    `((: stop (-> Nothing))
                      (define (stop) (stop))
                      (: bad (-> (List) (List i32)))
                      (define (bad groups)
                        (let-values ([(xs) ,body])
                          (flatten xs))))))))))
