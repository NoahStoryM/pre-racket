#lang racket/base

(module+ test
  (require racket/file
           racket/port
           racket/string
           racket/system
           rackunit
           pre-racket
           pre-racket/eval
           pre-racket/private/check/primitives
           pre-racket/private/structs
           pre-racket/private/types
           "support.rkt")

  (define (compile-tier tier forms)
    (compile-pre-racket (map (λ (f) (datum->syntax #f f)) forms) #:tier tier))

  (define (eval-datums forms fn [args '()])
    (eval-pre-racket-export (compile-datums-checked forms) fn args))

  (define (check-syntax-error-rx label rx thunk)
    (test-case label
      (check-exn (λ (e)
                   (and (exn:fail:syntax? e)
                        (regexp-match? rx (exn-message e))))
                 thunk)))

  (define (run-wat-all-exports/wabt wat)
    (define-values (wat2wasm wasm-validate wasm-interp)
      (require-or-find-wabt "tests/list-sequence.rkt"))
    (if (and wat2wasm wasm-validate wasm-interp)
        (let ([tmp-wat (make-temporary-file "list-seq-~a.wat")]
              [tmp-wasm (make-temporary-file "list-seq-~a.wasm")])
          (dynamic-wind
            void
            (λ ()
              (display-to-file wat tmp-wat #:exists 'replace)
              (check-true (system* wat2wasm tmp-wat "-o" tmp-wasm))
              (check-true (system* wasm-validate tmp-wasm))
              (with-output-to-string
                (λ ()
                  (check-true (system* wasm-interp tmp-wasm "--run-all-exports")))))
            (λ ()
              (when (file-exists? tmp-wat) (delete-file tmp-wat))
              (when (file-exists? tmp-wasm) (delete-file tmp-wasm)))))
        'skipped))

  ;; ------------------------------------------------------------------
  ;; 1. Builtin-only dotted type-sequence signatures & instantiation
  ;; ------------------------------------------------------------------

  (test-case "builtin-sequence-types exposes list and list->values with TR-aligned dotted signatures"
    (check-equal? (sort (hash-keys builtin-sequence-types) symbol<?)
                  '(list list->values))
    (check-false (hash-has-key? primitive-types 'list))
    (check-false (hash-has-key? primitive-types 'list->values))
    (define list-scheme (hash-ref builtin-sequence-types 'list))
    (define l2v-scheme (hash-ref builtin-sequence-types 'list->values))
    (check-true (builtin-sequence-scheme? list-scheme))
    (check-true (builtin-sequence-scheme? l2v-scheme))
    (check-equal? (builtin-sequence-scheme->datum list-scheme)
                  '(All (A ...) (-> A ... A (List A ... A))))
    (check-equal? (builtin-sequence-scheme->datum list-scheme #:unicode? #t)
                  '(∀ (A ...) (→ A ... A (List A ... A))))
    (check-equal? (builtin-sequence-scheme->datum l2v-scheme)
                  '(All (A ...) (-> (List A ... A) (Values A ... A))))
    (check-equal? (builtin-sequence-scheme->datum l2v-scheme #:unicode? #t)
                  '(∀ (A ...) (→ (List A ... A) (Values A ... A)))))

  (test-case "instantiate-builtin-sequence-scheme handles empty, singleton, heterogeneous, multi-slot, and linear sequences"
    (define list-scheme (hash-ref builtin-sequence-types 'list))
    (define l2v-scheme (hash-ref builtin-sequence-types 'list->values))

    ;; Empty sequence: (List) is 1 empty tuple value; (Values) is 0 return values
    (define list-empty (instantiate-builtin-sequence-scheme list-scheme '()))
    (check-equal? list-empty '(→ () (List)))
    (let-values ([(ins outs) (signature-parts list-empty)])
      (check-equal? ins '())
      (check-equal? outs '((List))))

    (define l2v-empty (instantiate-builtin-sequence-scheme l2v-scheme '()))
    (check-equal? l2v-empty '(→ ((List)) (Values)))
    (let-values ([(ins outs) (signature-parts l2v-empty)])
      (check-equal? ins '((List)))
      (check-equal? outs '()))

    ;; Singleton sequence: (List i32) -> i32 (1 value channel)
    (define list-one (instantiate-builtin-sequence-scheme list-scheme '(i32)))
    (check-equal? list-one '(→ (i32) (List i32)))
    (define l2v-one (instantiate-builtin-sequence-scheme l2v-scheme '(i32)))
    (check-equal? l2v-one '(→ ((List i32)) i32))
    (let-values ([(ins outs) (signature-parts l2v-one)])
      (check-equal? ins '((List i32)))
      (check-equal? outs '(i32)))

    ;; Heterogeneous, multi-slot, nested List, sum, linear Box/EBox, and View
    (define het-types '(i32 Boolean (Box i32) (EBox Boolean) (List i32 Boolean) (⊕ i32 (List)) (View (Box i32))))
    (define list-het (instantiate-builtin-sequence-scheme list-scheme het-types))
    (check-equal? list-het `(→ ,het-types (List ,@het-types)))
    (define l2v-het (instantiate-builtin-sequence-scheme l2v-scheme het-types))
    (check-equal? l2v-het `(→ ((List ,@het-types)) (Values ,@het-types)))
    (let-values ([(ins outs) (signature-parts l2v-het)])
      (check-equal? ins `((List ,@het-types)))
      (check-equal? outs het-types))

    ;; Values is a channel, not an admissible single-value element
    (check-exn exn:fail:contract?
               (λ () (instantiate-builtin-sequence-scheme list-scheme '((Values i32 Boolean)))))
    (check-exn exn:fail:contract?
               (λ () (instantiate-builtin-sequence-scheme l2v-scheme '((Values))))))

  (test-case "normalize-builtin-sequence-scheme accepts unicode/ASCII builtin forms and rejects invalid patterns"
    (check-equal? (normalize-builtin-sequence-scheme '(∀ (T ...) (→ T ... T (List T ... T))))
                  (builtin-sequence-scheme 'T (list (seq-splice 'T)) `(List ,(seq-splice 'T))))
    (check-equal? (normalize-builtin-sequence-scheme '(∀ (T ...) (→ (List T ... T) (Values T ... T))))
                  (builtin-sequence-scheme 'T (list `(List ,(seq-splice 'T))) `(Values ,(seq-splice 'T))))
    (check-exn exn:fail:syntax?
               (λ () (normalize-builtin-sequence-scheme '(All (A ...) (-> (Values A ... A) (List A ... A))))))
    (check-exn exn:fail:syntax?
               (λ () (normalize-builtin-sequence-scheme '(All (A ...) (-> A ... B (List A ... A))))))
    (check-exn exn:fail:syntax?
               (λ () (normalize-builtin-sequence-scheme '(All (i32 ...) (-> i32 ... i32 (List i32 ... i32)))))))

  ;; ------------------------------------------------------------------
  ;; 2. Empty sequence, (Values) vs (List), heterogeneous, multi-slot, linear
  ;; ------------------------------------------------------------------

  (test-case "Empty sequence, (Values) vs (List), heterogeneous multi-slot tuples, and zero-heap lowering"
    (define prog
      '((struct pair ([a : i32] [b : i32]) #:type-name Pair)
        (define-type MaybeI32 (U (List) i32))

        ;; (list) returns 1 empty tuple (List); (list->values (list)) returns 0 values (Values)
        (: mk-empty (→ (List)))
        (define (mk-empty) (list))

        (: unpack-empty (→ (List) (Values)))
        (define (unpack-empty xs) (list->values xs))

        (: check-empty-roundtrip (→ i32))
        (define (check-empty-roundtrip)
          (let-values ([(e) (mk-empty)])
            (let-values ([() (unpack-empty e)])
              (let-values ([() (list->values (list))])
                42))))

        ;; Heterogeneous + multi-slot struct + sum + nested List + empty tuple
        (: pack-het (→ i32 Boolean Pair MaybeI32 (List i32 Boolean Pair MaybeI32 (List) (List i32 i32))))
        (define (pack-het x flag p m)
          (list x flag p m (list) (list x (i32+ x 1))))

        (: sum-het (→ i32 Boolean i32))
        (define (sum-het x flag)
          (let-values ([(tup) (pack-het x flag (pair 10 20) (variant 1 5))])
            (let-values ([(a b p m empty-t inner) (list->values tup)])
              (let*-values ([() (list->values empty-t)]
                            [(p1 p2) (pair->values p)]
                            [(i1 i2) (list->values inner)])
                (define mval
                  (match m
                    [(variant 0 _) 0]
                    [(variant 1 v) v]))
                (i32+ (i32+ a (if b 100 0))
                      (i32+ (i32+ p1 p2)
                            (i32+ mval (i32+ i1 i2))))))))

        (: run-het-t (→ i32))
        (define (run-het-t) (sum-het 7 #t))

        (: run-het-f (→ i32))
        (define (run-het-f) (sum-het 7 #f))))

    ;; Zero-heap check: pure stack tuples emit no linear memory
    (define wat-off (compile-pre-racket (map (λ (f) (datum->syntax #f f)) prog) #:opt? #f))
    (define wat-on (compile-pre-racket (map (λ (f) (datum->syntax #f f)) prog) #:opt? #t))
    (check-false (string-contains? wat-off "(memory"))
    (check-false (string-contains? wat-on "(memory"))

    ;; Path A + Path C (WABT) verification for both opt-off and opt-on
    (check-equal? (eval-datums prog 'check-empty-roundtrip) (eval-ok '(42)))
    (check-equal? (eval-datums prog 'run-het-t) (eval-ok '(157)))
    (check-equal? (eval-datums prog 'run-het-f) (eval-ok '(57)))
    (for ([wat (in-list (list wat-off wat-on))])
      (define out (run-wat-all-exports/wabt wat))
      (unless (eq? out 'skipped)
        (check-regexp-match #rx"check-empty-roundtrip\\(\\) => i32:42" out)
        (check-regexp-match #rx"run-het-t\\(\\) => i32:157" out)
        (check-regexp-match #rx"run-het-f\\(\\) => i32:57" out))))

  (test-case "Linear resources (Box and EBox) pass through list and list->values with exact-once ownership"
    (define prog
      '((: pack-linear (→ (Box i32) (EBox i32) i32 (List (Box i32) (EBox i32) i32)))
        (define (pack-linear b eb k)
          (list b eb k))
        (: roundtrip-linear (→ i32 i32))
        (define (roundtrip-linear x)
          (let*-values ([(b0) (put (ebox) x)]
                        [(eb0) (ebox)])
            (let-values ([(tup) (pack-linear b0 eb0 9)])
              (let-values ([(b1 eb1 k) (list->values tup)])
                (let-values ([(eb2 v) (take b1)])
                  (let-values ([(b2) (put eb1 (i32+ v k))])
                    (let-values ([(eb3 out) (take b2)])
                      (begin
                        (debox eb2)
                        (debox eb3)
                        out))))))))
        (: main (→ i32))
        (define (main) (roundtrip-linear 33))))
    (check-equal? (eval-datums prog 'main) (eval-ok '(42)))
    (for ([opt? (in-list '(#f #t))])
      (define wat (compile-pre-racket (map (λ (f) (datum->syntax #f f)) prog) #:opt? opt?))
      (define out (run-wat-all-exports/wabt wat))
      (unless (eq? out 'skipped)
        (check-regexp-match #rx"main\\(\\) => i32:42" out))))

  ;; ------------------------------------------------------------------
  ;; 3. Negative tests: user All ..., Values-as-value, (Values) vs (List),
  ;;    inst-at on list/list->values, and linear resource errors
  ;; ------------------------------------------------------------------

  (test-case "User-written dotted sequence binders (All (A ...) / ∀ (A ...) / struct (A ...)) are rejected across all tiers"
    (for ([tier (in-list '(kernel base main))])
      (check-exn #rx"dotted type sequence binders"
                 (λ ()
                   (compile-tier tier
                                 '((: my-list (All (A ...) (-> A ... A (List A ... A))))
                                   (define (my-list x) (list x))))))
      (check-exn #rx"dotted type sequence binders"
                 (λ ()
                   (compile-tier tier
                                 '((: my-l2v (∀ (A ...) (→ (List A ... A) (Values A ... A))))
                                   (define (my-l2v xs) (list->values xs))))))
      (check-exn #rx"dotted type sequence binders"
                 (λ ()
                   (compile-tier tier
                                 '((: mixed (All ([a : Word] B ...) (-> a (List a))))
                                   (define (mixed x) (list x))))))
      (check-exn #rx"dotted type sequence binders"
                 (λ ()
                   (compile-tier tier
                                 '((struct (A ...) bad-tup ([x : i32]))
                                   (: main (→ i32))
                                   (define (main) 0)))))))

  (check-syntax-error-rx
   "Nested ∀ rejects inner dotted type sequence binder"
   #rx"dotted type sequence binders"
   (λ () (normalize-scheme (datum->syntax #f '(∀ ([a : Word]) (∀ (B ...) (→ a (List a))))))))

  (test-case "Zero return values (Values) and one empty tuple (List) are strictly distinct"
    (check-exn exn:fail:syntax?
               (λ ()
                 (compile-datums
                  '((: bad (→ (Values)))
                    (define (bad) (list))))))
    (check-exn exn:fail:syntax?
               (λ ()
                 (compile-datums
                  '((: bad (→ (List)))
                    (define (bad) (list->values (list)))))))
    (check-exn exn:fail:syntax?
               (λ ()
                 (compile-datums
                  '((: bad (→ i32))
                    (define (bad)
                      (let-values ([() (list)])
                        0))))))
    (check-exn exn:fail:syntax?
               (λ ()
                 (compile-datums
                  '((: bad (→ i32))
                    (define (bad)
                      (let-values ([(x) (list->values (list))])
                        0)))))))

  (test-case "Values remains a return channel and is rejected in value positions"
    (check-exn #rx"Values is only allowed in top-level return-channel positions"
               (λ ()
                 (compile-datums
                  '((: bad (→ (List (Values i32 Boolean))))
                    (define (bad) (list))))))
    (check-exn exn:fail:syntax?
               (λ ()
                 (compile-datums
                  '((: bad (→ (List i32 i32)))
                    (define (bad) (list (values 1 2)))))))
    (check-exn exn:fail:syntax?
               (λ ()
                 (compile-datums
                  '((: bad (→ (List i32 i32)))
                    (define (bad) (list (list->values (list 1 2)))))))))

  (test-case "inst-at on builtin list and list->values remains rejected"
    (check-exn #rx"inst-at: cannot instantiate reserved form list"
               (λ ()
                 (compile-datums
                  '((: bad (→ i32 (List i32)))
                    (define (bad x) ((inst-at list 0 i32) x))))))
    (check-exn #rx"inst-at: cannot instantiate reserved form list->values"
               (λ ()
                 (compile-datums
                  '((: bad (→ (List i32) i32))
                    (define (bad xs) ((inst-at list->values 0 i32) xs)))))))

  (test-case "Linear resource leak and double-use through list / list->values are rejected"
    (check-exn exn:fail:syntax?
               (λ ()
                 (compile-datums
                  '((: leak (→ (Box i32) i32))
                    (define (leak b)
                      (let-values ([(tup) (list b 1)])
                        (let-values ([(b1 n) (list->values tup)])
                          n)))))))
    (check-exn exn:fail:syntax?
               (λ ()
                 (compile-datums
                  '((: dup (→ (Box i32) (List (Box i32) (Box i32))))
                    (define (dup b)
                      (list b b))))))))
