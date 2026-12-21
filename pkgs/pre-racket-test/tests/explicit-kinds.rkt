#lang racket/base

(module+ test
  (require racket/file
           racket/port
           racket/system
           rackunit
           pre-racket
           pre-racket/eval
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

  ;; ------------------------------------------------------------------
  ;; Negative tests: bare binders rejected uniformly across all entry points
  ;; ------------------------------------------------------------------

  (check-syntax-error-rx
   "∀ rejects single bare type parameter with actionable diagnostic"
   #rx"missing kind annotation on type parameter a; write \\[a : Reg\\], \\[a : Copy\\], \\[a : Index\\], or \\[a : Prov\\]"
   (λ () (normalize-scheme #'(∀ (a) (→ a a)))))

  (check-syntax-error-rx
   "All rejects single bare type parameter with actionable diagnostic"
   #rx"missing kind annotation on type parameter a; write \\[a : Reg\\], \\[a : Copy\\], \\[a : Index\\], or \\[a : Prov\\]"
   (λ () (normalize-scheme #'(All (a) (-> a a)))))

  (check-syntax-error-rx
   "∀ rejects bare parameter mixed after explicit Copy binder"
   #rx"missing kind annotation on type parameter b; write \\[b : Reg\\], \\[b : Copy\\], \\[b : Index\\], or \\[b : Prov\\]"
   (λ () (normalize-scheme #'(∀ ([a : Copy] b) (→ a b (Values a b))))))

  (check-syntax-error-rx
   "All rejects bare parameter mixed before explicit Reg binder"
   #rx"missing kind annotation on type parameter a; write \\[a : Reg\\], \\[a : Copy\\], \\[a : Index\\], or \\[a : Prov\\]"
   (λ () (normalize-scheme #'(All (a [b : Reg]) (-> a b (Values a b))))))

  (check-syntax-error-rx
   "Nested ∀ rejects bare inner binder"
   #rx"missing kind annotation on type parameter b; write \\[b : Reg\\], \\[b : Copy\\], \\[b : Index\\], or \\[b : Prov\\]"
   (λ () (normalize-scheme #'(∀ ([a : Reg]) (∀ (b) (→ a b (Values b a)))))))

  (check-syntax-error-rx
   "Nested All rejects bare outer binder"
   #rx"missing kind annotation on type parameter a; write \\[a : Reg\\], \\[a : Copy\\], \\[a : Index\\], or \\[a : Prov\\]"
   (λ () (normalize-scheme #'(All (a) (All ([b : Copy]) (-> a b (Values b a)))))))

  (check-syntax-error-rx
   "∀ rejects bare parameter alongside Nat binder"
   #rx"missing kind annotation on type parameter a; write \\[a : Reg\\], \\[a : Copy\\], \\[a : Index\\], or \\[a : Prov\\]"
   (λ () (normalize-scheme #'(∀ ([n : (Refine ([i : i32]) (s32>= i 0))] a) (→ (Vectorof a 0 n) (Vectorof a 0 n))))))

  (check-syntax-error-rx
   "Parameterized struct rejects single bare type parameter with struct-specific diagnostic"
   #rx"missing kind annotation on type parameter a; write \\[a : Reg\\] or \\[a : Copy\\]"
   (λ () (parse-nominals (list #'(struct (a) wrap ([x : a]) #:type-name Wrap)))))

  (test-case "Parameterized struct bare-binder diagnostic does not suggest Nat or Prov"
    (with-handlers ([exn:fail:syntax?
                     (λ (e)
                       (define msg (exn-message e))
                       (check-regexp-match #rx"missing kind annotation on type parameter b" msg)
                       (check-false (regexp-match? #rx"Nat|Prov" msg)))])
      (parse-nominals (list #'(struct ([a : Copy] b) pair ([fst : a] [snd : b]) #:type-name Pair)))
      (fail-check "expected syntax error for bare struct parameter b")))

  (check-syntax-error-rx
   "Malformed non-symbol binder in ∀ gives explicit-kind diagnostic without bare-variable wording"
   #rx"expected an explicit kind binding \\[a : Reg\\], \\[a : Copy\\], \\[a : Type\\], \\[n : Index\\], or \\[p : Prov\\]"
   (λ () (normalize-scheme #'(∀ (123) (→ i32)))))

  (check-syntax-error-rx
   "Malformed non-symbol binder in struct gives explicit-kind diagnostic without bare-variable wording"
   #rx"expected an explicit kind binding \\[a : Reg\\], \\[a : Copy\\], or \\[a : Type\\]"
   (λ () (parse-nominals (list #'(struct (123) bad ([x : i32]))))))

  (test-case "All three language tiers reject bare binders in ∀, All, and struct"
    (for ([tier (in-list '(kernel base main))])
      (check-exn #rx"missing kind annotation on type parameter t"
                 (λ ()
                   (compile-tier tier
                                 '((: id (∀ (t) (→ t t)))
                                   (define (id x) x)))))
      (check-exn #rx"missing kind annotation on type parameter t"
                 (λ ()
                   (compile-tier tier
                                 '((: id (All (t) (-> t t)))
                                   (define (id x) x)))))
      (check-exn #rx"missing kind annotation on type parameter a"
                 (λ ()
                   (compile-tier tier
                                 '((struct (a) wrap ([x : a]) #:type-name Wrap)
                                   (: main (→ i32))
                                   (define (main) 0)))))))

  (define (qualified-dup quantifier name qualification [call 'dup])
    `((: dup (,quantifier ([,name : ,qualification]) (→ ,name (Values ,name ,name))))
      (define (dup x) (values x x))
      (: main (→ (Values i32 i32)))
      (define (main) (,call 8))))

  (test-case "Reg and Copy qualifications normalize and erase to the existing register protocol"
    (define baseline (qualified-dup '∀ 'A 'Copy))
    (define candidates
      (list (qualified-dup '∀ 'A '(∩ Reg Copy))
            (qualified-dup 'All 'Other '(∩ Copy Reg))
            ;; Copy-only conjunction is idempotent in existing direct schemes.
            (qualified-dup 'All 'A '(∩ Copy Copy))
            (qualified-dup '∀ 'A '(∩ Copy))
            (qualified-dup 'All 'A '(∩ Type Copy))
            (qualified-dup 'All 'B '(∩ (∩ Type) (∩ Reg (∩ Copy Type)) (∩)))
            (qualified-dup '∀ 'Other '(∩ Reg Copy Reg Copy))
            (qualified-dup '∀ 'A '(∩ Reg Copy) '(inst-at dup 0 i32))))
    (for ([forms (in-list candidates)])
      (check-equal? (eval-datums forms 'main) (eval-ok '(8 8))))
    (for ([opt? (in-list '(#f #t))])
      (define (compile forms)
        (compile-pre-racket (map (λ (f) (datum->syntax #f f)) forms)
                            #:tier 'base #:opt? opt?))
      (define wat (compile baseline))
      (define-values (baseline-wasm _output)
        (assemble-wat-with-wabt wat #:suite-label "qualification baseline"))
      (for ([forms (in-list candidates)])
        (define actual-wat (compile forms))
        (check-equal? actual-wat wat)
        (define-values (wasm output)
          (assemble-wat-with-wabt actual-wat #:run? #t #:suite-label "qualification"))
        (when baseline-wasm
          (check-equal? wasm baseline-wasm)
          (check-true (output-has-exact-line? output "main() => i32:8, i32:8"))))))

  (define top-quals '(Type (∩) (∩ Type) (∩ Type (∩))))
  (define register-quals '(Reg (∩ Reg) (∩ Reg Reg) (∩ Type (∩ Reg) (∩))))
  (define copy-quals '(Copy (∩ Copy) (∩ Type Copy) (∩ Reg Copy)))
  (test-case "legacy standalone Word directs both binder contexts to Reg"
    (for ([forms (in-list '(((: keep (All ([a : Word]) (-> a a)))
                             (define (keep x) x))
                            ((struct ([a : Word]) wrap ([item : a])))))])
      (check-exn #rx"Word is no longer a source qualification; use"
                 (λ () (compile-tier 'base forms)))))
  (define (qual-id bound)
    `((: keep (∀ ([A : ,bound]) (→ A A))) (define (keep x) x)))

  (test-case "Type and register-only conjunctions preserve one transfer, but cannot duplicate"
    (define good-tail
      '((: main (→ i32))
        (define (main)
          (let-values ([(shell x) (take (keep (put (ebox) (keep 8))))])
            (begin (debox shell) x)))))
    (define bounds (append top-quals register-quals))
    (for ([bound (in-list bounds)])
      (check-exn #rx"linear binding already consumed: x"
                 (λ () (compile-tier 'base (qualified-dup '∀ 'A bound))))
      (check-equal? (eval-datums (append (qual-id bound) good-tail) 'main)
                    (eval-ok '(8))))
    (for ([opt? (in-list '(#f #t))])
      (define (compile fs)
        (compile-pre-racket (map (λ (f) (datum->syntax #f f)) fs) #:tier 'base #:opt? opt?))
      (define baseline-wat (compile (append (qual-id 'Type) good-tail)))
      (define-values (baseline-wasm _output)
        (assemble-wat-with-wabt baseline-wat #:suite-label "qualification Type baseline"))
      (for ([bound (in-list bounds)])
        (define wat (compile (append (qual-id bound) good-tail)))
        (check-equal? wat baseline-wat)
        (define-values (wasm output)
          (assemble-wat-with-wabt wat #:run? #t #:suite-label "qualification Type/Reg"))
        (when baseline-wasm
          (check-equal? wasm baseline-wasm)
          (check-true (output-has-exact-line? output "main() => i32:8"))))))

  (test-case "Reject nonqualifications, including nested or dotted malformed operands"
    (for ([invalid (in-list '(i32 Nat Prov Word NoSuchBound (List i32) (∩ Type Nat)))])
      (check-exn #rx"expected Type, Reg, Copy, or ∩ qualification"
                 (λ ()
                   (compile-tier 'base (qualified-dup '∀ 'A `(∩ Type ,invalid))))))
    (for ([invalid (in-list '((∩ Reg . Copy) (∩ Type (∩ . Reg))))])
      (check-exn #rx"qualification intersection requires a proper operand list"
                 (λ () (compile-tier 'base (qualified-dup '∀ 'A invalid))))))

  (test-case "Inferred and explicit calls diagnose View, transport, and Copy in that order"
    (for* ([bound (in-list (append top-quals register-quals copy-quals))]
           [operator (in-list '(keep (inst-at keep 0 TwoWords)))])
      (check-exn #rx"requires a Word.*missing Reg transport"
                 (λ ()
                   (compile-tier 'base
                    (append (qual-id bound)
                            `((struct TwoWords ([lo : i32] [hi : i32]))
                              (: example (→ TwoWords))
                              (define (example) (,operator (TwoWords 8 9)))))))))
    (for* ([bound (in-list copy-quals)]
           [operator (in-list '(keep (inst-at keep 0 (Box i32))))])
      (check-exn #rx"requires a Copy type.*missing Copy qualification"
                 (λ ()
                   (compile-tier 'base
                    (append (qual-id bound) `((: example (→ (Box i32)))
                                              (define (example) (,operator (put (ebox) 8)))))))))
    (for* ([bound (in-list '(Type (∩) Reg Copy (∩ Type Copy)))]
           [operator (in-list '(keep (inst-at keep 0 (View (Box i32)))))])
      (check-exn #rx"View cannot instantiate a direct function type parameter"
                 (λ ()
                   (compile-tier 'base
                    (append (qual-id bound)
                            `((: example (→ (View (Box i32)) (View (Box i32))))
                              (define (example x) (,operator x)))))))))

  (test-case "Term parameters named like qualifiers do not bind static qualification syntax"
    (define prog
      '((: keep (All ([A : (∩ Type (∩ Reg Copy))]) (→ A A)))
        (define (keep Reg) Reg)
        (: main (→ i32))
        (define (main) (let ([Type 8]) (keep Type)))))
    (check-equal? (eval-datums prog 'main) (eval-ok '(8))))

  (test-case "struct and function bounds share qualification normalization without changing the ABI"
    (define (program copy-bound owner-bound)
      `((struct ([a : ,copy-bound] [b : ,owner-bound]) packet
                 ([label : a] [value : b]) #:type-name Packet)
        (: twice (All ([t : ,copy-bound]) (-> t (Values t t))))
        (define (twice x) (values x x))
        (: main (-> (Values i32 i32)))
        (define (main)
          (let-values ([(left right) (twice 31)])
            (let-values ([(label owner) (packet->values (packet left (put (ebox) right)))])
              (let-values ([(shell value) (take owner)])
                (begin (debox shell) (values label value))))))))
    (define baseline (program 'Copy 'Reg))
    (define candidate (program '(∩ Copy (∩ Reg Type Copy) (∩)) '(∩ Type (∩ Reg) Reg)))
    (define top-only (program 'Copy '(∩)))
    (for ([forms (in-list (list baseline candidate top-only))])
      (check-equal? (eval-datums forms 'main) (eval-ok '(31 31))))
    (for ([opt? '(#f #t)])
      (define (compile forms)
        (compile-pre-racket (map (λ (f) (datum->syntax #f f)) forms)
                            #:tier 'base #:opt? opt?))
      (define oracle-wat (compile baseline))
      (define-values (oracle-wasm _oracle-output)
        (assemble-wat-with-wabt oracle-wat #:suite-label "bare generic struct bounds"))
      (for ([forms (in-list (list candidate top-only))])
        (define candidate-wat (compile forms))
        (check-equal? candidate-wat oracle-wat)
        (define-values (wasm output)
          (assemble-wat-with-wabt candidate-wat #:run? #t #:suite-label "generic struct qualifications"))
        (when oracle-wasm
          (check-equal? wasm oracle-wasm)
          (check-true (output-has-exact-line? output "main() => i32:31, i32:31"))))))

  (test-case "struct qualifications grant neither ownership nor a new storage representation"
    (for ([bad '(Nat Prov (∩ Word) (∩ Reg . Copy))])
      (check-exn #rx"kind binding|qualification"
                 (λ () (compile-tier 'base `((struct ([a : ,bad]) holder ([x : a])))))))
    (for ([bound '(Reg (∩) (∩ Reg Copy))])
      (define declarations
        `((struct ([a : ,bound]) holder ([x : a]) #:type-name Holder)
          (struct TwoWords ([lo : i32] [hi : i32]))))
      (check-exn #rx"requires a (Word|Copy) type argument"
                 (λ ()
                   (compile-tier 'base
                                 (append declarations '((: f (-> (Holder TwoWords)))
                                                        (define (f) (holder (TwoWords 1 2)))))))))
    (check-exn #rx"requires a Copy type argument"
               (λ ()
                 (compile-tier 'base
                               '((struct ([a : (∩ Reg Copy)]) holder ([x : a]) #:type-name Holder)
                                 (: f (-> (Holder (Box i32))))
                                 (define (f) (holder (put (ebox) 1))))))))

  ;; ------------------------------------------------------------------
  ;; Positive tests: explicit Reg, Type, Copy, Nat, Prov
  ;; ------------------------------------------------------------------

  (test-case "Type and Reg keep the same current fixed-word protocol"
    (define word-prog
      '((struct ([a : Reg] [b : Reg]) pair ([fst : a] [snd : b]) #:type-name Pair)
        (: mk-box (All ([t : Reg]) (-> t (Boxof t))))
        (define (mk-box x) (put (ebox) x))
        (: swap-nested (∀ ([a : Reg]) (∀ ([b : Reg]) (→ a b (Values b a)))))
        (define (swap-nested x y) (values y x))
        (: probe (→ i32))
        (define (probe)
          (let-values ([(a b) (swap-nested 10 32)])
            (let*-values ([(eb1 x) (take (mk-box a))]
                          [(eb2 p) (take (put (ebox) (pair x b)))])
              (debox eb1)
              (debox eb2)
              (let-values ([(u v) (pair->values p)])
                (i32+ u v)))))))
    (define type-prog
      '((struct ([a : Type] [b : Type]) pair ([fst : a] [snd : b]) #:type-name Pair)
        (: mk-box (All ([t : Type]) (-> t (Boxof t))))
        (define (mk-box x) (put (ebox) x))
        (: swap-nested (∀ ([a : Type]) (∀ ([b : Type]) (→ a b (Values b a)))))
        (define (swap-nested x y) (values y x))
        (: probe (→ i32))
        (define (probe)
          (let-values ([(a b) (swap-nested 10 32)])
            (let*-values ([(eb1 x) (take (mk-box a))]
                          [(eb2 p) (take (put (ebox) (pair x b)))])
              (debox eb1)
              (debox eb2)
              (let-values ([(u v) (pair->values p)])
                (i32+ u v)))))))
    (check-equal? (compile-datums word-prog)
                  (compile-datums type-prog))
    (check-equal? (eval-datums word-prog 'probe) (eval-ok '(42)))
    (check-equal? (eval-datums type-prog 'probe) (eval-ok '(42))))

  (test-case "Explicit Reg, Type, Copy, Nat, and Prov binders typecheck, eval, and pass WABT"
    (define prog
      '((struct ([a : Copy] [b : Reg] [c : Type]) triple ([x : a] [y : b] [z : c]) #:type-name Triple)
        (: dup-copy (All ([a : Copy]) (-> a (Values a a))))
        (define (dup-copy x) (values x x))
        (: push-one (∀ ([p : Prov] [t : Reg] [f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))])
                      (→ (Slice p t f (+ e 1)) (Refine ([k : i32]) (and (s32>= k 0) (i32= k f))) t (Slice p t (+ f 1) e))))
        (define (push-one s k v)
          (vector-push s k v))
        (: main (→ i32))
        (define (main)
          (let-values ([(x1 x2) (dup-copy 20)])
            (let ([t (triple x1 x2 2)])
              (let-values ([(a b c) (triple->values t)])
                (let ([v0 (ann (empty-vector) (Vectorof i32 0 1))])
                  (let ([v1 (push-one v0 0 (i32+ a (i32+ b c)))])
                    (let*-values ([(v2 out) (vector-pop v1 1)])
                      (drop-empty-vector v2)
                      out)))))))))
    (check-equal? (eval-datums prog 'main) (eval-ok '(42)))
    (define wat (compile-datums prog))
    (define-values (wat2wasm wasm-validate wasm-interp)
      (require-or-find-wabt "tests/explicit-kinds.rkt"))
    (when (and wat2wasm wasm-validate wasm-interp)
      (define tmp-wat (make-temporary-file "explicit-kinds-~a.wat"))
      (define tmp-wasm (make-temporary-file "explicit-kinds-~a.wasm"))
      (dynamic-wind
        void
        (λ ()
          (display-to-file wat tmp-wat #:exists 'replace)
          (check-true (system* wat2wasm tmp-wat "-o" tmp-wasm))
          (check-true (system* wasm-validate tmp-wasm))
          (define out
            (with-output-to-string
              (λ ()
                (check-true (system* wasm-interp tmp-wasm "--run-all-exports")))))
          (check-regexp-match #rx"main\\(\\) => i32:42" out))
        (λ ()
          (when (file-exists? tmp-wat) (delete-file tmp-wat))
          (when (file-exists? tmp-wasm) (delete-file tmp-wasm)))))))
