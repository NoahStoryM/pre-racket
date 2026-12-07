#lang racket/base

(require racket/file
         racket/match
         racket/port
         racket/string
         racket/system
         rackunit
         "../main.rkt"
         "../private/ast.rkt"
         "../private/check.rkt"
         "../private/eval.rkt"
         "../private/structs.rkt"
         "../private/types.rkt"
         "support.rkt")

(define (compile-datums-opt forms #:opt? opt?)
  (compile-pre-racket (map (λ (f) (datum->syntax #f f)) forms) #:opt? opt?))

(define (check-datums-path-a-and-c! forms expected-exports)
  (define checked (compile-pre-racket-checked (map (λ (f) (datum->syntax #f f)) forms)))
  (define path-a (eval-pre-racket-exports checked))
  (check-equal? path-a expected-exports)
  (define wat2wasm (find-executable-path "wat2wasm"))
  (define wasm-validate (find-executable-path "wasm-validate"))
  (define wasm-interp (find-executable-path "wasm-interp"))
  (when (and wat2wasm wasm-validate wasm-interp)
    (for ([opt? (in-list '(#f #t))])
      (define wat (compile-datums-opt forms #:opt? opt?))
      (define dir (make-temporary-file "pre-racket-slice1a-~a" 'directory))
      (dynamic-wind
        void
        (λ ()
          (define wat-path (build-path dir "module.wat"))
          (define wasm-path (build-path dir "module.wasm"))
          (call-with-output-file wat-path (λ (p) (display wat p)) #:exists 'replace)
          (define (run-tool tool . args)
            (define out (open-output-string))
            (define ok?
              (parameterize ([current-output-port out] [current-error-port out])
                (apply system* tool args)))
            (unless ok?
              (fail-check (format "~a failed (opt?=~a): ~a" tool opt? (get-output-string out))))
            (get-output-string out))
          (run-tool wat2wasm (path->string wat-path) "-o" (path->string wasm-path))
          (run-tool wasm-validate (path->string wasm-path))
          (for ([entry (in-list expected-exports)])
            (match-define (cons name (eval-ok expected-vals)) entry)
            (define raw (string-trim (run-tool wasm-interp "--run-export" name (path->string wasm-path))))
            (define prefix (string-append name "() =>"))
            (check-true (string-prefix? raw prefix))
            (define body (string-trim (substring raw (string-length prefix))))
            (define got-vals
              (if (string=? body "")
                  '()
                  (for/list ([part (in-list (map string-trim (string-split body ",")))])
                    (match (regexp-match #rx"^i32:(-?[0-9]+)$" part)
                      [(list _ digits) (i32-bits (string->number digits))]
                      [_ (fail-check (format "unexpected wasm-interp value: ~a" part))]))))
            (check-equal? got-vals (map i32-bits expected-vals))))
        (λ () (delete-directory/files dir #:must-exist? #f))))))

(module+ test
  (define (reject label message forms)
    (test-case label
      (check-exn (λ (exn)
                   (and (exn:fail:syntax? exn)
                        (regexp-match? message (exn-message exn))))
                 (λ () (compile-datums forms)))))

  ;; ===========================================================================
  ;; 1. Astra Linear-Vector AoS Benchmark: (List i32 (Box i32)) in Vectorof
  ;;    vs equivalent nominal struct — layout, 0 extra allocations, Path A <-> WABT
  ;; ===========================================================================

  (test-case "Astra AoS benchmark: (List i32 (Box i32)) matches nominal struct in layout, allocations, and Path A <-> WABT"
    (define-values (nominals _ops)
      (parse-nominals (list #'(struct entry ([key : i32] [cell : (Box i32)]) #:type-name Entry))))
    (define entry-type (list (hash-ref nominals 'Entry)))
    (define vec-type (normalize-stack-type #'(List i32 (Box i32))))

    ;; Identical stride (8 bytes) and field offsets (0, 4).
    (check-equal? (type-layout vec-type) (layout 8 4 '(0 4)))
    (check-equal? (type-layout entry-type) (layout 8 4 '(0 4)))
    (check-equal? (type-layout vec-type) (type-layout entry-type))

    (define vector-aos-program
      '((: aos-bench (→ (Values i32 i32 i32 i32 i32 i32 i32 i32 i32)))
        (define (aos-bench)
          (let*-values
              ([(v0) (ann (empty-vector) (Empty-Vectorof (List i32 (Box i32)) 3))]
               [(v1) (vector-push v0 0 (list 10 (put (ebox) 100)))]
               [(v2) (vector-push v1 1 (list 20 (put (ebox) 200)))]
               [(v3) (vector-push v2 2 (list 30 (put (ebox) 300)))]
               ;; Borrow element 1 via view + vector-ref + list->values + box-ref
               [(peeked)
                (view (v3)
                  (let-values ([(t c) (list->values (vector-ref v3 1))])
                    (i32+ t (box-ref c))))]
               ;; Swap element 1 with a fresh linear Vector
               [(v3 old1) (vector-swap v3 1 (list 25 (put (ebox) 250)))]
               [(old-tag old-box) (match old1 [(list t c) (values t c)])]
               [(old-eb old-val) (take old-box)]
               [() (void->values (debox old-eb))]
               ;; Pop all 3 elements in LIFO order
               [(v2 e2) (vector-pop v3 3)]
               [(t2 b2) (match e2 [(list t c) (values t c)])]
               [(eb2 x2) (take b2)]
               [() (void->values (debox eb2))]
               [(v1 e1) (vector-pop v2 2)]
               [(t1 b1) (match e1 [(list t c) (values t c)])]
               [(eb1 x1) (take b1)]
               [() (void->values (debox eb1))]
               [(v0 e0) (vector-pop v1 1)]
               [(t0 b0) (match e0 [(list t c) (values t c)])]
               [(eb0 x0) (take b0)]
               [() (void->values (debox eb0))]
               [() (void->values (drop-empty-vector v0))])
            (values peeked old-tag old-val t0 x0 t1 x1 t2 x2)))))

    (define struct-aos-program
      '((struct entry ([key : i32] [cell : (Box i32)]) #:type-name Entry)
        (: aos-bench (→ (Values i32 i32 i32 i32 i32 i32 i32 i32 i32)))
        (define (aos-bench)
          (let*-values
              ([(v0) (ann (empty-vector) (Empty-Vectorof Entry 3))]
               [(v1) (vector-push v0 0 (entry 10 (put (ebox) 100)))]
               [(v2) (vector-push v1 1 (entry 20 (put (ebox) 200)))]
               [(v3) (vector-push v2 2 (entry 30 (put (ebox) 300)))]
               [(peeked)
                (view (v3)
                  (match (vector-ref v3 1)
                    [(entry t c) (i32+ t (box-ref c))]))]
               [(v3 old1) (vector-swap v3 1 (entry 25 (put (ebox) 250)))]
               [(old-tag old-box) (match old1 [(entry t c) (values t c)])]
               [(old-eb old-val) (take old-box)]
               [() (void->values (debox old-eb))]
               [(v2 e2) (vector-pop v3 3)]
               [(t2 b2) (match e2 [(entry t c) (values t c)])]
               [(eb2 x2) (take b2)]
               [() (void->values (debox eb2))]
               [(v1 e1) (vector-pop v2 2)]
               [(t1 b1) (match e1 [(entry t c) (values t c)])]
               [(eb1 x1) (take b1)]
               [() (void->values (debox eb1))]
               [(v0 e0) (vector-pop v1 1)]
               [(t0 b0) (match e0 [(entry t c) (values t c)])]
               [(eb0 x0) (take b0)]
               [() (void->values (debox eb0))]
               [() (void->values (drop-empty-vector v0))])
            (values peeked old-tag old-val t0 x0 t1 x1 t2 x2)))))

    ;; Ordered results detect any index/swap mis-ordering:
    ;; (peeked, old-tag, old-val, t0, x0, t1, x1, t2, x2)
    (define expected-ordered '(220 20 200 10 100 25 250 30 300))

    (define vec-wat-unopt (compile-datums-opt vector-aos-program #:opt? #f))
    (define struct-wat-unopt (compile-datums-opt struct-aos-program #:opt? #f))
    (define vec-wat-opt (compile-datums-opt vector-aos-program #:opt? #t))
    (define struct-wat-opt (compile-datums-opt struct-aos-program #:opt? #t))

    ;; Identical generated WAT and allocator calls across both optimization modes:
    ;; 1 x $alloc-24 (Vectorof buffer) and 4 x $alloc-4 (Box i32 payloads), 0 x $alloc-8.
    (define (alloc-calls wat) (regexp-match* #rx"call [$]alloc-[0-9]+" wat))
    (define (free-calls wat) (regexp-match* #rx"call [$]free-[0-9]+" wat))
    (check-equal? vec-wat-unopt struct-wat-unopt)
    (check-equal? vec-wat-opt struct-wat-opt)
    (check-equal? (alloc-calls vec-wat-unopt)
                  '("call $alloc-24" "call $alloc-4" "call $alloc-4" "call $alloc-4" "call $alloc-4"))
    (check-equal? (free-calls vec-wat-unopt) (free-calls struct-wat-unopt))
    (check-false (regexp-match? #rx"[$]alloc-8" vec-wat-unopt))

    ;; Path A <-> WABT 1.0.36 differential verification (both #:opt? #f and #:opt? #t).
    (check-datums-path-a-and-c! vector-aos-program (list (cons "aos-bench" (eval-ok expected-ordered))))
    (check-datums-path-a-and-c! struct-aos-program (list (cons "aos-bench" (eval-ok expected-ordered)))))

  ;; ===========================================================================
  ;; 2. Three-way distinction: 1/(List) vs Void vs (Values)
  ;;    + zero-instruction erasure + (List T) wrapper + refinements
  ;; ===========================================================================

  (test-case "Three-way distinction (1/(List) vs Void vs (Values)) across bindings, returns, vector-pop, and ⊕"
    (define prog
      '((: ret-empty (→ (Values)))
        (define (ret-empty) (values))
        (: ret-unit (→ (List)))
        (define (ret-unit) (list))
        (: ret-void (→ Void))
        (define (ret-void) (void))
        (: take-unit (→ (List) i32))
        (define (take-unit u)
          (let-values ([() (list->values u)]) 10))
        (: take-void (→ Void i32))
        (define (take-void v)
          (let-values ([() (void->values v)]) 20))
        (: sum-unit-void (→ (⊕ (List) Void) i32))
        (define (sum-unit-void s)
          (match s
            [(variant 0 u) (take-unit u)]
            [(variant 1 v) (take-void v)]))
        (: single-wrap (→ i32 (List i32)))
        (define (single-wrap x) (list x))
        (: single-unwrap (→ (List i32) i32))
        (define (single-unwrap v) (list->values v))
        (: pop-zero-slots (→ i32))
        (define (pop-zero-slots)
          (let*-values
              ([(vu0) (ann (empty-vector) (Empty-Vectorof (List) 2))]
               [(vu1) (vector-push vu0 0 (list))]
               [(vu0b u) (vector-pop vu1 1)]
               [() (void->values (drop-empty-vector vu0b))]
               [(vv0) (ann (empty-vector) (Empty-Vectorof Void 2))]
               [(vv1) (vector-push vv0 0 (void))]
               [(vv0b v) (vector-pop vv1 1)]
               [() (void->values (drop-empty-vector vv0b))]
               [() (ret-empty)])
            (i32+ (i32+ (take-unit u) (take-void v))
                  (i32+ (sum-unit-void (variant 0 (ret-unit)))
                        (i32+ (sum-unit-void (variant 1 (ret-void)))
                              (single-unwrap (single-wrap 7)))))))))
    ;; 10 + 20 + 10 + 20 + 7 = 67
    (check-datums-path-a-and-c! prog
                                (list (cons "ret-empty" (eval-ok '()))
                                      (cons "pop-zero-slots" (eval-ok '(67))))))

  (test-case "vector/list->values and void/void->values erase with zero Wasm instructions"
    (define direct-wat
      (compile-datums
       '((: f (→ i32 i32 (Values i32 i32)))
         (define (f a b) (values a b)))))
    (define roundtrip-wat
      (compile-datums
       '((: f (→ i32 i32 (Values i32 i32)))
         (define (f a b) (list->values (list a b))))))
    (check-equal? roundtrip-wat direct-wat)

    (define direct-void-wat
      (compile-datums
       '((: g (→ i32))
         (define (g) (let-values ([() (values)]) 42)))))
    (define erased-void-wat
      (compile-datums
       '((: g (→ i32))
         (define (g) (let-values ([() (void->values (void))]) 42)))))
    (check-equal? erased-void-wat direct-void-wat))

  (test-case "Field refinements are preserved across vector and list->values"
    (define prog
      '((: require-pos (→ (Refine [n : i32] (< 0 n)) i32))
        (define (require-pos n) n)
        (: pack-and-unpack (→ i32 i32))
        (define (pack-and-unpack x)
          (if (s32< 0 x)
              (let-values ([(p) (ann (list x 10) (List (Refine [n : i32] (< 0 n)) i32))])
                (let-values ([(pos tag) (list->values p)])
                  (i32+ (require-pos pos) tag)))
              0))
        (: probe-pos (→ i32))
        (define (probe-pos) (pack-and-unpack 5))
        (: probe-neg (→ i32))
        (define (probe-neg) (pack-and-unpack -3))))
    (check-datums-path-a-and-c! prog
                                (list (cons "probe-pos" (eval-ok '(15)))
                                      (cons "probe-neg" (eval-ok '(0))))))

  ;; ===========================================================================
  ;; 3. Negative Soundness Tests (Issue #59 Acceptance Matrix)
  ;; ===========================================================================

  (reject "Copying a linear Vector is rejected"
          #rx"linear binding already consumed: p"
          '((: bad (→ (List i32 (Box i32)) (Values (List i32 (Box i32)) (List i32 (Box i32)))))
            (define (bad p) (values p p))))

  (reject "Dropping a linear Vector is rejected"
          #rx"unused linear binding: p"
          '((: bad (→ (List i32 (Box i32)) i32))
            (define (bad p) 0)))

  (reject "Storing a View-containing Vector into Box is rejected"
          #rx"cannot contain View type"
          '((: bad (→ (Box (List i32 (View (Box i32)))) i32))
            (define (bad b) 0)))

  (reject "Storing a View-containing Vector into Vectorof is rejected"
          #rx"cannot contain View type"
          '((: bad (→ (Vectorof (List i32 (View (Box i32))) 1 0) i32))
            (define (bad v) 0)))

  (reject "Storing a View-containing Vector into a struct field is rejected"
          #rx"cannot contain View type"
          '((struct bad-holder ([v : (List i32 (View (Box i32)))]))
            (: probe (→ i32))
            (define (probe) 0)))

  (reject "Returning a View-containing Vector escaping view is rejected"
          #rx"view: result type cannot contain View"
          '((: bad (→ (Box i32) (Values (Box i32) (List i32 (View (Box i32))))))
            (define (bad b)
              (let-values ([(escaped) (view (b) (list 1 b))])
                (values b escaped)))))

  ;; Values forbidden in all Value positions
  (reject "Values forbidden in function parameter position"
          #rx"Values is only allowed in top-level return-channel positions"
          '((: bad (→ (Values i32 i32) i32))
            (define (bad x) 0)))

  (reject "Values forbidden inside Vector"
          #rx"Values is only allowed in top-level return-channel positions"
          '((: bad (→ (List (Values i32 i32) i32)))
            (define (bad) (list 1 2))))

  (reject "Values forbidden inside struct field"
          #rx"Values is only allowed in top-level return-channel positions"
          '((struct bad ([f : (Values i32 i32)]))
            (: probe (→ i32))
            (define (probe) 0)))

  (reject "Values forbidden inside Box"
          #rx"Values is only allowed in top-level return-channel positions"
          '((: bad (→ (Box (Values i32 i32)) i32))
            (define (bad b) 0)))

  (reject "Values forbidden inside Vectorof"
          #rx"Values is only allowed in top-level return-channel positions"
          '((: bad (→ (Vectorof (Values i32 i32) 1 0) i32))
            (define (bad v) 0)))

  (reject "Values forbidden inside Slice"
          #rx"Values is only allowed in top-level return-channel positions"
          '((: bad (∀ ([p : Prov]) (→ (Slice p (Values i32 i32) 0 1) i32)))
            (define (bad s) 0)))

  (reject "Values forbidden inside ⊕ (no return-channel ⊕)"
          #rx"Values is only allowed in top-level return-channel positions"
          '((: bad (→ Boolean (⊕ (Values i32 i32) i32)))
            (define (bad flag) (if flag (variant 0 (list 1 2)) (variant 1 3)))))

  (reject "Empty (Values) forbidden inside ⊕"
          #rx"Values is only allowed in top-level return-channel positions"
          '((: bad (→ Boolean (⊕ (Values) i32)))
            (define (bad flag) (if flag (variant 0 (list)) (variant 1 3)))))

  (reject "Values forbidden in ann (multi-value channel)"
          #rx"Values is only allowed in top-level return-channel positions"
          '((: bad (→ i32))
            (define (bad)
              (let-values ([(x y) (ann (values 20 22) (Values i32 i32))])
                (i32+ x y)))))

  (reject "Empty (Values) forbidden in ann"
          #rx"Values is only allowed in top-level return-channel positions"
          '((: bad (→ i32))
            (define (bad)
              (let-values ([() (ann (values) (Values))])
                42))))

  (reject "Values forbidden in define-type alias (multi-value channel)"
          #rx"Values is only allowed in top-level return-channel positions"
          '((define-type R (Values i32 i32))
            (: f (→ R))
            (define (f) (values 20 22))))

  (reject "Empty (Values) forbidden in define-type alias"
          #rx"Values is only allowed in top-level return-channel positions"
          '((define-type E (Values))
            (: f (→ E))
            (define (f) (values))))

  (reject "Values forbidden in parameterized define-type alias"
          #rx"Values is only allowed in top-level return-channel positions"
          '((define-type (PairRet a b) (Values a b))
            (: f (→ (PairRet i32 i32)))
            (define (f) (values 20 22))))

  ;; Syntax-enforced single-payload arity on variant and match/values-at (even on Dead scrutinees)
  (reject "variant rejects 0 payload expressions at syntax level"
          #rx"expected [(]variant k expr[)]"
          '((: bad (→ (⊕ 1 i32)))
            (define (bad) (variant 0))))

  (reject "variant rejects 2 payload expressions at syntax level"
          #rx"expected [(]variant k expr[)]"
          '((: bad (→ (⊕ (List i32 i32) i32)))
            (define (bad) (variant 0 1 2))))

  (reject "match/values-at rejects multi-pattern arm even on Dead scrutinee"
          #rx"expected [(]variant k pattern[)]"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: bad (→ i32))
            (define (bad)
              (match (absurd (stop))
                [(variant 0 x y) 42]))))

  (reject "match/values-at rejects 0-pattern arm even on Dead scrutinee"
          #rx"expected a pattern identifier"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: bad (→ i32))
            (define (bad)
              (match (absurd (stop))
                [(0) 42]))))

  (reject "Nested (Values (Values ...) ...) is rejected"
          #rx"Values is only allowed in top-level return-channel positions"
          '((: bad (→ (Values (Values i32 i32) i32)))
            (define (bad) (values 1 2 3))))

  (reject "Nested (Values (Values)) is rejected"
          #rx"Values is only allowed in top-level return-channel positions"
          '((: bad (→ (Values (Values))))
            (define (bad) (values))))

  ;; Nominal vs structural distinction & single-element Vector non-collapse
  (reject "Nominal Struct cannot be forged from equal-layout Vector"
          #rx"expected Point, got [(]List i32 i32[)]"
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: bad (→ Point))
            (define (bad) (list 1 2))))

  (reject "Void cannot be used where (List) / 1 is expected"
          #rx"expected [(]List[)], got Void"
          '((: bad (→ (List)))
            (define (bad) (void))))

  (reject "(List) / 1 cannot be used where Void is expected"
          #rx"expected Void, got [(]List[)]"
          '((: bad (→ Void))
            (define (bad) (list))))

  (reject "(List T) does not collapse to T"
          #rx"expected i32, got [(]List i32[)]"
          '((: bad (→ (List i32) i32))
            (define (bad v) v)))

  (reject "T cannot be used where (List T) is expected"
          #rx"expected [(]List i32[)], got i32"
          '((: bad (→ i32 (List i32)))
            (define (bad x) x)))

  ;; begin in PR 2 allows Copy values and (Values), and rejects linear resources
  (test-case "begin allows (List) and (Values) as intermediate expressions in PR 2"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: ok (→ i32))
          (define (ok) (begin (list) (values) 1)))))))

  ;; Dead-operand explicit type evidence in variant
  (test-case "variant preserves explicit type evidence from dead operands for earlier polymorphic arguments"
    (check-not-exn
     (λ ()
       (compile-datums
        '((: stop (→ 0))
          (define (stop) (stop))
          (: keep (∀ (a) (→ (EBox a) (⊕ a 1) (⊕ a 1))))
          (define (keep eb s) (debox eb) s)
          (: f (→ i32))
          (define (f)
            (let-values ([(s) (keep (ebox) (variant 0 (ann (absurd (stop)) i32)))])
              42)))))))

  (reject "variant rejects mismatched explicit type annotation on dead operand in sum arm"
          #rx"variant 0 payload 1: expected i32, got Boolean"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: bad (→ (⊕ i32 1)))
            (define (bad) (variant 0 (ann (absurd (stop)) Boolean)))))

  (reject "variant rejects mismatched explicit type annotation on dead operand in 1-arm type"
          #rx"variant 0 payload 1: expected i32, got Boolean"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: bad (→ (⊕ i32)))
            (define (bad) (variant 0 (ann (absurd (stop)) Boolean)))))

  (reject "variant rejects mismatched explicit type annotation on dead operand in finite type"
          #rx"variant 0 payload 1: expected [(]List[)], got Boolean"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: bad (→ 2))
            (define (bad) (variant 0 (ann (absurd (stop)) Boolean))))))
