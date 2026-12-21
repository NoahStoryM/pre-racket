#lang racket/base

(require racket/list
         racket/match
         rackunit
         pre-racket/private/ast
         pre-racket/private/check
         pre-racket/private/lower
         pre-racket
         pre-racket/private/wasm-ir
         pre-racket/private/wat
         "support.rkt"
         "tlv.rkt")

(module+ test
  (test-case "lower-to-wasm returns a structured wasm-module with raw unescaped export names"
    (define forms
      '((: λ-值 (→ i32))
        (define (λ-值) 42)
        (: helper (→ (Box i32) i32))
        (define (helper b)
          (let-values ([(eb v) (take b)])
            (begin (debox eb) v)))))
    (define mod (compile-datums-wasm forms))
    (check-true (wasm-module? mod))
    (check-equal? (wasm-module-memory mod) (wasm-memory 1 1))
    (check-equal? (car (wasm-module-globals mod))
                  (wasm-global '$bump #t 'i32 '(i32.const 4)))
    ;; IR holds raw unescaped Unicode export string; scalar-only export filter excludes helper.
    (check-equal? (wasm-module-exports mod)
                  (list (wasm-export "λ-值" 'func '$_-_)))
    ;; Pure WAT serializer handles UTF-8 byte escaping.
    (define wat (wasm-module->wat mod))
    (check-regexp-match #rx"\\(export \"\\\\ce\\\\bb-\\\\e5\\\\80\\\\bc\" \\(func \\$_-_\\)\\)" wat)
    (check-equal? wat (compile-datums forms)))

  (test-case "wasm-module->wat of lower-to-wasm is byte-identical to emit-wat"
    (define checked
      (check-module
       (parse-module
        (map (λ (form) (datum->syntax #f form))
             '((: pick (→ (⊕ 1 i32) (Values i32 i32)))
               (define (pick s)
                 (match s
                   [(variant 0 _) (values 7 8)]
                   [(variant 1 x) (values x (i32+ x 1))]))
               (: probe (→ (Values i32 i32)))
               (define (probe) (pick (variant 1 19))))))))
    (define mod (lower-to-wasm checked))
    (check-true (wasm-module? mod))
    (check-equal? (wasm-module-exports mod) (list (wasm-export "probe" 'func '$probe)))
    (check-equal? (wasm-module->wat mod) (emit-wat checked))
    ;; Demo and multi-bucket structure programs match across compile-pre-racket and compile-pre-racket-wasm.
    (check-equal? (wasm-module->wat (demo-wasm)) (demo-wat))
    (check-equal? (wasm-module->wat (compile-datums-wasm structure-program))
                  (compile-datums structure-program)))

  (test-case "lower-to-wasm and wasm-module->wat reject invalid inputs"
    (check-exn exn:fail:contract? (λ () (lower-to-wasm 'not-a-checked-module)))
    (check-exn exn:fail:contract? (λ () (wasm-module->wat 'not-a-wasm-module))))

  (test-case "Straight-line take->put elides redundant loads/stores while preserving swaps, reallocs, and side effects"
    (define (count-ops instrs op)
      (for/sum ([ins (in-list instrs)])
        (match ins
          [`(,head ,_ ...) #:when (eq? head op) 1]
          [`(if ,_ ... (then ,t ...) (else ,e ...)) (+ (count-ops t op) (count-ops e op))]
          [`(if ,_ ... (then ,t ...)) (count-ops t op)]
          [`(block ,_ (result ,_ ...) ,body ...) (count-ops body op)]
          [`(block ,_ ,body ...) (count-ops body op)]
          [`(loop ,_ (result ,_ ...) ,body ...) (count-ops body op)]
          [`(loop ,_ ,body ...) (count-ops body op)]
          [_ 0])))
    (define (func-body-by-id mod id)
      (wasm-func-body
       (findf (λ (f) (eq? (wasm-func-id f) id)) (wasm-module-functions mod))))

    (define mod
      (compile-datums-wasm
       '((struct nil () #:type-name Nil)
         (struct point ([x : i32] [y : i32]) #:type-name Point)
         (struct tagged ([n : Nil] [v : i32]) #:type-name Tagged)
         ;; $f0: single-slot identity roundtrip -> 0 load, 0 store
         (: roundtrip (-> (Box i32) (Box i32)))
         (define (roundtrip b)
           (let-values ([(d x) (take b)]) (put d x)))
         ;; $f1: 2-field point-take -> point-put changing only x -> 1 load, 1 store
         (: bump-x-struct (-> (Box Point) (Box Point)))
         (define (bump-x-struct p)
           (let-values ([(eb x y) (point-take p)])
             (point-put eb (i32+ x 1) y)))
         ;; $f2: 2-field take+match -> put changing only x -> 1 load, 1 store
         (: bump-x-take-match (-> (Box Point) (Box Point)))
         (define (bump-x-take-match p)
           (let-values ([(eb v) (take p)])
             (match v
               [(point x y) (put eb (point (i32+ x 1) y))])))
         ;; $f3: 2-field take+match -> point-put unchanged -> 0 load, 0 store
         (: roundtrip-take-match (-> (Box Point) (Box Point)))
         (define (roundtrip-take-match p)
           (let-values ([(eb v) (take p)])
             (match v
               [(point x y) (point-put eb x y)])))
         ;; $f4: negative — swapping two fields must keep 2 loads and 2 stores
         (: swap-xy (-> (Box Point) (Box Point)))
         (define (swap-xy p)
           (let-values ([(eb x y) (point-take p)])
             (point-put eb y x)))
         ;; $f5: negative — debox + same-bucket realloc must keep 1 load and 1 store
         (: realloc-same-bucket (-> (Box i32) (Box i32)))
         (define (realloc-same-bucket b)
           (let-values ([(eb x) (take b)])
             (begin (debox eb)
                    (put (ann (ebox) (EBox i32)) x))))
         ;; $f6: helper with 0-slot side effect
         (: free-then-nil (-> (EBox i32) Nil))
         (define (free-then-nil eb) (begin (debox eb) (nil)))
         ;; $f7: negative — 0-slot side-effecting operand must still execute and bail out of elision
         (: side-effect-put (-> (Box Tagged) (EBox i32) (Box Tagged)))
         (define (side-effect-put b other)
           (let-values ([(eb _n v) (tagged-take b)])
             (tagged-put eb (free-then-nil other) v))))))

    ;; Positive cases: target function bodies only (excluding allocator/init).
    (check-equal? (count-ops (func-body-by-id mod '$roundtrip) 'i32.load) 0)
    (check-equal? (count-ops (func-body-by-id mod '$roundtrip) 'i32.store) 0)
    (check-equal? (count-ops (func-body-by-id mod '$bump-x-struct) 'i32.load) 1)
    (check-equal? (count-ops (func-body-by-id mod '$bump-x-struct) 'i32.store) 1)
    (check-equal? (count-ops (func-body-by-id mod '$bump-x-take-match) 'i32.load) 1)
    (check-equal? (count-ops (func-body-by-id mod '$bump-x-take-match) 'i32.store) 1)
    (check-equal? (count-ops (func-body-by-id mod '$roundtrip-take-match) 'i32.load) 0)
    (check-equal? (count-ops (func-body-by-id mod '$roundtrip-take-match) 'i32.store) 0)

    ;; Negative cases: swaps, reallocs, and side effects are never falsely elided.
    (check-equal? (count-ops (func-body-by-id mod '$swap-xy) 'i32.load) 2)
    (check-equal? (count-ops (func-body-by-id mod '$swap-xy) 'i32.store) 2)
    (check-equal? (count-ops (func-body-by-id mod '$realloc-same-bucket) 'i32.load) 1)
    (check-equal? (count-ops (func-body-by-id mod '$realloc-same-bucket) 'i32.store) 1)
    (check-equal? (count-ops (func-body-by-id mod '$side-effect-put) 'call) 1)
    (check-equal? (count-ops (func-body-by-id mod '$side-effect-put) 'i32.load) 1)
    (check-equal? (count-ops (func-body-by-id mod '$side-effect-put) 'i32.store) 1))

  (test-case "Read-only View traversals (sum-list, get-tail) emit zero i32.store instructions"
    (define (count-ops instrs op)
      (for/sum ([ins (in-list instrs)])
        (match ins
          [`(,head ,_ ...) #:when (eq? head op) 1]
          [`(if ,_ ... (then ,t ...) (else ,e ...)) (+ (count-ops t op) (count-ops e op))]
          [`(if ,_ ... (then ,t ...)) (count-ops t op)]
          [`(block ,_ (result ,_ ...) ,body ...) (count-ops body op)]
          [`(block ,_ ,body ...) (count-ops body op)]
          [`(loop ,_ (result ,_ ...) ,body ...) (count-ops body op)]
          [`(loop ,_ ,body ...) (count-ops body op)]
          [_ 0])))
    (define (func-body-by-id mod id)
      (wasm-func-body
       (findf (λ (f) (eq? (wasm-func-id f) id)) (wasm-module-functions mod))))

    (define mod
      (compile-datums-wasm
       '((struct nil () #:type-name Nil)
         (struct ([a : Reg]) lcons ([head : a] [tail : (Listof a)]) #:type-name Cons)
         (define-type (Listof a) (Box (⊕ Nil (Cons a))))
         ;; $f0: sum-list (pure read-only traversal -> 0 i32.store)
         (: sum-list (→ (View (Listof i32)) i32))
         (define (sum-list xs)
           (match+ (box-ref xs)
             [(nil) 0]
             [(lcons h t) (i32+ h (sum-list t))]))
         ;; $f1: get-tail (returns sub-view -> 0 i32.store)
         (: get-tail (→ (View (Listof i32)) (View (Listof i32))))
         (define (get-tail xs)
           (match+ (box-ref xs)
             [(nil) xs]
             [(lcons _ t) t])))))

    (check-equal? (count-ops (func-body-by-id mod '$sum-list) 'i32.store) 0)
    (check-equal? (count-ops (func-body-by-id mod '$get-tail) 'i32.store) 0))

  (test-case "Asymmetric-sum fusion loads only tag + active arm slots"
    (define (count-ops instrs op)
      (for/sum ([ins (in-list instrs)])
        (match ins
          [`(,head ,_ ...) #:when (eq? head op) 1]
          [`(if ,_ ... (then ,t ...) (else ,e ...)) (+ (count-ops t op) (count-ops e op))]
          [`(if ,_ ... (then ,t ...)) (count-ops t op)]
          [`(block ,_ (result ,_ ...) ,body ...) (count-ops body op)]
          [`(block ,_ ,body ...) (count-ops body op)]
          [`(loop ,_ (result ,_ ...) ,body ...) (count-ops body op)]
          [`(loop ,_ ,body ...) (count-ops body op)]
          [_ 0])))
    ;; Extract per-arm instruction lists (in tag order) from a br_table dispatch block.
    (define (extract-br-table-arms instrs)
      (define done-block
        (findf (λ (ins)
                 (match ins
                   [`(block ,_ (result ,_ ...) (block ,_ ,_ ...) (unreachable)) #t]
                   [`(block ,_ (block ,_ ,_ ...) (unreachable)) #t]
                   [_ #f]))
               instrs))
      (define trap-body
        (match done-block
          [`(block ,_ (result ,_ ...) (block ,_ ,tb ...) (unreachable)) tb]
          [`(block ,_ (block ,_ ,tb ...) (unreachable)) tb]))
      (let peel ([body trap-body] [acc '()])
        (match body
          [`((block ,_ ,inner ...) ,arm-code ... (br ,_))
           (peel inner (cons arm-code acc))]
          [_ acc])))
    (define (func-body-by-id mod id)
      (wasm-func-body
       (findf (λ (f) (eq? (wasm-func-id f) id)) (wasm-module-functions mod))))

    (define mod
      (compile-datums-wasm
       '((struct empty () #:type-name Empty)
         (struct quad ([a : i32] [b : i32] [c : i32] [d : i32]) #:type-name Quad)
         (define-type Asym (Box (⊕ Empty Quad)))

         ;; $f0: fused take+match on asymmetric sum (0-slot Empty vs 4-slot Quad)
         (: sum-asym-box (→ Asym i32))
         (define (sum-asym-box x)
           (let-values ([(eb val) (take x)]) (match+ val [(empty) (debox eb) 0]
             [(quad a b c d) (debox eb) (i32+ (i32+ a b) (i32+ c d))])))

         ;; $f1: fused (match+ (box-ref v) ...) on asymmetric View sum
         (: sum-asym-view-direct (→ (View Asym) i32))
         (define (sum-asym-view-direct v)
           (match+ (box-ref v)
             [(empty) 0]
             [(quad a b c d) (i32+ (i32+ a b) (i32+ c d))]))

         ;; $f2: fused let-bound (let ([x (box-ref v)]) (match x ...)) on asymmetric View sum
         (: sum-asym-view-let (→ (View Asym) i32))
         (define (sum-asym-view-let v)
           (let ([x (box-ref v)])
             (match+ x
               [(empty) 0]
               [(quad a b c d) (i32+ (i32+ a b) (i32+ c d))])))

         ;; $f3: sparse 0-arm (Box (⊕ 0 Empty Quad)) still fuses and routes tag 0 to unreachable
         (: sum-asym-sparse (→ (Box (⊕ 0 Empty Quad)) i32))
         (define (sum-asym-sparse x)
           (let-values ([(eb val) (take x)])
             (match+ val
               [(empty) (debox eb) 0]
               [(quad a b c d) (debox eb) (i32+ (i32+ a b) (i32+ c d))])))

         ;; $f4: tag-only discrimination (neither arm reads payload -> 1 load total)
         (: is-quad-box (→ Asym i32))
         (define (is-quad-box x)
           (let-values ([(eb val) (take x)])
             (match+ val
               [(empty) (debox eb) 0]
               [(quad _a _b _c _d) (debox eb) 1]))))))

    ;; Total loads: 1 tag + 0 (Empty) + 4 (Quad) = 5.
    (for ([fid (in-list '($sum-asym-box $sum-asym-view-direct $sum-asym-view-let $sum-asym-sparse))])
      (define body (func-body-by-id mod fid))
      (check-equal? (count-ops body 'i32.load) 5
                    (format "~a should emit 1 tag + 4 Quad = 5 loads" fid))
      (check-equal? (count-ops body 'i32.store) 0
                    (format "~a should emit zero stores" fid))
      ;; Verify per-arm loads: Empty arm has 0 payload loads, Quad arm has 4 payload loads.
      (define arm-bodies (extract-br-table-arms body))
      (check-equal? (length arm-bodies) 2)
      (check-equal? (count-ops (first arm-bodies) 'i32.load) 0
                    (format "~a Empty arm must emit 0 payload loads" fid))
      (check-equal? (count-ops (second arm-bodies) 'i32.load) 4
                    (format "~a Quad arm must emit 4 payload loads" fid)))
    ;; Tag-only match loads only the tag word (1 load total).
    (check-equal? (count-ops (func-body-by-id mod '$is-quad-box) 'i32.load) 1))

  (test-case "TLV decoder Box (⊕ ...) emits exact load/store/allocator counts; View emits 0 stores"
    (define (count-ops instrs op)
      (for/sum ([ins (in-list instrs)])
        (match ins
          [`(,head ,_ ...) #:when (eq? head op) 1]
          [`(if ,_ ... (then ,t ...) (else ,e ...)) (+ (count-ops t op) (count-ops e op))]
          [`(if ,_ ... (then ,t ...)) (count-ops t op)]
          [`(block ,_ (result ,_ ...) ,body ...) (count-ops body op)]
          [`(block ,_ ,body ...) (count-ops body op)]
          [`(loop ,_ (result ,_ ...) ,body ...) (count-ops body op)]
          [`(loop ,_ ,body ...) (count-ops body op)]
          [_ 0])))
    (define (count-allocator-calls instrs prefix)
      (for/sum ([ins (in-list instrs)])
        (match ins
          [`(call ,callee)
           #:when (regexp-match? prefix (symbol->string callee))
           1]
          [`(if ,_ ... (then ,t ...) (else ,e ...))
           (+ (count-allocator-calls t prefix) (count-allocator-calls e prefix))]
          [`(if ,_ ... (then ,t ...)) (count-allocator-calls t prefix)]
          [`(block ,_ (result ,_ ...) ,body ...) (count-allocator-calls body prefix)]
          [`(block ,_ ,body ...) (count-allocator-calls body prefix)]
          [`(loop ,_ (result ,_ ...) ,body ...) (count-allocator-calls body prefix)]
          [`(loop ,_ ,body ...) (count-allocator-calls body prefix)]
          [_ 0])))
    (define (func-body-by-id mod id)
      (wasm-func-body
       (findf (λ (f) (eq? (wasm-func-id f) id)) (wasm-module-functions mod))))

    (define box-mod (compile-datums-wasm tlv-box-program))

    ;; decode-payload and decode-records
    (for ([fid (in-list '($decode-payload $decode-records))]
          [expected-loads (in-list '(3 5))]
          [expected-frees (in-list '(2 4))])
      (define box-body (func-body-by-id box-mod fid))
      (check-equal? (count-ops box-body 'i32.load) expected-loads)
      (check-equal? (count-ops box-body 'i32.store) 0)
      (check-equal? (count-allocator-calls box-body #rx"^\\$free-") expected-frees)
      (check-equal? (count-allocator-calls box-body #rx"^\\$alloc-") 0))

    ;; decode-payload-view and decode-records-view: 0 stores, 0 alloc/free, exact same loads.
    (for ([fid (in-list '($decode-payload-view $decode-records-view))]
          [expected-loads (in-list '(3 5))])
      (define view-body (func-body-by-id box-mod fid))
      (check-equal? (count-ops view-body 'i32.load) expected-loads)
      (check-equal? (count-ops view-body 'i32.store) 0)
      (check-equal? (count-allocator-calls view-body #rx"^\\$(alloc|free)-") 0)))

  (test-case "Single-inhabited-arm sum niche layout elides tag, br_table, and collapses (Box (⊕ 0 (List))) to ZST"
    (define (count-ops instrs op)
      (for/sum ([ins (in-list instrs)])
        (match ins
          [`(,head ,_ ...) #:when (eq? head op) 1]
          [`(if ,_ ... (then ,t ...) (else ,e ...)) (+ (count-ops t op) (count-ops e op))]
          [`(if ,_ ... (then ,t ...)) (count-ops t op)]
          [`(block ,_ (result ,_ ...) ,body ...) (count-ops body op)]
          [`(block ,_ ,body ...) (count-ops body op)]
          [`(loop ,_ (result ,_ ...) ,body ...) (count-ops body op)]
          [`(loop ,_ ,body ...) (count-ops body op)]
          [_ 0])))
    (define (count-allocator-calls instrs prefix)
      (for/sum ([ins (in-list instrs)])
        (match ins
          [`(call ,callee) #:when (regexp-match? prefix (symbol->string callee)) 1]
          [`(if ,_ ... (then ,t ...) (else ,e ...))
           (+ (count-allocator-calls t prefix) (count-allocator-calls e prefix))]
          [`(if ,_ ... (then ,t ...)) (count-allocator-calls t prefix)]
          [`(block ,_ (result ,_ ...) ,body ...) (count-allocator-calls body prefix)]
          [`(block ,_ ,body ...) (count-allocator-calls body prefix)]
          [`(loop ,_ (result ,_ ...) ,body ...) (count-allocator-calls body prefix)]
          [`(loop ,_ ,body ...) (count-allocator-calls body prefix)]
          [_ 0])))
    (define (func-by-id mod id)
      (findf (λ (f) (eq? (wasm-func-id f) id)) (wasm-module-functions mod)))

    ;; Part A: ZST collapse for (Box (⊕ 0 (List))) -> 0 allocator buckets/calls, 0 loads, 0 stores, 0 br_table.
    (define zst-mod
      (compile-datums-wasm
       '((: zst-sum-box (→ i32))
         (define (zst-sum-box)
           (let* ([b (put (ann (ebox) (EBox (⊕ 0 (List)))) (variant 1 (list)))]
                  [r (view (b) (match (box-ref b) [(variant 1 _) 7]))])
             (let*-values ([(eb v) (take b)])
               (debox eb)
               (match v [(variant 1 _) r])))))))
    (define zst-wat (wasm-module->wat zst-mod))
    (check-false (regexp-match? #rx"[$]alloc-|[$]free-" zst-wat))
    (check-equal? (count-ops (wasm-func-body (func-by-id zst-mod '$zst-sum-box)) 'br_table) 0)
    (check-equal? (count-ops (wasm-func-body (func-by-id zst-mod '$zst-sum-box)) 'i32.load) 0)
    (check-equal? (count-ops (wasm-func-body (func-by-id zst-mod '$zst-sum-box)) 'i32.store) 0)

    ;; Part B: Slot widths, 4-byte bucket for (Box (⊕ 0 i32)), 2-load offset 0/4 for (Box (⊕ 0 Point)),
    ;; struct field layout, and nested sum layout.
    (define mod
      (compile-datums-wasm
       '((struct point ([x : i32] [y : i32]) #:type-name Point)
         (struct wrap ([s : (⊕ 0 i32)] [y : i32]) #:type-name Wrap)
         ;; $f0: (⊕ 0 i32) -> 1 param slot, 1 result slot, 0 br_table, no tag i32.const 1
         (: unwrap-i32 (→ (⊕ 0 i32) i32))
         (define (unwrap-i32 s)
           (match s [(variant 1 x) x]))
         ;; $f1: construct (⊕ 0 i32) -> 1 result slot, no tag i32.const 1
         (: mk-i32 (→ i32 (⊕ 0 i32)))
         (define (mk-i32 n) (variant 1 n))
         ;; $f2: (⊕ 0 Point 0) -> 2 param slots, 1 result slot, 0 br_table
         (: unwrap-point (→ (⊕ 0 Point 0) i32))
         (define (unwrap-point s)
           (match s [(variant 1 (point x y)) (i32+ x y)]))
         ;; $f3: (⊕ 0 (List)) -> 0 param slots, 0 result slots, 0 br_table
         (: id-unit-sum (→ (⊕ 0 (List)) (⊕ 0 (List))))
         (define (id-unit-sum s)
           (match s [(variant 1 u) (variant 1 u)]))
         ;; $f4: (Box (⊕ 0 i32)) uses $alloc-4 / $free-4 (not 8-byte)
         (: box-i32-sum (→ i32))
         (define (box-i32-sum)
           (let* ([b (put (ann (ebox) (EBox (⊕ 0 i32))) (variant 1 42))])
             (let*-values ([(eb v) (take b)])
               (debox eb)
               (match+ v [x x]))))
         ;; $f5: (Box (⊕ 0 Point)) via take+match -> 2 loads (offset=0, offset=4), 0 br_table
         (: take-point-sum (→ (Box (⊕ 0 Point)) i32))
         (define (take-point-sum b)
           (let-values ([(eb v) (take b)])
             (match+ v
               [(point x y) (debox eb) (i32+ x y)])))
         ;; $f6: (View (Box (⊕ 0 Point))) via box-ref -> 2 loads (offset=0, offset=4), 0 stores, 0 br_table
         (: view-point-sum (→ (View (Box (⊕ 0 Point))) i32))
         (define (view-point-sum v)
           (match+ (box-ref v)
             [(point x y) (i32+ x y)]))
         ;; $f7: Wrap([s : (⊕ 0 i32)] [y : i32]) -> 2 param slots
         (: unwrap-wrap (→ Wrap i32))
         (define (unwrap-wrap w)
           (match w
             [(wrap s y) (i32+ (match+ s [x x]) y)]))
         ;; $f8: Nested (⊕ (⊕ 0 i32) (Box i32)) -> 2 param slots (1 tag + 1 payload)
         (: unwrap-nested (→ (⊕ (⊕ 0 i32) (Box i32)) i32))
         (define (unwrap-nested s)
           (match s
             [(variant 0 inner) (match+ inner [x x])]
             [(variant 1 b) (let*-values ([(eb x) (take b)]) (debox eb) x)])))))

    (check-equal? (length (wasm-func-params (func-by-id mod '$unwrap-i32))) 1)
    (check-equal? (length (wasm-func-results (func-by-id mod '$unwrap-i32))) 1)
    (check-equal? (count-ops (wasm-func-body (func-by-id mod '$unwrap-i32)) 'br_table) 0)

    (check-equal? (length (wasm-func-params (func-by-id mod '$mk-i32))) 1)
    (check-equal? (length (wasm-func-results (func-by-id mod '$mk-i32))) 1)
    (check-equal? (wasm-func-body (func-by-id mod '$mk-i32)) '((local.get $v0)))

    (check-equal? (length (wasm-func-params (func-by-id mod '$unwrap-point))) 2)
    (check-equal? (count-ops (wasm-func-body (func-by-id mod '$unwrap-point)) 'br_table) 0)

    (check-equal? (length (wasm-func-params (func-by-id mod '$id-unit-sum))) 0)
    (check-equal? (length (wasm-func-results (func-by-id mod '$id-unit-sum))) 0)
    (check-equal? (count-ops (wasm-func-body (func-by-id mod '$id-unit-sum)) 'br_table) 0)

    (define f4-body (wasm-func-body (func-by-id mod '$box-i32-sum)))
    (check-equal? (count-allocator-calls f4-body #rx"^[$]alloc-4$") 1)
    (check-equal? (count-allocator-calls f4-body #rx"^[$]free-4$") 1)
    (check-equal? (count-allocator-calls f4-body #rx"^[$](alloc|free)-8$") 0)

    (for ([fid (in-list '($take-point-sum $view-point-sum))])
      (define body (wasm-func-body (func-by-id mod fid)))
      (check-equal? (count-ops body 'i32.load) 2 (format "~a must emit 2 loads" fid))
      (check-equal? (count-ops body 'i32.store) 0 (format "~a must emit 0 stores" fid))
      (check-equal? (count-ops body 'br_table) 0 (format "~a must emit 0 br_table" fid))
      (define body-str (format "~s" body))
      (check-regexp-match #rx"i32[.]load offset=0" body-str)
      (check-regexp-match #rx"i32[.]load offset=4" body-str)
      (check-false (regexp-match? #rx"i32[.]load offset=8" body-str)))

    (check-equal? (length (wasm-func-params (func-by-id mod '$unwrap-wrap))) 2)
    (check-equal? (length (wasm-func-params (func-by-id mod '$unwrap-nested))) 2))
  (test-case "Headerless Vectorof lowering: zero bounds checks, zero header loads, zero stores on vector-ref, zero alloc for ZST/cap=0"
    (define (count-ops instrs op)
      (for/sum ([ins (in-list instrs)])
        (match ins
          [`(,head ,_ ...) #:when (eq? head op) 1]
          [`(if ,_ ... (then ,t ...) (else ,e ...)) (+ (count-ops t op) (count-ops e op))]
          [`(if ,_ ... (then ,t ...)) (count-ops t op)]
          [`(block ,_ (result ,_ ...) ,body ...) (count-ops body op)]
          [`(block ,_ ,body ...) (count-ops body op)]
          [`(loop ,_ (result ,_ ...) ,body ...) (count-ops body op)]
          [`(loop ,_ ,body ...) (count-ops body op)]
          [_ 0])))
    (define (count-allocator-calls instrs rx)
      (for/sum ([ins (in-list instrs)])
        (match ins
          [`(call ,target) #:when (regexp-match? rx (symbol->string target)) 1]
          [`(if ,_ ... (then ,t ...) (else ,e ...))
           (+ (count-allocator-calls t rx) (count-allocator-calls e rx))]
          [`(if ,_ ... (then ,t ...)) (count-allocator-calls t rx)]
          [`(block ,_ (result ,_ ...) ,body ...) (count-allocator-calls body rx)]
          [`(block ,_ ,body ...) (count-allocator-calls body rx)]
          [_ 0])))
    (define (func-body-by-id mod id)
      (wasm-func-body
       (findf (λ (f) (eq? (wasm-func-id f) id)) (wasm-module-functions mod))))

    (define mod
      (compile-datums-wasm
       '((: dyn-ref (∀ ([f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))])
                       (→ (View (Vectorof i32 f e))
                          (Refine ([i : i32]) (and (s32>= i 0) (s32< i f)))
                          i32)))
         (define (dyn-ref v i) (vector-ref v i))

         (: const-ref (→ (View (Vectorof i32 4 0)) i32))
         (define (const-ref v) (vector-ref v 2))

         (: headerless-alloc (→ i32))
         (define (headerless-alloc)
           (let ([v (ann (empty-vector) (Empty-Vectorof i32 4))])
             (begin (drop-empty-vector v) 0)))

         (: zst-and-zero-cap (→ i32))
         (define (zst-and-zero-cap)
           (let* ([v0 (ann (empty-vector) (Empty-Vectorof Void 2147483647))]
                  [v1 (vector-push v0 0 (void))])
             (let*-values ([(v2 _) (vector-pop v1 1)]
                           [(vz) (ann (empty-vector) (Empty-Vectorof i32 0))])
               (begin
                 (drop-empty-vector v2)
                 (drop-empty-vector vz)
                 1)))))))

    ;; dyn-ref: dynamic vector-ref -> 1 load, 0 stores, 0 branches
    (define f0 (func-body-by-id mod '$dyn-ref))
    (check-equal? (count-ops f0 'i32.load) 1)
    (check-equal? (count-ops f0 'i32.store) 0)
    (check-equal? (count-ops f0 'if) 0)
    (check-equal? (count-ops f0 'br_if) 0)
    (check-equal? (count-ops f0 'br_table) 0)

    ;; const-ref: constant vector-ref at index 2 -> 1 load with offset=8, 0 mul/add/store/branches
    (define f1 (func-body-by-id mod '$const-ref))
    (check-equal? (count-ops f1 'i32.load) 1)
    (check-equal? (count-ops f1 'i32.mul) 0)
    (check-equal? (count-ops f1 'i32.add) 0)
    (check-equal? (count-ops f1 'i32.store) 0)
    (check-regexp-match #rx"i32[.]load offset=8" (format "~s" f1))

    ;; headerless-alloc: headerless 4 x i32 = 16 bytes -> $alloc-16 and $free-16
    (define f2 (func-body-by-id mod '$headerless-alloc))
    (check-equal? (count-allocator-calls f2 #rx"^[$]alloc-16$") 1)
    (check-equal? (count-allocator-calls f2 #rx"^[$]free-16$") 1)

    ;; zst-and-zero-cap: ZST + cap=0 -> 0 allocator calls, 0 loads, 0 stores
    (define f3 (func-body-by-id mod '$zst-and-zero-cap))
    (check-equal? (count-allocator-calls f3 #rx"^[$](alloc|free)-") 0)
    (check-equal? (count-ops f3 'i32.load) 0)
    (check-equal? (count-ops f3 'i32.store) 0)

    ;; Stage 3: vector-split-at and vector-append emit 0 loads/stores and 0 allocator calls
    (define mod-stage3
      (compile-datums-wasm
       '((: split-and-rejoin-const (∀ ([p : Prov])
                                      (→ (Slice p i32 4 0) (Slice p i32 4 0))))
         (define (split-and-rejoin-const v)
           (let-values ([(l r) (vector-split-at v 2)])
             (vector-append l r)))
         (: split-and-rejoin-dyn (∀ ([p : Prov] [f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))] [m : (Refine ([i : i32]) (s32>= i 0))])
                                    (→ (Slice p i32 f e)
                                       (Refine ([km : i32]) (and (and (s32>= km 0) (i32= km m)) (<= m f)))
                                       (Slice p i32 f e))))
         (define (split-and-rejoin-dyn v km)
           (let-values ([(l r) (vector-split-at v km)])
             (vector-append l r)))
         (: split-and-rejoin-zst (∀ ([p : Prov])
                                    (→ (Slice p Void 4 0) (Slice p Void 4 0))))
         (define (split-and-rejoin-zst v)
           (let-values ([(l r) (vector-split-at v 2)])
             (vector-append l r))))))
    (for ([fid (in-list '($split-and-rejoin-const $split-and-rejoin-dyn $split-and-rejoin-zst))])
      (define fn (func-body-by-id mod-stage3 fid))
      (check-equal? (count-allocator-calls fn #rx"^[$](alloc|free)-") 0)
      (check-equal? (count-ops fn 'i32.load) 0)
      (check-equal? (count-ops fn 'i32.store) 0)))

  (test-case "Readable Wasm function identifiers sanitize Unicode and disambiguate collisions against allocator helpers"
    (define mod
      (compile-datums-wasm
       '((: alloc-4 (→ i32))
         (define (alloc-4)
           (let*-values ([(b) (put (ebox) 7)]
                         [(eb v) (take b)])
             (debox eb)
             v))
         (: free-4 (→ i32))
         (define (free-4) 1)
         (: foo-α (→ i32))
         (define (foo-α) 2)
         (: foo-β (→ i32))
         (define (foo-β) 3)
         (: inc-box! (→ i32 i32))
         (define (inc-box! x) (i32+ x 1))
         (: valid? (→ i32 Boolean))
         (define (valid? x) (i32= x 0)))))
    (define ids (map wasm-func-id (wasm-module-functions mod)))
    (check-equal? (length ids) (length (remove-duplicates ids eq?)))
    (check-true (and (memq '$alloc-4 ids) #t))
    (check-true (and (memq '$free-4 ids) #t))
    (check-true (and (memq '$alloc-4-1 ids) #t))
    (check-true (and (memq '$free-4-1 ids) #t))
    (check-true (and (memq '$foo-_ ids) #t))
    (check-true (and (memq '$foo-_-1 ids) #t))
    (check-true (and (memq '$inc-box! ids) #t))
    (check-true (and (memq '$valid? ids) #t)))

  (test-case "Pure stack-only modules omit unused (memory ...) and $bump while memory-using modules keep them"
    (define pure-mod
      (compile-datums-wasm
       '((: add1 (→ i32 i32))
         (define (add1 x) (i32+ x 1))
         (: main (→ i32))
         (define (main) (add1 41)))))
    (check-false (wasm-module-memory pure-mod))
    (check-equal? (wasm-module-globals pure-mod) '())
    (define pure-wat (wasm-module->wat pure-mod))
    (check-false (regexp-match? #rx"[(]memory" pure-wat))
    (check-false (regexp-match? #rx"[$]bump" pure-wat))

    (define mem-mod
      (compile-datums-wasm
       '((: read-box (→ (Box i32) i32))
         (define (read-box b)
           (let*-values ([(eb v) (take b)])
             (debox eb)
             v)))))
    (check-equal? (wasm-module-memory mem-mod) (wasm-memory 1 1))
    (check-equal? (car (wasm-module-globals mem-mod))
                  (wasm-global '$bump #t 'i32 '(i32.const 4)))))
