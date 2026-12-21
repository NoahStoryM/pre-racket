#lang racket/base

;; A ↔ C differential test suite (Issue #16 Stage 2).
;;
;; Observational equivalence contract on monomorphic 0-arg scalar exports:
;;   - Path A (eval.rkt): independent source-level interpreter over checked-module
;;     with an unbounded abstract linear heap and dynamic ownership/zero-leak checks.
;;   - Path C (lower.rkt → wat.rkt → WABT): lowered wasm-module serialized to WAT,
;;     assembled with wat2wasm, validated with wasm-validate, and executed per
;;     zero-arg export on a fresh instance via wasm-interp -r <export>.
;;   - Outcomes are compared in the explicit 4-way algebra:
;;       (eval-ok (list i32-bits ...)) | (eval-trap 'unreachable) | (eval-limit 'fuel)
;;     with source rejection checked separately before evaluation.
;;   - Fixed-page OOM exhaustion fixtures (e.g., page-program's one-too-many and
;;     order-program's 64 KiB page-capacity tests) are bounded-memory tests and
;;     are intentionally excluded from unbounded-heap A ↔ C equality.

(require racket/file
         racket/list
         racket/match
         racket/port
         racket/string
         racket/system
         rackunit
         pre-racket/private/ast
         pre-racket/private/check
         pre-racket/private/eval
         pre-racket/private/lower
         pre-racket
         pre-racket/private/structs
         pre-racket/private/wasm-ir
         pre-racket/private/wat
         "support.rkt")

(define (normalize-outcome outcome)
  (match outcome
    [(eval-ok vals) (eval-ok (map i32-bits vals))]
    [_ outcome]))

(define (normalize-export-results pairs)
  (for/list ([pair (in-list pairs)])
    (cons (car pair) (normalize-outcome (cdr pair)))))

(define (run-tool tool . args)
  (define out (open-output-string))
  (define ok?
    (parameterize ([current-output-port out] [current-error-port out])
      (apply system* tool args)))
  (define output (get-output-string out))
  (unless ok?
    (fail-check (format "~a failed: ~a" tool output)))
  output)

(define (parse-wabt-line expected-name line)
  (define prefix (string-append expected-name "() =>"))
  (unless (string-prefix? line prefix)
    (fail-check (format "unexpected wasm-interp output line for ~s: ~a" expected-name line)))
  (define trimmed (string-trim (substring line (string-length prefix))))
  (cond
    [(string=? trimmed "")
     (cons expected-name (eval-ok '()))]
    [(string=? trimmed "error: unreachable executed")
     (cons expected-name (eval-trap 'unreachable))]
    [else
     (define parts (map string-trim (string-split trimmed ",")))
     (define vals
       (for/list ([p (in-list parts)])
         (match (regexp-match #rx"^i32:(-?[0-9]+)$" p)
           [(list _ digits) (i32-bits (string->number digits))]
           [_ (fail-check (format "unexpected wasm-interp value: ~a" p))])))
     (cons expected-name (eval-ok vals))]))

(define (wasm-interp-supports-run-export? wasm-interp)
  (define out (open-output-string))
  (parameterize ([current-output-port out] [current-error-port out])
    (system* wasm-interp "--help"))
  (regexp-match? #rx"--run-export" (get-output-string out)))

;; Assemble and validate once, then run each zero-arg export in its own fresh
;; wasm-interp instance so Path C matches Path A's fresh-instance contract.
(define (run-path-c-module wat2wasm wasm-validate wasm-interp mod
                           #:use-run-export? [use-run-export?
                                              (wasm-interp-supports-run-export? wasm-interp)])
  (define func-by-id
    (for/hasheq ([fn (in-list (wasm-module-functions mod))])
      (values (wasm-func-id fn) fn)))
  (define zero-arg-exports
    (for/list ([exp (in-list (wasm-module-exports mod))]
               #:when (and (eq? (wasm-export-kind exp) 'func)
                           (null? (wasm-func-params (hash-ref func-by-id (wasm-export-id exp))))))
      exp))
  (define dir (make-temporary-file "pre-racket-diff-~a" 'directory))
  (define text-path (build-path dir "program.wat"))
  (define binary-path (build-path dir "program.wasm"))
  (dynamic-wind
    void
    (λ ()
      (display-to-file (wasm-module->wat mod) text-path)
      (run-tool wat2wasm text-path "-o" binary-path)
      (when wasm-validate (run-tool wasm-validate binary-path))
      (cond
        [use-run-export?
         (for/list ([exp (in-list zero-arg-exports)])
           (define name (wasm-export-name exp))
           (define output (run-tool wasm-interp "-V" "200000" "-r" name binary-path))
           (define lines (filter non-empty-string? (string-split output "\n")))
           (unless (= (length lines) 1)
             (fail-check (format "expected 1 output line for export ~a, got: ~s" name lines)))
           (parse-wabt-line name (car lines)))]
        [else
         ;; Fallback for older WABT (e.g. 1.0.32) lacking --run-export:
         ;; emit a single-export module per export to preserve fresh instances.
         (match-define (wasm-module mem globs funcs _exps) mod)
         (for/list ([exp (in-list zero-arg-exports)] [idx (in-naturals)])
           (define name (wasm-export-name exp))
           (define single-wat (build-path dir (format "single-~a.wat" idx)))
           (define single-wasm (build-path dir (format "single-~a.wasm" idx)))
           (display-to-file (wasm-module->wat (wasm-module mem globs funcs (list exp))) single-wat)
           (run-tool wat2wasm single-wat "-o" single-wasm)
           (when wasm-validate (run-tool wasm-validate single-wasm))
           (define output (run-tool wasm-interp "-V" "200000" "--run-all-exports" single-wasm))
           (define lines (filter non-empty-string? (string-split output "\n")))
           (unless (= (length lines) 1)
             (fail-check (format "expected 1 output line for export ~a, got: ~s" name lines)))
           (parse-wabt-line name (car lines)))]))
    (λ () (delete-directory/files dir))))

(define (compare-a-vs-c checked mod wat2wasm wasm-validate wasm-interp)
  (define a-results (normalize-export-results (eval-pre-racket-exports checked)))
  (define c-results (run-path-c-module wat2wasm wasm-validate wasm-interp mod))
  (values (equal? a-results c-results) a-results c-results))

;; Shared fixtures covering unboxed sums, generalized Box/EBox, inst-at, define-type,
;; finite naturals, wrapping i32 arithmetic, hygienic macros, and fresh-instance page budgets.
(define sum-diff-program
  '((: box (∀ ([t : Reg]) (→ t (Box t))))
    (define (box v) (put (ebox) v))
    (: unbox (∀ ([t : Reg]) (→ (Box t) t)))
    (define (unbox b) (let*-values ([(eb v) (take b)]) (debox eb) v))

    (: dispatch-wide (→ (⊕ (List) (⊗ i32 i32) i32) (Values i32 i32)))
    (define (dispatch-wide s)
      (match s
        [(variant 2 n) (values n (i32+ n 1))]
        [(variant 0 _) (values 10 20)]
        [(variant 1 p) (let-values ([(a b) (list->values p)]) (values (i32+ a b) (i32- b a)))]))

    (: eval-nested (→ (⊕ (⊕ i32 1) i32) i32))
    (define (eval-nested s)
      (match s
        [(variant 0 inner)
         (match inner
           [(variant 0 x) (i32+ x 100)]
           [(variant 1 _) 200])]
        [(variant 1 y) (i32+ y 300)]))

    (: consume-linear-sum (→ (⊕ (Box i32) i32) i32))
    (define (consume-linear-sum s)
      (match s
        [(variant 0 b) (unbox b)]
        [(variant 1 n) n]))

    (: sum-probe (→ (Values i32 i32 i32 i32 i32 i32)))
    (define (sum-probe)
      (let*-values ([(a0 b0) (dispatch-wide (variant 0 (list)))]
                    [(a1 b1) (dispatch-wide (variant 1 (list 3 10)))]
                    [(n1) (eval-nested (ann (variant 0 (variant 0 5)) (⊕ (⊕ i32 1) i32)))]
                    [(l1) (consume-linear-sum (variant 0 (box 41)))])
        (values a0 b0 a1 b1 n1 l1)))))

(define generalized-box-diff-program
  '((: eval-wide (→ (⊕ (List) (⊗ i32 i32) i32) i32))
    (define (eval-wide s)
      (match s
        [(variant 0 _) 1000]
        [(variant 1 p) (let-values ([(a b) (list->values p)]) (i32+ a b))]
        [(variant 2 n) n]))

    (: box-overwrite-probe (→ (Values i32 i32 i32 i32)))
    (define (box-overwrite-probe)
      (let*-values ([(u-eb) ((inst-at ebox 0 (List)))]
                    [(u-b) (put u-eb (list))]
                    [(u-b _u1) (peek u-b)]
                    [(u-eb _u2) (take u-b)]
                    [(_) (debox u-eb)]
                    [(eb) ((inst-at ebox 0 (⊕ (List) (⊗ i32 i32) i32)))]
                    [(b) (put eb (variant 1 (list 111 222)))]
                    [(b old1) (swap b (variant 0 (list)))]
                    [(b peeked) (peek b)]
                    [(eb short1) (take b)]
                    [(b2) (put eb (variant 2 55))]
                    [(eb2 final) (take b2)])
        (debox eb2)
        (values (eval-wide old1)
                (eval-wide peeked)
                (eval-wide short1)
                (eval-wide final))))))

(define alias-fin-diff-program
  '((define-type Int i32)
    (define-type (Option a) (⊕ a 1))
    (struct nil () #:type-name Nil)
    (struct ([a : Reg]) lcons ([head : a] [tail : (Listof a)]) #:type-name Cons)
    (define-type (Listof a) (Box (⊕ Nil (Cons a))))

    (: mk-nil (∀ ([a : Reg]) (→ (Listof a))))
    (define (mk-nil) (put (ebox) (variant 0 (nil))))

    (: mk-cons (∀ ([a : Reg]) (→ a (Listof a) (Listof a))))
    (define (mk-cons x xs) (put (ebox) (variant 1 (lcons x xs))))

    (: swap-pair (∀ ([a : Reg]) (∀ ([b : Reg]) (→ a b (Values b a)))))
    (define (swap-pair x y) (values y x))

    (: rev-onto (∀ ([a : Reg]) (→ (Listof a) (Listof a) (Listof a))))
    (define (rev-onto xs acc)
      (let-values ([(eb v) (take xs)])
        (match+ v
          [(nil) (debox eb) acc]
          [(lcons h t) (rev-onto t (put eb (variant 1 (lcons h acc))))])))

    (: sum-list (→ (Listof Int) Int))
    (define (sum-list xs)
      (let-values ([(eb v) (take xs)])
        (match+ v
          [(nil) (debox eb) 0]
          [(lcons h t) (debox eb) (i32+ h (sum-list t))])))

    (: fin-index (→ 3 Int))
    (define (fin-index t)
      (match t [(variant 0 _) 10] [(variant 1 _) 20] [(variant 2 _) 30]))

    (: alias-fin-probe (→ (Values Int Int Int)))
    (define (alias-fin-probe)
      (let*-values ([(b-opt) ((inst-at put 0 (Option Int))
                              ((inst-at ebox 0 (Option Int)))
                              (variant 0 42))]
                    [(eb-opt o) (take b-opt)]
                    [(_) (debox eb-opt)]
                    [(v1) (match o [(variant 0 n) n] [(variant 1 _) 0])]
                    [(xs) (rev-onto (mk-cons 3 (mk-cons 7 (mk-cons 11 ((inst-at mk-nil 0 Int)))))
                                    ((inst-at mk-nil 0 Int)))]
                    [(b-n n2) ((inst-at (inst-at swap-pair 0 Int) 0 (Box Int))
                               (fin-index (variant 2 (list)))
                               (put (ebox) 5))]
                    [(eb-n v-box) (take b-n)])
        (debox eb-n)
        (values v1 (sum-list xs) (i32+ n2 v-box))))))

(define wrapping-i32-diff-program
  '((: bool->i32 (→ Boolean i32))
    (define (bool->i32 b) (if b 1 0))
    (: wrap-probe (→ (Values i32 i32 i32 i32)))
    (define (wrap-probe)
      (values (i32+ 2147483647 1)
              (i32- 0 1)
              (bool->i32 (s32< -1 0))
              (bool->i32 (s32< -2147483648 2147483647))))))

;; Each export peaks at 33,120 bytes in a distinct bucket (2,760 × 12B and 4,140 × 8B).
;; Together they exceed the 65,536-byte Wasm page if an instance is reused across exports,
;; but each fits comfortably when Path C instantiates a fresh Wasm instance per export.
(define fresh-instance-budget-program
  `((struct triple ([a : i32] [b : i32] [c : i32]) #:type-name Triple)
    (struct pair2 ([a : i32] [b : i32]) #:type-name Pair2)

    (: hold-12 (→ i32 i32))
    (define (hold-12 n)
      (if (i32!= n 0)
          (let*-values (,@(for/list ([i (in-range 20)])
                            `((,(string->symbol (format "t~a" i))) (ann (ebox) (EBox Triple))))
                        [(r) (hold-12 (i32- n 1))])
            ,@(for/list ([i (in-range 20)])
                `(debox ,(string->symbol (format "t~a" i))))
            r)
          12))

    (: hold-8 (→ i32 i32))
    (define (hold-8 n)
      (if (i32!= n 0)
          (let*-values (,@(for/list ([i (in-range 30)])
                            `((,(string->symbol (format "p~a" i))) (ann (ebox) (EBox Pair2))))
                        [(r) (hold-8 (i32- n 1))])
            ,@(for/list ([i (in-range 30)])
                `(debox ,(string->symbol (format "p~a" i))))
            r)
          8))

    (: alloc-12-probe (→ i32))
    (define (alloc-12-probe) (hold-12 138))

    (: alloc-8-probe (→ i32))
    (define (alloc-8-probe) (hold-8 138))))


(define stack-struct-interop-program
  '((struct false () #:type-name False)
    (struct true () #:type-name True)
    (struct nil () #:type-name Nil)
    (define-type Bool (⊕ False True))
    (struct ascii ([code : i32]) #:type-name ASCII)
    (struct owner ([ptr : (Box i32)]) #:type-name Owner)
    (struct point ([x : i32] [y : i32]) #:type-name Point)
    (struct segment ([etag : Nil] [start : Point] [end : Point]) #:type-name Segment)

    (: bool->i32 (→ Bool i32))
    (define (bool->i32 b)
      (match b
        [(variant 0 (false)) 0]
        [(variant 1 (true)) 1]))

    (: keep-copy (∀ ([t : Copy]) (→ t (Values t t))))
    (define (keep-copy x) (values x x))

    (: keep-word (∀ ([t : Reg]) (→ t t)))
    (define (keep-word x) x)

    (: free-then-nil (→ (EBox i32) Nil))
    (define (free-then-nil eb)
      (begin (debox eb) (nil)))

    (: bool-and-word-probe (→ (Values i32 i32 i32)))
    (define (bool-and-word-probe)
      (let*-values ([(b0) (bool->i32 (variant 0 (false)))]
                    [(b1) (bool->i32 (variant 1 (true)))]
                    [(a1 a2) (keep-copy (ascii 65))]
                    [(c1) (ascii->values (keep-word a1))]
                    [(c2) (ascii->values a2)]
                    [(o) (keep-word (owner (put (ebox) 9)))]
                    [(ob) (owner->values o)]
                    [(eb ov) (take ob)])
        (debox eb)
        (values (i32+ b0 b1) (i32+ c1 c2) ov)))

    (: box-point-interop-probe (→ (Values i32 i32 i32 i32)))
    (define (box-point-interop-probe)
      ;; Path 1: created via legacy (point 10 20), consumed via generic peek/swap/take + unpack.
      (let*-values ([(p1) (point-put (ebox) 10 20)]
                    [(p1 peeked) (peek p1)]
                    [(px py) (point->values peeked)]
                    [(p1 old) (swap p1 (point 30 40))]
                    [(ox oy) (point->values old)]
                    [(eb1 final) (take p1)]
                    [(fx fy) (point->values final)]
                    ;; Path 2: created via generic (put (ebox) (point ...)), used via legacy field ops + match.
                    [(p2) (put (ebox) (point 3 4))]
                    [(p2 rx) (point-x p2)]
                    [(p2) (point-set-x p2 7)]
                    [(p2 old-y) (point-swap-y p2 8)]
                    [(mx my) (let-values ([(eb2 pv) (take p2)])
                               (match pv
                                 [(point x y)
                                  (let*-values ([(p3) (point-put eb2 (i32+ x 1) (i32+ y 2))]
                                                [(eb3 t1 t2) (point-take p3)])
                                    (debox eb3)
                                    (values t1 t2))]))])
        (debox eb1)
        (values (i32+ px py) (i32+ ox oy) (i32+ fx fy) (i32+ rx (i32+ old-y (i32+ mx my))))))

    (: nil-and-side-effect-probe (→ i32))
    (define (nil-and-side-effect-probe)
      (let*-values ([(e1) (ann (ebox) (EBox i32))]
                    [(e2) (ann (ebox) (EBox i32))]
                    [(e3) (ann (ebox) (EBox i32))]
                    ;; 0-slot side-effecting expressions passed to nil-unpack, put, and segment-pack.
                    [() (nil->values (free-then-nil e1))]
                    [(nb) (put (ebox) (free-then-nil e2))]
                    [(neb) (nil-take nb)]
                    [(nb2) (nil-put (ebox))]
                    [(neb2 _n) (take nb2)]
                    [(seg) (segment (free-then-nil e3) (point 1 2) (point 5 6))]
                    [(sb) (put (ebox) seg)]
                    [(sb _t) (segment-etag sb)]
                    [(sb s0) (segment-start sb)]
                    [(s0x s0y) (point->values s0)]
                    [(sb) (segment-set-end sb (point 10 20))]
                    [(sb old-start) (segment-swap-start sb (point 3 4))]
                    [(osx osy) (point->values old-start)]
                    [(sb e0) (segment-end sb)]
                    [(e0x e0y) (point->values e0)]
                    [(mt) (let-values ([(seb sv) (take sb)])
                            (match sv
                              [(segment _tag st en)
                               (let*-values ([(sx sy) (point->values st)]
                                             [(ex ey) (point->values en)])
                                 (debox seb)
                                 (i32+ sx (i32+ sy (i32+ ex ey))))]))])
        (debox neb)
        (debox neb2)
        (i32+ s0x (i32+ s0y (i32+ osx (i32+ osy (i32+ e0x (i32+ e0y mt))))))))

    (: nested-pattern-probe (→ (Values i32 i32)))
    (define (nested-pattern-probe)
      (let* ([seg (segment (nil) (point 3 4) (point 10 20))]
             [sum1 (match seg
                     [(segment (nil) (point x y) end)
                      (let-values ([(ex ey) (point->values end)])
                        (i32+ (i32+ x y) (i32+ ex ey)))])]
             [sum2 (match (ann (variant 0 (owner (put (ebox) 55))) (⊕ Owner Nil))
                     [(variant 0 (owner b))
                      (let*-values ([(eb v) (take b)])
                        (debox eb)
                        v)]
                     [(variant 1 (nil)) 0])])
        (values sum1 sum2)))))

(define boxed-listof-program
  '((struct nil () #:type-name Nil)
    (struct ([a : Reg]) lcons ([head : a] [tail : (Listof a)]) #:type-name Cons)
    (define-type (Listof a) (Box (⊕ Nil (Cons a))))

    (: mk-nil (∀ ([a : Reg]) (→ (Listof a))))
    (define (mk-nil)
      (put (ebox) (variant 0 (nil))))

    (: mk-cons (∀ ([a : Reg]) (→ a (Listof a) (Listof a))))
    (define (mk-cons x xs)
      (put (ebox) (variant 1 (lcons x xs))))

    (: rev-onto (∀ ([a : Reg]) (→ (Listof a) (Listof a) (Listof a))))
    (define (rev-onto xs acc)
      (let-values ([(eb node) (take xs)])
        (match node
          [(variant 0 (nil))
           (debox eb)
           acc]
          [(variant 1 (lcons h t))
           (rev-onto t (put eb (variant 1 (lcons h acc))))])))

    (: fold-digits (→ (Listof i32) i32 i32 (Values i32 i32)))
    (define (fold-digits xs acc len)
      (let-values ([(eb node) (take xs)])
        (match node
          [(variant 0 (nil))
           (debox eb)
           (values acc len)]
          [(variant 1 (lcons h t))
           (debox eb)
           (fold-digits t (i32+ (i32+ (i32+ acc acc) (i32+ (i32+ acc acc) (i32+ acc acc)))
                             (i32+ (i32+ acc acc) (i32+ (i32+ acc acc) h)))
                        (i32+ len 1))])))

    (: rev-onto-probe (→ (Values i32 i32)))
    (define (rev-onto-probe)
      ;; rev-onto [2, 5, 9] [7] -> [9, 5, 2, 7] => weighted digits 9527, length 4.
      (let* ([xs (mk-cons 2 (mk-cons 5 (mk-cons 9 (mk-nil))))]
             [ys (mk-cons 7 (mk-nil))]
             [zs (rev-onto xs ys)])
        (fold-digits zs 0 0)))))


(define single-value-match-diff-program
  '((struct false () #:type-name False)
    (struct true () #:type-name True)
    (define-type Bool (⊕ False True))
    (struct point ([x : i32] [y : i32]) #:type-name Point)
    (struct nil () #:type-name Nil)
    (struct ([a : Reg]) lcons ([head : a] [tail : (Box (⊕ Nil (Cons a)))]) #:type-name Cons)
    (define-type (Listof a) (Box (⊕ Nil (Cons a))))

    (: make-bool (→ i32 Bool))
    (define (make-bool n)
      (if (i32!= n 0) (variant 1 (true)) (variant 0 (false))))

    (: sum-point (→ Point i32))
    (define (sum-point p)
      (match p
        [(point x y) (i32+ x y)]))

    (: sum-boxed-point-hygiene (→ (Box Point) i32))
    (define (sum-boxed-point-hygiene p)
      (let ([val 10])
        (let-values ([(eb pval) (take p)]) (match pval [(point x y)
           (debox eb)
           (i32+ val (i32+ x y))]))))

    (: rev-onto (∀ ([a : Reg]) (→ (Listof a) (Listof a) (Listof a))))
    (define (rev-onto xs acc)
      (let-values ([(eb val) (take xs)]) (match+ val [(nil) (debox eb) acc]
        [(lcons h t)
         (rev-onto t (put eb (variant 1 (lcons h acc))))])))

    (: fold-digits (→ (Listof i32) i32 i32))
    (define (fold-digits xs acc)
      (let-values ([(eb val) (take xs)]) (match+ val [(nil) (debox eb) acc]
        [(lcons h t)
         (debox eb)
         (fold-digits t (i32+ (i32+ (i32+ acc acc) (i32+ (i32+ acc acc) (i32+ acc acc)))
                           (i32+ (i32+ acc acc) (i32+ (i32+ acc acc) h))))])))

    (: mk-nil (∀ ([a : Reg]) (→ (Listof a))))
    (define (mk-nil) (put (ebox) (variant 0 (nil))))

    (: mk-cons (∀ ([a : Reg]) (→ a (Listof a) (Listof a))))
    (define (mk-cons x xs) (put (ebox) (variant 1 (lcons x xs))))

    (: match-probe (→ (Values i32 i32 i32 i32)))
    (define (match-probe)
      (let ([zs (rev-onto (mk-cons 2 (mk-cons 5 (mk-cons 9 (mk-nil))))
                          (mk-cons 7 (mk-nil)))])
        (values
         (i32+ (match+ (make-bool 0) [(false) 100] [(true) 200])
            (match+ (make-bool 1) [(false) 100] [(true) 200]))
         (sum-point (point 13 29))
         (sum-boxed-point-hygiene (put (ebox) (point 13 29)))
         (fold-digits zs 0))))))

(define match-values-diff-program
  '((struct false () #:type-name False)
    (struct true () #:type-name True)
    (define-type Bool (⊕ False True))
    (struct nil () #:type-name Nil)
    (struct point ([x : i32] [y : i32]) #:type-name Point)
    (struct segment ([etag : Nil] [start : Point] [end : Point]) #:type-name Segment)
    (struct ([a : Reg]) lcons ([head : a] [tail : (Listof a)]) #:type-name Cons)
    (define-type (Listof a) (Box (⊕ Nil (Cons a))))

    (: mk-nil (∀ ([a : Reg]) (→ (Listof a))))
    (define (mk-nil) (put (ebox) (variant 0 (nil))))

    (: mk-cons (∀ ([a : Reg]) (→ a (Listof a) (Listof a))))
    (define (mk-cons x xs) (put (ebox) (variant 1 (lcons x xs))))

    (: rev-onto (∀ ([a : Reg]) (→ (Listof a) (Listof a) (Listof a))))
    (define (rev-onto xs acc)
      (let-values ([(eb node) (take xs)])
        (match+ node
          [(nil) (debox eb) acc]
          [(lcons h t) (rev-onto t (put eb (variant 1 (lcons h acc))))])))

    (: fold-digits (→ (Listof i32) i32 i32))
    (define (fold-digits xs acc)
      (let-values ([(eb node) (take xs)])
        (match+ node
          [(nil) (debox eb) acc]
          [(lcons h t)
           (debox eb)
           (fold-digits t (i32+ (i32+ (i32+ acc acc) (i32+ (i32+ acc acc) (i32+ acc acc)))
                             (i32+ (i32+ acc acc) (i32+ (i32+ acc acc) h))))])))

    (: unwrap-live (→ (⊕ 0 i32) i32))
    (define (unwrap-live s)
      (match+ s
        [n n]))

    (: match-values-probe (→ (Values i32 i32 i32 i32)))
    (define (match-values-probe)
      (let* ([b0 (match+ (ann (variant 0 (false)) Bool) [(false) 10] [(true) 20])]
             [b1 (match+ (ann (variant 1 (true)) Bool) [(false) 10] [(true) 20])]
             [seg-sum (match/values (segment (nil) (point 3 4) (point 10 20))
                        [((segment (nil) (point x y) (point z w))) (i32+ (i32+ x y) (i32+ z w))])]
             [rev (fold-digits (rev-onto (mk-cons 2 (mk-cons 5 (mk-cons 9 (mk-nil))))
                                         (mk-cons 7 (mk-nil)))
                               0)])
        (values (i32+ b0 b1) seg-sum (unwrap-live (variant 1 88)) rev)))))

(define match-let-diff-program
  '((struct nil () #:type-name Nil)
    (struct point ([x : i32] [y : i32]) #:type-name Point)
    (struct segment ([etag : Nil] [start : Point] [end : Point]) #:type-name Segment)
    (struct owner ([ptr : (Box i32)]) #:type-name Owner)

    (: unbox-point-sum (→ (Box Point) i32))
    (define (unbox-point-sum bp)
      (match-let*-values ([(eb (point x y)) (take bp)]
                          [(_) (debox eb)]
                          [(a b) (values (i32+ x 1) (i32+ y 2))])
        (i32+ a b)))

    (: segment-and-owner (→ Segment Owner i32))
    (define (segment-and-owner seg own)
      (match-let* ()
        (void)
        (match-let* ([(segment (nil) (point x y) end) seg]
                     [(point ex ey) end]
                     [(owner b) own])
          (match-let*-values ([(eb v) (take b)])
            (debox eb)
            (i32+ (i32+ x y) (i32+ (i32+ ex ey) v))))))

    (: match-let-probe (→ (Values i32 i32)))
    (define (match-let-probe)
      (values (unbox-point-sum (put (ebox) (point 19 20)))
              (segment-and-owner (segment (nil) (point 1 2) (point 3 4))
                                 (owner (put (ebox) 32)))))))

(define sparse-sums-diff-program
  '((define-type Sparse (⊕ 0 0 i32 0 0 (Box i32)))
    (define-type (Result ok err) (⊕ err ok))

    (: eval-at (→ Sparse i32))
    (define (eval-at s)
      (match s
        [(variant 2 n) (i32+ n 10)]
        [(variant 5 b)
         (match-let*-values ([(eb v) (take b)])
           (debox eb)
           (i32+ v 20))]))

    (: eval-match (→ Sparse i32))
    (define (eval-match s)
      (match+ s
        [n (i32+ n 100)]
        [b
         (match-let*-values ([(eb v) (take b)])
           (debox eb)
           (i32+ v 200))]))

    (: result-ops (→ (Result i32 0) i32))
    (define (result-ops r)
      (match-let* ([v (match+ r [x x])])
        (i32+ (match r [(variant 1 x) x])
           (i32+ (match+ r [x x])
              (i32+ (match+ r [x x]) v)))))

    (: zero-factor-ops (→ (⊕ (⊗ 0 i32) i32) i32))
    (define (zero-factor-ops s)
      (i32+ (match s [(variant 1 n) n])
         (match+ s [n n])))

    (: sparse-sums-probe (→ (Values i32 i32 i32 i32 i32 i32)))
    (define (sparse-sums-probe)
      (values (eval-at (variant 2 5))
              (eval-at (variant 5 (put (ebox) 7)))
              (eval-match (variant 2 5))
              (eval-match (variant 5 (put (ebox) 7)))
              (result-ops (variant 1 11))
              (zero-factor-ops (variant 1 21))))))

(define zst-boxes-diff-program
  '((struct nil () #:type-name Nil)
    (struct pair-nil ([a : Nil] [b : Nil]) #:type-name PairNil)
    (struct unit () #:type-name Unit)
    (: id (∀ ([t : Reg]) (→ t t)))
    (define (id x) x)
    (: zst-boxes-probe (→ (Values i32 i32 i32)))
    (define (zst-boxes-probe)
      (let*-values ([(b1) (id (put (ann (ebox) (Empty-Boxof (List))) (list)))]
                    [(b1 _u0) (peek b1)]
                    [(b1 _u1) (swap b1 (list))]
                    [(eb1 _u2) (take b1)]
                    [(_) (debox (id eb1))]
                    [(bn) (id (put (ebox) (nil)))]
                    [(bn _n0) (peek bn)]
                    [(bn _n1) (swap bn (nil))]
                    [(ebn _n2) (take bn)]
                    [(_) (debox ebn)]
                    [(bp) (id (pair-nil-put (ebox) (nil) (nil)))]
                    [(bp _a) (pair-nil-a bp)]
                    [(bp) (pair-nil-set-b bp (nil))]
                    [(bp _old) (pair-nil-swap-a bp (nil))]
                    [(ebp _a2 _b2) (pair-nil-take bp)]
                    [(_) (debox ebp)]
                    [(bt) (id (put (ann (ebox) (Empty-Boxof (⊗ Nil Nil))) (list (nil) (nil))))]
                    [(ebt _t) (take bt)]
                    [(_) (debox ebt)]
                    [(bu) (id (put (ebox) (unit)))])
        (let-values ([(ebu uv) (take bu)])
          (match uv
            [(unit)
             (let ([bu2 (unit-put ebu)])
               (let-values ([(ebu2 uv2) (take bu2)])
                 (match uv2
                   [(unit)
                    (debox ebu2)
                    (values 1 2 3)])))]))))))

(define bool-cond-primitives-diff-program
  '((struct flag-box ([active : Boolean] [payload : i32]) #:type-name FlagBox)
    (: id (∀ ([t : Reg]) (→ t t)))
    (define (id x) x)
    (: dup-copy (∀ ([t : Copy]) (→ t (Values t t))))
    (define (dup-copy x) (values x x))
    (: b2i (→ Boolean i32))
    (define (b2i b) (if b 1 0))
    (: classify (→ i32 (Box i32) i32))
    (define (classify n b)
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
           (i32+ v 100))]))
    (: bool-and-cond-probe (→ (Values i32 i32 i32 i32)))
    (define (bool-and-cond-probe)
      (let*-values ([(bb) (put (ebox) (id #t))]
                    [(bb b1) (peek bb)]
                    [(bb old) (swap bb #f)]
                    [(eb b2) (take bb)]
                    [(_) (debox eb)]
                    [(c1 c2) (dup-copy old)]
                    [(fb) (flag-box b1 10)]
                    [(act val) (flag-box->values fb)])
        (values (i32+ (b2i act) (i32+ (b2i c1) (i32+ (b2i c2) (b2i b2))))
                (classify -5 (put (ebox) val))
                (classify 0 (put (ebox) 7))
                (classify 5 (put (ebox) 7)))))
    (: arith-bitwise-probe (→ (Values i32 i32 i32 i32 i32 i32)))
    (define (arith-bitwise-probe)
      (values (i32+ 2147483647 1)
              (i32- -2147483648 1)
              (i32* -2147483648 -1)
              (i32and -2147483648 2147483647)
              (i32or -2147483648 2147483647)
              (i32xor -1 2147483647)))
    (: shift-edge-probe (→ (Values i32 i32 i32 i32 i32 i32 i32 i32 i32)))
    (define (shift-edge-probe)
      (values (i32shl 1 0)
              (i32shl 1 31)
              (i32shl 1 32)
              (i32shl 1 33)
              (i32shl 1 -1)
              (s32shr -2147483648 31)
              (s32shr -2147483648 32)
              (u32shr -2147483648 31)
              (u32shr -1 33)))
    (: signed-cmp-probe (→ (Values i32 i32 i32 i32 i32 i32)))
    (define (signed-cmp-probe)
      (values (i32+ (i32shl (b2i (i32= -1 -1)) 0)
                    (i32+ (i32shl (b2i (i32= -1 0)) 1)
                          (i32+ (i32shl (b2i (i32!= -1 0)) 2)
                                (i32shl (b2i (i32!= 0 0)) 3))))
              (i32+ (i32shl (b2i (s32< -2147483648 2147483647)) 0)
                    (i32+ (i32shl (b2i (s32< -1 0)) 1)
                          (i32shl (b2i (s32< 0 -1)) 2)))
              (i32+ (i32shl (b2i (s32<= -1 -1)) 0)
                    (i32+ (i32shl (b2i (s32<= -1 0)) 1)
                          (i32shl (b2i (s32<= 0 -1)) 2)))
              (i32+ (i32shl (b2i (s32> 2147483647 -2147483648)) 0)
                    (i32+ (i32shl (b2i (s32> 0 -1)) 1)
                          (i32shl (b2i (s32> -1 0)) 2)))
              (i32+ (i32shl (b2i (s32>= 0 0)) 0)
                    (i32+ (i32shl (b2i (s32>= 0 -1)) 1)
                          (i32shl (b2i (s32>= -2147483648 2147483647)) 2)))
              (i32+ (i32shl (b2i (s32< -1 1)) 0)
                    (i32shl (b2i (u32< -1 1)) 1))))
    (: unsigned-cmp-probe (→ (Values i32 i32 i32 i32)))
    (define (unsigned-cmp-probe)
      (values (i32+ (i32shl (b2i (u32< 0 1)) 0)
                    (i32+ (i32shl (b2i (u32< 2147483647 -2147483648)) 1)
                          (i32+ (i32shl (b2i (u32< -2147483648 -1)) 2)
                                (i32shl (b2i (u32< -1 0)) 3))))
              (i32+ (i32shl (b2i (u32<= -1 -1)) 0)
                    (i32+ (i32shl (b2i (u32<= 0 -1)) 1)
                          (i32shl (b2i (u32<= -1 0)) 2)))
              (i32+ (i32shl (b2i (u32> -1 2147483647)) 0)
                    (i32+ (i32shl (b2i (u32> -2147483648 2147483647)) 1)
                          (i32shl (b2i (u32> 0 -1)) 2)))
              (i32+ (i32shl (b2i (u32>= -1 -1)) 0)
                    (i32+ (i32shl (b2i (u32>= -1 0)) 1)
                          (i32shl (b2i (u32>= 0 -1)) 2)))))
    (: bit-count-clz-probe (→ (Values i32 i32 i32 i32 i32 i32)))
    (define (bit-count-clz-probe)
      (values (i32clz 0)
              (i32clz 1)
              (i32clz -1)
              (i32clz -2147483648)
              (i32clz 2147483647)
              (i32clz 1431655765)))
    (: bit-count-ctz-probe (→ (Values i32 i32 i32 i32 i32 i32 i32)))
    (define (bit-count-ctz-probe)
      (values (i32ctz 0)
              (i32ctz 1)
              (i32ctz -1)
              (i32ctz -2147483648)
              (i32ctz 2147483647)
              (i32ctz 8)
              (i32ctz 1431655765)))
    (: bit-count-popcnt-probe (→ (Values i32 i32 i32 i32 i32 i32)))
    (define (bit-count-popcnt-probe)
      (values (i32popcnt 0)
              (i32popcnt 1)
              (i32popcnt -1)
              (i32popcnt -2147483648)
              (i32popcnt 2147483647)
              (i32popcnt 1431655765)))
    (: rotate-probe (→ (Values i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32)))
    (define (rotate-probe)
      (values (i32rotl -2147483648 0)
              (i32rotl -2147483648 1)
              (i32rotl 1 31)
              (i32rotl 1431655765 32)
              (i32rotl 1431655765 33)
              (i32rotl 1 -1)
              (i32rotr -2147483648 0)
              (i32rotr 1 1)
              (i32rotr -2147483648 31)
              (i32rotr 1431655765 32)
              (i32rotr 1431655765 33)
              (i32rotr -2147483648 -1)))))

(define surface-polish-diff-program
  '((define-syntax-rule (box-val x) (put (ebox) x))
    (define-syntax-rule (unbox-val b)
      (match-let*-values ([(eb v) (take b)]
                          [(_) (debox eb)])
        v))
    (: spin-false (-> i32 Boolean))
    (define (spin-false n) (spin-false (i32+ n 1)))
    (: b2i (-> Boolean i32))
    (define (b2i b) (if b 1 0))
    (: id (All ([t : Reg]) (-> t t)))
    (define (id x) x)
    (: drop-void-box (-> (Empty-Boxof Void) Void))
    (define (drop-void-box eb)
      (begin (debox eb) (void)))
    (: unwrap-nothing-sum (-> (U Nothing i32) i32))
    (: unwrap-disjoint-sum (-> (⊎ Nothing i32) i32))
    (define (unwrap-disjoint-sum s) (match+ s [n n]))
    (define (unwrap-nothing-sum s) (match+ s [n n]))
    (: surface-polish-probe (-> (Values i32 i32 i32 i32)))
    (define (surface-polish-probe)
      (drop-void-box (ann (ebox) (Empty-Boxof Void)))
      (let* ([b (id (ann (box-val 42) (Boxof i32)))]
             ;; Short-circuiting must skip spin-false on both (and #f ...) and (or #t ...).
             [sc1 (and #f (spin-false 0))]
             [sc2 (or #t (spin-false 0))]
             [logic-bits (i32+ (i32shl (b2i (and)) 0)
                               (i32+ (i32shl (b2i (or)) 1)
                                     (i32+ (i32shl (b2i (not sc1)) 2)
                                           (i32+ (i32shl (b2i sc2) 3)
                                                 (i32+ (i32shl (b2i (and #t (not #f) (i32= 3 3))) 4)
                                                       (i32shl (b2i (or #f (s32< 5 2) (u32> -1 0))) 5))))))])
        (values (unbox-val b)
                (i32+ (unwrap-nothing-sum (variant 1 10)) (unwrap-disjoint-sum (variant 1 9)))
                logic-bits
                (b2i (and (or #f #t) (not (or #f #f)))))))))

(define writeback-elision-diff-program
  '((struct nil () #:type-name Nil)
    (struct point ([x : i32] [y : i32]) #:type-name Point)
    (struct tagged ([n : Nil] [v : i32]) #:type-name Tagged)

    (: roundtrip (-> (Box i32) (Box i32)))
    (define (roundtrip b)
      (let-values ([(d x) (take b)]) (put d x)))

    (: bump-x-struct (-> (Box Point) (Box Point)))
    (define (bump-x-struct p)
      (let-values ([(eb x y) (point-take p)])
        (point-put eb (i32+ x 1) y)))

    (: bump-x-match-box (-> (Box Point) (Box Point)))
    (define (bump-x-match-box p)
      (let-values ([(eb pval) (take p)]) (match pval [(point x y) (put eb (point (i32+ x 1) y))])))

    (: swap-xy (-> (Box Point) (Box Point)))
    (define (swap-xy p)
      (let-values ([(eb x y) (point-take p)])
        (point-put eb y x)))

    (: realloc-same-bucket (-> (Box i32) (Box i32)))
    (define (realloc-same-bucket b)
      (let-values ([(eb x) (take b)])
        (begin (debox eb)
               (put (ann (ebox) (EBox i32)) x))))

    (: free-then-nil (-> (EBox i32) Nil))
    (define (free-then-nil eb) (begin (debox eb) (nil)))

    (: side-effect-put (-> (Box Tagged) (EBox i32) (Box Tagged)))
    (define (side-effect-put b other)
      (let-values ([(eb _n v) (tagged-take b)])
        (tagged-put eb (free-then-nil other) v)))

    (: elision-probe (-> (Values i32 i32 i32 i32 i32 i32 i32 i32)))
    (define (elision-probe)
      (let*-values ([(b1) (roundtrip (put (ebox) 73))]
                    [(eb1 v1) (take b1)]
                    [(_) (debox eb1)]
                    [(p1) (bump-x-struct (point-put (ebox) 10 20))]
                    [(eb2 x1 y1) (point-take p1)]
                    [(_) (debox eb2)]
                    [(p2) (bump-x-match-box (put (ebox) (point 30 40)))]
                    [(eb3 x2 y2) (point-take p2)]
                    [(_) (debox eb3)]
                    [(p3) (swap-xy (point-put (ebox) 1 2))]
                    [(eb4 sx sy) (point-take p3)]
                    [(_) (debox eb4)]
                    [(b2) (realloc-same-bucket (put (ebox) 99))]
                    [(eb5 v2) (take b2)]
                    [(_) (debox eb5)]
                    [(tb) (side-effect-put (tagged-put (ebox) (nil) 55) (ann (ebox) (EBox i32)))]
                    [(eb6 _n tv) (tagged-take tb)]
                    [(_) (debox eb6)])
        (values v1 x1 y1 x2 y2 (i32+ (i32* sx 10) sy) v2 tv)))))

(define macro-diff-source
  #<<SOURCE
(define-syntax update-box
  (syntax-rules ()
    [(_ b val-var expr)
     (let*-values ([(eb val-var) (take b)])
       (put eb expr))]))

(: macro-diff-probe (→ i32))
(define (macro-diff-probe)
  (let* ([b (put (ebox) 10)]
         [b (update-box b v (i32+ v 32))]
         [eb-val (let*-values ([(eb x) (take b)])
                   (debox eb)
                   x)])
    eb-val))
SOURCE
  )

(define (read-source-forms src)
  (define in (open-input-string src))
  (port-count-lines! in)
  (port->list (λ (p) (read-syntax 'macro-diff in)) in))

(define view-diff-program
  '((struct nil () #:type-name Nil)
    (struct ([a : Reg]) lcons ([head : a] [tail : (Listof a)]) #:type-name Cons)
    (define-type (Listof a) (Box (⊕ Nil (Cons a))))
    (struct unit () #:type-name Unit)
    (struct bundle ([u : Unit] [eb : (Empty-Boxof i32)] [b : (Box i32)]) #:type-name Bundle)

    (: mk-nil (∀ ([a : Reg]) (→ (Listof a))))
    (define (mk-nil)
      (put (ann (ebox) (Empty-Boxof (⊕ Nil (Cons a)))) (variant 0 (nil))))

    (: mk-cons (∀ ([a : Reg]) (→ a (Listof a) (Listof a))))
    (define (mk-cons h t)
      (put (ann (ebox) (Empty-Boxof (⊕ Nil (Cons a)))) (variant 1 (lcons h t))))

    (: free-list (→ (Listof i32) i32))
    (define (free-list xs)
      (let-values ([(eb val) (take xs)]) (match+ val [(nil) (debox eb) 0]
        [(lcons h t) (debox eb) (i32+ h (free-list t))])))

    (: sum-list (→ (View (Listof i32)) i32))
    (define (sum-list xs)
      (match+ (box-ref xs)
        [(nil) 0]
        [(lcons h t) (i32+ h (sum-list t))]))

    (: get-tail (→ (View (Listof i32)) (View (Listof i32))))
    (define (get-tail xs)
      (match+ (box-ref xs)
        [(nil) xs]
        [(lcons _ t) t]))

    (: pick (→ Boolean (View (Listof i32)) (View (Listof i32)) (View (Listof i32))))
    (define (pick flag a b) (if flag a b))

    (: sum-pair (→ (View (Listof i32)) (View (Listof i32)) i32))
    (define (sum-pair a b) (i32+ (sum-list a) (sum-list b)))

    (: read-bundle-match (→ (View Bundle) i32))
    (define (read-bundle-match bnd)
      (match bnd [(bundle _u _eb vb) (box-ref vb)]))

    (: read-bundle-unpack (→ (View Bundle) i32))
    (define (read-bundle-unpack bnd)
      (let-values ([(_u _eb vb) (bundle->values bnd)])
        (box-ref vb)))

    (: view-probe (→ (Values i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32)))
    (define (view-probe)
      (let*-values ([(xs) (mk-cons 10 (mk-cons 20 (mk-cons 30 (mk-nil))))]
                    [(ys) (mk-cons 1 (mk-cons 2 (mk-nil)))]
                    [(empty) (mk-nil)]
                    [(s1 s2 t-nonempty t-empty p-t p-f dbl)
                     (view (xs empty)
                       (let*-values ([(s1) (sum-list xs)]
                                     [(s2) (sum-list xs)]
                                     [(t1) (sum-list (get-tail xs))]
                                     [(t2) (sum-list (get-tail empty))]
                                     [(p1 p2)
                                      (view (ys)
                                        (values (sum-list (pick #t xs ys))
                                                (sum-list (pick #f xs ys))))]
                                     [(d) (sum-pair xs xs)])
                         (values s1 s2 t1 t2 p1 p2 d)))]
                    [(f-xs) (free-list xs)]
                    [(f-ys) (free-list ys)]
                    [(f-emp) (free-list empty)]
                    [(kept) (put (ann (ebox) (Empty-Boxof i32)) 10)]
                    [(gone) (put (ann (ebox) (Empty-Boxof i32)) 32)]
                    [(mixed)
                     (view (kept)
                       (let*-values ([(eb v) (take gone)])
                         (debox eb)
                         (i32+ (box-ref kept) v)))]
                    [(eb-k kept-v) (take kept)]
                    [(_) (debox eb-k)]
                    [(bnd) (bundle (unit) (ann (ebox) (Empty-Boxof i32)) (put (ann (ebox) (Empty-Boxof i32)) 77))]
                    [(bv1 bv2) (view (bnd) (values (read-bundle-match bnd) (read-bundle-unpack bnd)))]
                    [(bv3) (match bnd
                             [(bundle _u eb b)
                              (debox eb)
                              (let*-values ([(eb2 v) (take b)])
                                (debox eb2)
                                v)])]
                    [(z1) (put (ann (ebox) (Empty-Boxof Unit)) (unit))]
                    [(zv) (view (z1) (let ([_ (box-ref z1)]) 55))]
                    [(eb-z _uz) (take z1)]
                    [(_) (debox eb-z)])
        (values s1 s2 f-xs t-nonempty t-empty p-t p-f dbl mixed kept-v bv1 bv2 bv3 (i32+ zv (i32+ f-ys f-emp)))))))

(define idempotent-view-diff-program
  '((struct nil () #:type-name Nil)
    (struct ([a : Reg]) lcons ([head : a] [tail : (Listof a)]) #:type-name Cons)
    (define-type (Listof a) (Box (⊕ Nil (Cons a))))

    (define-syntax-rule (read-with-view b)
      (view (b) (box-ref b)))

    (: mk-nil (∀ ([a : Reg]) (→ (Listof a))))
    (define (mk-nil)
      (put (ann (ebox) (Empty-Boxof (⊕ Nil (Cons a)))) (variant 0 (nil))))

    (: mk-cons (∀ ([a : Reg]) (→ a (Listof a) (Listof a))))
    (define (mk-cons h t)
      (put (ann (ebox) (Empty-Boxof (⊕ Nil (Cons a)))) (variant 1 (lcons h t))))

    (: free-list (→ (Listof i32) i32))
    (define (free-list xs)
      (let-values ([(eb val) (take xs)]) (match+ val [(nil) (debox eb) 0]
        [(lcons h t) (debox eb) (i32+ h (free-list t))])))

    (: sum-list (→ (View (Listof i32)) i32))
    (define (sum-list xs)
      (match+ (box-ref xs)
        [(nil) 0]
        [(lcons h t) (i32+ h (sum-list t))]))

    (: sum-via-review (→ (View (Listof i32)) i32))
    (define (sum-via-review xs)
      (view (xs) (sum-list xs)))

    (: read-mixed (→ (View (⊕ (Box i32) (View (Box i32)))) i32))
    (define (read-mixed vm)
      (match vm
        [(variant 0 b) (box-ref b)]
        [(variant 1 vb) (box-ref vb)]))

    (: consume-mixed (→ (⊕ (Box i32) (View (Box i32))) i32))
    (define (consume-mixed m)
      (match m
        [(variant 0 b) (let*-values ([(eb v) (take b)]) (debox eb) v)]
        [(variant 1 vb) (box-ref vb)]))

    (: idempotent-view-probe (→ (Values i32 i32 i32 i32 i32 i32 i32 i32 i32)))
    (define (idempotent-view-probe)
      (let*-values ([(x) (put (ann (ebox) (Empty-Boxof i32)) 29)]
                    [(nested-v) (view (x) (view (x) (box-ref x)))]
                    [(eb-x x-v) (take x)]
                    [(_) (debox eb-x)]
                    [(xs) (mk-cons 10 (mk-cons 20 (mk-nil)))]
                    [(rev-sum) (view (xs) (sum-via-review xs))]
                    [(freed-sum) (free-list xs)]
                    [(b) (put (ann (ebox) (Empty-Boxof i32)) 7)]
                    [(m-owned) (read-with-view b)]
                    [(m-viewed) (view (b) (read-with-view b))]
                    [(eb-b b-v) (take b)]
                    [(_) (debox eb-b)]
                    [(outer) (put (ann (ebox) (Empty-Boxof i32)) 100)]
                    [(owned1) (put (ann (ebox) (Empty-Boxof i32)) 11)]
                    [(r0 c0 r1 c1)
                     (view (outer)
                       (let* ([m0 (ann (variant 0 owned1) (⊕ (Box i32) (View (Box i32))))]
                              [m1 (ann (variant 1 outer) (⊕ (Box i32) (View (Box i32))))]
                              [r0 (view (m0) (read-mixed m0))]
                              [c0 (consume-mixed m0)]
                              [r1 (view (m1) (read-mixed m1))]
                              [c1 (consume-mixed m1)])
                         (values r0 c0 r1 c1)))]
                    [(eb-o o-v) (take outer)]
                    [(_) (debox eb-o)])
        (values nested-v x-v rev-sum freed-sum m-owned (i32+ m-viewed b-v) r0 (i32+ c0 r1) (i32+ c1 o-v))))))


(define single-inhabited-sum-diff-program
  '((struct point ([x : i32] [y : i32]) #:type-name Point)
    (struct wrap ([s : (⊕ 0 i32)] [y : i32]) #:type-name Wrap)

    (: unwrap-i32-both (→ (⊕ 0 i32) i32))
    (define (unwrap-i32-both s)
      (match s
        [(variant 1 n) n]))

    (: unwrap-unit (→ (⊕ 0 (List)) i32))
    (define (unwrap-unit s)
      (match s
        [(variant 1 _) 7]))

    (: unwrap-box (→ (⊕ 0 (Box i32) 0) i32))
    (define (unwrap-box s)
      (match+ s
        [b (let*-values ([(eb v) (take b)]) (debox eb) v)]))

    (: diverge (→ Nothing))
    (define (diverge) (diverge))

    (: dead-tag-helper (→ (⊕ 0 i32)))
    (define (dead-tag-helper)
      (variant 0 (diverge)))

    (: live-or-dead (→ Boolean (⊕ 0 i32)))
    (define (live-or-dead flag)
      (if flag (dead-tag-helper) (variant 1 19)))

    (: sum-nested (→ (⊕ (⊕ 0 i32) (⊕ 0 (Box i32))) i32))
    (define (sum-nested s)
      (match s
        [(variant 0 inner) (match+ inner [x x])]
        [(variant 1 inner) (match+ inner [b (let*-values ([(eb v) (take b)]) (debox eb) v)])]))

    (: single-inhabited-probe (→ (Values i32 i32 i32 i32 i32 i32 i32 i32)))
    (define (single-inhabited-probe)
      (let*-values ([(v-i32) (unwrap-i32-both (variant 1 42))]
                    [(v-unit) (unwrap-unit (variant 1 (list)))]
                    [(v-box) (unwrap-box (variant 1 (put (ebox) 31)))]
                    ;; (Box (⊕ 0 (List))) ZST cycle + view/box-ref
                    [(bz) (put (ann (ebox) (EBox (⊕ 0 (List)))) (variant 1 (list)))]
                    [(bz-view) (view (bz) (match (box-ref bz) [(variant 1 _) 5]))]
                    [(bz _p) (peek bz)]
                    [(bz _o) (swap bz (variant 1 (list)))]
                    [(ebz vz) (take bz)]
                    [(_) (debox ebz)]
                    [(v-zst) (i32+ bz-view (match vz [(variant 1 _) 6]))]
                    ;; (Box (⊕ 0 Point)) view/box-ref + take/match + reuse put eb
                    [(bp) (put (ann (ebox) (EBox (⊕ 0 Point))) (variant 1 (point 10 20)))]
                    [(bp-view) (view (bp) (match+ (box-ref bp) [(point x y) (i32+ x y)]))]
                    [(bp2) (let-values ([(eb pv) (take bp)])
                             (match+ pv
                               [(point x y) (put eb (variant 1 (point (i32+ x 3) y)))]))]
                    [(bp-final) (let-values ([(eb pv) (take bp2)])
                                  (match+ pv
                                    [(point x y) (debox eb) (i32+ x y)]))]
                    ;; (struct wrap ([s : (⊕ 0 i32)] [y : i32])) stack + boxed field ops
                    [(bw) (wrap-put (ebox) (variant 1 8) 9)]
                    [(bw rs) (wrap-s bw)]
                    [(bw) (wrap-set-y bw 12)]
                    [(ebw ws wy) (wrap-take bw)]
                    [(_) (debox ebw)]
                    [(v-wrap) (i32+ (match+ rs [a a]) (i32+ (match+ ws [b b]) wy))]
                    ;; Nested (⊕ (⊕ 0 i32) (⊕ 0 (Box i32)))
                    [(n0) (sum-nested (variant 0 (variant 1 100)))]
                    [(n1) (sum-nested (variant 1 (variant 1 (put (ebox) 23))))])
        (values v-i32 v-unit v-box v-zst bp-view bp-final v-wrap (i32+ n0 n1))))))


(define refine-diff-program
  '((define-type ASCII (Refine ([c : i32]) (and (s32>= c 0) (s32< c 128))))
    (define-type Byte  (Refine ([b : i32]) (and (s32>= b 0) (s32< b 256))))
    (define-type NonZero (Refine ([d : i32]) (i32!= d 0)))
    (struct ascii ([code : ASCII]) #:type-name AsciiChar)

    (: id-word (∀ ([t : Reg]) (→ t t)))
    (define (id-word x) x)

    (: dup-copy (∀ ([t : Copy]) (→ t (Values t t))))
    (define (dup-copy x) (values x x))

    (: to-lower (→ ASCII ASCII))
    (define (to-lower c)
      (if (and (s32>= c 65) (s32<= c 90))
          (i32+ c 32)
          c))

    (: parse-ascii (→ i32 (⊕ Void ASCII)))
    (define (parse-ascii x)
      (if (or (s32< x 0) (s32>= x 128))
          (variant 0 (void))
          (variant 1 x)))

    (: parse-byte (→ i32 (⊕ Void Byte)))
    (define (parse-byte x)
      (cond
        [(not (and (s32>= x 0) (s32< x 256))) (variant 0 (void))]
        [else (variant 1 x)]))

    (: unwrap-ascii (→ (⊕ Void ASCII) i32 i32))
    (define (unwrap-ascii r fallback)
      (match r [(variant 0 _) fallback] [(variant 1 c) (to-lower c)]))

    (: unwrap-byte (→ (⊕ Void Byte) i32 i32))
    (define (unwrap-byte r fallback)
      (match r [(variant 0 _) fallback] [(variant 1 b) b]))

    (: use-nz (→ NonZero i32))
    (define (use-nz d) d)

    (: mk-five (→ (Refine ([x : i32]) (i32= x 5))))
    (define (mk-five) 5)

    (: refine-probe (→ (Values i32 i32 i32 i32 i32 i32 i32)))
    (define (refine-probe)
      (let*-values ([(a1 a2) (dup-copy (id-word (ascii 65)))]
                    [(b) (put (ann (ebox) (EBox Byte)) (id-word (ann 200 Byte)))]
                    [(bv) (view (b) (box-ref b))]
                    [(eb bout) (take b)]
                    [(_) (debox eb)])
        (values (unwrap-ascii (parse-ascii 65) -1)
                (unwrap-ascii (parse-ascii 90) -1)
                (unwrap-ascii (parse-ascii 127) -1)
                (unwrap-ascii (parse-ascii 128) -1)
                (unwrap-byte (parse-byte 255) -1)
                (i32+ (ascii->values a1) (ascii->values a2))
                (i32+ (i32+ bv bout) (i32+ (use-nz -7) (mk-five))))))))

(define (non-returning-box-operand-program arm)
  `((: diverge (→ 0))
    (define (diverge) (diverge))
    (: boom (→ Boolean i32))
    (define (boom b)
      (if b ,arm 99))
    (: run-live (→ i32))
    (define (run-live) (boom #f))))

(define non-returning-box-operand-fixtures
  (list (cons "put" (non-returning-box-operand-program
                    '(let-values ([(_b) (put (ann (ebox) (Empty-Boxof i32)) (absurd (diverge)))]) 0)))
        (cons "take" (non-returning-box-operand-program
                     '(let-values ([(d x) ((inst-at take 0 i32) (absurd (diverge)))])
                        0)))))


(define vector-diff-program
  '((: sum-vec-loop (∀ ([n : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))])
                       (→ (View (Vectorof i32 n e))
                          (Refine ([i : i32]) (and (s32>= i 0) (s32<= i n)))
                          (Refine ([len : i32]) (and (s32>= len 0) (i32= len n)))
                          i32 i32)))
    (define (sum-vec-loop v i len acc)
      (if (s32< i len)
          (sum-vec-loop v (i32+ i 1) len (i32+ acc (vector-ref v i)))
          acc))

    (: vector-probe (→ (Values i32 i32 i32 i32 i32)))
    (define (vector-probe)
      ;; 1. i32 vector: push 4 elements, dynamic loop sum, swap, pop all, drop
      (let* ([v0 (ann (empty-vector) (Empty-Vectorof i32 4))]
             [v1 (vector-push v0 0 10)]
             [v2 (vector-push v1 1 20)]
             [v3 (vector-push v2 2 30)]
             [v4 (vector-push v3 3 40)]
             [s1 (view (v4) (sum-vec-loop v4 0 4 0))])
        (let*-values ([(v4s old2) (vector-swap v4 2 300)]
                      [(s2) (view (v4s) (sum-vec-loop v4s 0 4 0))]
                      [(v3b x3) (vector-pop v4s 4)]
                      [(v2b x2) (vector-pop v3b 3)]
                      [(v1b x1) (vector-pop v2b 2)]
                      [(v0b x0) (vector-pop v1b 1)])
          (drop-empty-vector v0b)
          ;; 2. ZST (Void) at S32-MAX and cap=0
          (let*-values ([(z0) (ann (empty-vector) (Empty-Vectorof Void 2147483647))]
                        [(z1) (vector-push z0 0 (void))]
                        [(z2 _) (vector-pop z1 1)]
                        [(c0) (ann (empty-vector) (Empty-Vectorof i32 0))])
            (drop-empty-vector z2)
            (drop-empty-vector c0)
            ;; 3. Multi-slot (⊗ i32 i32) vector
            (let* ([p0 (ann (empty-vector) (Empty-Vectorof (⊗ i32 i32) 2))]
                   [p1 (vector-push p0 0 (list 3 4))]
                   [p2 (vector-push p1 1 (list 5 6))]
                   [ps (view (p2)
                         (let*-values ([(a b) (list->values (vector-ref p2 0))]
                                       [(c d) (list->values (vector-ref p2 1))])
                           (i32+ (i32+ a b) (i32+ c d))))])
              (let*-values ([(p1b _cd) (vector-pop p2 2)]
                            [(p0b ab) (vector-pop p1b 1)]
                            [(a b) (list->values ab)])
                (drop-empty-vector p0b)
                ;; 4. Linear (Box i32) vector with view + box-ref + swap + pop
                (let* ([bv0 (ann (empty-vector) (Empty-Vectorof (Box i32) 1))]
                       [bv1 (vector-push bv0 0 (put (ebox) 77))]
                       [br (view (bv1) (box-ref (vector-ref bv1 0)))])
                  (let*-values ([(bv1s oldb) (vector-swap bv1 0 (put (ebox) 88))]
                                [(eb-old ov) (take oldb)]
                                [(bv0b newb) (vector-pop bv1s 1)]
                                [(eb-new nv) (take newb)])
                    (debox eb-old)
                    (debox eb-new)
                    (drop-empty-vector bv0b)
                    ;; s1=100, s2=370, old2+x3+x2+x1+x0 = 30+40+300+20+10 = 400, ps+a+b = 18+7 = 25, br+ov+nv = 77+77+88 = 242
                    (values s1 s2 (i32+ old2 (i32+ x3 (i32+ x2 (i32+ x1 x0))))
                            (i32+ ps (i32+ a b))
                            (i32+ br (i32+ ov nv)))))))))))

    ;; 5. Locally proved f = 0 for drop-empty-vector (both i32 and Void elements)
    (: drop-if-empty-i32 (∀ ([f : (Refine ([i : i32]) (s32>= i 0))])
                            (→ (Vectorof i32 f 1) (Refine ([k : i32]) (and (s32>= k 0) (i32= k f)))
                               (⊕ Void (Vectorof i32 f 1)))))
    (define (drop-if-empty-i32 v k)
      (if (i32= k 0)
          (begin (drop-empty-vector v) (variant 0 (void)))
          (variant 1 v)))

    (: drop-if-empty-void (∀ ([f : (Refine ([i : i32]) (s32>= i 0))])
                             (→ (Vectorof Void f 1) (Refine ([k : i32]) (and (s32>= k 0) (i32= k f)))
                                (⊕ Void (Vectorof Void f 1)))))
    (define (drop-if-empty-void v k)
      (if (i32= k 0)
          (begin (drop-empty-vector v) (variant 0 (void)))
          (variant 1 v)))

    (: drop-if-empty-probe (→ (Values i32 i32)))
    (define (drop-if-empty-probe)
      (let* ([r1 (match (drop-if-empty-i32 (ann (empty-vector) (Empty-Vectorof i32 1)) 0)
                   [(variant 0 _) 42]
                   [(variant 1 v) (drop-empty-vector v) 0])]
             [r2 (match (drop-if-empty-void (ann (empty-vector) (Empty-Vectorof Void 1)) 0)
                   [(variant 0 _) 99]
                   [(variant 1 v) (drop-empty-vector v) 0])])
        (values r1 r2)))

    (: read-untaken-neg (→ (View (Vectorof i32 1 0)) i32))
    (define (read-untaken-neg v)
      (if #f (vector-ref v -1) (vector-ref v 0)))

    (: read-pair-untaken-neg (→ (View (Vectorof (⊗ i32 i32) 1 0)) (⊗ i32 i32)))
    (define (read-pair-untaken-neg v)
      (if #f (vector-ref v -1) (vector-ref v 0)))

    (: pop-untaken-zero (→ (Vectorof i32 1 0) (Values (Vectorof i32 0 1) i32)))
    (define (pop-untaken-zero v)
      (if #f (vector-pop v 0) (vector-pop v 1)))

    (: untaken-neg-offset-probe (→ (Values i32 i32 i32)))
    (define (untaken-neg-offset-probe)
      (let* ([v0 (ann (empty-vector) (Empty-Vectorof i32 1))]
             [v1 (vector-push v0 0 73)]
             [r1 (view (v1) (read-untaken-neg v1))])
        (let*-values ([(v0b r2) (pop-untaken-zero v1)])
          (drop-empty-vector v0b)
          (let* ([p0 (ann (empty-vector) (Empty-Vectorof (⊗ i32 i32) 1))]
                 [p1 (vector-push p0 0 (list 10 20))])
            (let*-values ([(ab) (view (p1) (read-pair-untaken-neg p1))]
                          [(a b) (list->values ab)]
                          [(p0b _xy) (vector-pop p1 1)])
              (drop-empty-vector p0b)
              (values r1 r2 (i32+ a b)))))))

    ;; 6. Stage 3 end-to-end linear (Box i32) checkout at symbolic index j via split(j+1) -> pop -> mutate -> push -> append
    (: bump-box-at (∀ ([p : Prov] [f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))] [j : (Refine ([i : i32]) (s32>= i 0))])
                      (→ (Slice p (Box i32) f e)
                         (Refine ([i : i32]) (and (and (s32>= i 0) (i32= i j)) (s32< i f)))
                         i32
                         (Slice p (Box i32) f e))))
    (define (bump-box-at v i delta)
      (let*-values ([(l r) (vector-split-at v (i32+ i 1))]
                    [(l1 b) (vector-pop l (i32+ i 1))]
                    [(eb x) (take b)]
                    [(b2) (put eb (i32+ x delta))]
                    [(l2) (vector-push l1 i b2)])
        (vector-append l2 r)))

    (: slice-checkout-probe (→ (Values i32 i32 i32)))
    (define (slice-checkout-probe)
      (let* ([v0 (ann (empty-vector) (Empty-Vectorof (Box i32) 3))]
             [v1 (vector-push v0 0 (put (ebox) 10))]
             [v2 (vector-push v1 1 (put (ebox) 20))]
             [v3 (vector-push v2 2 (put (ebox) 30))]
             [v3 ((inst-at bump-box-at 3 1) v3 1 100)])
        (let*-values ([(v2b b2) (vector-pop v3 3)]
                      [(eb2 x2) (take b2)]
                      [(v1b b1) (vector-pop v2b 2)]
                      [(eb1 x1) (take b1)]
                      [(v0b b0) (vector-pop v1b 1)]
                      [(eb0 x0) (take b0)])
          (debox eb2)
          (debox eb1)
          (debox eb0)
          (drop-empty-vector v0b)
          (values x0 x1 x2))))

    ;; 7. Stage 3 boundary probes: page-end 65536 tail slice, multi-word stride, cap=0 root, ZST S32-MAX,
    ;;    and trapping second operand in ZST split / append beside a live branch.
    (: zst-trap-split (→ (⊕ 0 i32) (Empty-Vectorof Void 2147483647) i32))
    (define (zst-trap-split s v)
      (match s
        [(variant 1 n)
         (let*-values ([(l r) (vector-split-at v 1000)]
                       [(l1) (vector-push l 0 (void))]
                       [(l0 _) (vector-pop l1 1)]
                       [(v2) (vector-append l0 r)])
           (drop-empty-vector v2)
           n)]))

    (: append-trap-rhs (→ (⊕ 0 i32) (Vectorof i32 2 0) i32))
    (define (append-trap-rhs s v)
      (match s
        [(variant 1 n)
         (let*-values ([(l r) (vector-split-at v 1)]
                       [(v2) (vector-append l r)]
                       [(v1 _b) (vector-pop v2 2)]
                       [(v0 _a) (vector-pop v1 1)])
           (drop-empty-vector v0)
           n)]))

    (: slice-boundaries-probe (→ (Values i32 i32 i32)))
    (define (slice-boundaries-probe)
      ;; cap = 0 non-ZST root split at 0 + append + drop
      (let*-values ([(c0) (ann (empty-vector) (Empty-Vectorof i32 0))]
                    [(c0l c0r) (vector-split-at c0 0)]
                    [(c0b) (vector-append c0l c0r)])
        (drop-empty-vector c0b)
        ;; Multi-word stride (⊗ i32 i32) split/swap/append
        (let*-values ([(p0) (ann (empty-vector) (Empty-Vectorof (⊗ i32 i32) 2))]
                      [(p1) (vector-push p0 0 (list 1 2))]
                      [(p2) (vector-push p1 1 (list 3 4))]
                      [(pl pr) (vector-split-at p2 1)]
                      [(pr2 _oxy) (vector-swap pr 0 (list 30 40))]
                      [(p2b) (vector-append pl pr2)]
                      [(s) (view (p2b)
                             (let*-values ([(a b) (list->values (vector-ref p2b 0))]
                                           [(c d) (list->values (vector-ref p2b 1))])
                               (i32+ (i32+ a b) (i32+ c d))))]
                      [(p1b _cd) (vector-pop p2b 2)]
                      [(p0b _ab) (vector-pop p1b 1)])
          (drop-empty-vector p0b)
          (let* ([zres (zst-trap-split (variant 1 55) (ann (empty-vector) (Empty-Vectorof Void 2147483647)))]
                 [v0 (ann (empty-vector) (Empty-Vectorof i32 2))]
                 [v1 (vector-push v0 0 1)]
                 [v2 (vector-push v1 1 2)]
                 [ares (append-trap-rhs (variant 1 66) v2)])
            (values s zres ares)))))))

;; Fresh-heap program so $bump starts at 4 and 4 + 16383 * 4 = 65536 hits the exact Wasm page end.
(define page-end-slice-program
  '((: page-end-tail-probe (→ i32))
    (define (page-end-tail-probe)
      (let*-values ([(big) (ann (empty-vector) (Empty-Vectorof i32 16383))]
                    [(bl br) (vector-split-at big 16383)]
                    [(brl brr) (vector-split-at br 0)]
                    [(br2) (vector-append brl brr)]
                    [(big2) (vector-append bl br2)])
        (drop-empty-vector big2)
        16383))))

(module+ test
  (for ([fixture (in-list non-returning-box-operand-fixtures)])
    (test-case (format "Lowering accepts a non-returning ~a operand" (car fixture))
      (define checked (compile-datums-checked (cdr fixture)))
      (check-equal? (eval-pre-racket-export checked 'run-live) (eval-ok '(99)))
      (check-not-exn (λ () (lower-to-wasm checked)))))

  ;; --- Unconditional Path A checks (run even without WABT) ---

  (test-case "Path A evaluates all positive fixtures with exact scalar outputs and zero leaks"
    (check-equal? (eval-pre-racket-exports (demo-checked))
                  `(("lifecycle" . ,(eval-ok '(42 42 7)))
                    ("abs-demo" . ,(eval-ok '(7 5)))
                    ("nested-demo" . ,(eval-ok '(23)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked polymorphic-program))
                  `(("polymorphic-demo" . ,(eval-ok '(17 31 23)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked climb-program))
                  `(("probe" . ,(eval-ok '(11 37)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked copy-kind-program))
                  `(("copy-probe" . ,(eval-ok '(7 7 33)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked structure-program))
                  `(("bucket-probe" . ,(eval-ok '(41 72 101 102)))
                    ("point-probe" . ,(eval-ok '(10 14 19 39 10)))
                    ("pair-probe" . ,(eval-ok '(7 31 42)))
                    ("node-probe" . ,(eval-ok '(77)))
                    ("recycle-point-probe" . ,(eval-ok '()))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked struct-match-program))
                  `(("point-match-probe" . ,(eval-ok '(10 20 31 42)))
                    ("pair-match-probe" . ,(eval-ok '(7 31 9 42)))
                    ("node-match-probe" . ,(eval-ok '(77)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked sum-diff-program))
                  `(("sum-probe" . ,(eval-ok '(10 20 13 7 105 41)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked generalized-box-diff-program))
                  `(("box-overwrite-probe" . ,(eval-ok '(333 1000 1000 55)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked alias-fin-diff-program))
                  `(("alias-fin-probe" . ,(eval-ok '(42 21 35)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked wrapping-i32-diff-program))
                  `(("wrap-probe" . ,(eval-ok '(-2147483648 -1 1 1)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked fresh-instance-budget-program))
                  `(("alloc-12-probe" . ,(eval-ok '(12)))
                    ("alloc-8-probe" . ,(eval-ok '(8)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked stack-struct-interop-program))
                  `(("bool-and-word-probe" . ,(eval-ok '(1 130 9)))
                    ("box-point-interop-probe" . ,(eval-ok '(30 30 70 25)))
                    ("nil-and-side-effect-probe" . ,(eval-ok '(73)))
                    ("nested-pattern-probe" . ,(eval-ok '(37 55)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked boxed-listof-program))
                  `(("rev-onto-probe" . ,(eval-ok '(9527 4)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked single-value-match-diff-program))
                  `(("match-probe" . ,(eval-ok '(300 42 52 9527)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked match-values-diff-program))
                  `(("match-values-probe" . ,(eval-ok '(30 37 88 9527)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked match-let-diff-program))
                  `(("match-let-probe" . ,(eval-ok '(42 42)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked sparse-sums-diff-program))
                  `(("sparse-sums-probe" . ,(eval-ok '(15 27 105 207 44 42)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked zst-boxes-diff-program))
                  `(("zst-boxes-probe" . ,(eval-ok '(1 2 3)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked bool-cond-primitives-diff-program))
                  `(("bool-and-cond-probe" . ,(eval-ok '(3 -10 7 107)))
                    ("arith-bitwise-probe" . ,(eval-ok '(-2147483648 2147483647 -2147483648 0 -1 -2147483648)))
                    ("shift-edge-probe" . ,(eval-ok '(1 -2147483648 1 2 -2147483648 -1 -2147483648 1 2147483647)))
                    ("signed-cmp-probe" . ,(eval-ok '(5 3 3 3 3 1)))
                    ("unsigned-cmp-probe" . ,(eval-ok '(7 3 3 3)))
                    ("bit-count-clz-probe" . ,(eval-ok '(32 31 0 0 1 1)))
                    ("bit-count-ctz-probe" . ,(eval-ok '(32 0 0 31 0 3 0)))
                    ("bit-count-popcnt-probe" . ,(eval-ok '(0 1 32 1 31 16)))
                    ("rotate-probe" . ,(eval-ok '(-2147483648 1 -2147483648 1431655765 -1431655766 -2147483648
                                                   -2147483648 -2147483648 1 1431655765 -1431655766 1)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked surface-polish-diff-program))
                  `(("surface-polish-probe" . ,(eval-ok '(42 19 61 1)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked writeback-elision-diff-program))
                  `(("elision-probe" . ,(eval-ok '(73 11 20 31 40 21 99 55)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked view-diff-program))
                  `(("view-probe" . ,(eval-ok '(60 60 60 50 0 60 3 120 42 10 77 77 77 58)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked idempotent-view-diff-program))
                  `(("idempotent-view-probe" . ,(eval-ok '(29 29 30 30 7 14 11 111 200)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked single-inhabited-sum-diff-program))
                  `(("single-inhabited-probe" . ,(eval-ok '(42 7 31 11 30 33 28 123)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked refine-diff-program))
                  `(("refine-probe" . ,(eval-ok '(97 122 127 -1 255 130 398)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked vector-diff-program))
                  `(("vector-probe" . ,(eval-ok '(100 370 400 25 242)))
                    ("drop-if-empty-probe" . ,(eval-ok '(42 99)))
                    ("untaken-neg-offset-probe" . ,(eval-ok '(73 73 30)))
                    ("slice-checkout-probe" . ,(eval-ok '(10 120 30)))
                    ("slice-boundaries-probe" . ,(eval-ok '(73 55 66)))))
    (check-equal? (eval-pre-racket-exports (compile-datums-checked page-end-slice-program))
                  `(("page-end-tail-probe" . ,(eval-ok '(16383)))))
    (check-equal? (eval-pre-racket-exports (compile-pre-racket-checked (read-source-forms macro-diff-source)))
                  `(("macro-diff-probe" . ,(eval-ok '(42))))))

  (test-case "Path A distinguishes traps, fuel limits, and dynamic linearity/leak/generation violations"
    ;; 1. Unreachable trap on 0-arm match/values-at (absurd).
    (define trap-checked
      (compile-datums-checked
       '((: boom (→ (⊕ 0 i32) i32))
         (define (boom s)
           (match s
                  [(variant 1 n) n]))
         (: run-live (→ i32))
         (define (run-live) (boom (variant 1 99))))))
    (check-equal? (eval-pre-racket-export trap-checked 'run-live) (eval-ok '(99)))

    ;; 2. Fuel exhaustion returns (eval-limit 'fuel), distinct from traps.
    (define loop-checked
      (compile-datums-checked
       '((: spin (→ i32 i32))
         (define (spin n) (spin (i32+ n 1)))
         (: run-spin (→ i32))
         (define (run-spin) (spin 0)))))
    (check-equal? (eval-pre-racket-export loop-checked 'run-spin #:fuel 100)
                  (eval-limit 'fuel))

    ;; 3. Dynamic zero-leak oracle detects an unfreed handle in a synthetic unchecked module.
    (define leak-def
      (definition 'leak '() #f
                  '(∀ () (→ () i32))
                  (expression
                   `(let-values (,(binding 'eb #f)) #f
                                ,(expression '(call ebox ()) #f)
                                ,(expression '(const 7) #f))
                   #f)
                  #f))
    (define leak-mod (checked-module (list leak-def) (hasheq) (hasheq) (hasheq) (hasheq) (hasheq)))
    (check-equal? (eval-pre-racket-export leak-mod 'leak) (eval-trap 'leak))

    ;; 4. Dynamic ownership oracle detects double-debox in a synthetic unchecked module.
    (define eb-var (binding 'eb #f))
    (define dbl-free-def
      (definition 'double-free '() #f
                  '(∀ () (→ () i32))
                  (expression
                   `(let-values (,eb-var) #f
                                ,(expression '(call ebox ()) #f)
                                ,(expression
                                  `(let-values (,(binding '_d1 #f)) #f
                                               ,(expression `(call debox (,(expression `(var ,eb-var) #f))) #f)
                                               ,(expression
                                                 `(let-values (,(binding '_d2 #f)) #f
                                                              ,(expression `(call debox (,(expression `(var ,eb-var) #f))) #f)
                                                              ,(expression '(const 0) #f))
                                                 #f))
                                  #f))
                   #f)
                  #f))
    (define dbl-free-mod (checked-module (list dbl-free-def) (hasheq) (hasheq) (hasheq) (hasheq) (hasheq)))
    (check-equal? (eval-pre-racket-export dbl-free-mod 'double-free) (eval-trap 'ownership))

    ;; 5. Retired handle after full → empty → full cycle must still trap 'ownership.
    (define b-var (binding 'b #f))
    (define eb2-var (binding 'eb2 #f))
    (define v1-var (binding 'v1 #f))
    (define b2-var (binding 'b2 #f))
    (define eb3-var (binding 'eb3 #f))
    (define v2-var (binding 'v2 #f))
    (define retired-cycle-def
      (definition 'retired-cycle '() #f
                  '(∀ () (→ () i32))
                  (expression
                   `(let-values (,b-var) #f
                                ,(expression `(call put (,(expression '(call ebox ()) #f)
                                                         ,(expression '(const 10) #f)))
                                             #f)
                                ,(expression
                                  `(let-values (,eb2-var ,v1-var) #f
                                               ,(expression `(call take (,(expression `(var ,b-var) #f))) #f)
                                               ,(expression
                                                 `(let-values (,b2-var) #f
                                                              ,(expression `(call put (,(expression `(var ,eb2-var) #f)
                                                                                       ,(expression '(const 20) #f)))
                                                                           #f)
                                                              ,(expression
                                                                `(let-values (,eb3-var ,v2-var) #f
                                                                             ,(expression `(call take (,(expression `(var ,b-var) #f))) #f)
                                                                             ,(expression
                                                                               `(let-values () #f
                                                                                            ,(expression `(call debox (,(expression `(var ,eb3-var) #f))) #f)
                                                                                            ,(expression `(var ,v2-var) #f))
                                                                               #f))
                                                                #f))
                                                 #f))
                                  #f))
                   #f)
                  #f))
    (define retired-cycle-mod
      (checked-module (list retired-cycle-def) (hasheq) (hasheq) (hasheq) (hasheq) (hasheq)))
    (check-equal? (eval-pre-racket-export retired-cycle-mod 'retired-cycle) (eval-trap 'ownership))

    ;; 6. Retired handle after peek (same handle kind) must also trap 'ownership.
    (define bp-var (binding 'bp #f))
    (define bp2-var (binding 'bp2 #f))
    (define vp-var (binding 'vp #f))
    (define retired-peek-def
      (definition 'retired-peek '() #f
                  '(∀ () (→ () i32))
                  (expression
                   `(let-values (,bp-var) #f
                                ,(expression `(call put (,(expression '(call ebox ()) #f)
                                                         ,(expression '(const 10) #f)))
                                             #f)
                                ,(expression
                                  `(let-values (,bp2-var ,vp-var) #f
                                               ,(expression `(call peek (,(expression `(var ,bp-var) #f))) #f)
                                               ,(expression
                                                 `(let-values (,eb3-var ,v2-var) #f
                                                              ,(expression `(call take (,(expression `(var ,bp-var) #f))) #f)
                                                              ,(expression
                                                                `(let-values () #f
                                                                             ,(expression `(call debox (,(expression `(var ,eb3-var) #f))) #f)
                                                                             ,(expression `(var ,v2-var) #f))
                                                                #f))
                                                 #f))
                                  #f))
                   #f)
                  #f))
    (define retired-peek-mod
      (checked-module (list retired-peek-def) (hasheq) (hasheq) (hasheq) (hasheq) (hasheq)))
    (check-equal? (eval-pre-racket-export retired-peek-mod 'retired-peek) (eval-trap 'ownership))

    ;; 7. Direct 0-arm match/values-at traps with 'unreachable.
    (define absurd-def
      (definition 'hit-absurd '() #f
                  '(∀ () (→ () i32))
                  (expression `(match ,(expression '(values ()) #f) ()) #f)
                  #f))
    (define absurd-mod (checked-module (list absurd-def) (hasheq) (hasheq) (hasheq) (hasheq) (hasheq)))
    (check-equal? (eval-pre-racket-export absurd-mod 'hit-absurd) (eval-trap 'unreachable)))

  (test-case "eval-pre-racket-export enforces monomorphic i32-only host-export contract"
    (define checked
      (compile-datums-checked
       '((: hidden-id (-> (Box i32) (Box i32)))
         (define (hidden-id b) b)
         (: branch (-> Boolean i32))
         (define (branch b) (if b 11 22))
         (: niche-in (-> (⊕ 0 i32) i32))
         (define (niche-in s) (match+ s [x x]))
         (: niche-out (-> (⊕ 0 i32)))
         (define (niche-out) (variant 1 42))
         (: poly-id (All ([t : Reg]) (-> t t)))
         (define (poly-id x) x)
         (: add-sub (-> i32 i32 (Values i32 i32)))
         (define (add-sub a b) (values (i32+ a b) (i32- a b))))))
    (define mod (lower-to-wasm checked))
    (check-equal? (map wasm-export-name (wasm-module-exports mod)) '("add-sub"))
    (check-equal? (eval-pre-racket-exports checked) '())
    (check-exn exn:fail:contract?
               (λ () (eval-pre-racket-export checked 'hidden-id '(7))))
    (check-exn exn:fail:contract?
               (λ () (eval-pre-racket-export checked 'branch '(0))))
    (check-exn exn:fail:contract?
               (λ () (eval-pre-racket-export checked 'niche-in '(7))))
    (check-exn exn:fail:contract?
               (λ () (eval-pre-racket-export checked 'niche-out '())))
    (check-exn exn:fail:contract?
               (λ () (eval-pre-racket-export checked 'poly-id '(7))))
    (check-equal? (eval-pre-racket-export checked 'add-sub '(10 3))
                  (eval-ok '(13 7))))

  ;; --- Full A ↔ C Differential Suite (when WABT is available) ---

  (define-values (wat2wasm wasm-validate wasm-interp)
    (require-or-find-wabt "A ↔ C WABT differential checks"))

  (when (and wat2wasm wasm-validate wasm-interp)
     (define diff-fixtures
       (list (cons "examples/demo.rkt" (demo-checked))
             (cons "polymorphic-program" (compile-datums-checked polymorphic-program))
             (cons "climb-program" (compile-datums-checked climb-program))
             (cons "copy-kind-program" (compile-datums-checked copy-kind-program))
             (cons "structure-program" (compile-datums-checked structure-program))
             (cons "struct-match-program" (compile-datums-checked struct-match-program))
             (cons "sum-diff-program" (compile-datums-checked sum-diff-program))
             (cons "generalized-box-diff-program" (compile-datums-checked generalized-box-diff-program))
             (cons "alias-fin-diff-program" (compile-datums-checked alias-fin-diff-program))
             (cons "wrapping-i32-diff-program" (compile-datums-checked wrapping-i32-diff-program))
             (cons "fresh-instance-budget-program" (compile-datums-checked fresh-instance-budget-program))
             (cons "stack-struct-interop-program" (compile-datums-checked stack-struct-interop-program))
             (cons "boxed-listof-program" (compile-datums-checked boxed-listof-program))
             (cons "match-values-diff-program" (compile-datums-checked match-values-diff-program))
             (cons "single-value-match-diff-program" (compile-datums-checked single-value-match-diff-program))
             (cons "match-let-diff-program" (compile-datums-checked match-let-diff-program))
             (cons "sparse-sums-diff-program" (compile-datums-checked sparse-sums-diff-program))
             (cons "zst-boxes-diff-program" (compile-datums-checked zst-boxes-diff-program))
             (cons "bool-cond-primitives-diff-program"
                   (compile-datums-checked bool-cond-primitives-diff-program))
             (cons "surface-polish-diff-program"
                   (compile-datums-checked surface-polish-diff-program))
             (cons "writeback-elision-diff-program"
                   (compile-datums-checked writeback-elision-diff-program))
             (cons "view-diff-program"
                   (compile-datums-checked view-diff-program))
             (cons "idempotent-view-diff-program"
                   (compile-datums-checked idempotent-view-diff-program))
             (cons "single-inhabited-sum-diff-program"
                   (compile-datums-checked single-inhabited-sum-diff-program))
             (cons "refine-diff-program"
                   (compile-datums-checked refine-diff-program))
             (cons "vector-diff-program"
                   (compile-datums-checked vector-diff-program))
             (cons "page-end-slice-program"
                   (compile-datums-checked page-end-slice-program))
             (cons "macro-diff-source" (compile-pre-racket-checked (read-source-forms macro-diff-source)))))

     (for ([fixture (in-list non-returning-box-operand-fixtures)])
       (test-case (format "Wasm runs the live branch beside a non-returning ~a operand" (car fixture))
         (define mod (lower-to-wasm (compile-datums-checked (cdr fixture))))
         (check-equal? (run-path-c-module wat2wasm wasm-validate wasm-interp mod)
                       `(("run-live" . ,(eval-ok '(99)))))))

     (for ([fixture (in-list diff-fixtures)])
       (match-define (cons label checked) fixture)
       (for ([opt? (in-list '(#f #t))])
         (test-case (format "A ↔ C differential agreement (~a): ~a" (if opt? "opt" "unopt") label)
           (define mod (lower-to-wasm checked #:opt? opt?))
           (define-values (agree? a-res c-res)
             (compare-a-vs-c checked mod wat2wasm wasm-validate wasm-interp))
           (check-true agree?
                       (format "A ↔ C mismatch (~a) on ~a:\n  Path A: ~s\n  Path C: ~s"
                               (if opt? "opt" "unopt") label a-res c-res)))))

     (test-case "A ↔ C differential harness catches a deliberate spec-valid return-slot mutation"
       (define checked
         (compile-datums-checked
          '((: swap-probe (→ (Values i32 i32)))
            (define (swap-probe)
              (let*-values ([(b) (put (ebox) 10)]
                            [(b old) (swap b 20)]
                            [(eb new) (take b)])
                (debox eb)
                (values old new))))))
       (define valid-mod (lower-to-wasm checked))
       (define-values (unmutated-ok? _a0 _c0)
         (compare-a-vs-c checked valid-mod wat2wasm wasm-validate wasm-interp))
       (check-true unmutated-ok?)

       ;; Deliberate semantic mutation: reverse the two returned i32 slots in $f0,
       ;; producing a still 100% spec-valid Wasm module that returns (20, 10) instead of (10, 20).
       (define mutated-funcs
         (for/list ([fn (in-list (wasm-module-functions valid-mod))])
           (cond
             [(eq? (wasm-func-id fn) '$swap-probe)
              (match-define (wasm-func id params results locals body) fn)
              (define n (length body))
              (define prefix (take body (- n 2)))
              (define last-two (drop body (- n 2)))
              (wasm-func id params results locals (append prefix (reverse last-two)))]
             [else fn])))
       (define mutated-mod
         (wasm-module (wasm-module-memory valid-mod)
                      (wasm-module-globals valid-mod)
                      mutated-funcs
                      (wasm-module-exports valid-mod)))
       (define-values (mutated-ok? a-res c-res)
         (compare-a-vs-c checked mutated-mod wat2wasm wasm-validate wasm-interp))
       (check-false mutated-ok?)
       (check-equal? a-res `(("swap-probe" . ,(eval-ok '(10 20)))))
       (check-equal? c-res `(("swap-probe" . ,(eval-ok '(20 10))))))

     (test-case "A ↔ C differential harness catches a deliberate struct field-offset mutation"
       (define checked
         (compile-datums-checked
          '((struct point ([x : i32] [y : i32]) #:type-name Point)
            (: read-y (→ i32))
            (define (read-y)
              (let*-values ([(p) (put (ebox) (point 11 42))]
                            [(p y) (point-y p)]
                            [(eb _x _y) (point-take p)])
                (debox eb)
                y)))))
       ;; Mutate point-y's byte offset from 4 to 0 while keeping declaration field-index = 1.
       (match-define (checked-module defs ops results dead resolved-matches vector-sizes) checked)
       (match-define (nominal-operation scheme action storage _offset field-index vname fslots)
         (hash-ref ops 'point-y))
       (define mutated-ops
         (hash-set (for/hasheq ([(k v) (in-hash ops)]) (values k v))
                   'point-y
                   (nominal-operation scheme action storage 0 field-index vname fslots)))
       (define mutated-checked (checked-module defs mutated-ops results dead resolved-matches vector-sizes))
       (define mutated-mod
         (lower-to-wasm
          (checked-module-with-exports mutated-checked (checked-module-export-names checked))))
       (define-values (agree? a-res c-res)
         (compare-a-vs-c mutated-checked mutated-mod wat2wasm wasm-validate wasm-interp))
       (check-false agree?)
       (check-equal? a-res `(("read-y" . ,(eval-ok '(42)))))
       (check-equal? c-res `(("read-y" . ,(eval-ok '(11))))))

     (test-case "Path C handles parenthesized export names and single-export fallback for older WABT"
       (define paren-checked
         (compile-datums-checked
          '((: |paren(name)| (→ i32))
            (define (|paren(name)|) 15))))
       (define paren-mod (lower-to-wasm paren-checked))
       (define-values (agree? a-res c-res)
         (compare-a-vs-c paren-checked paren-mod wat2wasm wasm-validate wasm-interp))
       (check-true agree? (format "mismatch: ~s vs ~s" a-res c-res))
       ;; Also verify the --run-all-exports single-export fallback preserves fresh instances.
       (define budget-checked (compile-datums-checked fresh-instance-budget-program))
       (define budget-mod (lower-to-wasm budget-checked))
       (check-equal? (run-path-c-module wat2wasm wasm-validate wasm-interp budget-mod
                                        #:use-run-export? #f)
                     `(("alloc-12-probe" . ,(eval-ok '(12)))
                       ("alloc-8-probe" . ,(eval-ok '(8))))))))
