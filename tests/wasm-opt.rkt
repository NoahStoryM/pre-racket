#lang racket/base

(require racket/file
         racket/list
         racket/match
         racket/port
         racket/string
         racket/system
         rackunit
         "../private/ast.rkt"
         "../private/check.rkt"
         "../private/eval.rkt"
         "../private/lower.rkt"
         "../main.rkt"
         "../private/wasm-ir.rkt"
         "../private/wasm-opt.rkt"
         "../private/wat.rkt"
         "support.rkt"
         "tlv.rkt")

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

(define (count-loops instrs)
  (for/sum ([ins (in-list instrs)])
    (match ins
      [`(loop ,_ (result ,_ ...) ,body ...) (+ 1 (count-loops body))]
      [`(loop ,_ ,body ...) (+ 1 (count-loops body))]
      [`(if ,_ ... (then ,t ...) (else ,e ...)) (+ (count-loops t) (count-loops e))]
      [`(if ,_ ... (then ,t ...)) (count-loops t)]
      [`(block ,_ (result ,_ ...) ,body ...) (count-loops body)]
      [`(block ,_ ,body ...) (count-loops body)]
      [_ 0])))

(define (count-calls-to instrs target)
  (for/sum ([ins (in-list instrs)])
    (match ins
      [`(call ,callee) #:when (eq? callee target) 1]
      [`(if ,_ ... (then ,t ...) (else ,e ...))
       (+ (count-calls-to t target) (count-calls-to e target))]
      [`(if ,_ ... (then ,t ...)) (count-calls-to t target)]
      [`(block ,_ (result ,_ ...) ,body ...) (count-calls-to body target)]
      [`(block ,_ ,body ...) (count-calls-to body target)]
      [`(loop ,_ (result ,_ ...) ,body ...) (count-calls-to body target)]
      [`(loop ,_ ,body ...) (count-calls-to body target)]
      [_ 0])))

(define (func-by-id mod id)
  (findf (λ (f) (eq? (wasm-func-id f) id)) (wasm-module-functions mod)))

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

(define (normalize-outcome outcome)
  (match outcome
    [(eval-ok vals) (eval-ok (map i32-bits vals))]
    [_ outcome]))

(define (normalize-export-results pairs)
  (for/list ([pair (in-list pairs)])
    (cons (car pair) (normalize-outcome (cdr pair)))))

(define (wasm-interp-supports-run-export? wasm-interp)
  (define out (open-output-string))
  (parameterize ([current-output-port out] [current-error-port out])
    (system* wasm-interp "--help"))
  (regexp-match? #rx"--run-export" (get-output-string out)))

(define (run-wasm-exports wat2wasm wasm-validate wasm-interp mod
                          #:use-run-export? [use-run-export?
                                             (wasm-interp-supports-run-export? wasm-interp)])
  (define func-by
    (for/hasheq ([fn (in-list (wasm-module-functions mod))])
      (values (wasm-func-id fn) fn)))
  (define zero-arg-exports
    (for/list ([exp (in-list (wasm-module-exports mod))]
               #:when (and (eq? (wasm-export-kind exp) 'func)
                           (null? (wasm-func-params (hash-ref func-by (wasm-export-id exp))))))
      exp))
  (define dir (make-temporary-file "pre-racket-wasm-opt-~a" 'directory))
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

(define tail-and-nontail-forms
  '(;; $f0: tail-recursive sum-to
    (: sum-to (→ i32 i32 i32))
    (define (sum-to n acc)
      (if (i32= n 0)
          acc
          (sum-to (i32- n 1) (i32+ acc n))))

    ;; $f1: tail-recursive sum-vec over (View (Vectorof i32 n e))
    (: sum-vec (∀ ([n : Nat] [e : Nat])
                  (→ (View (Vectorof i32 n e))
                     (Refine [i : i32] (and (>= i 0) (<= i n)))
                     (Refine [len : i32] (= len n))
                     i32 i32)))
    (define (sum-vec v i len acc)
      (if (s32< i len)
          (sum-vec v (i32+ i 1) len (i32+ acc (vector-ref v i)))
          acc))

    ;; $f2 / $f3: decode-vec-payload (self-tail + mutual tail call) + decode-vec-tlv
    (: decode-vec-payload
       (∀ ([n : Nat] [e : Nat])
          (→ (View (Vectorof i32 n e))
             (Refine [pos : i32] (and (>= pos 0) (<= pos n)))
             (Refine [len : i32] (= len n))
             (Refine [rem : i32] (>= rem 0))
             i32 i32 i32
             (Values i32 i32 i32))))
    (define (decode-vec-payload buf pos len rem acc recs total)
      (if (i32= rem 0)
          (decode-vec-tlv buf pos len (i32+ recs 1) (i32+ total acc))
          (if (s32< pos len)
              (let ([b (vector-ref buf pos)])
                (decode-vec-payload buf (i32+ pos 1) len (i32- rem 1) (i32+ acc b) recs total))
              (values 1 recs total))))

    (: decode-vec-tlv
       (∀ ([n : Nat] [e : Nat])
          (→ (View (Vectorof i32 n e))
             (Refine [pos : i32] (and (>= pos 0) (<= pos n)))
             (Refine [len : i32] (= len n))
             i32 i32
             (Values i32 i32 i32))))
    (define (decode-vec-tlv buf pos len recs total)
      (if (i32= pos len)
          (values 0 recs total)
          (let ([len-pos (i32+ pos 1)])
            (if (s32< len-pos len)
                (let* ([rec-len (vector-ref buf len-pos)]
                       [payload-pos (i32+ len-pos 1)])
                  (if (s32< rec-len 0)
                      (values 1 recs total)
                      (decode-vec-payload buf payload-pos len rec-len 0 recs total)))
                (values 1 recs total)))))

    ;; $f4: non-tail recursive fact (i32* follows recursive call)
    (: fact (→ i32 i32))
    (define (fact n)
      (if (s32<= n 1)
          1
          (i32* n (fact (i32- n 1)))))

    ;; $f5: non-tail recursive bump-all (vector-append follows recursive call)
    (: bump-all
       (∀ ([p : Prov] [n : Nat])
          (→ (Slice p i32 n 0)
             (Refine [len : i32] (= len n))
             i32
             (Slice p i32 n 0))))
    (define (bump-all s len delta)
      (if (s32> len 0)
          (let*-values ([(head tail) (vector-split-at s 1)]
                        [(head0 x) (vector-pop head 1)]
                        [(head1) (vector-push head0 0 (i32+ x delta))]
                        [(tail1) (bump-all tail (i32- len 1) delta)])
            (vector-append head1 tail1))
          s))

    ;; $f6 / $f7: mutual tail recursion (stays as call)
    (: is-even (→ i32 i32))
    (define (is-even n)
      (if (i32= n 0) 1 (is-odd (i32- n 1))))

    (: is-odd (→ i32 i32))
    (define (is-odd n)
      (if (i32= n 0) 0 (is-even (i32- n 1))))

    ;; $f8: Nothing-returning diverge compiles to (loop $tail (br $tail))
    (: diverge (→ Nothing))
    (define (diverge)
      (diverge))))

(define tail-recursion-diff-program
  '((: sum-to (→ i32 i32 i32))
    (define (sum-to n acc)
      (if (i32= n 0)
          acc
          (sum-to (i32- n 1) (i32+ acc n))))

    (: count-and-sum (→ i32 i32 i32 (Values i32 i32)))
    (define (count-and-sum n steps acc)
      (if (i32= n 0)
          (values steps acc)
          (count-and-sum (i32- n 1) (i32+ steps 1) (i32+ acc n))))

    (: step-sum (→ (⊕ i32 (⊗ i32 i32) 1) i32 i32))
    (define (step-sum st acc)
      (match st
        [(variant 0 n)
         (if (s32<= n 0)
             acc
             (step-sum (variant 1 (list (i32- n 1) 2)) (i32+ acc n)))]
        [(variant 1 p)
         (let-values ([(n k) (list->values p)])
           (step-sum (variant 0 n) (i32+ acc k)))]
        [(variant 2 _) acc]))

    (: fact (→ i32 i32))
    (define (fact n)
      (if (s32<= n 1) 1 (i32* n (fact (i32- n 1)))))

    (: is-even (→ i32 i32))
    (define (is-even n)
      (if (i32= n 0) 1 (is-odd (i32- n 1))))

    (: is-odd (→ i32 i32))
    (define (is-odd n)
      (if (i32= n 0) 0 (is-even (i32- n 1))))

    (: tail-probe (→ (Values i32 i32 i32 i32 i32 i32)))
    (define (tail-probe)
      (let-values ([(steps total) (count-and-sum 20 0 0)])
        (values (sum-to 200 0)
                steps
                total
                (step-sum (variant 0 10) 0)
                (fact 6)
                (is-even 12))))))

;; Direct IR regression: trailing block with smaller result arity than the enclosing function.
;; f(n) -> (i32, i32) pushes n, then enters (block $done (result i32)) where (call $f) (br $done)
;; drops $f's first result and keeps the outer caller's n as the first result.
(define partial-result-block-ir-mod
  (wasm-module
   (wasm-memory 1 1)
   '()
   (list
    (wasm-func '$f
               '([$n i32])
               '(i32 i32)
               '()
               '((local.get $n)
                 (block $done (result i32)
                   (local.get $n)
                   (i32.eqz)
                   (if (then (i32.const 42) (br $done)))
                   (local.get $n)
                   (i32.const 1)
                   (i32.sub)
                   (call $f)
                   (br $done))))
    (wasm-func '$probe
               '()
               '(i32 i32)
               '()
               '((i32.const 3) (call $f))))
   (list (wasm-export "probe" 'func '$probe))))

;; Direct IR regression: non-parameter local read before assignment relies on Wasm's
;; zero-initialization on entry and must be reset on the tail-loop backedge.
(define uninit-local-ir-mod
  (wasm-module
   (wasm-memory 1 1)
   '()
   (list
    (wasm-func '$g
               '([$n i32])
               '(i32)
               '([$scratch i32])
               '((local.get $n)
                 (i32.eqz)
                 (if (result i32)
                     (then (local.get $scratch))
                     (else
                      (local.get $n)
                      (local.set $scratch)
                      (local.get $n)
                      (i32.const 1)
                      (i32.sub)
                      (call $g)))))
    (wasm-func '$probe3
               '()
               '(i32)
               '()
               '((i32.const 3) (call $g)))
    (wasm-func '$probe20000
               '()
               '(i32)
               '()
               '((i32.const 20000) (call $g))))
   (list (wasm-export "probe3" 'func '$probe3)
         (wasm-export "probe20000" 'func '$probe20000))))

;; Direct IR regression: numeric local indices (local.get 1 / local.set 1) are skipped
;; by the symbolic-IR guard so uninitialized-local semantics are preserved.
(define numeric-local-ir-mod
  (wasm-module
   (wasm-memory 1 1)
   '()
   (list
    (wasm-func '$g
               '([$n i32])
               '(i32)
               '([$scratch i32])
               '((local.get $n)
                 (i32.eqz)
                 (if (result i32)
                     (then (local.get 1))
                     (else
                      (local.get $n)
                      (local.set 1)
                      (local.get $n)
                      (i32.const 1)
                      (i32.sub)
                      (call $g)))))
    (wasm-func '$probe3
               '()
               '(i32)
               '()
               '((i32.const 3) (call $g))))
   (list (wasm-export "probe3" 'func '$probe3))))

;; Direct IR regression: numeric branch depths (br_table 0 1) are skipped so wrapping
;; in (loop $tail ...) cannot shift depth 1 onto the empty-typed loop label.
(define numeric-br-table-ir-mod
  (wasm-module
   (wasm-memory 1 1)
   '()
   (list
    (wasm-func '$h
               '([$n i32])
               '(i32)
               '()
               '((local.get $n)
                 (i32.eqz)
                 (if (result i32)
                     (then (i32.const 42) (i32.const 0) (br_table 0 1))
                     (else
                      (local.get $n)
                      (i32.const 1)
                      (i32.sub)
                      (call $h)))))
    (wasm-func '$probe
               '()
               '(i32)
               '()
               '((i32.const 2) (call $h))))
   (list (wasm-export "probe" 'func '$probe))))

(module+ test
  (test-case "Pass 1 (Issue #46): self-tail-recursion lowers to Wasm MVP loop + br while preserving non-tail and mutual calls"
    (check-exn exn:fail:contract? (λ () (optimize-wasm-module 'not-a-wasm-module)))

    (define opt-mod (compile-datums-wasm tail-and-nontail-forms))
    (define unopt-mod
      (parameterize ([current-wasm-opt? #f])
        (compile-datums-wasm tail-and-nontail-forms)))
    (define checked (compile-datums-checked tail-and-nontail-forms))
    (check-equal? (wasm-module->wat unopt-mod)
                  (wasm-module->wat (lower-to-wasm checked #:opt? #f)))
    (check-equal? (wasm-module->wat opt-mod)
                  (wasm-module->wat (lower-to-wasm checked #:opt? #t)))

    ;; Tail-recursive functions ($f0 sum-to, $f1 sum-vec, $f2 decode-vec-payload):
    ;; opt=#t emits (loop ...) + (br ...) and 0 self calls; opt=#f keeps self (call $f).
    (for ([fid (in-list '($f0 $f1 $f2))])
      (define opt-body (wasm-func-body (func-by-id opt-mod fid)))
      (define unopt-body (wasm-func-body (func-by-id unopt-mod fid)))
      (check-equal? (count-loops opt-body) 1)
      (check-true (> (count-ops opt-body 'br) 0))
      (check-equal? (count-calls-to opt-body fid) 0)
      (check-equal? (count-loops unopt-body) 0)
      (check-true (> (count-calls-to unopt-body fid) 0)))

    ;; $f2 decode-vec-payload still keeps its mutual call to $f3 decode-vec-tlv.
    (check-equal? (count-calls-to (wasm-func-body (func-by-id opt-mod '$f2)) '$f3) 1)

    ;; Non-tail ($f4 fact, $f5 bump-all) and mutual ($f6 is-even, $f7 is-odd)
    ;; keep their calls and emit 0 loops.
    (for ([fid (in-list '($f4 $f5))])
      (define opt-body (wasm-func-body (func-by-id opt-mod fid)))
      (check-equal? (count-loops opt-body) 0)
      (check-equal? (count-calls-to opt-body fid) 1))
    (check-equal? (count-loops (wasm-func-body (func-by-id opt-mod '$f6))) 0)
    (check-equal? (count-calls-to (wasm-func-body (func-by-id opt-mod '$f6)) '$f7) 1)
    (check-equal? (count-loops (wasm-func-body (func-by-id opt-mod '$f7))) 0)
    (check-equal? (count-calls-to (wasm-func-body (func-by-id opt-mod '$f7)) '$f6) 1)

    ;; Direct IR soundness check 1: (call $f0) followed by (unreachable) is NOT tail
    ;; (if $f0 returns Void, the unreachable trap must still execute).
    (define trap-after-call-mod
      (wasm-module (wasm-memory 1 1)
                   '()
                   (list (wasm-func '$f0 '([$x i32]) '() '()
                                    '((local.get $x)
                                      (if (then (local.get $x) (i32.const 1) (i32.sub)
                                                (call $f0)
                                                (unreachable))))))
                   '()))
    (check-equal? (optimize-wasm-module trap-after-call-mod) trap-after-call-mod)

    ;; Direct IR soundness check 2: trailing block with smaller result arity than function
    ;; is NOT tail-forwarding, so (call $f) (br $done) must stay a real call.
    (define partial-opt (optimize-wasm-module partial-result-block-ir-mod))
    (check-equal? partial-opt partial-result-block-ir-mod)
    (check-equal? (count-loops (wasm-func-body (func-by-id partial-opt '$f))) 0)
    (check-equal? (count-calls-to (wasm-func-body (func-by-id partial-opt '$f)) '$f) 1)

    ;; Direct IR soundness check 3: non-parameter local read before assignment is reset to 0
    ;; on the tail-loop backedge.
    (define uninit-opt (optimize-wasm-module uninit-local-ir-mod))
    (define g-body (wasm-func-body (func-by-id uninit-opt '$g)))
    (check-equal? (count-loops g-body) 1)
    (check-equal? (count-calls-to g-body '$g) 0)

    ;; Direct IR soundness check 4: numeric local indices and numeric branch depths
    ;; are skipped unchanged by the symbolic-IR guard.
    (check-equal? (optimize-wasm-module numeric-local-ir-mod) numeric-local-ir-mod)
    (check-equal? (optimize-wasm-module numeric-br-table-ir-mod) numeric-br-table-ir-mod)

    ;; $f8 diverge: (→ Nothing) -> 0 results, exact body ((loop $tail (br $tail))).
    (define diverge-fn (func-by-id opt-mod '$f8))
    (check-equal? (wasm-func-results diverge-fn) '())
    (check-equal? (wasm-func-body diverge-fn) '((loop $tail (br $tail))))
    (check-equal? (count-calls-to (wasm-func-body diverge-fn) '$f8) 0))

  (define wat2wasm (find-executable-path "wat2wasm"))
  (define wasm-validate (find-executable-path "wasm-validate"))
  (define wasm-interp (find-executable-path "wasm-interp"))

  (cond
    [(and wat2wasm wasm-validate wasm-interp)
     (test-case "Pass 1 (Issue #46): WABT validates tail-loop IR including diverge : (→ Nothing)"
       (define opt-mod (compile-datums-wasm tail-and-nontail-forms))
       (define dir (make-temporary-file "pre-racket-opt-val-~a" 'directory))
       (define wat-path (build-path dir "opt.wat"))
       (define wasm-path (build-path dir "opt.wasm"))
       (dynamic-wind
         void
         (λ ()
           (display-to-file (wasm-module->wat opt-mod) wat-path)
           (run-tool wat2wasm wat-path "-o" wasm-path)
           (run-tool wasm-validate wasm-path))
         (λ () (delete-directory/files dir))))

     (test-case "Pass 1 (Issue #46): IR soundness regressions preserve exact WABT semantics (partial-result block and uninit local reset)"
       ;; Partial-result trailing block: f(3) must return (3, 42) both before and after opt.
       (define partial-unopt-res
         (run-wasm-exports wat2wasm wasm-validate wasm-interp partial-result-block-ir-mod))
       (define partial-opt-res
         (run-wasm-exports wat2wasm wasm-validate wasm-interp
                           (optimize-wasm-module partial-result-block-ir-mod)))
       (check-equal? partial-unopt-res `(("probe" . ,(eval-ok '(3 42)))))
       (check-equal? partial-opt-res partial-unopt-res)

       ;; Uninitialized non-parameter local: g(3) must return 0 both before and after opt,
       ;; and g(20000) must complete with 0 in constant stack space after opt.
       (define uninit-opt-mod (optimize-wasm-module uninit-local-ir-mod))
       (define probe3-only-unopt
         (wasm-module (wasm-module-memory uninit-local-ir-mod)
                      (wasm-module-globals uninit-local-ir-mod)
                      (wasm-module-functions uninit-local-ir-mod)
                      (list (wasm-export "probe3" 'func '$probe3))))
       (check-equal? (run-wasm-exports wat2wasm wasm-validate wasm-interp probe3-only-unopt)
                     `(("probe3" . ,(eval-ok '(0)))))
       (check-equal? (run-wasm-exports wat2wasm wasm-validate wasm-interp uninit-opt-mod)
                     `(("probe3" . ,(eval-ok '(0)))
                       ("probe20000" . ,(eval-ok '(0)))))

       ;; Numeric local indices and numeric branch depths: skipped safely and match opt-off.
       (check-equal? (run-wasm-exports wat2wasm wasm-validate wasm-interp
                                       (optimize-wasm-module numeric-local-ir-mod))
                     `(("probe3" . ,(eval-ok '(0)))))
       (check-equal? (run-wasm-exports wat2wasm wasm-validate wasm-interp
                                       (optimize-wasm-module numeric-br-table-ir-mod))
                     `(("probe" . ,(eval-ok '(42))))))

     (test-case "Pass 1 (Issue #46): deep self-tail-recursion (N = 20000) completes in constant stack space under WABT (including single-export fallback)"
       (define deep-checked
         (compile-datums-checked
          '((: sum-to (→ i32 i32 i32))
            (define (sum-to n acc)
              (if (i32= n 0)
                  acc
                  (sum-to (i32- n 1) (i32+ acc n))))
            (: sum-20000 (→ i32))
            (define (sum-20000) (sum-to 20000 0)))))
       (define deep-mod (lower-to-wasm deep-checked #:opt? #t))
       (check-equal? (run-wasm-exports wat2wasm wasm-validate wasm-interp deep-mod)
                     `(("sum-20000" . ,(eval-ok '(200010000)))))
       ;; Verify older-WABT (--run-all-exports) single-export fallback path as well.
       (check-equal? (run-wasm-exports wat2wasm wasm-validate wasm-interp deep-mod
                                       #:use-run-export? #f)
                     `(("sum-20000" . ,(eval-ok '(200010000))))))

     (test-case "Pass 1 (Issue #46): A ↔ C (opt=#t) ↔ C (opt=#f) differential agreement on tail-recursive fixtures"
       (for ([entry (in-list (list (cons "tail-recursion-diff-program"
                                         (compile-datums-checked tail-recursion-diff-program))
                                   (cons "tlv-box-program"
                                         (compile-datums-checked tlv-box-program))
                                   (cons "structure-program"
                                         (compile-datums-checked structure-program))))])
         (match-define (cons label checked) entry)
         (define a-res (normalize-export-results (eval-pre-racket-exports checked)))
         (define opt-res (run-wasm-exports wat2wasm wasm-validate wasm-interp
                                           (lower-to-wasm checked #:opt? #t)))
         (define unopt-res (run-wasm-exports wat2wasm wasm-validate wasm-interp
                                             (lower-to-wasm checked #:opt? #f)))
         (check-equal? opt-res a-res (format "Path A vs opt=#t mismatch on ~a" label))
         (check-equal? opt-res unopt-res (format "opt=#t vs opt=#f mismatch on ~a" label))))]
    [else
     (eprintf "Skipping wasm-opt WABT checks: wat2wasm, wasm-validate, and wasm-interp are required.\n")]))
