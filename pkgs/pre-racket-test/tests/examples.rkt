#lang racket/base

(require racket/file
         racket/match
         racket/port
         racket/runtime-path
         racket/string
         racket/system
         rackunit
         pre-racket
         pre-racket/eval
         "../private/examples-wat.rkt"
         "support.rkt")

(define-runtime-path ex-linear-pipeline "../examples/linear-pipeline.rkt")
(define-runtime-path ex-list-ops "../examples/list-ops.rkt")
(define-runtime-path ex-pattern-and-defines "../examples/pattern-and-defines.rkt")
(define-runtime-path ex-slices-and-ranges "../examples/slices-and-ranges.rkt")

(define-runtime-path ex-kernel-core "../examples/kernel-core.rkt")
(define-runtime-path ex-batch-report "../examples/batch-report.rkt")
(define-runtime-path ex-function-contracts "../examples/function-contracts.rkt")
(define-runtime-path ex-demo "../examples/demo.rkt")
(define-runtime-path ex-finite-types "../examples/finite-types.rkt")
(define-runtime-path ex-in-place-reuse "../examples/in-place-reuse-and-macros.rkt")
(define-runtime-path ex-niche-and-zst "../examples/niche-and-zst.rkt")
(define-runtime-path ex-refine-scalar "../examples/refine-scalar.rkt")
(define-runtime-path ex-runtime-index "../examples/runtime-index.rkt")
(define-runtime-path ex-struct-fields "../examples/struct-fields.rkt")
(define-runtime-path ex-tlv-decoder "../examples/tlv-decoder.rkt")
(define-runtime-path ex-vector-slices "../examples/vector-slices.rkt")
(define-runtime-path ex-vectors-and-tlv "../examples/vectors-and-tlv.rkt")
(define-runtime-path ex-views-and-borrowing "../examples/views-and-borrowing.rkt")

(define current-wabt-tools (make-parameter '(#f #f #f)))

(define (run-process exe args)
  (define out (open-output-string))
  (define err (open-output-string))
  (define ok?
    (parameterize ([current-output-port out]
                   [current-error-port err]
                   [current-input-port (open-input-string "")])
      (apply system* exe args)))
  (values ok? (get-output-string out) (get-output-string err)))

(define (u32->s32 n)
  (if (>= n #x80000000) (- n #x100000000) n))

(define (parse-wabt-output text)
  (for/hash ([line (in-list (string-split text "\n"))]
             #:when (regexp-match? #rx"^[^()]+\\(\\) =>" line))
    (match-define (list _ name rhs) (regexp-match #rx"^([^()]+)\\(\\) =>(.*)$" line))
    (define rhs* (string-trim rhs))
    (cond
      [(string=? rhs* "") (values name (eval-ok '()))]
      [(regexp-match? #rx"^error:" rhs*) (values name 'trap)]
      [else
       (define vals
         (for/list ([part (in-list (string-split rhs* ","))])
           (define m (regexp-match #rx"i32:(-?[0-9]+)" (string-trim part)))
           (u32->s32 (string->number (cadr m)))))
       (values name (eval-ok vals))])))

(define (check-example-path-a-and-c! label path expected-alist)
  (define-values (tier forms) (read-example-tier-and-forms path))
  (define checked (compile-pre-racket-checked forms #:tier tier))
  (define actual-a (eval-pre-racket-exports checked))
  (for ([entry (in-list expected-alist)])
    (match-define (cons fn-name want) entry)
    (check-equal? (cdr (assoc fn-name actual-a)) want
                  (format "~a: Path A mismatch for ~a" label fn-name)))
  (match-define (list wat2wasm wasm-validate wasm-interp) (current-wabt-tools))
  (when (and wat2wasm wasm-validate wasm-interp)
    (for ([opt? (in-list '(#f #t))])
      (define wat (compile-pre-racket forms #:tier tier #:opt? opt?))
      (define tmp-dir (make-temporary-file "pre-racket-ex-~a" 'directory))
      (dynamic-wind
        void
        (λ ()
          (define wat-path (build-path tmp-dir "prog.wat"))
          (define wasm-path (build-path tmp-dir "prog.wasm"))
          (call-with-output-file wat-path (λ (out) (display wat out)) #:exists 'truncate)
          (define-values (ok1 _out1 err1)
            (run-process wat2wasm (list (path->string wat-path) "-o" (path->string wasm-path))))
          (check-true ok1 (format "~a: wat2wasm failed (opt?=~a): ~a" label opt? err1))
          (define-values (ok2 _out2 err2)
            (run-process wasm-validate (list (path->string wasm-path))))
          (check-true ok2 (format "~a: wasm-validate failed (opt?=~a): ~a" label opt? err2))
          (define-values (ok3 out3 err3)
            (run-process wasm-interp (list "--run-all-exports" (path->string wasm-path))))
          (check-true ok3 (format "~a: wasm-interp failed (opt?=~a): ~a" label opt? err3))
          (define actual-c (parse-wabt-output out3))
          (for ([entry (in-list expected-alist)])
            (match-define (cons fn-name want) entry)
            (check-equal? (hash-ref actual-c fn-name 'missing) want
                          (format "~a: WABT mismatch for ~a (opt?=~a)" label fn-name opt?))))
        (λ () (delete-directory/files tmp-dir))))))

(module+ test
  (define-values (wat2wasm wasm-validate wasm-interp)
    (require-or-find-wabt "examples Path C WABT checks"))
  (current-wabt-tools (list wat2wasm wasm-validate wasm-interp))

  (test-case "the explicit Kernel comparison stays runnable without Base"
    (check-example-path-a-and-c! "kernel-core.rkt" ex-kernel-core
                                  (list (cons "kernel-demo" (eval-ok '(42 1 0 30))))))

  (test-case "function contracts use the declared Base language on both paths"
    (check-example-path-a-and-c! "function-contracts.rkt" ex-function-contracts
                                  (list (cons "function-contracts-demo" (eval-ok '(70 70 1 9))))))

  (test-case "batch report consumes vectors and reuses the borrowed threshold"
    (check-example-path-a-and-c! "batch-report.rkt" ex-batch-report
                                  (list (cons "batch-report-demo" (eval-ok '(24 1 0 9))))))

  (test-case "examples/linear-pipeline.rkt (Path A ↔ WABT, opt?=#f/#t)"
    (check-example-path-a-and-c!
     "examples/linear-pipeline.rkt"
     ex-linear-pipeline
     (list (cons "linear-pipeline-demo" (eval-ok '(150 50 1400))))))

  (test-case "examples/list-ops.rkt (Path A ↔ WABT, opt?=#f/#t)"
    (check-example-path-a-and-c!
     "examples/list-ops.rkt"
     ex-list-ops
     (list (cons "list-ops-demo" (eval-ok '(163 163 1000 35))))))

  (test-case "examples/pattern-and-defines.rkt (Path A ↔ WABT, opt?=#f/#t)"
    (check-example-path-a-and-c!
     "examples/pattern-and-defines.rkt"
     ex-pattern-and-defines
     (list (cons "pattern-and-defines-demo" (eval-ok '(444 31 42))))))

  (test-case "examples/slices-and-ranges.rkt (Path A ↔ WABT, opt?=#f/#t)"
    (check-example-path-a-and-c!
     "examples/slices-and-ranges.rkt"
     ex-slices-and-ranges
     (list (cons "slices-and-ranges-demo" (eval-ok '(70 290 935))))))

  (test-case "examples/demo.rkt (Path A ↔ WABT, opt?=#f/#t)"
    (check-example-path-a-and-c!
     "examples/demo.rkt"
     ex-demo
     (list (cons "lifecycle" (eval-ok '(42 42 7)))
           (cons "abs-demo" (eval-ok '(7 5)))
           (cons "nested-demo" (eval-ok '(23))))))

  (test-case "examples/finite-types.rkt (Path A ↔ WABT, opt?=#f/#t)"
    (check-example-path-a-and-c!
     "examples/finite-types.rkt"
     ex-finite-types
     (list (cons "finite-demo" (eval-ok '(25 5 30))))))

  (test-case "examples/in-place-reuse-and-macros.rkt (Path A ↔ WABT, opt?=#f/#t)"
    (check-example-path-a-and-c!
     "examples/in-place-reuse-and-macros.rkt"
     ex-in-place-reuse
     (list (cons "reuse-demo" (eval-ok '(73 321 18765))))))

  (test-case "examples/niche-and-zst.rkt (Path A ↔ WABT, opt?=#f/#t)"
    (check-example-path-a-and-c!
     "examples/niche-and-zst.rkt"
     ex-niche-and-zst
     (list (cons "ret-empty" (eval-ok '()))
           (cons "niche-zst-demo" (eval-ok '(42 7 11 33 28 30 123))))))

  (test-case "runtime Index reuses the passed vector length without a runtime check"
    (check-example-path-a-and-c! "runtime-index.rkt" ex-runtime-index
      (list (cons "runtime-index-demo" (eval-ok '(30))))))

  (test-case "examples/refine-scalar.rkt (Path A ↔ WABT, opt?=#f/#t)"
    (check-example-path-a-and-c!
     "examples/refine-scalar.rkt"
     ex-refine-scalar
     (list (cons "refine-demo" (eval-ok '(97 122 -1 255 130 -2 5 0))))))

  (test-case "examples/struct-fields.rkt (Path A ↔ WABT, opt?=#f/#t)"
    (check-example-path-a-and-c!
     "examples/struct-fields.rkt"
     ex-struct-fields
     (list (cons "struct-fields-demo" (eval-ok '(10 11 20 30))))))

  (test-case "examples/tlv-decoder.rkt (Path A ↔ WABT, opt?=#f/#t)"
    (check-example-path-a-and-c!
     "examples/tlv-decoder.rkt"
     ex-tlv-decoder
     (list (cons "tlv-ok" (eval-ok '(0 2 357)))
           (cons "tlv-truncated" (eval-ok '(1 2 357)))
           (cons "tlv-empty" (eval-ok '(0 0 0)))
           (cons "tlv-tag-only" (eval-ok '(1 0 0)))
           (cons "tlv-ok-view" (eval-ok '(0 2 357))))))

  (test-case "examples/vector-slices.rkt (Path A ↔ WABT, opt?=#f/#t)"
    (check-example-path-a-and-c!
     "examples/vector-slices.rkt"
     ex-vector-slices
     (list (cons "slice-box-demo" (eval-ok '(10 120 30)))
           (cons "slice-recursive-and-sibling-demo" (eval-ok '(11 12 24 14))))))

  (test-case "inferred split uses exactly the explicit signed cursor and resource ABI"
    (define source (file->string ex-vector-slices))
    (define implicit "(vector-split-at v (i32+ ki 1))")
    (check-true (string-contains? source implicit))
    (define explicit
      (open-input-string
       (string-replace source implicit "((inst-at vector-split-at 0 (+ i 1)) v (i32+ ki 1))")))
    (read-line explicit) ; Lambda-free fixture follows its existing #lang header.
    (define explicit-forms (port->list (λ (in) (read-syntax 'explicit-split in)) explicit))
    (define-values (tier inferred-forms) (read-example-tier-and-forms ex-vector-slices))
    (define (path-a forms)
      (eval-pre-racket-exports (compile-pre-racket-checked forms #:tier tier)))
    (check-equal? (path-a inferred-forms) (path-a explicit-forms))
    (for ([opt? '(#f #t)])
      (define (compile forms) (compile-pre-racket forms #:tier tier #:opt? opt?))
      (check-equal? (compile inferred-forms) (compile explicit-forms))))

  (test-case "examples/vectors-and-tlv.rkt (Path A ↔ WABT, opt?=#f/#t)"
    (check-example-path-a-and-c!
     "examples/vectors-and-tlv.rkt"
     ex-vectors-and-tlv
     (list (cons "vector-tlv-demo" (eval-ok '(100 190 0 2 357 99))))))

  (test-case "examples/views-and-borrowing.rkt (Path A ↔ WABT, opt?=#f/#t)"
    (check-example-path-a-and-c!
     "examples/views-and-borrowing.rkt"
     ex-views-and-borrowing
     (list (cons "views-demo" (eval-ok '(60 60 50 60 3 77 14))))))

  (test-case "an owner is not Copy"
    (define (rejected rx datums)
      (check-exn (lambda (e)
                   (and (exn:fail:syntax? e) (regexp-match? rx (exn-message e))))
                 (lambda ()
                   (compile-pre-racket-checked
                    (map (lambda (d) (datum->syntax #f d)) datums) #:tier 'base))))
    (rejected
     #rx"Copy"
     '((: duplicate (∀ ([A : (∩ Reg Copy)]) (→ A (Values A A))))
       (define (duplicate value) (values value value))
       (: refuse (→ (Box i32) (Values (Box i32) (Box i32))))
       (define (refuse owner) (duplicate owner)))))

  (test-case "examples/wat/*.wat snapshots stay in sync with all examples/*.rkt"
    (define expected-names (list-example-basenames))
    (define existing-wat-names (list-wat-basenames))
    (check-true (>= (length expected-names) 17)
                "expected at least 17 example files in examples/")
    (check-equal? existing-wat-names expected-names
                  "examples/wat/*.wat must match examples/*.rkt (no missing or stale .wat files); run `raco pre-racket-examples`")
    (define-values (ok? issues) (check-examples-wat))
    (check-true ok? (string-join (append issues '("Run `raco pre-racket-examples` to regenerate.")) "\n"))))
