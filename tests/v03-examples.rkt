#lang racket/base

(require racket/file
         racket/match
         racket/port
         racket/runtime-path
         racket/string
         racket/system
         rackunit
         "../main.rkt"
         "../eval.rkt")

(define-runtime-path v03-linear-pipeline "../examples/v03-linear-pipeline.rkt")
(define-runtime-path v03-pattern-and-defines "../examples/v03-pattern-and-defines.rkt")
(define-runtime-path v03-slices-and-ranges "../examples/v03-slices-and-ranges.rkt")

(define wat2wasm (find-executable-path "wat2wasm"))
(define wasm-validate (find-executable-path "wasm-validate"))
(define wasm-interp (find-executable-path "wasm-interp"))

(define (read-example-forms path)
  (call-with-input-file path
    (λ (in)
      (port-count-lines! in)
      (read-line in)
      (port->list (λ (p) (read-syntax path p)) in))))

(define (run-process exe args)
  (define out (open-output-string))
  (define err (open-output-string))
  (define ok?
    (parameterize ([current-output-port out]
                   [current-error-port err]
                   [current-input-port (open-input-string "")])
      (apply system* exe args)))
  (values ok? (get-output-string out) (get-output-string err)))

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
           (string->number (cadr m))))
       (values name (eval-ok vals))])))

(define (check-example-path-a-and-c! label path expected-alist)
  (define forms (read-example-forms path))
  (define checked (compile-pre-racket-checked forms))
  (define actual-a (eval-pre-racket-exports checked))
  (for ([entry (in-list expected-alist)])
    (match-define (cons fn-name want) entry)
    (check-equal? (cdr (assoc fn-name actual-a)) want
                  (format "~a: Path A mismatch for ~a" label fn-name)))
  (when (and wat2wasm wasm-validate wasm-interp)
    (for ([opt? (in-list '(#f #t))])
      (define wat (compile-pre-racket forms #:opt? opt?))
      (define tmp-dir (make-temporary-file "pre-racket-v03-ex-~a" 'directory))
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
  (test-case "examples/v03-linear-pipeline.rkt (Path A ↔ WABT, opt?=#f/#t)"
    (check-example-path-a-and-c!
     "examples/v03-linear-pipeline.rkt"
     v03-linear-pipeline
     (list (cons "linear-pipeline-demo" (eval-ok '(150 50 1400))))))

  (test-case "examples/v03-pattern-and-defines.rkt (Path A ↔ WABT, opt?=#f/#t)"
    (check-example-path-a-and-c!
     "examples/v03-pattern-and-defines.rkt"
     v03-pattern-and-defines
     (list (cons "pattern-and-defines-demo" (eval-ok '(444 31 42))))))

  (test-case "examples/v03-slices-and-ranges.rkt (Path A ↔ WABT, opt?=#f/#t)"
    (check-example-path-a-and-c!
     "examples/v03-slices-and-ranges.rkt"
     v03-slices-and-ranges
     (list (cons "slices-and-ranges-demo" (eval-ok '(70 290 935)))))))
