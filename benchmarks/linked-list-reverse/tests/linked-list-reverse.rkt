#lang racket/base

;; Correctness & WABT verification suite for benchmarks/linked-list-reverse.
;; Run with:
;;   PRE_RACKET_REQUIRE_WABT=1 raco test benchmarks/linked-list-reverse/tests/linked-list-reverse.rkt

(require json
         racket/file
         racket/list
         racket/match
         racket/port
         racket/runtime-path
         racket/string
         racket/system
         rackunit
         pre-racket
         "../../../eval.rkt"
         "../../../pkgs/pre-racket-test/tests/support.rkt")

(define-runtime-path pre-racket-src "../pre-racket.rkt")
(define-runtime-path fixtures-path "../fixtures.json")

(define (read-pre-racket-forms path)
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

;; Extract the balanced S-expression of `(func $rev_onto ...)` from WAT text.
(define (extract-func-wat wat-text func-sym)
  (define needle (format "$~a" func-sym))
  (define pos (regexp-match-positions (regexp-quote needle) wat-text))
  (check-not-false pos (format "missing function ~a in WAT" needle))
  (define func-start
    (let loop ([i (caar pos)])
      (cond
        [(< i 5) (fail-check (format "could not locate (func for ~a" needle))]
        [(string=? (substring wat-text (- i 5) i) "(func") (- i 5)]
        [else (loop (sub1 i))])))
  (let loop ([i func-start] [depth 0])
    (define ch (string-ref wat-text i))
    (define depth*
      (cond
        [(char=? ch #\() (add1 depth)]
        [(char=? ch #\)) (sub1 depth)]
        [else depth]))
    (if (and (> i func-start) (= depth* 0))
        (substring wat-text func-start (add1 i))
        (loop (add1 i) depth*))))

(module+ test
  (define fixtures (call-with-input-file fixtures-path read-json))
  (define canonical (hash-ref fixtures 'canonical_fixtures))
  (define smoke-expected (hash-ref fixtures 'smoke_verify_expected))
  (define parametric (hash-ref fixtures 'parametric_lcg_cases))

  (define forms (read-pre-racket-forms pre-racket-src))
  (define checked (compile-pre-racket-checked forms))

  (test-case "Path A: canonical fixtures full output order, checksums, and zero-leak disposal"
    (check-equal? (eval-pre-racket-export checked 'smoke_verify '() #:fuel 2000000)
                  (eval-ok (list smoke-expected))
                  "Path A smoke_verify mismatch")
    (for ([fx (in-list canonical)])
      (define id (hash-ref fx 'id))
      (define name (hash-ref fx 'name))
      (define len (hash-ref fx 'length))
      (define expected-seq (hash-ref fx 'expected_reversed))
      (define expected-cs (hash-ref fx 'expected_reversed_checksum))
      (check-equal? (eval-pre-racket-export checked 'fixture_len (list id))
                    (eval-ok (list len))
                    (format "Path A fixture_len mismatch for ~a" name))
      (check-equal? (eval-pre-racket-export checked 'fixture_checksum (list id) #:fuel 2000000)
                    (eval-ok (list expected-cs))
                    (format "Path A fixture_checksum mismatch for ~a" name))
      (define actual-seq
        (for/list ([idx (in-range len)])
          (define res (eval-pre-racket-export checked 'fixture_reverse_at (list id idx) #:fuel 2000000))
          (check-pred eval-ok? res (format "Path A trap/limit on ~a idx=~a" name idx))
          (car (eval-ok-values res))))
      (check-equal? actual-seq expected-seq
                    (format "Path A full output sequence mismatch for ~a" name))))

  (test-case "Path A: parametric LCG cases, kernel parity, and non-zero timed export digests"
    (for ([pc (in-list parametric)]
          #:when (<= (hash-ref pc 'length) 64))
      (define len (hash-ref pc 'length))
      (define seed (hash-ref pc 'seed))
      (define exp-rev (hash-ref pc 'expected_reversed_checksum))
      (define exp-in (hash-ref pc 'expected_input_checksum))
      (define bd-digests (hash-ref pc 'expected_build_destroy_digests))
      (define e2e-digests (hash-ref pc 'expected_e2e_digests))
      (check-equal? (eval-pre-racket-export checked 'lcg_checksum (list len seed) #:fuel 2000000)
                    (eval-ok (list exp-rev))
                    (format "Path A lcg_checksum mismatch len=~a seed=~a" len seed))
      (check-equal? (eval-pre-racket-export checked 'bench_kernel (list len seed 3) #:fuel 2000000)
                    (eval-ok (list exp-rev))
                    (format "Path A bench_kernel odd reps mismatch len=~a" len))
      (check-equal? (eval-pre-racket-export checked 'bench_kernel (list len seed 4) #:fuel 2000000)
                    (eval-ok (list exp-in))
                    (format "Path A bench_kernel even reps mismatch len=~a" len))
      (for ([k (in-list '(1 2 3))])
        (define key (string->symbol (number->string k)))
        (define exp-bd (hash-ref bd-digests key))
        (define exp-e2e (hash-ref e2e-digests key))
        (check-equal? (eval-pre-racket-export checked 'bench_build_destroy (list len seed k) #:fuel 2000000)
                      (eval-ok (list exp-bd))
                      (format "Path A bench_build_destroy mismatch len=~a iters=~a" len k))
        (check-equal? (eval-pre-racket-export checked 'bench_e2e (list len seed k) #:fuel 2000000)
                      (eval-ok (list exp-e2e))
                      (format "Path A bench_e2e mismatch len=~a iters=~a" len k)))))

  (test-case "Static WAT invariant: rev_onto performs 0 allocations and only 1 sentinel free (opt?=#f/#t)"
    (for ([opt? (in-list '(#f #t))])
      (define wat (compile-pre-racket forms #:opt? opt?))
      (define rev-wat (extract-func-wat wat 'rev_onto))
      (check-false (regexp-match? #rx"\\(call \\$alloc-" rev-wat)
                   (format "rev_onto must not allocate (opt?=~a): ~a" opt? rev-wat))
      (define free-calls (regexp-match* #rx"\\(call \\$free-" rev-wat))
      (check-equal? (length free-calls) 1
                    (format "rev_onto should have exactly 1 sentinel free call in Nil arm (opt?=~a)" opt?))))

  (define-values (wat2wasm wasm-validate wasm-interp)
    (require-or-find-wabt "benchmarks/linked-list-reverse Path C WABT checks"))
  (when (and wat2wasm wasm-validate wasm-interp)
    (test-case "Path C (WABT): wat2wasm + wasm-validate + wasm-interp (opt?=#f/#t)"
      (for ([opt? (in-list '(#f #t))])
        (define wat (compile-pre-racket forms #:opt? opt?))
        (define tmp-dir (make-temporary-file "pre-racket-bench-llr-~a" 'directory))
        (dynamic-wind
          void
          (λ ()
            (define wat-path (build-path tmp-dir "prog.wat"))
            (define wasm-path (build-path tmp-dir "prog.wasm"))
            (call-with-output-file wat-path (λ (out) (display wat out)) #:exists 'truncate)
            (define-values (ok1 _out1 err1)
              (run-process wat2wasm (list (path->string wat-path) "-o" (path->string wasm-path))))
            (check-true ok1 (format "wat2wasm failed (opt?=~a): ~a" opt? err1))
            (define-values (ok2 _out2 err2)
              (run-process wasm-validate (list (path->string wasm-path))))
            (check-true ok2 (format "wasm-validate failed (opt?=~a): ~a" opt? err2))
            (define-values (ok3 out3 err3)
              (run-process wasm-interp (list "--run-all-exports" (path->string wasm-path))))
            (check-true ok3 (format "wasm-interp failed (opt?=~a): ~a" opt? err3))
            (define actual-c (parse-wabt-output out3))
            (check-equal? (hash-ref actual-c "smoke_verify" 'missing)
                          (eval-ok (list smoke-expected))
                          (format "WABT smoke_verify mismatch (opt?=~a)" opt?)))
          (λ () (delete-directory/files tmp-dir)))))))
