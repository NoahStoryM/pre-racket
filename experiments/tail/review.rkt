#lang racket/base
(require rackunit racket/list racket/runtime-path
         "candidate.rkt" "standalone.rkt"
         pre-racket/private/wasm-ir pre-racket/private/wat
         "../../pkgs/pre-racket-test/tests/support.rkt")

;; Reviewer only. Keep private access out of the candidate and production API.
(define opt (collection-file-path "wasm-opt.rkt" "pre-racket" "private"))
(define-runtime-path fixtures "../../pkgs/pre-racket-test/tests/wasm-opt.rkt")
(define (lookup path name)
  (dynamic-require path #f)
  (parameterize ([current-namespace (module->namespace path)]) (eval name)))
(define old (lookup opt 'optimize-self-tail-recursion))
(define cleanup (lookup opt 'optimize-locals))
(define (apply-pass m pass)
  (struct-copy wasm-module m [functions (map pass (wasm-module-functions m))]))
(define partial (lookup fixtures 'partial-result-block-ir-mod))
(define reset (lookup fixtures 'uninit-local-ir-mod))
(define shallow (struct-copy wasm-module reset [exports (take (wasm-module-exports reset) 1)]))
(define (run m)
  (or (run-wat-with-wabt (wasm-module->wat m) #:suite-label "tail experiment")
      (error 'review "WABT required")))

;; Well-typed bounded control contexts, independently of the source compiler.
(define (nested depth)
  (define (nest n)
    (define label (string->symbol (format "$case~a" n)))
    (if (zero? n) '((local.get $n) (i32.const 1) (i32.sub) (call $f))
        (case (random 4)
          [(0) `((block ,label (result i32) ,@(nest (sub1 n)) (br ,label)))]
          [(1) `((loop ,label (result i32) ,@(nest (sub1 n))))]
          [(2) `((i32.const 1) (if (result i32) (then ,@(nest (sub1 n))) (else (unreachable))))]
          [else `(,@(nest (sub1 n)) (return))])))
  (wasm-module #f '()
    (list (wasm-func '$f '(($n i32)) '(i32) '()
            `((local.get $n) (if (result i32) (then ,@(nest depth)) (else (i32.const 42)))))
          (wasm-func '$run '() '(i32) '() '((i32.const 7) (call $f))))
    (list (wasm-export "run" 'func '$run))))
(define generated
  (parameterize ([current-pseudo-random-generator (make-pseudo-random-generator)])
    (random-seed 138)
    (for/list ([i (in-range 16)]) (nested (add1 (modulo i 6))))))

(module+ test
  (define-values (wat2wasm _validate _interp)
    (require-or-find-wabt "tail experiment"))
  (when wat2wasm
    (for ([m (in-list (append (list (make-order-module values) partial shallow) generated))]
          [answer (in-list (append '("run() => i32:9, i32:4, i32:12" "probe() => i32:3, i32:42"
                                    "probe3() => i32:0") (make-list 16 "run() => i32:42")))])
      (define original (run m))
      (check-true (output-has-exact-line? original answer))
      (for ([pass (list old eliminate-self-tail)])
        (define next (apply-pass m pass))
        (unless (eq? m partial)
          (check-not-equal? next m))
        (check-equal? (run next) original)
        (check-equal? (run (apply-pass next cleanup)) original)))
    (for ([pass (list old eliminate-self-tail)])
      (check-true (output-has-exact-line? (run (apply-pass reset pass)) "probe20000() => i32:0")))))

(module+ main
  (define modules (list* (make-order-module values) partial reset generated))
  (define functions (append-map wasm-module-functions modules))
  (define (time pass n)
    (define start (current-inexact-monotonic-milliseconds))
    (for* ([_ (in-range n)] [fn (in-list functions)]) (pass fn))
    (- (current-inexact-monotonic-milliseconds) start))
  (define passes (list old eliminate-self-tail))
  (define n (let loop ([n 32]) (if (< (apply min (map (lambda (p) (time p n)) passes)) 150)
                                   (loop (* n 2)) n)))
  (define samples (make-hasheq))
  (for* ([k (in-range -5 30)] [p (in-list (if (odd? k) passes (reverse passes)))])
    (define elapsed (time p n))
    (when (>= k 0) (hash-update! samples p (lambda (xs) (cons elapsed xs)) '())))
  (for ([p passes])
    (define xs (sort (hash-ref samples p) <))
    (define bytes
      (for/sum ([m modules])
        (define-values (binary _) (assemble-wat-with-wabt (wasm-module->wat (apply-pass m p)) #:run? #f))
        (bytes-length binary)))
    (printf "~a batches=30 repeats=~a min=~a median=~a p95=~a wasm-bytes=~a\n"
            (object-name p) n (car xs) (/ (+ (list-ref xs 14) (list-ref xs 15)) 2)
            (list-ref xs 28) bytes)))
