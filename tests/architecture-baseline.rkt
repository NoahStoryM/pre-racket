#lang racket/base

(require rackunit file/sha1
         "../main.rkt" "../private/eval.rkt" "support.rkt")

;; Record code generation separately from the semantic assertions. A change to
;; optimization policy should not require preserving a historical WAT digest.
(define program
  '((define-type S (⊕ i32 i32))
    (: roundtrip (-> (Box S) (Box S)))
    (define (roundtrip b)
      (let-values ([(d x) (take b)])
        (match x
          [(variant 0 a) (put d (variant 0 a))]
          [(variant 1 a) (put d (variant 1 a))])))
    (: run (-> i32))
    (define (run)
      (define b (roundtrip (put (ann (ebox) (EBox S)) (variant 0 42))))
      (define-values (e x) (take b))
      (debox e)
      (match x [(variant 0 a) a] [(variant 1 a) a]))))

(define (matrix report)
  (for ([explicit? '(#f #t)])
    (define forms
      (for/list ([d (in-list (if explicit? (cons '(provide run) program) program))])
        (datum->syntax #f d)))
    (define a (eval-pre-racket-exports (compile-pre-racket-checked forms)))
    (check-equal? a (list (cons "run" (eval-ok '(42)))))
    (for ([opt? '(#f #t)])
      (define wat (compile-pre-racket forms #:opt? opt?))
      (define c (run-wat-with-wabt wat #:suite-label "architecture matrix"))
      (when c (check-true (output-has-exact-line? c "run() => i32:42")))
      (report explicit? opt? wat a c))))

(module+ test
  (test-case "single file: provide x optimize, reference and Wasm" (matrix void)))

(module+ main
  (matrix (lambda (explicit? opt? wat a c)
            (printf "provide=~a opt=~a bytes=~a sha1=~a A=~s C=~s\n"
                    explicit? opt? (bytes-length (string->bytes/utf-8 wat))
                    (sha1 (open-input-string wat)) a c))))
