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
         (only-in "support.rkt" require-or-find-wabt))

(define repo-root (collection-path "pre-racket"))

(define-values (wat2wasm wasm-validate wasm-interp)
  (require-or-find-wabt "named-let Path C checks"))

(define (compile-datums forms #:tier [tier 'main] #:opt? [opt? #t])
  (compile-pre-racket (map (λ (f) (datum->syntax #f f)) forms) #:tier tier #:opt? opt?))

(define (compile-datums-checked forms #:tier [tier 'main])
  (compile-pre-racket-checked (map (λ (f) (datum->syntax #f f)) forms) #:tier tier))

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

(define (check-path-a-and-c! forms expected-alist #:tier [tier 'main] #:fuel [fuel 500000])
  (define checked (compile-datums-checked forms #:tier tier))
  (define actual-a (eval-pre-racket-exports checked #:fuel fuel))
  (for ([entry (in-list expected-alist)])
    (match-define (cons fn-name want) entry)
    (check-equal? (cdr (assoc fn-name actual-a)) want
                  (format "Path A mismatch for ~a" fn-name)))
  (when (and wat2wasm wasm-validate wasm-interp)
    (for ([opt? (in-list '(#f #t))])
      (define wat (compile-datums forms #:tier tier #:opt? opt?))
      (define tmp-dir (make-temporary-file "pre-racket-nlet-~a" 'directory))
      (dynamic-wind
        void
        (λ ()
          (define wat-path (build-path tmp-dir "m.wat"))
          (define wasm-path (build-path tmp-dir "m.wasm"))
          (call-with-output-file wat-path #:exists 'replace (λ (p) (display wat p)))
          (define-values (ok1 _o1 e1) (run-process wat2wasm (list (path->string wat-path) "-o" (path->string wasm-path))))
          (check-true ok1 (format "wat2wasm failed (opt?=~a): ~a" opt? e1))
          (define-values (ok2 _o2 e2) (run-process wasm-validate (list (path->string wasm-path))))
          (check-true ok2 (format "wasm-validate failed (opt?=~a): ~a" opt? e2))
          (define-values (ok3 o3 e3) (run-process wasm-interp (list (path->string wasm-path) "--run-all-exports")))
          (check-true ok3 (format "wasm-interp failed (opt?=~a): ~a" opt? e3))
          (define table (parse-wabt-output o3))
          (for ([entry (in-list expected-alist)])
            (match-define (cons fn-name want) entry)
            (check-equal? (hash-ref table fn-name) want
                          (format "WABT mismatch (opt?=~a) for ~a" opt? fn-name))))
        (λ () (delete-directory/files tmp-dir))))))

(define (reject label rx forms #:tier [tier 'main])
  (test-case label
    (check-exn
     (λ (e) (and (exn:fail:syntax? e) (regexp-match? rx (exn-message e))))
     (λ () (compile-datums forms #:tier tier)))))

(module+ test
  ;; ------------------------------------------------------------------
  ;; Positive differential tests (Path A <-> WABT opt?=#f/#t)
  ;; ------------------------------------------------------------------
  (test-case "named let counting loop with Refine, parallel swap, nested loops, zero-iter, and internal define"
    (define prog
      '((: sum-down (→ (Refine ([n : i32]) (s32>= n 0)) i32))
        (define (sum-down n)
          (let loop : i32 ([i : (Refine ([k : i32]) (s32>= k 0)) n]
                           [acc : i32 0])
            (if (i32= i 0)
                acc
                (begin
                  (define next-i (i32- i 1))
                  (define next-acc (i32+ acc i))
                  (loop next-i next-acc)))))

        (: swap-iter (→ (Refine ([k : i32]) (s32>= k 0)) i32 i32 (Values i32 i32)))
        (define (swap-iter k a b)
          (let loop : (Values i32 i32) ([n : (Refine ([m : i32]) (s32>= m 0)) k]
                                        [x : i32 a]
                                        [y : i32 b])
            (if (i32= n 0)
                (values x y)
                (loop (i32- n 1) y x))))

        (: nested-mul (→ (Refine ([r : i32]) (s32>= r 0)) (Refine ([c : i32]) (s32>= c 0)) i32))
        (define (nested-mul rows cols)
          (let outer : i32 ([i : (Refine ([k : i32]) (s32>= k 0)) rows]
                            [total : i32 0])
            (if (i32= i 0)
                total
                (let ([row-sum
                       (let inner : i32 ([j : (Refine ([m : i32]) (s32>= m 0)) cols]
                                         [acc : i32 0])
                         (if (i32= j 0)
                             acc
                             (inner (i32- j 1) (i32+ acc 1))))])
                  (outer (i32- i 1) (i32+ total row-sum))))))

        (: run (→ (Values i32 i32 i32 i32 i32 i32 i32)))
        (define (run)
          (define-values (s1a s1b) (swap-iter 1 10 20))
          (define-values (s2a s2b) (swap-iter 2 10 20))
          (values (sum-down 0)
                  (sum-down 10)
                  s1a s1b s2a s2b
                  (nested-mul 4 5)))))
    (check-path-a-and-c! prog `(("run" . ,(eval-ok '(0 55 20 10 10 20 20))))))

  (test-case "Nat-polymorphic named let folds owned Vectorof (Box i32) right-to-left and returns empty vector"
    (define prog
      '((: sum-and-free-boxes (→ i32))
        (define (sum-and-free-boxes)
          (define v0 (ann (empty-vector) (Empty-Vectorof (Box i32) 3)))
          (define v1 (vector-push v0 0 (put (ebox) 10)))
          (define v2 (vector-push v1 1 (put (ebox) 20)))
          (define v3 (vector-push v2 2 (put (ebox) 30)))
          (define-values (empty-v total)
            (let loop #:forall ([f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))])
                      : (Values (Vectorof (Box i32) 0 (+ f e)) i32)
                      ([v : (Vectorof (Box i32) f e) v3]
                       [len : (Refine ([k : i32]) (and (s32>= k 0) (i32= k f))) 3]
                       [acc : i32 0])
              (if (i32= len 0)
                  (values v acc)
                  (begin
                    (define-values (v* bx) (vector-pop v len))
                    (define-values (eb val) (take bx))
                    (debox eb)
                    (loop v* (i32- len 1) (i32+ acc val))))))
          (drop-empty-vector empty-v)
          total)))
    (check-path-a-and-c! prog `(("sum-and-free-boxes" . ,(eval-ok '(60))))))

  (test-case "zero-iteration Nat-polymorphic named let returns owned vector immediately"
    (define prog
      '((: zero-iter-vec (→ i32))
        (define (zero-iter-vec)
          (define v0 (ann (empty-vector) (Empty-Vectorof i32 2)))
          (define-values (empty-v total)
            (let loop #:forall ([f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))])
                      : (Values (Vectorof i32 0 (+ f e)) i32)
                      ([v : (Vectorof i32 f e) v0]
                       [len : (Refine ([k : i32]) (and (s32>= k 0) (i32= k f))) 0]
                       [acc : i32 42])
              (if (i32= len 0)
                  (values v acc)
                  (begin
                    (define-values (v* x) (vector-pop v len))
                    (loop v* (i32- len 1) (i32+ acc x))))))
          (drop-empty-vector empty-v)
          total)))
    (check-path-a-and-c! prog `(("zero-iter-vec" . ,(eval-ok '(42))))))

  (test-case "read-only View (Vectorof i32 n e) traversal inside view via named let"
    (define prog
      '((: sum-view-vec (→ i32))
        (define (sum-view-vec)
          (define v0 (ann (empty-vector) (Empty-Vectorof i32 3)))
          (define v1 (vector-push v0 0 7))
          (define v2 (vector-push v1 1 8))
          (define v3 (vector-push v2 2 9))
          (define total
            (view (v3)
              (let loop : i32 ([i : (Refine ([k : i32]) (and (s32>= k 0) (s32<= k 3))) 0]
                               [acc : i32 0])
                (if (i32= i 3)
                    acc
                    (loop (i32+ i 1) (i32+ acc (vector-ref v3 i)))))))
          (define-values (v2* _c) (vector-pop v3 3))
          (define-values (v1* _b) (vector-pop v2* 2))
          (define-values (v0* _a) (vector-pop v1* 1))
          (drop-empty-vector v0*)
          total)))
    (check-path-a-and-c! prog `(("sum-view-vec" . ,(eval-ok '(24))))))

  (test-case "large iteration count (20000) runs in O(1) stack with direct Wasm loop even when opt?=#f"
    (define prog
      '((: count-20k (→ i32))
        (define (count-20k)
          (let loop : i32 ([i : (Refine ([k : i32]) (s32>= k 0)) 20000]
                           [acc : i32 0])
            (if (i32= i 0)
                acc
                (loop (i32- i 1) (i32+ acc 1)))))))
    (define wat (compile-datums prog #:opt? #f))
    (check-true (regexp-match? #rx"\\(loop[ \n\t]" wat))
    (check-false (regexp-match? #rx"\\(call " wat))
    (check-path-a-and-c! prog `(("count-20k" . ,(eval-ok '(20000)))) #:fuel 500000))

  (test-case "kernel tier supports named-let directly"
    (define prog
      '((: kloop (→ i32))
        (define (kloop)
          (named-let loop () ([i : i32 5] [acc : i32 0]) : i32
            (if (i32= i 0)
                acc
                (loop (i32- i 1) (i32+ acc i)))))))
    (check-path-a-and-c! prog `(("kloop" . ,(eval-ok '(15)))) #:tier 'kernel))

  ;; ------------------------------------------------------------------
  ;; Negative soundness tests
  ;; ------------------------------------------------------------------
  (reject "non-tail call to named-let loop is rejected"
          #rx"can only be called in tail position"
          '((: bad (→ i32))
            (define (bad)
              (let loop : i32 ([i : i32 5])
                (if (i32= i 0) 0 (i32+ 1 (loop (i32- i 1))))))))

  (reject "using named-let loop name as a value is rejected"
          #rx"cannot be used as a value"
          '((: bad (→ i32))
            (define (bad)
              (let loop : i32 ([i : i32 0]) loop))))

  (reject "calling outer named-let loop across view boundary is rejected"
          #rx"can only be called in tail position"
          '((: bad (→ i32))
            (define (bad)
              (define b (put (ebox) 1))
              (let loop : i32 ([bx : (Box i32) b] [i : i32 2])
                (if (i32= i 0)
                    (let*-values ([(eb v) (take bx)]) (debox eb) v)
                    (view (bx)
                      (loop bx (i32- i 1))))))))

  (reject "calling outer named-let loop across inner named-let boundary is rejected"
          #rx"cannot tail-call outer named-let loop"
          '((: bad (→ i32))
            (define (bad)
              (let outer : i32 ([i : i32 2])
                (if (i32= i 0)
                    0
                    (let inner : i32 ([j : i32 1])
                      (if (i32= j 0)
                          (outer (i32- i 1))
                          (inner (i32- j 1)))))))))

  (reject "implicitly capturing outer owned linear Box inside named-let is rejected"
          #rx"cannot capture outer owned linear binding"
          '((: bad (→ i32))
            (define (bad)
              (define b (put (ebox) 10))
              (define r
                (let loop : i32 ([i : i32 1])
                  (if (i32= i 0)
                      (let*-values ([(eb v) (take b)]) (debox eb) v)
                      (loop (i32- i 1)))))
              r)))

  (reject "implicitly capturing outer owned EBox inside named-let is rejected"
          #rx"cannot capture outer owned linear binding"
          '((: bad (→ i32))
            (define (bad)
              (define eb (ann (ebox) (EBox i32)))
              (let loop : i32 ([i : i32 1])
                (if (i32= i 0)
                    (begin (debox eb) 0)
                    (loop (i32- i 1)))))))

  (reject "implicitly capturing outer owned Vectorof inside named-let is rejected"
          #rx"cannot capture outer owned linear binding"
          '((: bad (→ i32))
            (define (bad)
              (define v (ann (empty-vector) (Empty-Vectorof i32 2)))
              (let loop : i32 ([i : i32 1])
                (if (i32= i 0)
                    (begin (drop-empty-vector v) 0)
                    (loop (i32- i 1)))))))

  (reject "back-edge dropping linear state binding is rejected"
          #rx"unused linear binding before loop back-edge"
          '((: bad (→ i32))
            (define (bad)
              (let loop : i32 ([eb : (EBox i32) (ann (ebox) (EBox i32))] [i : i32 2])
                (if (i32= i 0)
                    (begin (debox eb) 0)
                    (loop (ann (ebox) (EBox i32)) (i32- i 1)))))))

  (reject "back-edge double-consuming linear state binding is rejected"
          #rx"linear binding already consumed"
          '((: bad (→ i32))
            (define (bad)
              (let loop : i32 ([eb : (EBox i32) (ann (ebox) (EBox i32))] [i : i32 2])
                (if (i32= i 0)
                    (begin (debox eb) 0)
                    (begin (debox eb) (loop eb (i32- i 1))))))))

  (reject "exit omitting consumption of linear state binding is rejected"
          #rx"unused linear binding in named-let body"
          '((: bad (→ i32))
            (define (bad)
              (let loop : i32 ([eb : (EBox i32) (ann (ebox) (EBox i32))] [i : i32 2])
                (if (i32= i 0)
                    0
                    (loop eb (i32- i 1)))))))

  (reject "back-edge violating Nat conservation invariant is rejected"
          #rx"cannot unify|Nat|expected"
          '((: bad (→ i32))
            (define (bad)
              (define v0 (ann (empty-vector) (Empty-Vectorof i32 2)))
              (define v1 (vector-push v0 0 1))
              (define-values (out _n)
                (let loop #:forall ([f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))])
                          : (Values (Vectorof i32 0 (+ f e)) i32)
                          ([v : (Vectorof i32 f e) v1]
                           [len : (Refine ([k : i32]) (and (s32>= k 0) (i32= k f))) 1])
                  (if (i32= len 0)
                      (values v 0)
                      (begin
                        (define-values (v* _x) (vector-pop v len))
                        ;; Wrongly drops v* and passes a fresh size-1 empty vector!
                        (drop-empty-vector v*)
                        (loop (ann (empty-vector) (Empty-Vectorof i32 1)) 0)))))
              (drop-empty-vector out)
              0)))

  (reject "back-edge failing Refine constraint is rejected"
          #rx"refinement failed"
          '((: bad (→ i32))
            (define (bad)
              (let loop : i32 ([i : (Refine ([k : i32]) (s32>= k 0)) 5])
                (if (i32= i 0)
                    0
                    (loop (i32- i 2)))))))

  (reject "escaping View out of view via named-let return is rejected"
          #rx"view: result type cannot contain View"
          '((: bad (→ i32))
            (define (bad)
              (define b (put (ebox) 7))
              (define leaked
                (view (b)
                  (let loop : (View (Box i32)) ([i : i32 1])
                    (if (i32= i 0) b (loop (i32- i 1))))))
              (define v (box-ref leaked))
              (define-values (eb _x) (take b))
              (debox eb)
              v)))
  (test-case "Nat-polymorphic vector fold works in both state orders (length witness before or after vector)"
    (define prog
      '((: fold-len-first (→ i32))
        (define (fold-len-first)
          (define v0 (ann (empty-vector) (Empty-Vectorof i32 2)))
          (define v1 (vector-push v0 0 23))
          (define-values (out sum)
            (let spin #:forall ([f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))])
                      : (Values (Vectorof i32 0 (+ f e)) i32)
                      ([len : (Refine ([k : i32]) (and (s32>= k 0) (i32= k f))) 1]
                       [v : (Vectorof i32 f e) v1]
                       [acc : i32 0])
              (if (i32= len 0)
                  (values v acc)
                  (begin
                    (define-values (v* x) (vector-pop v len))
                    (spin (i32- len 1) v* (i32+ acc x))))))
          (drop-empty-vector out)
          sum)

        (: fold-vec-first (→ i32))
        (define (fold-vec-first)
          (define v0 (ann (empty-vector) (Empty-Vectorof i32 2)))
          (define v1 (vector-push v0 0 23))
          (define-values (out sum)
            (let spin #:forall ([f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))])
                      : (Values (Vectorof i32 0 (+ f e)) i32)
                      ([v : (Vectorof i32 f e) v1]
                       [len : (Refine ([k : i32]) (and (s32>= k 0) (i32= k f))) 1]
                       [acc : i32 0])
              (if (i32= len 0)
                  (values v acc)
                  (begin
                    (define-values (v* x) (vector-pop v len))
                    (spin v* (i32- len 1) (i32+ acc x))))))
          (drop-empty-vector out)
          sum)))
    (check-path-a-and-c! prog `(("fold-len-first" . ,(eval-ok '(23)))
                                ("fold-vec-first" . ,(eval-ok '(23))))))

  (reject "apply on a local named-let loop is rejected even with a colliding top-level function"
          #rx"cannot be called via apply"
          '((: spin (→ i32 i32))
            (define (spin i) 99)
            (: probe (→ i32))
            (define (probe)
              (let spin : i32 ([i : i32 1])
                (if (i32= i 0) 42 (apply spin (list 0)))))))

  (reject "inst-at on a local named-let loop is rejected even with a colliding polymorphic top-level function"
          #rx"cannot be explicitly instantiated with inst-at"
          '((: spin (∀ ([a : Copy]) (→ a i32)))
            (define (spin x) 99)
            (: probe (→ i32))
            (define (probe)
              (let spin : i32 ([i : i32 1])
                (if (i32= i 0) 42 ((inst-at spin 0 i32) 0))))))

  (reject "apply with inst-at on a local named-let loop is rejected even with a colliding top-level function"
          #rx"cannot be explicitly instantiated with inst-at"
          '((: spin (∀ ([a : Copy]) (→ a i32)))
            (define (spin x) 99)
            (: probe (→ i32))
            (define (probe)
              (let spin : i32 ([i : i32 1])
                (if (i32= i 0) 42 (apply (inst-at spin 0 i32) (list 0)))))))

  (test-case "deferred Nat-dependent Refine preserves let/if local evidence in length-first order"
    (define prog
      '((: fold-let-init (→ i32))
        (define (fold-let-init)
          (define v0 (ann (empty-vector) (Empty-Vectorof i32 2)))
          (define v1 (vector-push v0 0 23))
          (define-values (out sum)
            (let spin #:forall ([f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))])
                      : (Values (Vectorof i32 0 (+ f e)) i32)
                      ([len : (Refine ([k : i32]) (and (s32>= k 0) (i32= k f))) (let ([one 1]) one)]
                       [v : (Vectorof i32 f e) v1]
                       [acc : i32 0])
              (if (i32= len 0)
                  (values v acc)
                  (begin
                    (define-values (v* x) (vector-pop v len))
                    (spin (i32- len 1) v* (i32+ acc x))))))
          (drop-empty-vector out)
          sum)

        (: fold-if-init (→ i32))
        (define (fold-if-init)
          (define v0 (ann (empty-vector) (Empty-Vectorof i32 2)))
          (define v1 (vector-push v0 0 23))
          (define-values (out sum)
            (let spin #:forall ([f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))])
                      : (Values (Vectorof i32 0 (+ f e)) i32)
                      ([len : (Refine ([k : i32]) (and (s32>= k 0) (i32= k f))) (if #t 1 1)]
                       [v : (Vectorof i32 f e) v1]
                       [acc : i32 0])
              (if (i32= len 0)
                  (values v acc)
                  (begin
                    (define-values (v* x) (vector-pop v len))
                    (spin (i32- len 1) v* (i32+ acc x))))))
          (drop-empty-vector out)
          sum)

        (: fold-if-back-edge (→ i32))
        (define (fold-if-back-edge)
          (define v0 (ann (empty-vector) (Empty-Vectorof i32 2)))
          (define v1 (vector-push v0 0 23))
          (define-values (out sum)
            (let spin #:forall ([f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))])
                      : (Values (Vectorof i32 0 (+ f e)) i32)
                      ([len : (Refine ([k : i32]) (and (s32>= k 0) (i32= k f))) 1]
                       [v : (Vectorof i32 f e) v1]
                       [acc : i32 0])
              (if (i32= len 0)
                  (values v acc)
                  (begin
                    (define-values (v* x) (vector-pop v len))
                    (spin (if (i32= len 1) 0 (i32- len 1)) v* (i32+ acc x))))))
          (drop-empty-vector out)
          sum)))
    (check-path-a-and-c! prog `(("fold-let-init" . ,(eval-ok '(23)))
                                ("fold-if-init" . ,(eval-ok '(23)))
                                ("fold-if-back-edge" . ,(eval-ok '(23))))))

  (reject "length-first fold still rejects genuinely wrong initial length"
          #rx"refinement failed"
          '((: bad (→ i32))
            (define (bad)
              (define v0 (ann (empty-vector) (Empty-Vectorof i32 2)))
              (define v1 (vector-push v0 0 23))
              (define-values (out sum)
                (let spin #:forall ([f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))])
                          : (Values (Vectorof i32 0 (+ f e)) i32)
                          ([len : (Refine ([k : i32]) (and (s32>= k 0) (i32= k f))) 0]
                           [v : (Vectorof i32 f e) v1]
                           [acc : i32 0])
                  (if (i32= len 0)
                      (values v acc)
                      (begin
                        (define-values (v* x) (vector-pop v len))
                        (spin (i32- len 1) v* (i32+ acc x))))))
              (drop-empty-vector out)
              sum)))

  (reject "length-first fold still rejects unchanged back-edge length"
          #rx"refinement failed"
          '((: bad (→ i32))
            (define (bad)
              (define v0 (ann (empty-vector) (Empty-Vectorof i32 2)))
              (define v1 (vector-push v0 0 23))
              (define-values (out sum)
                (let spin #:forall ([f : (Refine ([i : i32]) (s32>= i 0))] [e : (Refine ([i : i32]) (s32>= i 0))])
                          : (Values (Vectorof i32 0 (+ f e)) i32)
                          ([len : (Refine ([k : i32]) (and (s32>= k 0) (i32= k f))) 1]
                           [v : (Vectorof i32 f e) v1]
                           [acc : i32 0])
                  (if (i32= len 0)
                      (values v acc)
                      (begin
                        (define-values (v* x) (vector-pop v len))
                        (spin len v* (i32+ acc x))))))
              (drop-empty-vector out)
              sum)))

  (reject "entry live-prefix call refinement failure is not masked by a later Dead initializer"
          #rx"refinement failed"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: witness (∀ ([n : (Refine ([i : i32]) (s32>= i 0))])
                         (→ (Refine ([k : i32]) (and (s32>= k 0) (i32= k n)))
                            (View (Vectorof i32 n 0)) i32)))
            (define (witness len v) len)
            (: probe (→ i32))
            (define (probe)
              (define v (vector-push (ann (empty-vector) (Empty-Vectorof i32 1)) 0 23))
              (view (v)
                (let spin : i32
                          ([x : i32 (witness 0 v)]
                           [y : i32 (absurd (stop))])
                  x)))))

  (reject "back-edge live-prefix call refinement failure is not masked by a later Dead argument"
          #rx"refinement failed"
          '((: stop (→ 0))
            (define (stop) (stop))
            (: witness (∀ ([n : (Refine ([i : i32]) (s32>= i 0))])
                         (→ (Refine ([k : i32]) (and (s32>= k 0) (i32= k n)))
                            (View (Vectorof i32 n 0)) i32)))
            (define (witness len v) len)
            (: probe (→ i32))
            (define (probe)
              (define v (vector-push (ann (empty-vector) (Empty-Vectorof i32 1)) 0 23))
              (view (v)
                (let spin : i32
                          ([x : i32 0]
                           [y : i32 1])
                  (spin (witness 0 v) (absurd (stop))))))))
)
