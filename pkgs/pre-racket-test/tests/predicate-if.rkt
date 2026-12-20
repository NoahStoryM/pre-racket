#lang racket/base
(require rackunit pre-racket pre-racket/eval "support.rkt")
(define (forms ds) (map (lambda (d) (datum->syntax #f d)) ds))
(define (checked ds) (compile-pre-racket-checked (forms ds) #:tier 'base))
(define (wat ds opt?) (compile-pre-racket (forms ds) #:tier 'base #:opt? opt?))
(define (reject rx ds)
  (check-exn (lambda (e) (and (exn:fail:syntax? e) (regexp-match? rx (exn-message e))))
             (lambda () (checked ds))))

(define result-type
  '(Π ([flag : Boolean])
      (Refine ([out : Boolean] [code : i32])
        (and (boolean=? out flag)
             (i32= code (if flag 1 9))))))

(define (flag-program [plain? #f] [no 9])
  `((: flag-and-code ,(if plain? '(→ Boolean (Values Boolean i32)) result-type))
    (define (flag-and-code flag) (if flag (values flag 1) (values flag ,no)))
    (: true-code (→ (Values i32 i32)))
    (define (true-code)
      (let-values ([(b n) (flag-and-code #t)]) (values (if b 1 0) n)))
    (: false-code (→ (Values i32 i32)))
    (define (false-code)
      (let-values ([(b n) (flag-and-code #f)]) (values (if b 1 0) n)))
    (provide true-code false-code)))

(module+ test
  (test-case "requested dependent flag-and-code checks and erases"
    (define fs (flag-program))
    (define ast (checked fs))
    (check-equal? (eval-pre-racket-export ast 'true-code) (eval-ok '(1 1)))
    (check-equal? (eval-pre-racket-export ast 'false-code) (eval-ok '(0 9)))
    (for ([opt? (in-list '(#f #t))])
      (define out (wat fs opt?))
      (define plain (wat (flag-program #t) opt?))
      (check-equal? out plain)
      (define-values (wasm lines) (assemble-wat-with-wabt out #:suite-label "conditional proof"))
      (define-values (baseline _) (assemble-wat-with-wabt plain #:run? #f #:suite-label "erased proof"))
      (when wasm
        (check-equal? wasm baseline)
        (check-true (output-has-exact-line? lines "true-code() => i32:1, i32:1"))
        (check-true (output-has-exact-line? lines "false-code() => i32:0, i32:9"))))
    (reject #rx"flag-and-code return.*refinement failed" (flag-program #f 8)))

  (test-case "Boolean equality at runtime is typed and agrees on all four pairs"
    (define fs
      '((: same (Π ([a : Boolean] [b : Boolean])
                    (Refine ([out : Boolean]) (boolean=? out (boolean=? a b)))))
        (define (same a b) (boolean=? a b))
        (: run (→ (Values i32 i32 i32 i32)))
        (define (run) (values (if (same #f #f) 1 0) (if (same #f #t) 1 0)
                              (if (same #t #f) 1 0) (if (same #t #t) 1 0)))
        (provide run)))
    (check-equal? (eval-pre-racket-export (checked fs) 'run) (eval-ok '(1 0 0 1)))
    (define lines (run-wat-with-wabt (wat fs #f) #:suite-label "boolean equality"))
    (when lines (check-true (output-has-exact-line? lines "run() => i32:1, i32:0, i32:0, i32:1")))
    (reject #rx"Boolean" '((: nope (→ Boolean)) (define (nope) (boolean=? #f 0)))))

  (test-case "local refinement composes Boolean/word if and validates mixed captures"
    (define fs
      '((define-type One (Refine ([word : i32]) (i32= word (if (boolean=? #t #t) 1 8))))
        (: run (→ i32))
        (define (run)
          (: b Boolean)
          (define b #t)
          (: n i32)
          (define n 1)
          (if (ann #t (Refine ([ok : Boolean])
                       (if (i32= n (if b 1 2)) (boolean=? ok b) (not ok))))
              (ann 1 (Refine ([word : One]) (i32= word (if b n 2))))
              0))))
    (check-equal? (eval-pre-racket-export (checked fs) 'run) (eval-ok '(1)))
    (reject #rx"must have type Boolean"
            '((: run (→ i32))
              (define (run)
                (: n i32)
                (define n 0)
                (ann 1 (Refine ([word : i32]) (i32= word (if n 1 2))))))))

  (test-case "an ordinary i32 refinement alone activates Boolean snapshot evidence"
    (define (program plain? wrong?)
      `((: choose (→ Boolean i32))
        (define (choose flag)
          (if flag
              ,(if plain? 1 '(ann 1 (Refine ([x : i32]) (i32= x (if flag 1 0)))))
              ,(cond [plain? 0]
                     [wrong? '(ann 1 (Refine ([x : i32]) (i32= x (if flag 1 0))))]
                     [else '(ann 0 (Refine ([x : i32]) (i32= x (if flag 1 0))))])))
        (: run (→ (Values i32 i32)))
        (define (run) (values (choose #t) (choose #f)))
        (provide run)))
    (define fs (program #f #f))
    (check-equal? (eval-pre-racket-export (checked fs) 'run) (eval-ok '(1 0)))
    (for ([opt? (in-list '(#t #f))])
      (check-equal? (wat fs opt?) (wat (program #t #f) opt?)))
    (reject #rx"ann: refinement failed" (program #f #t))
    (reject #rx"inconsistent sorts"
            '((: pick (→ Boolean i32))
              (define (pick flag)
                (ann 0 (Refine ([x : i32])
                         (if flag (i32= x 0) (i32= x flag))))))))

  (test-case "conditional signed/unsigned views and an active unsupported arithmetic path"
    (define (test-guard compare)
      `((: sign (Π ([flag : Boolean])
                    (Refine ([r : i32])
                      (if flag (,compare r 0) (i32= r 0)))))
        (define (sign flag) (if flag -1 0))
        (: run (→ (Values i32 i32)))
        (define (run) (values (sign #t) (sign #f)))))
    (check-equal? (eval-pre-racket-export (checked (test-guard 'u32>)) 'run) (eval-ok '(-1 0)))
    (reject #rx"sign return.*refinement failed" (test-guard 's32>))
    (reject #rx"word return.*refinement failed"
            '((: word (Π ([x : i32] [flag : Boolean])
                        (Refine ([r : i32]) (i32= r (if flag (i32+ x 1) 0)))))
              (define (word x flag) (if flag 0 0)))))

  (test-case "both branches and guard checked before simplification even when inaccessible"
    (define (src p)
      `((: f (→ (Refine ([x : i32]) ,p))) (define (f) 1)))
    (reject #rx"non-Boolean observation x" (src '(i32= x (if x 1 2))))
    (reject #rx"expected an i32" (src '(i32= x (if #t 1 #f))))
    (reject #rx"non-i32 observation missing" (src '(i32= x (if #t 1 missing))))
    (reject #rx"unsupported Phase 1 machine predicate" (src '(if #t (i32= x 1) (helper x))))
    (reject #rx"expected an i32" (src '(i32= x (if #t 1 (helper x)))))
    (reject #rx"unsupported Phase 1 machine predicate" (src '(boolean=? #t 1))))

  (test-case "open arithmetic stays range-checked and closed i32 wraps"
    (define fs
      '((: probe
          (Π ([n : i32])
             (Refine ([r : i32])
                (i32= r (if (s32< n #x7fffffff) (i32+ n 1) (i32+ #x7fffffff 1))))))
        (define (probe n) (if (s32< n #x7fffffff) (i32+ n 1) (i32+ #x7fffffff 1)))
        (: run (→ (Values i32 i32)))
        (define (run) (values (probe 3) (probe #x7fffffff)))))
    (check-equal? (eval-pre-racket-export (checked fs) 'run) (eval-ok '(4 -2147483648))))

  (test-case "a wide guarded term may be unknown, never an accidental proof"
    (define names (for/list ([i (in-range 8)]) (string->symbol (format "b~a" i))))
    (define term
      (foldl (lambda (n acc) `(i32+ (if ,n 1 2) ,acc)) 0 names))
    (reject #rx"refinement failed"
            `((: f (Π ,(map (lambda (n) `(,n : Boolean)) names)
                        (Refine ([r : i32]) (i32= r ,term))))
              (define (f ,@names) 0)))))
