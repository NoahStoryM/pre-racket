#lang racket/base

(require racket/file racket/port racket/system
         rackunit
         pre-racket pre-racket/eval
         "support.rkt")

(define equivalent '(and (or (not input) out) (or input (not out))))
(define (route-program [plain? #f])
  `((define-type Flag Boolean)
    (: gate ,(if plain?
                 '(→ Boolean Boolean)
                 '(→ (Refine ([p : Flag]) p) (Refine ([r : Flag]) r))))
    (define (gate p) p)
    (: route ,(if plain?
                  '(→ Boolean (Values Boolean i32))
                  '(Π ([input : Boolean])
                     (Refine ([out : Boolean] [n : i32])
                       (and (or (not input) (and out (i32= n 1)))
                            (or input (and (not out) (i32= n 9))))))))
    (define (route b) (if b (values (gate b) 1) (values b 9)))
    (: relay ,(if plain?
                  '(→ Boolean (Values Boolean i32))
                  `(Π ([input : Boolean]) (Refine ([out : Boolean] [n : i32]) ,equivalent))))
    (define (relay b) (route b))
    (: false-result (→ (Values i32 i32)))
    (define (false-result)
      (let-values ([(b n) (relay #f)]) (values (if b 111 222) n)))
    (: true-result (→ (Values i32 i32)))
    (define (true-result)
      (let-values ([(b n) (relay #t)]) (values (if b 111 222) n)))
    (provide false-result true-result)))

(define (forms datums)
  (map (lambda (d) (datum->syntax #f d)) datums))

(define (checked datums)
  (compile-pre-racket-checked (forms datums) #:tier 'base))

(define (wat datums opt?)
  (compile-pre-racket (forms datums) #:tier 'base #:opt? opt?))

(define (reject rx datums)
  (check-exn (lambda (e) (and (exn:fail:syntax? e) (regexp-match? rx (exn-message e))))
             (lambda () (checked datums))))

(module+ test
  (test-case "Sorted direct clauses and a Boolean/word tail channel erase to the bare signature"
    (define example (route-program))
    (define program (checked example))
    (check-equal? (eval-pre-racket-export program 'false-result) (eval-ok '(222 9)))
    (check-equal? (eval-pre-racket-export program 'true-result) (eval-ok '(111 1)))
    (for ([opt? (in-list '(#f #t))])
      (define actual (wat example opt?))
      (define baseline (wat (route-program #t) opt?))
      (check-equal? actual baseline)
      (define-values (as output) (assemble-wat-with-wabt actual #:suite-label "bounded Boolean"))
      (define-values (bs _output)
        (assemble-wat-with-wabt baseline #:run? #f #:suite-label "bare Boolean"))
      (when as
        (check-equal? as bs)
        (check-true (output-has-exact-line? output "false-result() => i32:222, i32:9"))
        (check-true (output-has-exact-line? output "true-result() => i32:111, i32:1")))))

  (test-case "False, opaque Boolean and nonobservable values are distinct; proof syntax is pure"
    (reject #rx"f return.*refinement failed [(]refuted[)]"
            '((: f (→ (Refine ([b : Boolean]) b))) (define (f) #f)))
    (reject #rx"f return.*refinement failed [(]unknown[)]"
            '((: opaque (→ Boolean)) (define (opaque) #t)
              (: f (→ (Refine ([b : Boolean]) b))) (define (f) (opaque))))
    (reject #rx"unbound or non-Boolean observation owner"
            '((: f (→ (Refine ([owner : (Box i32)] [b : Boolean]) (not owner))))
              (define (f) (values (put (ebox) 1) #f))))
    (reject #rx"unbound or non-i32 observation b"
            '((: f (→ (Refine ([b : Boolean]) (i32= b 0)))) (define (f) #f)))
    (reject #rx"unbound or non-Boolean observation n"
            '((: f (→ (Refine ([n : i32]) n))) (define (f) 0)))
    (reject #rx"unsupported Phase 1 machine predicate"
            '((: helper (→ Boolean Boolean)) (define (helper p) p)
              (: f (→ (Refine ([b : Boolean]) (or #t (helper b))))) (define (f) #t)))
    (reject #rx"Boolean Refine is currently limited to direct signatures"
            '((define-type Yes (Refine ([flag : Boolean]) flag))))
    (reject #rx"Boolean Refine is currently limited to direct signatures"
            '((: f (→ Boolean))
              (define (f) (ann #t (Refine ([flag : Boolean]) flag))))))

  (test-case "Boolean argument and variable snapshots obey left-to-right SSA versions"
    (define (probe initial updated)
      `((: first (Π ([b : (Refine ([p : Boolean]) p)] [later : Boolean])
                    (Refine ([result : Boolean]) result)))
        (define (first b later) b)
        (: run (→ (Values i32 i32)))
        (define (run)
          (: x Boolean)
          (define x ,initial)
          (define saved (first x (begin (set! x ,updated) x)))
          (values (if saved 1 0) (if x 1 0)))))
    (define good (probe #t #f))
    (check-equal? (eval-pre-racket-export (checked good) 'run) (eval-ok '(1 0)))
    (define out (run-wat-with-wabt (wat good #t) #:suite-label "Boolean snapshots"))
    (when out (check-true (output-has-exact-line? out "run() => i32:1, i32:0")))
    (reject #rx"first input.*#f.*refinement failed" (probe #f #t))
    (reject #rx"bad return.*refinement failed"
            `((: bad (Π ([input : Boolean]) (Refine ([out : Boolean]) ,equivalent)))
              (define (bad x) (begin (set! x #f) x))))
    (define shadowed
      '((: choose (Π ([input : Boolean] [p : (Refine ([input : Boolean]) input)])
                     (Refine ([result : Boolean]) (not result))))
        (define (choose x p) x)
        (: run (→ i32))
        (define (run) (if (choose #f #t) 1 0))))
    ;; The input Refinement's local input is the second value. It does not
    ;; change the initial binding named input, nor prove that it is false.
    (reject #rx"choose return.*refinement failed" shadowed)
    (define valid-shadow
      '((: choose (Π ([input : Boolean] [p : (Refine ([input : Boolean]) input)])
                     (Refine ([result : Boolean]) result)))
        (define (choose x p) p)
        (: run (→ i32))
        (define (run) (if (choose #f #t) 1 0))))
    (check-equal? (eval-pre-racket-export (checked valid-shadow) 'run) (eval-ok '(1))))

  (test-case "Result and reassignment joins account for both paths; logical contradiction is not Dead"
    (define (cfg false-value)
      `((: choose (Π ([input : Boolean]) (Refine ([out : Boolean]) ,equivalent)))
        (define (choose b)
          (: holder Boolean)
          (define holder #f)
          (if b (set! holder #t) (set! holder ,false-value))
          (let-values ([(flag n) (if b (values holder 1) (values holder 2))])
            flag))
        (: run (→ (Values i32 i32)))
        (define (run) (values (if (choose #t) 1 0) (if (choose #f) 1 0)))))
    (check-equal? (eval-pre-racket-export (checked (cfg #f)) 'run) (eval-ok '(1 0)))
    (reject #rx"choose return.*refinement failed" (cfg #t))
    (reject #rx"consume different linear bindings"
            '((: keep (Π ([x : (Refine ([b : Boolean]) b)] [box : (Box i32)])
                       (Refine ([owner : (Box i32)] [p : Boolean]) p)))
              (define (keep x box) (if x (values box #t) (values (put (ebox) 1) #f))))))

  (test-case "Legacy word result guarantees can be forwarded at their own direct tail positions"
    (define legacy
      '((define-type One (Refine ([k : i32]) (i32= k 1)))
        (define-type Two (Refine ([k : i32]) (i32= k 2)))
        (: legacy (→ (Values One Boolean Two)))
        (define (legacy) (values 1 #f 2))))
    (define (onto condition)
      `((: onto (→ (Refine ([a : i32] [b : Boolean] [c : i32]) ,condition)))
        (define (onto) (legacy))))
    (define initial (append legacy (onto '(and (i32= a 1) (i32= c 2)))))
    (define witnesses
      (append initial
              '((: back (→ (Values One Boolean Two)))
                (define (back) (onto))
                (: run (→ (Values i32 i32 i32)))
                (define (run)
                  (let-values ([(a flag c) (back)])
                    (values a (if flag 10 20) c))))))
    (check-equal? (eval-pre-racket-export (checked witnesses) 'run) (eval-ok '(1 20 2)))
    (reject #rx"onto return.*refinement failed"
            (append legacy (onto '(i32= a 2))))
    (reject #rx"wrong return.*refinement failed"
            (append initial
                    '((: wrong (→ (Values Two Boolean One)))
                      (define (wrong) (onto))))))

  (test-case "A mixed tail returns the same owner and may forward known false"
    (define suffix
      '((: make-owner (→ (Refine ([b : (Box i32)] [p : Boolean]) (not p))))
        (define (make-owner) (values (put (ebox) 8) #f))
        (: tail (→ (Refine ([b : (Box i32)] [p : Boolean]) (not p))))
        (define (tail) (make-owner))
        (: via-bind (→ (Refine ([b : (Box i32)] [p : Boolean]) (not p))))
        (define (via-bind)
          (let-values ([(owner flag) (tail)]) (values owner flag)))
        (: run (→ (Values i32 i32)))
        (define (run)
          (let-values ([(owner flag) (via-bind)])
            (let-values ([(shell n) (take owner)])
              (begin (debox shell) (values n (if flag 7 9))))))))
    (check-equal? (eval-pre-racket-export (checked suffix) 'run) (eval-ok '(8 9)))
    (define out (run-wat-with-wabt (wat suffix #t) #:suite-label "Boolean/resource tail"))
    (when out (check-true (output-has-exact-line? out "run() => i32:8, i32:9"))))

  (test-case "Installed public Base entry has identical Boolean code generation"
    (define file (make-temporary-file "bounded-Boolean-~a.rkt"))
    (dynamic-wind
      void
      (lambda ()
        (call-with-output-file file
          (lambda (out)
            (displayln "#lang pre-racket/base" out)
            (for ([d (in-list (route-program))]) (write d out) (newline out)))
          #:exists 'truncate)
        (define text (open-output-string))
        (parameterize ([current-output-port text])
          (check-true (system* (find-system-path 'exec-file) file)))
        (check-equal? (get-output-string text) (wat (route-program) #t)))
      (lambda () (delete-file file)))))
