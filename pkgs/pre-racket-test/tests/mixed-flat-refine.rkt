#lang racket/base

(require racket/file racket/list racket/port racket/system
         rackunit
         pre-racket pre-racket/eval
         "support.rkt")

(define (output-contract condition status-first?)
  (define owner '(owner : (Box i32)))
  (define status '(status : i32))
  `(Refine ,(if status-first? (list status owner) (list owner status)) ,condition))

(define relation
  '(and (or (s32>= next 0) (i32= status 1))
        (or (s32< next 0) (i32= status 0))))

(define (replace-forms [status-first? #f]
                       #:erase? [erase? #f]
                       #:failure [failure 'normal]
                       #:success [success 'normal]
                       #:condition [condition relation])
  (define (result owner status)
    (if status-first? `(values ,status ,owner) `(values ,owner ,status)))
  (define channel
    (if status-first? '(Values i32 (Box i32)) '(Values (Box i32) i32)))
  `((: try-replace
       ,(if erase?
            `(→ (Box i32) i32 ,channel)
            `(Π ([box : (Box i32)] [next : i32])
                ,(output-contract condition status-first?))))
    (define (try-replace b next)
      (if (s32< next 0)
          ,(case failure
             [(missing-owner) '(let-values ([(shell _old) (take b)])
                                (begin (debox shell) (values 1)))]
             [(unconsumed-owner) '(values 1)]
             [(wrong-status) (result 'b 0)]
             [else (result 'b 1)])
          (let-values ([(shell _old) (take b)])
            ,(case success
               [(reuse-owner) `(begin (debox shell) ,(result 'b 0))]
               [else (result '(put shell next) 0)]))))))

(define (exercise-forms status-first? #:erase? [erase? #f])
  (append
   (replace-forms status-first? #:erase? erase?)
   `((: exercise
        ,(if erase?
             '(→ i32 (Values i32 i32))
             `(Π ([next : i32]) (Refine ([status : i32] [payload : i32]) ,relation))))
     (define (exercise next)
       (define-values ,(if status-first? '(status owner) '(owner status))
         (try-replace (put (ebox) 7) next))
       (define payload (view (owner) (box-ref owner)))
       (let-values ([(shell _old) (take owner)])
         (begin (debox shell) (values status payload))))
     (: negative (→ (Values i32 i32)))
     (define (negative) (exercise -1))
     (: positive (→ (Values i32 i32)))
     (define (positive) (exercise 42))
     (: order (→ (Values i32 i32 i32)))
     (define (order)
       (: count i32)
       (define count 0)
       (define-values ,(if status-first? '(status owner) '(owner status))
         (try-replace (begin (set! count (i32+ count 1)) (put (ebox) 7))
                      (begin (set! count (i32+ count 1)) count)))
       (let-values ([(shell value) (take owner)])
         (begin (debox shell) (values status value count))))
     (provide negative positive order))))

(define (forms datum)
  (map (lambda (x) (datum->syntax #f x)) datum))

(define (checked datum)
  (compile-pre-racket-checked (forms datum) #:tier 'base))

(define (wat datum opt?)
  (compile-pre-racket (forms datum) #:tier 'base #:opt? opt?))

(define (reject rx datum)
  (check-exn (lambda (e) (and (exn:fail:syntax? e) (regexp-match? rx (exn-message e))))
             (lambda () (checked datum))))

(module+ test
  (test-case "Box status contracts preserve both logical orderings and erase to ordinary ABI"
    (for ([first? (in-list '(#f #t))])
      (define example (exercise-forms first?))
      (define check (checked example))
      (check-equal? (eval-pre-racket-export check 'negative) (eval-ok '(1 7)))
      (check-equal? (eval-pre-racket-export check 'positive) (eval-ok '(0 42)))
      (check-equal? (eval-pre-racket-export check 'order) (eval-ok '(0 2 2)))
      (for ([opt? (in-list '(#f #t))])
        (define actual (wat example opt?))
        (define ordinary (wat (exercise-forms first? #:erase? #t) opt?))
        (check-equal? actual ordinary)
        (define-values (a output) (assemble-wat-with-wabt actual #:suite-label "mixed flat"))
        (define-values (b _output)
          (assemble-wat-with-wabt ordinary #:run? #f #:suite-label "ordinary flat"))
        (when a
          (check-equal? a b)
          (check-true (output-has-exact-line? output "negative() => i32:1, i32:7"))
          (check-true (output-has-exact-line? output "positive() => i32:0, i32:42"))
          (check-true (output-has-exact-line? output "order() => i32:0, i32:2, i32:2"))))))

  (test-case "Result owners are nonobservable and resource obligations remain independent"
    (reject #rx"(expected 2 value|arity|result channel|branch result)" (replace-forms #:failure 'missing-owner))
    (reject #rx"consume different linear bindings" (replace-forms #:failure 'unconsumed-owner))
    (reject #rx"linear binding already consumed: b" (replace-forms #:success 'reuse-owner))
    (reject #rx"try-replace return.*refinement failed" (replace-forms #:failure 'wrong-status))
    (reject #rx"unbound or non-i32 observation owner"
            (replace-forms #:condition '(i32= owner status)))
    (reject #rx"unbound or non-i32 observation box"
            (replace-forms #:condition '(i32= box status)))
    (reject #rx"expected an i32 literal, snapshot"
            (replace-forms #:condition '(i32= (box-ref owner) status)))
    (reject #rx"unbound or non-i32 observation borrowed"
            '((: bad (→ (View (Box i32))
                         (Refine ([borrowed : (View (Box i32))] [n : i32]) (i32= borrowed n))))
              (define (bad v) (values v 0))))
    (reject #rx"unbound Index variable"
            '((: bad (→ (Refine ([status : i32] [s : (Vectorof i32 status 0)])
                                  (i32= status 0))))
              (define (bad) (values 0 0))))
    (reject #rx"linear binding already consumed: b"
            '((: duplicate (Π ([box : (Box i32)])
                              (Refine ([x : (Box i32)] [y : (Box i32)] [n : i32]) (i32= n 0))))
              (define (duplicate b) (values b b 0))))
    (reject #rx"single-result Refine requires an i32 observation"
            '((: single (Π ([box : (Box i32)]) (Refine ([result : (Box i32)]) #t)))
              (define (single b) b))))

  (test-case "Non-observable fields do not shift later logical results or coerce Boolean"
    (define (fixture flag condition [count 9])
      `((struct Two ([lo : i32] [hi : i32]))
        (: mix (→ (Refine ([first : i32] [pair : Two] [flag : Boolean] [n : i32])
                          ,condition)))
        (define (mix) (values 9 (Two 2 3) ,flag ,count))
        (: run (→ (Values i32 i32)))
        (define (run)
          (let-values ([(first pair flag n) (mix)])
            (values (if flag 111 222) (i32+ first n))))))
    (define condition '(i32= n first))
    (define example (fixture #f condition))
    (check-equal? (eval-pre-racket-export (checked example) 'run)
                  (eval-ok '(222 18)))
    (define out (run-wat-with-wabt (wat example #t) #:suite-label "mixed Boolean payload"))
    (when out (check-true (output-has-exact-line? out "run() => i32:222, i32:18")))
    (reject #rx"mix return.*refinement failed" (fixture #f condition 12))
    (reject #rx"mix return.*expected Boolean.*got i32" (fixture 0 condition))
    (reject #rx"unbound or non-i32 observation flag"
            (fixture #f '(i32= flag n))))

  (test-case "Mixed-result joins keep only scalar facts supported by every predecessor"
    (define (for-branch n)
      `((: joined (Π ([test : Boolean])
                     (Refine ([owner : (Box i32)] [status : i32]) (i32= status 0))))
        (define (joined test)
          (let-values ([(owner status)
                        (if test (values (put (ebox) 19) 0) (values (put (ebox) 42) ,n))])
            (values owner status)))
        (: run (→ (Values i32 i32)))
        (define (run)
          (let-values ([(owner status) (joined #f)])
            (let-values ([(shell payload) (take owner)])
              (begin (debox shell) (values status payload)))))))
    (check-equal? (eval-pre-racket-export (checked (for-branch 0)) 'run)
                  (eval-ok '(0 42)))
    (reject #rx"joined return.*refinement failed" (for-branch 1)))

  (test-case "Installed #lang pre-racket/base uses the mixed-flat public entry point"
    (define probe (make-temporary-file "mixed-flat-~a.rkt"))
    (dynamic-wind
      void
      (lambda ()
        (define example (exercise-forms #f))
        (call-with-output-file probe
          (lambda (out)
            (displayln "#lang pre-racket/base" out)
            (for ([f (in-list example)]) (write f out) (newline out)))
          #:exists 'truncate)
        (define out (open-output-string))
        (parameterize ([current-output-port out])
          (check-true (system* (find-system-path 'exec-file) probe)))
        (check-equal? (get-output-string out) (wat example #t)))
      (lambda () (delete-file probe)))))
