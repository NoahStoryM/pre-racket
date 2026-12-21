#lang racket/base
(require rackunit pre-racket pre-racket/eval
         (only-in pre-racket/private/ast parse-module) "support.rkt")
(define (forms datum) (map (lambda (d) (datum->syntax #f d)) datum))
(define (checked datum) (compile-pre-racket-checked (forms datum) #:tier 'base))
(define (wat datum opt?) (compile-pre-racket (forms datum) #:tier 'base #:opt? opt?))
(define (reject rx datum)
  (check-exn (lambda (e) (and (exn:fail:syntax? e) (regexp-match? rx (exn-message e))))
             (lambda () (checked datum))))
(define direct '(Π ([count : Index] [v : (View (Vectorof i32 count 0))]) i32))
(define explicit
  '(∀ ([k : Index])
     (Π ([n : (Refine ([x : Index]) (and (i32= x k) (u32>= x 0)))]
         [v : (View (Vectorof i32 k 0))]) i32)))
(define (program [proto direct] [initial 2] [arg 'n] [v-arg 'v]
                 #:body [body '(for/fold ([a 0]) #:length n ([x v]) (i32+ a x))]
                 #:callee [callee 'sum-sized])
  `((define-type Index (Refine ([x : i32]) (s32>= x 0)))
    (provide run)
    (: sum-sized ,proto)
    (define (sum-sized n v) ,body)
    (: run (→ i32))
    (define (run)
      (define v : (Empty-Vectorof i32 2) (empty-vector))
      (vector-push! v 0 10)
      (vector-push! v 1 20)
      (define n ,initial)
      (define s (view (v) (,callee ,arg ,v-arg)))
      (define-values (e _) (for/foldr ([a 0]) ([x v]) a))
      (drop-empty-vector! e)
      s)))
(define (result p n)
  (check-equal? (eval-pre-racket-exports (checked p))
                (list (cons "run" (eval-ok (list n))))))
(module+ test
  (test-case "Dependent count infers an erased shape, with no codegen difference"
    (result (program) 30)
    (for ([opt? '(#f #t)])
      (define w (wat (program) opt?))
      (check-equal? w (wat (program explicit) opt?))
      (define out (run-wat-with-wabt w #:suite-label "runtime Index"))
      (when out (check-true (output-has-exact-line? out "run() => i32:30")))))
  (test-case "Only a bounded input and a statically established count equality are accepted"
    (reject #rx"refinement" (program direct 3))
    (reject #rx"refinement" (program direct -1))
    (reject #rx"refinement" (program direct '(i32+ 2147483647 1)))
    (reject #rx"earlier Index parameter" (program '(Π ([n : i32] [v : (View (Vectorof i32 n 0))]) i32)))
    (reject #rx"static index|unbound" (program '(Π ([n : Index] [v : (View (Vectorof i32 (+ n 0) 0))]) i32)))
    (reject #rx"static index|unbound" (program '(Π ([n : Index] [v : (View (Vectorof i32 n 0))]) (Vectorof i32 n 0)))))
  (test-case "Argument evaluation records a snapshot, not a later rebinding"
    (define p (program direct 2 'n '(begin (set! n 3) v)))
    (result p 30)
    (reject #rx"refinement" (program direct 3 'n '(begin (set! n 2) v))))
  (test-case "Index aliases are structural; arbitrary type-head expansion is not inferred"
    (define p (program '(Π ([n : Cursor] [v : (View (Vectorof i32 n 0))]) i32)))
    (result (cons '(define-type Cursor (Refine ([i : i32]) (s32<= 0 i))) p) 30)
    (define aliased (program '(Π ([n : Index] [v : (View (Buffer n))]) i32)))
    (reject #rx"unbound|static index"
            (cons '(define-type (Buffer [k : (Refine ([i : i32]) (s32>= i 0))])
                     (Vectorof i32 k 0))
                  aliased)))
  (test-case "Independent lexical identifiers cannot bind a shape"
    (define foreign ((make-syntax-introducer) #'count))
    (define source
      (list #'(define-type Index (Refine ([x : i32]) (s32>= x 0)))
            #`(: f (Π ([count : Index] [v : (View (Vectorof i32 #,foreign 0))]) i32))
            #'(define (f count v) 0)))
    (check-exn #rx"unbound|static index"
               (lambda () (parse-module source #:tier 'base))))
  (test-case "An owning input stays linear, with no new symbolic free-capacity support"
    (define p
      '((define-type Cursor (Refine ([i : i32]) (s32<= 0 i)))
        (: consume (Π ([n : Cursor] [v : (Vectorof i32 n 0)]) i32))))
    (reject #rx"(?i:consum|ownership|linear|live)"
            (append p '((define (consume n v) n))))
    (reject #rx"capacity must be a compile-time"
            (append p '((define (consume n v)
                         (define-values (rem total)
                           (for/foldr ([a 0]) #:length n ([x v]) (i32+ a x)))
                         (drop-empty-vector! rem)
                         total)))))
  (test-case "A dead argument does not create a reachable call obligation"
    (define p (append '((: diverge (→ 0)) (define (diverge) (diverge)))
                      (program direct 3 'n '(absurd (diverge)))))
    (check-true (eval-limit? (eval-pre-racket-export (checked p) 'run #:fuel 100))))
  (test-case "A generated witness is not an explicit inst-at argument"
    (reject #rx"inst-at: sum-sized has no remaining type parameters"
            (program #:callee '(inst-at sum-sized 0 2)))))
