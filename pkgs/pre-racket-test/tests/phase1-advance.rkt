#lang racket/base

(require racket/file racket/match racket/port racket/string racket/system
         rackunit
         pre-racket pre-racket/eval
         (only-in pre-racket/private/ast binding parse-module)
         (only-in pre-racket/private/check/context
                  make-check-ctx check-ctx-extra-gamma-cell bstate-live bstate-live-type)
         (only-in pre-racket/private/check/unify join-branch-states!)
         (only-in pre-racket/private/refine lin-var lin-const pred-eq
                  ast-pred->solver-pred refine-prove)
         (only-in pre-racket/private/types refine-self refine-var)
         "support.rkt")

(define advance
  '((define-type Nonnegative (Refine ([k : i32]) (s32>= k 0)))
    (: advance
       (Π ([pos : Nonnegative]
           [len : (Refine ([k : i32]) (s32< pos k))])
          (Refine ([at : i32] [end : i32])
            (and (i32= at (i32+ pos 1))
                 (i32= end len)
                 (s32<= at end)))))
    (define (advance p l)
      (values (i32+ p 1) l))))
(define cancel
  '((: cancel-pair
       (Π ([left : i32]
           [right : (Refine ([k : i32]) (i32= (i32+ left k) 0))])
          (Values i32 i32)))
    (define (cancel-pair left right)
      (values left right))))
(define snap
  '((: id-snap (Π ([input : i32])
                  (Refine ([output : i32]) (i32= output input))))
    (define (id-snap x) x)
    (define-type One (Refine ([k : i32]) (i32= k 1)))
    (define-type Two (Refine ([k : i32]) (i32= k 2)))))
(define witness
  (append advance cancel snap
          '((provide run order snapshot)
            (: run (→ (Values i32 i32 i32 i32)))
            (define (run)
              (define-values (at end) (advance 0 1))
              (define-values (left right) (cancel-pair 1 #xffffffff))
              (values at end left right))
            (: order (→ (Values i32 i32 i32)))
            (define (order)
              (: pos i32)
              (define pos 0)
              (define-values (at end)
                (advance pos (begin (set! pos 2) 1)))
              (values at end pos))
            (: snapshot (→ i32))
            (define (snapshot)
              (: x i32)
              (define x 1)
              (define r (id-snap x))
              (set! x 2)
              (ann r One)))))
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
  (test-case "advance, modular cancel, immutable snapshots, and actual argument order"
    (define prog (checked witness))
    (define a (eval-pre-racket-exports prog))
    (check-equal? (cdr (assoc "run" a)) (eval-ok '(1 1 1 -1)))
    (check-equal? (cdr (assoc "order" a)) (eval-ok '(1 1 2)))
    (check-equal? (cdr (assoc "snapshot" a)) (eval-ok '(1)))
    (define erased
      (for/list ([f (in-list witness)])
        (case (and (pair? f) (eq? (car f) ':) (cadr f))
          [(advance cancel-pair) `(: ,(cadr f) (→ i32 i32 (Values i32 i32)))]
          [(id-snap) '(: id-snap (→ i32 i32))]
          ;; Erasure comparator must not rely on the now-absent postcondition.
          [(snapshot) f]
          [else
           (if (and (pair? f) (equal? (cadr f) '(snapshot)))
               '(define (snapshot)
                  (: x i32)
                  (define x 1)
                  (define r (id-snap x))
                  (set! x 2)
                  r)
               f)])))
    (for ([opt? '(#f #t)])
      (define generated (wat witness opt?))
      ;; Same signatures, code, exports and lack of dynamic checks after erasure.
      (check-equal? generated (wat erased opt?))
      (define out (run-wat-with-wabt generated #:suite-label "Phase 1 Π"))
      (when out
        (check-true (output-has-exact-line? out "run() => i32:1, i32:1, i32:1, i32:4294967295"))
        (check-true (output-has-exact-line? out "order() => i32:1, i32:1, i32:2"))
        (check-true (output-has-exact-line? out "snapshot() => i32:1")))))

  (test-case "call obligations reject a wrong relation, a second advance at its bound, and a stale snapshot"
    (reject #rx"cancel-pair input.*left 1.*right 1.*i32\\+"
            (append cancel '((: bad (→ (Values i32 i32)))
                             (define (bad) (cancel-pair 1 1)))))
    (reject #rx"advance input.*refinement failed"
            (append advance '((: bad (→ (Values i32 i32)))
                              (define (bad)
                                (define-values (a end) (advance 0 1))
                                (advance a end)))))
    (reject #rx"bad return|refinement failed"
            (append snap '((: bad (→ Two))
                           (define (bad)
                             (: x i32)
                             (define x 1)
                             (define r (id-snap x))
                             (set! x 2)
                             r))))
    (reject #rx"unknown"
            (append cancel '((: bad (→ i32 (Values i32 i32)))
                             (define (bad x) (cancel-pair x 1))))))

  (test-case "lexical scoping, alpha stability, and same-call result identities"
    (define renamed
      '((: advance (Π ([old : (Refine ([k : i32]) (s32>= k 0))]
                   [bound : (Refine ([k : i32]) (s32< old k))])
                  (Refine ([next : i32] [limit : i32])
                          (and (i32= next (i32+ old 1))
                               (i32= limit bound)
                               (s32<= next limit)))))
        (define (advance p l) (values (i32+ p 1) l))))
    (define main '((: run (→ (Values i32 i32))) (define (run) (advance 0 1))))
    (check-equal? (wat (append advance main) #f) (wat (append renamed main) #f))
    ;; At the post-expansion boundary, a same-spelled identifier in a
    ;; different context must not resolve to the Π binder. The public
    ;; programmatic entry intentionally strips incoming host scopes first.
    (define foreign ((make-syntax-introducer) #'x))
    (check-exn #rx"unbound or non-i32 observation x"
               (lambda ()
                 (parse-module
                  (list #`(: f (Π ([x : i32]) (Refine ([y : i32]) (i32= y #,foreign))))
                        #'(define (f x) x))
                  #:tier 'base)))
    (reject #rx"unbound.* k"
            '((: f (Π ([x : (Refine ([k : i32]) (s32>= k 0))])
                      (Refine ([y : i32]) (i32= y k))))
              (define (f x) x)))
    (reject #rx"capture return.*refinement failed"
            (append advance
                    '((: capture (Π ([at : i32])
                                     (Refine ([y : i32]) (i32= y at))))
                      (define (capture at)
                        (define-values (at-now end) (advance 0 1))
                        at-now))))
    (reject #rx"mix return.*refinement failed"
            (append advance
                    '((: mix (→ (Refine ([at : i32] [end : i32]) (s32<= at end))))
                      (define (mix)
                        (define-values (at-a end-a) (advance 0 1))
                        (define-values (at-b end-b) (advance 9 10))
                        (values at-b end-a))))))

  (test-case "scoped results reprove the enclosing return; explicit Dead has no normal result"
    (define wrapped
      (append advance
              '((: relay
                   (Π ([p : Nonnegative] [l : (Refine ([k : i32]) (s32< p k))])
                      (Refine ([q : i32] [r : i32])
                        (and (i32= q (i32+ p 1)) (i32= r l)))))
                (define (relay p l)
                  (let-values ([(local-q local-r) (advance p l)])
                    (values local-q local-r)))
                (: run (→ (Values i32 i32)))
                (define (run) (relay 0 2)))))
    (check-equal? (eval-pre-racket-export (checked wrapped) 'run) (eval-ok '(1 2)))
    (define no-return
      '((: diverge (→ 0))
        (define (diverge) (diverge))
        (: constrained (Π ([x : i32]) (Refine ([y : i32]) #f)))
        (define (constrained x) (ann (absurd (diverge)) i32))
        (: run (→ i32))
        (define (run) (constrained 0))))
    (check-true (eval-limit? (eval-pre-racket-export (checked no-return) 'run #:fuel 20)))
    (for ([opt? '(#f #t)])
      (define-values (_wasm _output)
        (assemble-wat-with-wabt (wat no-return opt?) #:run? #f
                                #:suite-label "Phase 1 Dead return"))
      (void)))

  (test-case "Π without a contract is the ordinary fixed-arity signature"
    (define plain '((: run (→ i32 i32)) (define (run n) n)))
    (define named '((: run (Π ([n : i32]) i32)) (define (run n) n)))
    (check-equal? (wat plain #f) (wat named #f))
    (reject #rx"expected 2 argument" (append advance '((: bad (→ i32)) (define (bad) (advance 1)))))
    (reject #rx"monomorphic i32 signature" (cons '(provide advance) advance))
    (check-equal? (eval-pre-racket-exports (checked advance)) '()))

  (test-case "nullary Π and arrows agree at the host boundary"
    (define (program signature)
      `((provide run) (: run ,signature) (define (run) 17)))
    (define nullary (program '(Π () i32)))
    (check-equal? (eval-pre-racket-export (checked nullary) 'run) (eval-ok '(17)))
    (for ([opt? '(#f #t)])
      (check-equal? (wat nullary opt?) (wat (program '(→ i32)) opt?))))

  (test-case "nondependent modular and unsigned domain clauses ignore input naming"
    (define domain '(Refine ([x : i32])
                      (and (u32> x #x7fffffff) (i32= (i32+ x 1) 0))))
    (define (program signature [arg -1])
      `((: local ,signature)
        (define (local x) x)
        (: run (→ i32))
        (define (run) (local ,arg))))
    (define plain `(→ ,domain i32))
    (define named `(Π ([ignored : ,domain]) i32))
    (check-equal? (eval-pre-racket-export (checked (program plain)) 'run) (eval-ok '(-1)))
    (check-equal? (eval-pre-racket-export (checked (program named)) 'run) (eval-ok '(-1)))
    (for ([opt? '(#f #t)])
      (check-equal? (wat (program plain) opt?) (wat (program named) opt?)))
    (for ([signature (in-list (list plain named))])
      (reject #rx"refinement failed" (program signature 0))))

  (test-case "ordinary local binder spelling and Kernel signature profile are preserved"
    (define plain '(→ (Refine ([_ : i32]) #t) i32))
    (define named '(Π ([input : (Refine ([_ : i32]) #t)]) i32))
    (define (program signature)
      `((: f ,signature) (define (f x) x)))
    (check-equal? (wat (program plain) #f) (wat (program named) #f))
    (check-exn #rx"Π surface signatures require pre-racket/base"
               (lambda ()
                 (compile-pre-racket-checked (forms (program named)) #:tier 'kernel)))
    (check-exn #rx"standalone Refine"
               (lambda ()
                 (compile-pre-racket-checked
                  (forms (program '(→ (Refine ([x : i32]) (u32< x 8)) i32)))
                  #:tier 'kernel))))

  (test-case "a local Nat bridge still admits an existing quantified positional clause"
    (define program
      '((: preserve
           (∀ ([n : Nat])
             (Π ([x : (Refine ([w : i32]) (= (u32->nat w) n))]
                 [y : (Refine ([w : i32]) (i32= x w))])
                i32)))
        (define (preserve x y) y)
        (: run (→ i32))
        (define (run) ((inst-at preserve 0 4294967295) -1 -1))))
    (check-equal? (eval-pre-racket-export (checked program) 'run) (eval-ok '(-1))))

  (test-case "named and unnamed local Nat refinements have the same representation"
    (define (program signature)
      `((: local (∀ ([n : Nat]) ,signature))
        (define (local x) x)
        (: run (→ i32))
        (define (run) ((inst-at local 0 0) 23))))
    (define plain (program '(→ (Refine ([r : i32]) (= n 0)) i32)))
    (define named (program '(Π ([x : (Refine ([r : i32]) (= n 0))]) i32)))
    (check-equal? (eval-pre-racket-export (checked named) 'run) (eval-ok '(23)))
    (for ([opt? '(#f #t)])
      (check-equal? (wat plain opt?) (wat named opt?))))

  (test-case "result binders shadow input binders hygienically, without fall-through"
    (define (program result-name body)
      `((: f (Π ([x : i32]) (Refine ([,result-name : i32]) (i32= ,result-name 0))))
        (define (f actual) ,body)))
    (check-not-exn (lambda () (checked (program 'x 0))))
    (for ([opt? '(#f #t)])
      (check-equal? (wat (program 'x 0) opt?) (wat (program 'fresh 0) opt?)))
    (reject #rx"refinement failed" (program 'x 'actual))
    (reject #rx"duplicate signature binder"
            '((: f (Π ([x : i32] [x : i32]) i32))
              (define (f a b) a)))
    (reject #rx"duplicate signature binder"
            '((: f (Π ([x : i32]) (Refine ([x : i32] [x : i32]) #t)))
              (define (f a) (values a a))))
    (reject #rx"unbound or non-i32 observation x"
            '((: f (Π ([x : i32])
                     (Refine ([x : (Box i32)] [code : i32]) (i32= x code))))
              (define (f a) (values (put (ebox) a) a))))
    ;; A same-spelled hygienically introduced result does not shadow an
    ;; input reference outside its scope.
    (define introduced ((make-syntax-introducer) #'x))
    (check-not-exn
     (lambda ()
       (parse-module
        (list #`(: f (Π ([x : i32]) (Refine ([#,introduced : i32]) (i32= #,introduced x))))
              #'(define (f actual) actual))
        #:tier 'base))))

  (test-case "joint results retain each scalar component's independent refinement"
    (define sig
      '((define-type NN (Refine ([k : i32]) (s32>= k 0)))
        (: pair (→ (Refine ([a : NN] [b : i32]) (i32= a b))))))
    (define echo '((: run (→ (Values i32 i32))) (define (run) (pair))))
    (define prog (checked (append sig '((define (pair) (values 1 1))) echo)))
    (check-equal? (eval-pre-racket-export prog 'run) (eval-ok '(1 1)))
    (reject #rx"values component.*refinement failed"
            (append sig '((define (pair) (values -1 -1)))))
    (reject #rx"pair return.*refinement failed"
            (append sig '((define (pair) (values 1 2)))))
    ;; Inline scalar component and transparent alias are the same constraint.
    (check-equal?
     (eval-pre-racket-export
      (checked
       (append '((: pair (→ (Refine ([a : (Refine ([k : i32]) (s32>= k 0))]
                                       [b : i32])
                                    (i32= a b))))
                 (define (pair) (values 1 1)))
               echo))
      'run)
     (eval-ok '(1 1))))

  (test-case "only proof facts common to normal if predecessors cross a logical result join"
    (define sig '((: f (Π ([sign : i32])
                          (Refine ([a : i32] [b : i32]) (i32= a b))))))
    (define echo '((: run (→ (Values i32 i32))) (define (run) (f 2))))
    (define (join-values otherwise)
      `((define (f sign)
          (let-values ([(x y) (if (s32>= sign 0) (values 1 1) ,otherwise)])
            (values x y)))))
    (check-equal? (eval-pre-racket-export
                   (checked (append sig (join-values '(values 2 2)) echo)) 'run)
                  (eval-ok '(1 1)))
    (reject #rx"f return.*unknown" (append sig (join-values '(values 2 3))))
    (define (nested second)
      `((: diverge (→ 0))
        (define (diverge) (diverge))
        (define (f sign)
          (let-values ([(x y)
                        (if (s32>= sign 0)
                            (if (i32= sign 0) (values 1 1) ,second)
                            (absurd (diverge)))])
            (values x y)))))
    (check-equal? (eval-pre-racket-export
                   (checked (append sig (nested '(values 2 2)) echo)) 'run)
                  (eval-ok '(2 2)))
    (reject #rx"f return.*unknown" (append sig (nested '(values 2 3))))
    ;; The equality to 1 is present on each arm, but through two distinct
    ;; call-result identities. No predecessor proof id is reused at the join.
    (define (same-result fallback)
      `((: f (Π ([sign : i32]) (Refine ([n : i32]) (i32= n 1))))
        (define (f sign)
          (let ([x (if (s32>= sign 0) (id-snap 1) (id-snap ,fallback))])
            x))
        (: run (→ i32))
        (define (run) (f -1))))
    (check-equal? (eval-pre-racket-export
                   (checked (append snap (same-result 1))) 'run)
                  (eval-ok '(1)))
    ;; The local output bound is now an ordinary value refinement, so the
    ;; failure is located where the body's result is narrowed. A branch
    ;; must still not borrow the sibling's value fact.
    (reject #rx"let-values body.*refinement failed" (append snap (same-result 2))))

  (test-case "flow-state joins use the split snapshot, not ambient arm facts"
    (define ctx (make-check-ctx (hasheq) (hasheq) (hasheq) (hasheq) (hasheq) (hasheq) (hasheq)))
    (define key (binding 'key #f))
    (define value (binding 'value #f))
    (define left (binding 'left #f))
    (define right (binding 'right #f))
    (define zero (pred-eq (lin-var key) (lin-const 0)))
    (define zero-type `(Refine i32 v (= ,(refine-self) 0)))
    (define states
      (list (list 'left #f (hasheq value
                                  (bstate-live left `(Refine i32 v (= ,(refine-self)
                                                                  ,(refine-var 'key key))))))
            (list 'right #f (hasheq value (bstate-live right zero-type)))))
    (define (joined-type predecessors pre-extra ambient)
      (set-box! (check-ctx-extra-gamma-cell ctx) ambient)
      (define-values (st _extra _decls _moves)
        (join-branch-states! ctx (hasheq value (bstate-live value 'i32)) pre-extra
                             predecessors #f "if" #t '()))
      (bstate-live-type (hash-ref st value)))
    (for ([predecessors (in-list (list states (reverse states)))])
      (check-equal? (joined-type predecessors '() (list zero)) 'i32)
      (match (joined-type predecessors (list zero) '())
        [`(Refine i32 ,_ ,predicate)
         (define result (lin-var (gensym 'result)))
         (check-equal? (refine-prove (list (ast-pred->solver-pred predicate #f result))
                                     (pred-eq result (lin-const 0)))
                       'proved)]
        [other (fail-check (format "lost a common refinement: ~s" other))])))

  (test-case "dotted headers observe fixed input slots without changing codegen"
    (define (sample sig body)
      `((provide run)
        (: last-arg ,sig)
        (define (last-arg x . yz) ,body)
        (: run (→ i32))
        (define (run) (last-arg 11 22 33))))
    (define sig '(Π ([x : i32] [y : i32] [z : i32])
                    (Refine ([r : i32]) (i32= r z))))
    (define program (sample sig '(cadr yz)))
    (check-equal? (eval-pre-racket-export (checked program) 'run) (eval-ok '(33)))
    (reject #rx"last-arg return: refinement failed" (sample sig 0))
    (reject #rx"last-arg return: refinement failed"
            (sample sig '(begin (set! yz (list 77 88)) (cadr yz))))
    (for ([opt? '(#f #t)])
      (check-equal? (wat program opt?)
                    (wat (sample '(→ i32 i32 i32 i32) '(cadr yz)) opt?))))

  (test-case "dotted rest does not observe nested aggregate slots"
    (define (sample body)
      `((: probe (Π ([x : i32] [items : (List i32)])
                    (Refine ([r : i32]) (i32= r x))))
        (define (probe head . rest) ,body)
        (: run (→ i32))
        (define (run) (probe 11 (list 22)))))
    (check-equal? (eval-pre-racket-export (checked (sample '(begin (caar rest) head))) 'run)
                  (eval-ok '(11)))
    (reject #rx"probe return: refinement failed" (sample '(caar rest))))

  (test-case "new scalar predicates never read Nat binders as words"
    (reject #rx"Refine predicate: unbound or non-i32 observation n"
            '((: f (∀ ([n : Nat]) (→ (Refine ([r : i32]) (i32= r n)) i32)))
              (define (f x) 0)))
    (reject #rx"Refine predicate:"
            '((define-type (At [n : Nat]) (Refine ([v : i32]) (i32= v n)))
              (: f (→ (At 3) i32))
              (define (f x) x)))
    (checked '((: f (∀ ([n : Nat]) (→ (Refine ([r : i32]) (and (s32>= r 0) (= (u32->nat r) n))) i32)))
               (define (f x) 0))))

  (test-case "transparent i32 mothers normalize identically in either declaration order"
    (define aliases '((define-type WordAlias i32)
                      (define-type Nonneg (Refine ([r : WordAlias]) (s32>= r 0)))))
    (for* ([ds (in-list (list aliases (reverse aliases)))]
           [ret (in-list '(Nonneg (Refine ([r : WordAlias]) (s32>= r 0))))])
      (define program (append ds `((: f (→ ,ret)) (define (f) 7)
                                    (: run (→ i32)) (define (run) (f)))))
      (check-equal? (eval-pre-racket-export (checked program) 'run) (eval-ok '(7))))
    ;; A plain Boolean alias is a valid direct mother type, not a legacy
    ;; word refinement or an alias of a refinement.
    (define flag
      '((define-type BoolAlias Boolean)
        (: f (→ (Refine ([r : BoolAlias]) r)))
        (define (f) #t)
        (: run (→ i32))
        (define (run) (if (f) 1 0))))
    (check-equal? (eval-pre-racket-export (checked flag) 'run) (eval-ok '(1))))

  (test-case "scalar alias and inline proof agree with or without unrelated Π"
    (define result '(Refine ([r : i32]) (i32= r #x80000000)))
    (for* ([ret (in-list (list result 'Smallest))]
           [unused '(() ((: unused (Π ([x : i32]) (Refine ([y : i32]) #t)))
                         (define (unused x) x)))])
      (define ds
        (append `((define-type Smallest ,result)
                  (: wrapped (→ ,ret))
                  (define (wrapped) (i32+ #x7fffffff 1)))
                unused '((: run (→ i32)) (define (run) (wrapped)))))
      (check-equal? (eval-pre-racket-export (checked ds) 'run)
                    (eval-ok '(-2147483648)))))

  (test-case "direct scalar returns forward both inline and aliased guarantees"
    (define exact-one '(Refine ([producer : i32]) (i32= producer 1)))
    (define (program produced required)
      `((define-type One (Refine ([a : i32]) (i32= a 1)))
        (define-type Two (Refine ([b : i32]) (i32= b 2)))
        (: one (→ ,produced))
        (define (one) 1)
        (: forward (→ ,required))
        (define (forward) (one))
        (provide run)
        (: run (→ i32))
        (define (run) (forward))))
    (define erased (program 'i32 'i32))
    (for* ([produced (in-list (list 'One exact-one))]
           [required (in-list '(One (Refine ([r : i32]) (i32= r 1))))])
      (define ds (program produced required))
      (check-equal? (eval-pre-racket-export (checked ds) 'run) (eval-ok '(1)))
      (for ([opt? '(#f #t)])
        (check-equal? (wat ds opt?) (wat erased opt?))))
    (for* ([produced (in-list (list 'One exact-one))]
           [required (in-list '(Two (Refine ([r : i32]) (i32= r 2))))])
      (reject #rx"forward return: refinement failed" (program produced required))))

  (test-case "non-word call results do not cross the scalar forwarding boundary"
    (define declarations
      '((define-type One (Refine ([v : i32]) (i32= v 1)))
        (: truth (Π ([x : (Refine ([i : i32]) (i32= i 1))]) Boolean))
        (define (truth x) #t)))
    (define good
      (append declarations '((: yes (→ Boolean))
                             (define (yes) (truth 1))
                             (: run (→ i32))
                             (define (run) (if (yes) 1 0)))))
    (check-equal? (eval-pre-racket-export (checked good) 'run) (eval-ok '(1)))
    (reject #rx"bad return: expected .*got Boolean"
            (append declarations '((: bad (→ One))
                                   (define (bad) (truth 1))))))

  (test-case "#lang pre-racket/base exercises the same checked entry"
    (define source (make-temporary-file "phase1-~a.rkt"))
    (dynamic-wind
      void
      (lambda ()
        (call-with-output-file source
          (lambda (out)
            (displayln "#lang pre-racket/base" out)
            (for ([f (in-list witness)]) (write f out) (newline out)))
          #:exists 'truncate)
        (define out (open-output-string))
        (parameterize ([current-output-port out])
          (check-true (system* (find-system-path 'exec-file) source)))
        (check-equal? (string-trim (get-output-string out))
                      (string-trim (wat witness #t))))
      (lambda () (delete-file source)))))
