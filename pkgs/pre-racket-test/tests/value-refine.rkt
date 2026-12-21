#lang racket/base

(require rackunit racket/file racket/port racket/system
         pre-racket pre-racket/eval
         (only-in pre-racket/private/types
                  normalize-type normalize-signature signature-parts
                  refine-alpha-equal? refine-mother)
         (only-in pre-racket/private/phase1-signature call-contract?)
         "support.rkt")

(define (forms datums)
  (map (lambda (d) (datum->syntax #f d)) datums))
(define (checked datums)
  (compile-pre-racket-checked (forms datums) #:tier 'base))
(define (wat datums opt?)
  (compile-pre-racket (forms datums) #:tier 'base #:opt? opt?))
(define (reject rx datums)
  (check-exn (lambda (e) (and (exn:fail:syntax? e) (regexp-match? rx (exn-message e))))
             (lambda () (checked datums))))

(define aliases
  '((define-type Nonnegative (Refine ([x : i32]) (s32>= x 0)))
    (define-type True (Refine ([x : Boolean]) x))
    (define-type False (Refine ([x : Boolean]) (not x)))))

(define (program [plain? #f])
  (append aliases
          `((: keep ,(if plain? '(→ Boolean Boolean) '(→ True True)))
            (define (keep b) b)
            (: flip ,(if plain? '(→ Boolean Boolean)
                         '(Π ([b : (Refine ([arg : Boolean]) arg)]) False)))
            (define (flip b) (not b))
            (: plus ,(if plain? '(→ i32 i32) '(→ Nonnegative Nonnegative)))
            (define (plus n) n)
            (: inline ,(if plain? '(→ Boolean Boolean)
                           '(→ (Refine ([x : Boolean]) x)
                               (Refine ([y : Boolean]) y))))
            (define (inline b) (keep b))
            (: run (→ (Values i32 i32 i32)))
            (define (run)
              (values (if (inline ,(if plain? #t '(ann #t True))) 1 0)
                      (if (flip #t) 1 0)
                      (plus ,(if plain? 8 '(ann 8 Nonnegative)))))
            (provide run))))

(module+ test
  (test-case "old unwrapped Refine is rejected in aliases, signatures and annotations"
    (for ([forms (in-list
                  '(((define-type Old (Refine [x : i32] (>= x 0))))
                    ((: f (-> (Refine [x : i32] (>= x 0)))) (define (f) 1))
                    ((: f (-> (Refine [x : i32] (>= x 0)) i32)) (define (f x) x))
                    ((: f (-> i32)) (define (f) (ann 1 (Refine [x : i32] (>= x 0)))))))])
      (reject #rx"expected .*Scalar" forms)))

  (test-case "local value formulas share alpha-normalization without creating a contract"
    (define ordinary
      (normalize-type #'(Refine ([r : (Refine ([previous : i32]) (s32>= previous 0))])
                          (i32= (if (boolean=? #f #f) r 1) 7))))
    (define signature
      (normalize-signature
       #'(Π ([arg : (Refine ([in : (Refine ([r : i32]) (s32>= r 0))])
                       (i32= (if (boolean=? #f #f) in 1) 7))])
           (Refine ([out : (Refine ([in : i32]) (s32>= in 0))])
             (i32= (if (boolean=? #f #f) out 1) 7)))))
    (check-false (call-contract? signature))
    (define-values (inputs outputs) (signature-parts signature))
    (check-true (refine-alpha-equal? ordinary (car inputs)))
    (check-true (refine-alpha-equal? ordinary (car outputs)))
    (check-true
     (call-contract?
      (normalize-signature #'(Π ([entry : i32])
                                (Refine ([out : i32]) (i32= entry out)))))))

  (test-case "profiles share a grammar but do not share additional observation capabilities"
    (reject #rx"only plain i32 observations"
            '((define-type Bad (Refine ([n : i32]) (i32= (i32+ n 1) 2)))))
    (reject #rx"standalone Refine"
            '((define-type Bad (Refine ([n : i32]) (u32<= n 5)))))
    (reject #rx"unbound or non-i32 observation local"
            '((: f (Π ([entry : (Refine ([local : i32]) (s32>= local 0))])
                      (Refine ([out : i32]) (i32= out local))))
              (define (f x) x)))
    (reject #rx"unbound or non-i32 observation entry"
            '((: f (→ i32 (Refine ([out : i32]) (i32= out entry))))
              (define (f entry) entry))))

  (test-case "One base-tagged representation for alpha-equivalent Boolean and i32 types"
    (define yes (normalize-type #'(Refine ([x : Boolean]) x)))
    (define yes/alpha (normalize-type #'(Refine ([y : Boolean]) y)))
    (define no (normalize-type #'(Refine ([x : Boolean]) (not x))))
    (define word (normalize-type #'(Refine ([x : i32]) (s32>= x 0))))
    (check-eq? (refine-mother yes) 'Boolean)
    (check-eq? (refine-mother word) 'i32)
    (check-true (refine-alpha-equal? yes yes/alpha))
    (check-false (refine-alpha-equal? yes no))
    (check-false (refine-alpha-equal? (normalize-type #'(Refine ([x : Boolean]) #t))
                                     (normalize-type #'(Refine ([x : i32]) #t))))
    (check-true (refine-alpha-equal? word (normalize-type #'(Refine ([v : i32]) (s32>= v 0))))))

  (test-case "Standalone aliases, annotation and inline ordinary/Π signatures erase"
    (define example (program))
    (check-equal? (eval-pre-racket-export (checked example) 'run)
                  (eval-ok '(1 0 8)))
    (for ([opt? (in-list '(#f #t))])
      (define actual (wat example opt?))
      (define bare (wat (program #t) opt?))
      (check-equal? actual bare)
      (define-values (a out) (assemble-wat-with-wabt actual #:suite-label "base-tagged refinement"))
      (define-values (b _out) (assemble-wat-with-wabt bare #:run? #f #:suite-label "bare scalar"))
      (when a
        (check-equal? a b)
        (check-true (output-has-exact-line? out "run() => i32:1, i32:0, i32:8")))))

  (test-case "Subtyping keeps the mother and proves the predicate; no runtime coercion"
    (define (as expr)
      (append aliases `((: f (→ Boolean)) (define (f) ,expr))))
    (reject #rx"expected .*Boolean.*got i32" (as '(ann 0 False)))
    (reject #rx"refinement failed" (as '(ann #f True)))
    (reject #rx"refinement failed" (as '(ann #t False)))
    (reject #rx"expected .*i32.*got Boolean"
            (append aliases '((: bad (→ Nonnegative)) (define (bad) #t))))
    (reject #rx"monomorphic i32 signature"
            (append aliases '((: f (→ True True)) (define (f b) b) (provide f))))
    (define implied
      (append aliases
              '((define-type Either (Refine ([p : Boolean]) (or p (not p))))
                (: from-true (→ True Either))
                (define (from-true p) p)
                (: run (→ i32))
                (define (run) (if (from-true (ann #t True)) 1 0)))))
    (check-equal? (eval-pre-racket-export (checked implied) 'run) (eval-ok '(1))))

  (test-case "A value annotation captures an earlier Boolean SSA version, not its name"
    (define example
      (append aliases
              '((: run (→ (Values i32 i32)))
                (define (run)
                  (: earlier Boolean)
                  (define earlier #t)
                  (define saved (ann #t (Refine ([v : Boolean]) (and earlier v))))
                  (set! earlier #f)
                  (values (if (ann saved True) 1 0) (if earlier 1 0))))))
    (check-equal? (eval-pre-racket-export (checked example) 'run) (eval-ok '(1 0)))
    (reject #rx"must have type Boolean"
            '((: f (→ Boolean))
              (define (f)
                (let ([n 0]) (ann #t (Refine ([b : Boolean]) (and n b)))))))
    (reject #rx"must have type i32"
            '((: f (→ i32))
              (define (f)
                (let ([b #t]) (ann 0 (Refine ([x : i32]) (i32= x b))))))))

  (test-case "Nested ordinary mothers retain and correlate the two predicates"
    (define nested
      (append aliases
              '((define-type NonzeroNonnegative
                  (Refine ([n : Nonnegative]) (i32!= n 0)))
                (define-type Positive
                  (Refine ([n : NonzeroNonnegative]) (s32> n 0)))
                (define-type Impossible (Refine ([b : True]) (not b))))))
    ;; Each value satisfies just one of the two component predicates.
    (for ([n (in-list '(-2 0))])
      (reject #rx"refinement failed"
              (append nested `((: bad (→ i32))
                               (define (bad) (ann ,n NonzeroNonnegative))))))
    (for ([b (in-list '(#t #f))])
      (reject #rx"refinement failed"
              (append nested `((: bad (→ Boolean))
                               (define (bad) (ann ,b Impossible))))))
    (define (program* plain?)
      (append nested
              `((: keep ,(if plain? '(→ i32 i32)
                             '(Π ([unpack : (Refine ([n : Positive]) (i32!= n 1))])
                                 Nonnegative)))
                (define (keep unpack) unpack)
                (: run (→ i32))
                (define (run) (keep ,(if plain? 2 '(ann 2 Positive))))
                (provide run))))
    (check-equal? (eval-pre-racket-export (checked (program* #f)) 'run) (eval-ok '(2)))
    (for ([opt? (in-list '(#f #t))])
      (define refined (wat (program* #f) opt?))
      (define bare (wat (program* #t) opt?))
      (check-equal? refined bare)
      (define-values (a out) (assemble-wat-with-wabt refined #:suite-label "nested mother"))
      (define-values (b _) (assemble-wat-with-wabt bare #:run? #f #:suite-label "bare mother"))
      (when a
        (check-equal? a b)
        (check-true (output-has-exact-line? out "run() => i32:2")))))

  (test-case "Nested local result types conjoin; positional clauses preserve both layers"
    (reject #rx"i32 or Boolean mother"
            '((define-type Bad (Refine ([x : (Box i32)]) #t))))
    (define guarded
      (append aliases
              '((: validate (Π ([input : Boolean])
                               (Refine ([result : True]) (and result (not input)))))
                (define (validate input) (if input (validate #f) #t)))))
    (reject #rx"validate return.*refinement failed" guarded)
    (for ([r (in-list '(#t #f))])
      (reject #rx"refinement failed"
              (append aliases `((: too-strong (→ (Refine ([b : True]) (not b))))
                                 (define (too-strong) ,r)))))
    (define representable
      (append aliases
              '((: word (→ (Refine ([n : Nonnegative]) (i32= n 8))))
                (define (word) 8)
                (: yes (→ (Refine ([b : True]) b)))
                (define (yes) #t)
                (: run (→ i32))
                (define (run) (if (yes) (word) 0)))))
    (check-equal? (eval-pre-racket-export (checked representable) 'run) (eval-ok '(8))))

  (test-case "Loop-local Boolean refinements cannot escape in inferred aggregate elements"
    (define (make element use-element)
      `((: run (→ i32))
        (define (run)
          (define stable #t)
          (define v
            (for/vector ([i (in-range 2)])
              (define b (i32= i 1))
              ,element))
          (define-values (eb sum)
            (for/foldr ([s 0]) ([e v]) (i32+ s (if ,use-element 1 0))))
          (drop-empty-vector! eb)
          sum)))
    (define escape-terms
      '((ann b (Refine ([x : Boolean]) (or (not b) x)))
        (ann b (Refine ([x : (Refine ([y : Boolean]) (or (not b) y))]) #t))
        (ann b (Refine ([x : (Refine ([y : Boolean]) #t)]) (or (not b) x)))))
    (for ([escaping (in-list escape-terms)])
      (reject #rx"for/vector: inferred element type cannot reference iteration-local or loop-internal bindings"
              (make `(list ,escaping) '(match e [(list x) x])))
      (check-equal? (eval-pre-racket-export (checked (make escaping 'e)) 'run)
                    (eval-ok '(1))))
    ;; A scalar can forget the iteration-local predicate before it enters
    ;; the inferred vector element type; an aggregate with a stable outer
    ;; capture may keep the predicate without widening the invariant slot.
    (check-equal?
     (eval-pre-racket-export
      (checked (make '(list (ann #t (Refine ([x : Boolean]) (and stable x))))
                     '(match e [(list x) x])))
      'run)
     (eval-ok '(2))))

  (test-case "Installed #lang Base keeps inner and outer capture scopes distinct"
    (define path (make-temporary-file "nested-refine-hygiene-~a.rkt"))
    (dynamic-wind
      void
      (lambda ()
        (call-with-output-file path
          (lambda (out)
            (display
             (string-append
              "#lang pre-racket/base\n"
              "(: run (→ i32))\n"
              "(define (run)\n"
              "  (define captured #t)\n"
              "  (define saved\n"
              "    (ann #t (Refine ([captured : (Refine ([inner : Boolean]) (and captured inner))]) captured)))\n"
              "  (set! captured #f)\n"
              "  (if saved 1 0))\n"
              "(provide run)\n") out))
          #:exists 'truncate)
        (define text (open-output-string))
        (parameterize ([current-output-port text])
          (check-true (system* (find-system-path 'exec-file) path)))
        (define-values (_wasm out)
          (assemble-wat-with-wabt (get-output-string text) #:suite-label "installed nested hygiene"))
        (when out (check-true (output-has-exact-line? out "run() => i32:1"))))
      (lambda () (delete-file path))))

  (test-case "Installed #lang Base accepts ordinary value refinements"
    (define path (make-temporary-file "value-refine-~a.rkt"))
    (dynamic-wind
      void
      (lambda ()
        (call-with-output-file path
          (lambda (out)
            (displayln "#lang pre-racket/base" out)
            (for ([d (in-list (program))]) (write d out) (newline out)))
          #:exists 'truncate)
        (define text (open-output-string))
        (parameterize ([current-output-port text])
          (check-true (system* (find-system-path 'exec-file) path)))
        (check-equal? (get-output-string text) (wat (program) #t)))
      (lambda () (delete-file path)))))
