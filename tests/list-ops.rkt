#lang racket/base

(require racket/file
         racket/match
         racket/port
         racket/string
         racket/system
         rackunit
         "../main.rkt"
         "../eval.rkt"
         "support.rkt")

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

(define (check-path-a-and-c! forms expected-alist
                             #:tier [tier 'main]
                             #:fuel [fuel 500000]
                             #:wat2wasm [wat2wasm #f]
                             #:wasm-validate [wasm-validate #f]
                             #:wasm-interp [wasm-interp #f])
  (define checked (compile-datums-checked forms #:tier tier))
  (define actual-a (eval-pre-racket-exports checked #:fuel fuel))
  (for ([entry (in-list expected-alist)])
    (match-define (cons fn-name want) entry)
    (check-equal? (cdr (assoc fn-name actual-a)) want
                  (format "Path A mismatch for ~a" fn-name)))
  (when (and wat2wasm wasm-validate wasm-interp)
    (for ([opt? (in-list '(#f #t))])
      (define wat (compile-datums forms #:tier tier #:opt? opt?))
      (define tmp-dir (make-temporary-file "pre-racket-listops-~a" 'directory))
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
  (define-values (wat2wasm wasm-validate wasm-interp) (require-or-find-wabt "list-ops"))

  (define (diff! forms expected-alist #:tier [tier 'main])
    (check-path-a-and-c! forms expected-alist
                         #:tier tier
                         #:wat2wasm wat2wasm
                         #:wasm-validate wasm-validate
                         #:wasm-interp wasm-interp))

  ;; ------------------------------------------------------------------
  ;; Positive differential tests (Path A <-> WABT opt?=#f/#t)
  ;; ------------------------------------------------------------------

  (test-case "cons: empty, non-empty, heterogeneous linear Boxes, and left-to-right order"
    (diff!
     '((: unbox-i32 (→ (Box i32) i32))
       (define (unbox-i32 b)
         (define-values (eb v) (take b))
         (debox eb)
         v)
       (: t-cons-basic (→ (Values i32 i32 i32)))
       (define (t-cons-basic)
         (define xs (cons 10 (cons 20 (cons 30 (list)))))
         (list->values xs))
       (: t-cons-linear (→ (Values i32 i32 i32)))
       (define (t-cons-linear)
         (define b1 (put (ebox) 7))
         (define b2 (put (ebox) 9))
         (define xs (cons b1 (cons #t (list b2))))
         (define-values (r1 flag r2) (list->values xs))
         (values (unbox-i32 r1) (if flag 1 0) (unbox-i32 r2)))
       (: t-cons-eval-order (→ (Values i32 i32)))
       (define (t-cons-eval-order)
         (define x 1)
         (define xs (cons (begin (set! x 5) x) (list (i32+ x 10))))
         (list->values xs)))
     (list (cons "t-cons-basic" (eval-ok '(10 20 30)))
           (cons "t-cons-linear" (eval-ok '(7 1 9)))
           (cons "t-cons-eval-order" (eval-ok '(5 15))))))

  (test-case "split-at: owned (k=0, middle, k=n, empty) with linear Boxes and View List"
    (diff!
     '((: unbox-i32 (→ (Box i32) i32))
       (define (unbox-i32 b)
         (define-values (eb v) (take b))
         (debox eb)
         v)
       (: t-split-middle (→ (Values i32 i32 i32)))
       (define (t-split-middle)
         (define xs (list (put (ebox) 11) 22 (put (ebox) 33)))
         (define-values (l r) (split-at xs 1))
         (define-values (b1) (list->values l))
         (define-values (mid b3) (list->values r))
         (values (unbox-i32 b1) mid (unbox-i32 b3)))
       (: t-split-edges (→ (Values i32 i32)))
       (define (t-split-edges)
         (define-values (e1 e2) (split-at (list) 0))
         (list->values e1)
         (list->values e2)
         (define-values (l0 r0) (split-at (list 4 5) 0))
         (list->values l0)
         (define-values (ln rn) (split-at r0 2))
         (list->values rn)
         (list->values ln))
       (: t-split-view (→ (Values i32 i32 i32)))
       (define (t-split-view)
         (define xs (list (put (ebox) 100) 200 (put (ebox) 300)))
         (define-values (v1 v2 v3)
           (view (xs)
             (define-values (l r) (split-at xs 2))
             (define-values (vb1 mid) (list->values l))
             (define-values (vb3) (list->values r))
             (values (box-ref vb1) mid (box-ref vb3))))
         (define-values (b1 _m b3) (list->values xs))
         (values (i32+ v1 (unbox-i32 b1)) v2 (i32+ v3 (unbox-i32 b3)))))
     (list (cons "t-split-middle" (eval-ok '(11 22 33)))
           (cons "t-split-edges" (eval-ok '(4 5)))
           (cons "t-split-view" (eval-ok '(200 200 600))))))

  (test-case "append: 0, 1, 2+ args with linear Boxes and left-to-right evaluation"
    (diff!
     '((: unbox-i32 (→ (Box i32) i32))
       (define (unbox-i32 b)
         (define-values (eb v) (take b))
         (debox eb)
         v)
       (: t-append-zero (→ (Values)))
       (define (t-append-zero)
         (list->values (append)))
       (: t-append-one (→ (Values i32 i32)))
       (define (t-append-one)
         (list->values (append (list 3 4))))
       (: t-append-multi-linear (→ (Values i32 i32 i32 i32)))
       (define (t-append-multi-linear)
         (define xs (append (list (put (ebox) 1))
                            (list)
                            (list 2 (put (ebox) 3))
                            (list 4)))
         (define-values (b1 n2 b3 n4) (list->values xs))
         (values (unbox-i32 b1) n2 (unbox-i32 b3) n4))
       (: t-append-order (→ (Values i32 i32 i32)))
       (define (t-append-order)
         (define x 1)
         (define xs (append (begin (set! x 2) (list x))
                            (begin (set! x (i32+ x 10)) (list x))
                            (list (i32* x 2))))
         (list->values xs)))
     (list (cons "t-append-zero" (eval-ok '()))
           (cons "t-append-one" (eval-ok '(3 4)))
           (cons "t-append-multi-linear" (eval-ok '(1 2 3 4)))
           (cons "t-append-order" (eval-ok '(2 12 24))))))

  (test-case "append*: 1-arg, empty outer list, multi-arg with linear Boxes"
    (diff!
     '((: unbox-i32 (→ (Box i32) i32))
       (define (unbox-i32 b)
         (define-values (eb v) (take b))
         (debox eb)
         v)
       (: t-append*-empty (→ (Values)))
       (define (t-append*-empty)
         (list->values (append* (list))))
       (: t-append*-single (→ (Values i32 i32 i32)))
       (define (t-append*-single)
         (define xs (append* (list (list 1 2) (list) (list (put (ebox) 3)))))
         (define-values (a b c) (list->values xs))
         (values a b (unbox-i32 c)))
       (: t-append*-multi (→ (Values i32 i32 i32 i32 i32)))
       (define (t-append*-multi)
         (define xs (append* (list 10)
                             (list (put (ebox) 20))
                             (list (list 30) (list) (list (put (ebox) 40) 50))))
         (define-values (a b c d e) (list->values xs))
         (values a (unbox-i32 b) c (unbox-i32 d) e)))
     (list (cons "t-append*-empty" (eval-ok '()))
           (cons "t-append*-single" (eval-ok '(1 2 3)))
           (cons "t-append*-multi" (eval-ok '(10 20 30 40 50))))))

  (test-case "flatten: nested lists, empty lists, atomic, linear Boxes, non-List boundaries, and parametricity"
    (diff!
     '((struct pair ([a : i32] [b : i32]) #:type-name Pair)
       (: unbox-i32 (→ (Box i32) i32))
       (define (unbox-i32 b)
         (define-values (eb v) (take b))
         (debox eb)
         v)
       ;; Parametric flatten: must NOT recurse into abstract type variable `a`.
       (: flat-poly (∀ ([a : Word]) (→ (List a (List a)) (List a a))))
       (define (flat-poly xs)
         (flatten xs))
       (: t-flatten-nested (→ (Values i32 i32 i32 i32)))
       (define (t-flatten-nested)
         (define xs (flatten (list 1 (list 2 (list)) (list (list 3) 4))))
         (list->values xs))
       (: t-flatten-empty-and-atomic (→ i32))
       (define (t-flatten-empty-and-atomic)
         (list->values (flatten (list (list) (list (list)))))
         (car (flatten 99)))
       (: t-flatten-linear-and-boundaries (→ (Values i32 i32 i32 i32)))
       (define (t-flatten-linear-and-boundaries)
         ;; Does not recurse into Box, struct, or ⊕
         (define boxed-list (put (ebox) (list 5 6)))
         (define s (pair 7 8))
         (define xs (flatten (list boxed-list (list s (list (put (ebox) 9))))))
         (define-values (bl p b9) (list->values xs))
         (define-values (eb inner-l) (take bl))
         (debox eb)
         (define-values (n5 n6) (list->values inner-l))
         (define-values (p7 p8) (pair->values p))
         (values (i32+ n5 n6) p7 p8 (unbox-i32 b9)))
       (: t-flatten-parametric (→ (Values i32 i32 i32 i32)))
       (define (t-flatten-parametric)
         ;; Instantiate `a = (Box (List i32 i32))` and `a = i32`: `a` remains atomic inside `flat-poly`.
         (define res (flat-poly (list (put (ebox) (list 1 2)) (list (put (ebox) (list 3 4))))))
         (define-values (b1 b2) (list->values res))
         (define-values (eb1 p1) (take b1))
         (debox eb1)
         (define-values (eb2 p2) (take b2))
         (debox eb2)
         (define-values (a b) (list->values p1))
         (define-values (c d) (list->values p2))
         (values a b c d)))
     (list (cons "t-flatten-nested" (eval-ok '(1 2 3 4)))
           (cons "t-flatten-empty-and-atomic" (eval-ok '(99)))
           (cons "t-flatten-linear-and-boundaries" (eval-ok '(11 7 8 9)))
           (cons "t-flatten-parametric" (eval-ok '(1 2 3 4))))))

  (test-case "c[ad]{1,4}r: Copy lists, mixed linear/Copy owned lists, and View Lists"
    (diff!
     '((: unbox-i32 (→ (Box i32) i32))
       (define (unbox-i32 b)
         (define-values (eb v) (take b))
         (debox eb)
         v)
       (: t-cxr-copy (→ (Values i32 i32 i32 i32 i32)))
       (define (t-cxr-copy)
         (define xs (list 10 20 30 40))
         (define a (car xs))
         (define b (cadr xs))
         (define c (caddr xs))
         (define d (cadddr xs))
         (define e (car (cddr xs)))
         (values a b c d e))
       (: t-cxr-nested-4 (→ (Values i32 i32)))
       (define (t-cxr-nested-4)
         (define deep (list (list (list (list 77))) 1 2 3 4))
         (values (caaaar deep) (car (cddddr deep))))
       (: t-cxr-mixed-linear (→ (Values i32 i32 i32 i32)))
       (define (t-cxr-mixed-linear)
         ;; Only Copy positions are discarded at each step.
         (define b1 (car (list (put (ebox) 1) 99 88)))
         (define b2 (cadr (list 10 (put (ebox) 2) 20)))
         (define b3 (caddr (list 10 20 (put (ebox) 3) 30)))
         (define b4 (cadddr (list 10 20 30 (put (ebox) 4))))
         (values (unbox-i32 b1) (unbox-i32 b2) (unbox-i32 b3) (unbox-i32 b4)))
       (: t-cxr-cdr-linear (→ (Values i32 i32)))
       (define (t-cxr-cdr-linear)
         (define rest (cdr (list 999 (put (ebox) 5) (put (ebox) 6))))
         (define-values (b5 b6) (list->values rest))
         (values (unbox-i32 b5) (unbox-i32 b6)))
       (: t-cxr-view-linear (→ (Values i32 i32 i32)))
       (define (t-cxr-view-linear)
         ;; On View List, all elements are View (Copy), so any cXr is allowed.
         (define xs (list (put (ebox) 10)
                          (list (put (ebox) 20) (put (ebox) 30))))
         (define-values (v1 v2 v3)
           (view (xs)
             (values (box-ref (car xs))
                     (box-ref (caadr xs))
                     (box-ref (cadadr xs)))))
         (define-values (b1 inner) (list->values xs))
         (define-values (b2 b3) (list->values inner))
         (values (i32+ v1 (unbox-i32 b1))
                 (i32+ v2 (unbox-i32 b2))
                 (i32+ v3 (unbox-i32 b3)))))
     (list (cons "t-cxr-copy" (eval-ok '(10 20 30 40 30)))
           (cons "t-cxr-nested-4" (eval-ok '(77 4)))
           (cons "t-cxr-mixed-linear" (eval-ok '(1 2 3 4)))
           (cons "t-cxr-cdr-linear" (eval-ok '(5 6)))
           (cons "t-cxr-view-linear" (eval-ok '(20 40 60))))))

  (test-case "base tier accepts all new List operations"
    (diff!
     '((: t-base-tier (→ (Values i32 i32)))
       (define (t-base-tier)
         (define xs (cons 1 (append (list 2) (append* (list (list 3) (list 4))))))
         (define-values (l r) (split-at (flatten (list xs (list 5))) 2))
         (values (cadr l) (caddr r))))
     (list (cons "t-base-tier" (eval-ok '(2 5))))
     #:tier 'base))

  ;; ------------------------------------------------------------------
  ;; Negative tests
  ;; ------------------------------------------------------------------

  ;; Kernel tier rejections
  (for ([spec (in-list '((cons (cons 1 (list)))
                         (split-at (split-at (list 1 2) 1))
                         (append (append (list 1)))
                         (append* (append* (list (list 1))))
                         (flatten (flatten (list 1)))
                         (car (car (list 1)))
                         (cdr (cdr (list 1)))
                         (cadr (cadr (list 1 2)))
                         (cadddr (cadddr (list 1 2 3 4)))))])
    (match-define (list op expr) spec)
    (reject (format "kernel rejects ~a" op)
            #rx"is not available in pre-racket/kernel"
            `((: bad (→ i32))
              (define (bad) ,expr))
            #:tier 'kernel))

  ;; Reserved name collision rejections
  (reject "cannot define struct named cons"
          #rx"reserved"
          '((struct cons ([x : i32]) #:type-name MyCons)))
  (reject "cannot define function named car"
          #rx"reserved"
          '((: car (→ i32 i32))
            (define (car x) x)))

  ;; split-at negative tests
  (reject "split-at rejects negative constant k"
          #rx"compile-time non-negative integer constant"
          '((: bad (→ (Values (List) (List))))
            (define (bad) (split-at (list 1 2) -1))))
  (reject "split-at rejects non-constant variable k"
          #rx"compile-time non-negative integer constant"
          '((: bad (→ i32 (Values (List) (List))))
            (define (bad k) (split-at (list 1 2) k))))
  (reject "split-at rejects non-constant expression k"
          #rx"compile-time non-negative integer constant"
          '((: bad (→ (Values (List) (List))))
            (define (bad) (split-at (list 1 2) (i32+ 1 0)))))
  (reject "split-at rejects k > n"
          #rx"out of bounds"
          '((: bad (→ (Values (List i32 i32) (List))))
            (define (bad) (split-at (list 1 2) 3))))
  (reject "split-at rejects non-List first argument"
          #rx"List"
          '((: bad (→ (Values (List) (List))))
            (define (bad) (split-at 42 0))))

  ;; append / append* negative tests
  (reject "append rejects non-List argument"
          #rx"List"
          '((: bad (→ (List i32)))
            (define (bad) (append (list 1) 2))))
  (reject "append* rejects 0 arguments"
          #rx"expected at least 1 argument"
          '((: bad (→ (List)))
            (define (bad) (append*))))
  (reject "append* rejects non-List element inside last argument"
          #rx"element 2 of last argument must be a \\(List"
          '((: bad (→ (List i32 i32)))
            (define (bad) (append* (list (list 1) 2)))))
  (reject "append* reports a non-List tail as a syntax error"
          #rx"append\\*: last argument must be a \\(List"
          '((: bad (→ i32 (List)))
            (define (bad x) (append* x))))
  (reject "append* still diagnoses an invalid prefix before a non-List tail"
          #rx"append\\*: argument 1 must be a \\(List"
          '((: bad (→ i32 (List)))
            (define (bad x) (append* 1 x))))
  (reject "append* rejects non-List prefix argument"
          #rx"argument 1 must be a \\(List"
          '((: bad (→ (List i32)))
            (define (bad) (append* 1 (list (list 2))))))

  ;; c[ad]{1,4}r negative tests
  (reject "car rejects empty (List)"
          #rx"empty"
          '((: bad (→ i32))
            (define (bad) (car (list)))))
  (reject "cdr rejects empty (List)"
          #rx"empty"
          '((: bad (→ (List)))
            (define (bad) (cdr (list)))))
  (reject "cadr rejects 1-element List"
          #rx"empty"
          '((: bad (→ i32))
            (define (bad) (cadr (list 1)))))
  (reject "car rejects discarding linear Box tail element"
          #rx"cannot discard non-Copy.*match or split-at"
          '((: bad (→ i32))
            (define (bad) (car (list 1 (put (ebox) 2))))))
  (reject "cdr rejects discarding linear Box head element"
          #rx"cannot discard non-Copy.*match or split-at"
          '((: bad (→ (List i32)))
            (define (bad) (cdr (list (put (ebox) 1) 2)))))
  (reject "cadr rejects discarding linear Box at step 1 (cdr)"
          #rx"cannot discard non-Copy.*match or split-at"
          '((: bad (→ i32))
            (define (bad) (cadr (list (put (ebox) 1) 2)))))
  (reject "cadr rejects discarding linear Box at step 2 (car)"
          #rx"cannot discard non-Copy.*match or split-at"
          '((: bad (→ i32))
            (define (bad) (cadr (list 1 2 (put (ebox) 3))))))
  (reject "caar rejects non-List head"
          #rx"expected a \\(List"
          '((: bad (→ i32))
            (define (bad) (caar (list 1 2)))))
  (reject "View projected by car cannot escape view scope"
          #rx"View|escape"
          '((: bad (→ (List (Box i32) i32) (View (Box i32))))
            (define (bad xs)
              (view (xs) (car xs)))))

  ;; Regression tests for deferred cXr unrestricted checks & dead append/append* reachability
  (test-case "car accepts discarding deferred (View (EBox ?u)) and (List (View (EBox ?u)))"
    (diff!
     '((: demo (→ (Values i32 i32)))
       (define (demo)
         (define eb1 (ebox))
         (define eb2 (ebox))
         (define a (view (eb1) (car (list 41 eb1))))
         (define b (view (eb2) (car (list 42 (list eb2)))))
         (debox (ann eb1 (EBox i32)))
         (debox (ann eb2 (EBox i32)))
         (values a b)))
     (list (cons "demo" (eval-ok '(41 42))))))

  (reject "car rejects discarding deferred linear (List (EBox ?u)) after unification"
          #rx"cannot discard non-Copy.*match or split-at"
          '((: bad (→ Boolean i32))
            (define (bad flag)
              (define eb (ebox))
              (if flag
                  (car (list 1 (list eb)))
                  (begin (debox (ann eb (EBox i32))) 0)))))

  (test-case "append and append* ignore unreachable arguments after diverging (absurd ...)"
    (diff!
     '((: diverge (→ 0))
       (define (diverge) (diverge))
       (: demo (→ (Values i32 i32)))
       (define (demo)
         (define a
           (if #f
               (car (append (ann (absurd (diverge)) (List i32)) (list (ebox))))
               99))
         (define b
           (if #f
               (car (append* (ann (absurd (diverge)) (List i32)) (list (list (ebox)))))
               88))
         (values a b)))
     (list (cons "demo" (eval-ok '(99 88))))))

  (test-case "flatten preserves current and joined SSA versions, including linear leaves"
    (diff!
     '((: flatten-set (→ i32))
       (define (flatten-set)
         (define x 1)
         (set! x 9)
         (car (flatten x)))
       (: flatten-join (→ Boolean i32))
       (define (flatten-join flag)
         (define x 2)
         (if flag (set! x 9) (set! x 16))
         (car (flatten x)))
       (: flatten-both-joins (→ (Values i32 i32)))
       (define (flatten-both-joins)
         (values (flatten-join #t) (flatten-join #f)))
       (: flatten-linear (→ (Values i32 i32)))
       (define (flatten-linear)
         (define x (ann (ebox) (EBox i32)))
         (debox! x)
         (set! x (put (ebox) 31))
         (define b (car (flatten x)))
         (define n (take! b))
         (debox! b)
         (define calls 0)
         (define value (car (flatten (begin (set! calls (i32+ calls 1)) n))))
         (values value calls)))
     (list (cons "flatten-set" (eval-ok '(9)))
           (cons "flatten-both-joins" (eval-ok '(9 16)))
           (cons "flatten-linear" (eval-ok '(31 1)))))))
