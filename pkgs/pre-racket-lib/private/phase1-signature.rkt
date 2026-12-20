#lang racket/base

(require racket/list racket/match)

(provide (struct-out call-contract)
         (struct-out clause)
         (struct-out position)
         parse-phase1-clause phase1-result-refine?
         signed-word normalize-closed-word-predicate)

;; A contract annotates the same fixed-arity, flattened signature understood
;; by all consumers of signature-parts. Positional references never survive
;; as lexical source names; clause source and labels are diagnostic only.
(struct call-contract (arrow inputs outputs labels) #:transparent)
(struct clause (term source) #:transparent)
(struct position (side index sort) #:transparent)

(define word-mod (expt 2 32))
(define signed-limit (expt 2 31))
(define (signed-word n)
  (define u (modulo n word-mod))
  (if (>= u signed-limit) (- u word-mod) u))

(define (i32-literal? n)
  (and (exact-integer? n) (<= (- signed-limit) n (sub1 word-mod))))

;; The context is a list of (identifier . position) pairs, nearest first.
;; The expected observation sort is checked before proof substitution.
;; No term can evaluate a user call.
(define (parse-phase1-clause source env)
  (define (fail message site)
    (raise-syntax-error 'pre-racket message source site))
  (define (observe stx sort)
    (define found
      (for/or ([binding (in-list env)])
        (and (bound-identifier=? stx (car binding)) (cdr binding))))
    (unless (and found (eq? (position-sort found) sort))
      (fail (format "Refine predicate: unbound or non-~a observation ~a" sort (syntax-e stx)) stx))
    found)
  (define (word stx)
    (define d (syntax-e stx))
    (cond
      [(i32-literal? d) (signed-word d)]
      [(identifier? stx) (observe stx 'i32)]
      [else
       (match (syntax->list stx)
         [(list op a b) #:when (memq (syntax-e op) '(i32+ i32-))
          (list (syntax-e op) (word a) (word b))]
         [_ (fail "Refine predicate: expected an i32 literal, snapshot, or i32+/i32- expression" stx)])]))
  (define (pred stx)
    (match (syntax-e stx)
      [(? boolean? b) b]
      [_ #:when (identifier? stx) (observe stx 'Boolean)]
      [_
       (match (syntax->list stx)
         [(list op a b) #:when (memq (syntax-e op) '(i32= i32!= s32< s32<= s32> s32>= u32< u32<= u32> u32>=))
          (list (syntax-e op) (word a) (word b))]
         [(list op args ...) #:when (memq (syntax-e op) '(and or))
          (cons (syntax-e op) (map pred args))]
         [(list op a) #:when (eq? (syntax-e op) 'not) (list 'not (pred a))]
         [_ (fail "Refine predicate: unsupported Phase 1 machine predicate" stx)])]))
  (clause (pred source) source))

(define (phase1-result-refine? stx)
  (match (syntax->list stx)
    [(list head bindings _)
     (and (eq? (syntax-e head) 'Refine)
          (let ([bs (syntax->list bindings)])
            (and bs (pair? bs) (syntax->list (car bs)) #t)))]
    [_ #f]))

;; Stateless standalone i32 aliases need no tuple contract. Signed comparisons
;; and bit equality of plain words may reuse the existing signed solver.
;; i32+/i32- must go through the checked word-clause path instead.
(define (normalize-closed-word-predicate predicate source)
  (define (word d)
    (cond [(i32-literal? d) (signed-word d)]
          [(symbol? d) d]
          [else
           (raise-syntax-error 'pre-racket
                               "standalone Refine: only plain i32 observations are supported; use a named Π contract for machine arithmetic"
                               source)]))
  (let loop ([p predicate])
    (match p
      [(? boolean?) p]
      [`(,op ,args ...) #:when (memq op '(and or))
       (cons op (map loop args))]
      [`(not ,arg) `(not ,(loop arg))]
      [`(,op ,a ,b) #:when (memq op '(i32= i32!= s32< s32<= s32> s32>=))
       (list (case op
               [(i32=) '=] [(i32!=) '!=] [(s32<) '<] [(s32<=) '<=] [(s32>) '>] [(s32>=) '>=])
             (word a) (word b))]
      [_
       (raise-syntax-error 'pre-racket
                           "standalone Refine: expected signed comparison or i32 bit equality of plain words"
                           source)])))
