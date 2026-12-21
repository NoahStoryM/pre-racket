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
(define (parse-phase1-clause source env #:nat [parse-static-nat #f])
  (define (fail message site)
    (raise-syntax-error 'pre-racket message source site))
  (define (binding-for stx)
    (for/or ([binding (in-list env)])
      (and (bound-identifier=? stx (car binding)) binding)))
  (define (observe stx sort)
    (define found (cond [(binding-for stx) => cdr] [else #f]))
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
         [(list op c a b) #:when (eq? (syntax-e op) 'if)
          (list 'if (pred c) (word a) (word b))]
         [(list op a b) #:when (memq (syntax-e op) '(i32+ i32-))
          (list (syntax-e op) (word a) (word b))]
         [_ (fail "Refine predicate: expected an i32 literal, snapshot, if, or i32+/i32- expression" stx)])]))
  (define (nat stx)
    (match (syntax->list stx)
      [(list op a) #:when (eq? (syntax-e op) 'u32->nat)
       (unless (or (identifier? a) (i32-literal? (syntax-e a)))
         (fail "u32->nat: expected an already evaluated i32 observation or literal" a))
       (list 'u32->nat (word a))]
      [(list op a b rest ...) #:when (eq? (syntax-e op) '+)
       (for/fold ([sum (list '+ (nat a) (nat b))]) ([e (in-list rest)])
         (list '+ sum (nat e)))]
      [_ #:when (and (identifier? stx) (binding-for stx))
       (fail "Refine predicate: runtime observations in Nat comparisons require u32->nat" stx)]
      [_ (list 'static-nat (parse-static-nat stx))]))
  (define (pred stx)
    (match (syntax-e stx)
      [(? boolean? b) b]
      [_ #:when (identifier? stx) (observe stx 'Boolean)]
      [_
       (match (syntax->list stx)
         [(list op c a b) #:when (eq? (syntax-e op) 'if)
          (list 'if (pred c) (pred a) (pred b))]
         [(list op a b) #:when (eq? (syntax-e op) 'boolean=?)
          (list 'boolean=? (pred a) (pred b))]
         [(list op a b) #:when (memq (syntax-e op) '(i32= i32!= s32< s32<= s32> s32>= u32< u32<= u32> u32>=))
          (list (syntax-e op) (word a) (word b))]
         [(list op a b) #:when (and parse-static-nat (memq (syntax-e op) '(= < <= > >=)))
          (list 'nat-cmp (syntax-e op) (nat a) (nat b))]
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

;; Ordinary scalar refinements use the same sorted conditionals but retain the
;; existing plain-word dialect; i32+/i32- require a scoped word clause.
(define (normalize-closed-word-predicate predicate source)
  (define (word d)
    (cond [(i32-literal? d) (signed-word d)]
          [(symbol? d) d]
          [(match d [`(if ,_ ,_ ,_) #t] [_ #f])
           (match-define `(if ,c ,a ,b) d)
           `(if ,(loop c) ,(word a) ,(word b))]
          [else
           (raise-syntax-error 'pre-racket
                               "standalone Refine: only plain i32 observations are supported; use a named Π contract for machine arithmetic"
                               source)]))
  (define (loop p)
    (match p
      [(? boolean?) p]
      [`(,op ,args ...) #:when (memq op '(and or))
       (cons op (map loop args))]
      [`(not ,arg) `(not ,(loop arg))]
      [`(if ,c ,a ,b) `(if ,(loop c) ,(loop a) ,(loop b))]
      [`(boolean=? ,a ,b) `(boolean=? ,(loop a) ,(loop b))]
      [(? symbol?) p]
      [`(,op ,a ,b) #:when (memq op '(= < <= > >=))
       ;; Naked comparison syntax here is Nat-sorted, not the old implicit
       ;; word/index comparison. Keep it separate until both sides are checked.
       `(nat-cmp ,op ,a ,b)]
      [`(,op ,a ,b) #:when (memq op '(i32= i32!= s32< s32<= s32> s32>=))
       (list (case op
               [(i32=) '=] [(i32!=) '!=] [(s32<) '<] [(s32<=) '<=] [(s32>) '>] [(s32>=) '>=])
             (word a) (word b))]
      [_
       (raise-syntax-error 'pre-racket
                           "standalone Refine: expected signed comparison or i32 bit equality of plain words"
                           source)]))
  (loop predicate))
