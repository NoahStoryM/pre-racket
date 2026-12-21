#lang racket/base

(require racket/list racket/match)

(provide (struct-out call-contract)
         (struct-out clause)
         (struct-out position)
         parse-phase1-clause parse-refine-predicate phase1-result-refine?
         signed-word word-comparison->operator)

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

(define (word-comparison->operator op)
  (case op
    [(i32=) '=] [(i32!=) '!=]
    [(s32< u32<) '<] [(s32<= u32<=) '<=]
    [(s32> u32>) '>] [(s32>= u32>=) '>=] [else #f]))

;; One sorted grammar for modern Refine. Binding resolution belongs to the
;; surrounding value or signature, not to logical operators. The narrower
;; value profile intentionally does not admit open machine arithmetic or
;; unsigned machine comparisons (the legacy affine spelling is separate).
(define (parse-refine-predicate source observe observation-bound? parse-static-nat
                                #:signature? [signature? #f]
                                #:check-projection [check-projection void])
  (define (fail message site)
    (raise-syntax-error 'pre-racket message source site))
  (define (word stx)
    (define d (syntax-e stx))
    (cond
      [(i32-literal? d) (signed-word d)]
      [(identifier? stx) (observe stx 'i32)]
      [else
       (match (syntax->list stx)
         [(list op c a b) #:when (eq? (syntax-e op) 'if)
          (list 'if (pred c) (word a) (word b))]
         [(list op a b) #:when (and signature? (memq (syntax-e op) '(i32+ i32-)))
          (list (syntax-e op) (word a) (word b))]
         [_ (fail (if signature?
                      "Refine predicate: expected an i32 literal, snapshot, if, or i32+/i32- expression"
                      "standalone Refine: only plain i32 observations are supported; use a named Π contract for machine arithmetic")
                  stx)])]))
  (define (nat stx)
    (match (syntax->list stx)
      [(list op a) #:when (eq? (syntax-e op) 'u32->nat)
       (unless (or (identifier? a) (i32-literal? (syntax-e a)))
         (fail "u32->nat: expected an already evaluated i32 observation or literal" a))
       (check-projection a)
       (list 'u32->nat (word a))]
      [(list op a b rest ...) #:when (eq? (syntax-e op) '+)
       (for/fold ([sum (list '+ (nat a) (nat b))]) ([e (in-list rest)])
         (list '+ sum (nat e)))]
      [_ #:when (and (identifier? stx) (observation-bound? stx))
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
         [(list op a b)
          #:when (or (memq (syntax-e op) '(i32= i32!= s32< s32<= s32> s32>=))
                     (and signature? (memq (syntax-e op) '(u32< u32<= u32> u32>=))))
          (list (syntax-e op) (word a) (word b))]
         [(list op a b) #:when (and parse-static-nat (memq (syntax-e op) '(= < <= > >=)))
          (list 'nat-cmp (syntax-e op) (nat a) (nat b))]
         [(list op args ...) #:when (memq (syntax-e op) '(and or))
          (cons (syntax-e op) (map pred args))]
         [(list op a) #:when (eq? (syntax-e op) 'not) (list 'not (pred a))]
         [_ (fail (if signature?
                      "Refine predicate: unsupported Phase 1 machine predicate"
                      "standalone Refine: expected signed comparison or i32 bit equality of plain words")
                  stx)])]))
  (pred source))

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
  (clause (parse-refine-predicate source observe binding-for parse-static-nat
                                 #:signature? #t)
          source))

(define (phase1-result-refine? stx)
  (match (syntax->list stx)
    [(list head bindings _)
     (and (eq? (syntax-e head) 'Refine)
          (let ([bs (syntax->list bindings)])
            (and bs (pair? bs) (syntax->list (car bs)) #t)))]
    [_ #f]))
