#lang racket/base

(require racket/match
         "../phase1-signature.rkt"
         "../refine.rkt")

(provide prove-word-clause word-clause-fact)

(define word-mod (expt 2 32))
(define (proved? gamma goal) (eq? (refine-prove gamma goal) 'proved))

;; Adapt the restricted word terms to the signed affine oracle. Closed terms
;; always use machine arithmetic. Open arithmetic is translated only after a
;; range proof; #f denotes an unsupported derivation, not logical false.
(define (word-clause-fact term inputs outputs gamma)
  (define (lookup ref)
    (define snapshots (if (eq? (position-side ref) 'in) inputs outputs))
    (list-ref snapshots (position-index ref)))
  (define (word t)
    (match t
      [(? exact-integer? k) (lin-const k)]
      [(? position? ref) (lookup ref)]
      [`(,op ,a ,b)
       (define x (word a))
       (define y (word b))
       (and x y
            (let* ([sum ((if (eq? op 'i32+) lin-add lin-sub) x y)]
                   [constant (lin-constant? sum)])
              (cond [constant (lin-const (signed-word constant))]
                    [(proved? gamma (pred-and (pred-cmp '>= sum (lin-const S32-MIN))
                                              (pred-cmp '<= sum (lin-const S32-MAX))))
                     sum]
                    [else #f])))]))
  (define (unsigned e)
    (define k (lin-constant? e))
    (cond [k (lin-const (modulo k word-mod))]
          [(proved? gamma (pred-cmp '>= e (lin-const 0))) e]
          [(proved? gamma (pred-cmp '< e (lin-const 0))) (lin-add e (lin-const word-mod))]
          [else #f]))
  ;; Return an option wrapped in a pair because #f is also a valid predicate.
  (let loop ([p term])
    (match p
      [(? boolean?) (list p)]
      [`(not ,q)
       (define got (loop q))
       (and got (list (pred-not (car got))))]
      [`(,op ,qs ...) #:when (memq op '(and or))
       (define got (map loop qs))
       (and (andmap values got)
            (list (apply (if (eq? op 'and) pred-and pred-or) (map car got))))]
      [`(,op ,a ,b)
       (define ua? (memq op '(u32< u32<= u32> u32>=)))
       (define x0 (word a))
       (define y0 (word b))
       (define x (if (and x0 ua?) (unsigned x0) x0))
       (define y (if (and y0 ua?) (unsigned y0) y0))
       (and x y
            (list (pred-cmp (case op
                              [(i32=) '=] [(i32!=) '!=]
                              [(s32< u32<) '<] [(s32<= u32<=) '<=]
                              [(s32> u32>) '>] [(s32>= u32>=) '>=])
                            x y)))])))

(define (prove-word-clause c inputs outputs gamma context
                          #:site [site #f] #:input-labels [labels #f])
  (define (rename-inputs term)
    (match term
      [(position 'in i) (list-ref labels i)]
      [(? list?) (map rename-inputs term)]
      [_ term]))
  (define displayed
    (if labels (rename-inputs (clause-term c)) (syntax->datum (clause-source c))))
  (define fact (word-clause-fact (clause-term c) inputs outputs gamma))
  (define verdict (if fact (refine-prove gamma (car fact)) 'unknown))
  (unless (eq? verdict 'proved)
    (raise-syntax-error 'pre-racket
                        (format "~a: refinement failed (~a): ~s"
                                context verdict displayed)
                        (or site (clause-source c))))
  (car fact))
