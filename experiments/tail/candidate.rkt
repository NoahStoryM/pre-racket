#lang racket/base

(require racket/list
         racket/match
         "../../private/wasm-ir.rkt")

(provide eliminate-self-tail)

;; Input uses instruction lists and WAT-style structured control forms.
(define (eliminate-self-tail fn)
  (match-define (wasm-func id params results locals body) fn)
  (let/ec skip
    (define names (make-hash))
    (define (named? x) (and (symbol? x) (regexp-match? #rx"^[$].+" (symbol->string x))))
    (define (check-name x) (unless (named? x) (skip fn)))
    (define (scan x)
      (when (symbol? x) (hash-set! names (symbol->string x) #t))
      (when (pair? x)
        (match x
          [(list (or 'local.get 'local.set 'local.tee 'br 'br_if) target _ ...)
           (check-name target)]
          [(list 'br_table targets ...)
           (for ([target (in-list targets)] #:break (pair? target))
             (check-name target))]
          [(list (or 'try 'try_table 'catch 'catch_all 'delegate 'throw
                     'br_on_null 'br_on_non_null 'br_on_cast 'br_on_cast_fail
                     'end 'return_call 'return_call_indirect 'return_call_ref) _ ...)
           (skip fn)]
          [_ (void)])
        (for-each scan x)))
    (check-name id)
    (for ([binding (in-list (append params locals))])
      (match binding
        [(list name _) (check-name name)]
        [_ (skip fn)]))
    (for-each scan body)
    (define restart
      (let fresh ([n 0])
        (define name (if (zero? n) "$tail" (format "$tail~a" n)))
        (if (hash-has-key? names name) (fresh (add1 n)) (string->symbol name))))
    (define reset
      (append-map
       (lambda (binding)
         (match-define (list name type) binding)
         (unless (memq type '(i32 i64 f32 f64)) (skip fn))
         (list (list (string->symbol (format "~a.const" type)) 0)
               (list 'local.set name)))
       locals))
    ;; By the time we pop the arguments all their effects have occurred.
    ;; Branching to the loop also discards any unrelated stack prefix.
    (define jump
      (append (for/list ([p (in-list (reverse params))]) (list 'local.set (car p)))
              (list (list 'br restart))))
    (define changed? #f)
    (define (exits? label env)
      (define binding (assq label env))
      (and binding (cdr binding)))
    (define (sequence instructions tail? env)
      (let walk ([xs instructions])
        (cond
          [(null? xs) '()]
          [else
           (define here?
             (match (cdr xs)
               ['() tail?]
               [(cons '(return) _) #t]
               [(cons (list 'br target) _) (exits? target env)]
               [_ #f]))
           (append (rewrite (car xs) here? env) (walk (cdr xs)))])))
    (define (rewrite ins tail? env)
      (match ins
        [(list 'call (== id))
         #:when tail?
         (set! changed? #t)
         jump]
        [(list (and kind (or 'if 'loop 'block)) parts ...)
         (define label (and (pair? parts) (named? (car parts)) (car parts)))
         (define-values (annotations code)
           (splitf-at (if label (cdr parts) parts)
                      (lambda (x) (and (pair? x) (eq? (car x) 'result)))))
         (define full? (and tail? (equal? results (append-map cdr annotations))))
         ;; Even a non-exiting binding shadows an outer exit of the same name.
         (define inner (if label (cons (cons label (and full? (not (eq? kind 'loop)))) env) env))
         (define rewritten
           (if (eq? kind 'if)
               (match code
                 [(list (list 'then yes ...) (list 'else no ...))
                  (list (cons 'then (sequence yes full? inner))
                                      (cons 'else (sequence no full? inner)))]
                 [(list (list 'then yes ...))
                  (list (cons 'then (sequence yes full? inner)))]
                 [_ (skip fn)])
               (sequence code full? inner)))
         (list (append (if label (list kind label) (list kind)) annotations rewritten))]
        [(list (or 'type 'param 'then 'else) _ ...) (skip fn)]
        [(list (? symbol? op) immediates ...)
         (when (or (ormap list? immediates)
                   (not (or (memq op '(call return br br_if br_table nop unreachable
                                             drop select local.get local.set local.tee
                                             global.get global.set memory.size memory.grow
                                             memory.copy memory.fill))
                            (regexp-match? #rx"^[if](32|64)[.]" (symbol->string op)))))
           (skip fn))
         (list ins)]
        [_ (skip fn)]))
    (define transformed (sequence body #t '()))
    (if changed?
        (struct-copy wasm-func fn
                     [body (list (append (list 'loop restart)
                                         (if (null? results) '() (list (cons 'result results)))
                                         reset transformed))])
        fn)))
