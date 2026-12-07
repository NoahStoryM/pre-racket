#lang racket/base

(require racket/list
         racket/match
         racket/set
         "wasm-ir.rkt")

(provide optimize-wasm-module
         current-wasm-opt?)

;; Controls whether lower-to-wasm runs the Wasm IR optimization pipeline.
(define current-wasm-opt? (make-parameter #t))

;; Check whether a function uses numeric (non-symbolic) local indices or branch depths
;; (or anonymous params/locals). Wrapping a function in `(loop $tail ...)` shifts
;; relative numeric branch depths, and numeric local indices bypass symbolic local
;; definite-assignment tracking, so such functions are left untouched.
(define (uses-numeric-indices? params locals body)
  (or (ormap (λ (p) (not (symbol? (car p)))) params)
      (ormap (λ (l) (not (symbol? (car l)))) locals)
      (let walk ([xs body])
        (for/or ([ins (in-list xs)])
          (match ins
            [(or `(local.get ,loc) `(local.set ,loc) `(local.tee ,loc))
             (not (symbol? loc))]
            [(or `(br ,lbl) `(br_if ,lbl))
             (not (symbol? lbl))]
            [`(br_table ,targets ...)
             (ormap (λ (t) (not (symbol? t))) targets)]
            [`(block ,lbl (result ,_ ...) ,b ...)
             (or (not (symbol? lbl)) (walk b))]
            [`(block ,lbl ,b ...)
             (or (not (symbol? lbl)) (walk b))]
            [`(loop ,lbl (result ,_ ...) ,b ...)
             (or (not (symbol? lbl)) (walk b))]
            [`(loop ,lbl ,b ...)
             (or (not (symbol? lbl)) (walk b))]
            [`(if (result ,_ ...) (then ,t ...) (else ,e ...))
             (or (walk t) (walk e))]
            [`(if (then ,t ...) (else ,e ...))
             (or (walk t) (walk e))]
            [`(if (then ,t ...))
             (walk t)]
            [_ #f])))))

;; Collect all structured control-flow labels currently used in an instruction tree.
(define (collect-labels instrs)
  (define seen (mutable-seteq))
  (let walk ([xs instrs])
    (for ([ins (in-list xs)])
      (match ins
        [`(block ,lbl (result ,_ ...) ,b ...)
         (set-add! seen lbl)
         (walk b)]
        [`(block ,lbl ,b ...)
         (set-add! seen lbl)
         (walk b)]
        [`(loop ,lbl (result ,_ ...) ,b ...)
         (set-add! seen lbl)
         (walk b)]
        [`(loop ,lbl ,b ...)
         (set-add! seen lbl)
         (walk b)]
        [`(if (result ,_ ...) (then ,t ...) (else ,e ...))
         (walk t)
         (walk e)]
        [`(if (then ,t ...) (else ,e ...))
         (walk t)
         (walk e)]
        [`(if (then ,t ...))
         (walk t)]
        [_ (void)])))
  seen)

(define (fresh-loop-label existing)
  (if (not (set-member? existing '$tail))
      '$tail
      (let loop ([i 0])
        (define cand (string->symbol (format "$tail~a" i)))
        (if (set-member? existing cand)
            (loop (add1 i))
            cand))))

;; Conservative definite-assignment analysis over non-parameter locals.
;; Returns the set of declared non-parameter locals that may be read before being
;; written on some control-flow path from function entry. Such locals rely on Wasm's
;; zero-initialization on function entry and must be reset to zero before a tail-loop
;; backedge.
(define (locals-needing-reset body non-param-set)
  (define needs-reset (mutable-seteq))
  (define (walk instrs assigned)
    (for/fold ([assigned assigned]) ([ins (in-list instrs)])
      (match ins
        [`(local.get ,loc)
         (when (and (set-member? non-param-set loc)
                    (not (set-member? assigned loc)))
           (set-add! needs-reset loc))
         assigned]
        [(or `(local.set ,loc) `(local.tee ,loc))
         (if (set-member? non-param-set loc)
             (set-add assigned loc)
             assigned)]
        [`(if (result ,_ ...) (then ,t ...) (else ,e ...))
         (set-intersect (walk t assigned) (walk e assigned))]
        [`(if (then ,t ...) (else ,e ...))
         (set-intersect (walk t assigned) (walk e assigned))]
        [`(if (then ,t ...))
         (walk t assigned)
         assigned]
        [`(block ,_ (result ,_ ...) ,b ...)
         (walk b assigned)
         assigned]
        [`(block ,_ ,b ...)
         (walk b assigned)
         assigned]
        [`(loop ,_ (result ,_ ...) ,b ...)
         (walk b assigned)
         assigned]
        [`(loop ,_ ,b ...)
         (walk b assigned)
         assigned]
        [_ assigned])))
  (walk body (seteq))
  needs-reset)

(define (zero-const-for-type ty)
  (case ty
    [(i32) '(i32.const 0)]
    [(i64) '(i64.const 0)]
    [(f32) '(f32.const 0)]
    [(f64) '(f64.const 0)]
    [else (error 'optimize-wasm-module "unsupported local type for zero-reset: ~s" ty)]))

;; Pass 1: Self-Tail-Recursion -> Wasm MVP (loop $tail ...) + (br $tail).
;;
;; Input contract: operates on symbolic Wasm IR (named params/locals and symbolic
;; branch/block/loop labels, as emitted by `private/lower.rkt`). Functions containing
;; numeric local indices or numeric branch depths are skipped unchanged.
;;
;; Strictly rewrites self-calls `(call fn-id)` that are in tail position of `fn`:
;;   - at the end of the function body (or inside a tail-position `if` / `block` / `loop`
;;     whose result type vector matches `fn`'s full result vector `results`), or
;;   - immediately followed by `(return)` or `(br lbl)` where `lbl` is an enclosing
;;     tail-position `block` whose result vector matches `fn`'s full `results`.
;; Non-tail self-calls, partial-result trailing blocks, and mutual recursion remain untouched.
;; Arguments are already evaluated on the Wasm operand stack before `(call fn-id)`,
;; so popping them into `fn`'s parameter locals in reverse order (`p_{k-1} ... p_0`)
;; performs an exact parallel assignment with zero extra locals. Any non-parameter
;; local that may be read before assignment is reset to zero before `(br $tail)` to
;; preserve Wasm's per-invocation zero-initialization semantics.
(define (optimize-self-tail-recursion fn)
  (match-define (wasm-func fn-id params results locals body) fn)
  (cond
    [(uses-numeric-indices? params locals body) fn]
    [else
     (define param-sets
       (for/list ([p (in-list (reverse params))])
         `(local.set ,(car p))))
     (define non-param-set
       (for/seteq ([l (in-list locals)]) (car l)))
     (define needs-reset (locals-needing-reset body non-param-set))
     (define local-resets
       (append*
        (for/list ([l (in-list locals)] #:when (set-member? needs-reset (car l)))
          (list (zero-const-for-type (cadr l))
                `(local.set ,(car l))))))
     (define loop-label (fresh-loop-label (collect-labels body)))
     (define rewritten? #f)

     (define (tail-branch? rest tail-labels)
       (match rest
         [`((br ,lbl) ,_ ...) (set-member? tail-labels lbl)]
         [`((return) ,_ ...) #t]
         [_ #f]))

     (define (rewrite-seq instrs in-tail? tail-labels)
       (let loop ([xs instrs] [acc '()])
         (match xs
           ['() (reverse acc)]
           [(cons ins rest)
            (define followed-by-tail-br? (tail-branch? rest tail-labels))
            (define ins-tail?
              (or (and (null? rest) in-tail?)
                  followed-by-tail-br?))
            (match ins
              [`(call ,callee)
               #:when (and ins-tail? (eq? callee fn-id))
               (set! rewritten? #t)
               (define replacement (append param-sets local-resets `((br ,loop-label))))
               ;; If the immediately following instruction is the tail `(br lbl)` or `(return)`
               ;; that this call was feeding into, drop that dead transfer.
               (define next-rest
                 (match rest
                   [`((br ,lbl) ,more ...) #:when (set-member? tail-labels lbl) more]
                   [`((return) ,more ...) more]
                   [_ rest]))
               (loop next-rest (append (reverse replacement) acc))]
              [`(if (result ,r ...) (then ,t ...) (else ,e ...))
               (define child-tail? (and ins-tail? (equal? r results)))
               (define t* (rewrite-seq t child-tail? tail-labels))
               (define e* (rewrite-seq e child-tail? tail-labels))
               (loop rest (cons `(if (result ,@r) (then ,@t*) (else ,@e*)) acc))]
              [`(if (then ,t ...) (else ,e ...))
               (define child-tail? (and ins-tail? (null? results)))
               (define t* (rewrite-seq t child-tail? tail-labels))
               (define e* (rewrite-seq e child-tail? tail-labels))
               (loop rest (cons `(if (then ,@t*) (else ,@e*)) acc))]
              [`(if (then ,t ...))
               (define child-tail? (and ins-tail? (null? results)))
               (define t* (rewrite-seq t child-tail? tail-labels))
               (loop rest (cons `(if (then ,@t*)) acc))]
              [`(block ,lbl (result ,r ...) ,b ...)
               (define child-tail? (and ins-tail? (equal? r results)))
               (define inner-labels
                 (if child-tail? (set-add tail-labels lbl) (set-remove tail-labels lbl)))
               (define b* (rewrite-seq b child-tail? inner-labels))
               (loop rest (cons `(block ,lbl (result ,@r) ,@b*) acc))]
              [`(block ,lbl ,b ...)
               (define child-tail? (and ins-tail? (null? results)))
               (define inner-labels
                 (if child-tail? (set-add tail-labels lbl) (set-remove tail-labels lbl)))
               (define b* (rewrite-seq b child-tail? inner-labels))
               (loop rest (cons `(block ,lbl ,@b*) acc))]
              [`(loop ,lbl (result ,r ...) ,b ...)
               (define child-tail? (and ins-tail? (equal? r results)))
               (define b* (rewrite-seq b child-tail? (set-remove tail-labels lbl)))
               (loop rest (cons `(loop ,lbl (result ,@r) ,@b*) acc))]
              [`(loop ,lbl ,b ...)
               (define child-tail? (and ins-tail? (null? results)))
               (define b* (rewrite-seq b child-tail? (set-remove tail-labels lbl)))
               (loop rest (cons `(loop ,lbl ,@b*) acc))]
              [_
               (loop rest (cons ins acc))])])))

     (define body* (rewrite-seq body #t (seteq)))
     (if rewritten?
         (let ([wrapped
                (if (null? results)
                    `((loop ,loop-label ,@body*))
                    `((loop ,loop-label (result ,@results) ,@body*)))])
           (wasm-func fn-id params results locals wrapped))
         fn)]))

(define (optimize-wasm-module mod)
  (unless (wasm-module? mod)
    (raise-argument-error 'optimize-wasm-module "wasm-module?" mod))
  (match-define (wasm-module memory globals functions exports) mod)
  (wasm-module memory
               globals
               (map optimize-self-tail-recursion functions)
               exports))
