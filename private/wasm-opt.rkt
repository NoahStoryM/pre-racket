#lang racket/base

(require racket/list
         racket/match
         racket/set
         "wasm-ir.rkt")

(provide optimize-wasm-module
         current-wasm-opt?)

;; Controls whether lower-to-wasm runs the Wasm IR optimization pipeline.
(define current-wasm-opt? (make-parameter #t))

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

;; Pass 1: Self-Tail-Recursion -> Wasm MVP (loop $tail ...) + (br $tail).
;;
;; Strictly rewrites self-calls `(call fn-id)` that are in tail position of `fn`:
;;   - at the end of the function body, or
;;   - immediately followed by `(br lbl)` where `lbl` is an enclosing `block`
;;     label whose exit is in tail position of `fn`, or
;;   - inside tail-position `if` / `block` / `loop` branches.
;; Non-tail self-calls and mutual recursion remain untouched.
;; Arguments are already evaluated on the Wasm operand stack before `(call fn-id)`,
;; so popping them into `fn`'s parameter locals in reverse order (`p_{k-1} ... p_0`)
;; performs an exact parallel assignment with zero extra locals.
(define (optimize-self-tail-recursion fn)
  (match-define (wasm-func fn-id params results locals body) fn)
  (define param-sets
    (for/list ([p (in-list (reverse params))])
      `(local.set ,(car p))))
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
            (define replacement (append param-sets `((br ,loop-label))))
            ;; If the immediately following instruction is the tail `(br lbl)` that
            ;; this call was feeding into, drop that dead branch.
            (define next-rest
              (match rest
                [`((br ,lbl) ,more ...) #:when (set-member? tail-labels lbl) more]
                [_ rest]))
            (loop next-rest (append (reverse replacement) acc))]
           [`(if (result ,r ...) (then ,t ...) (else ,e ...))
            (define t* (rewrite-seq t ins-tail? tail-labels))
            (define e* (rewrite-seq e ins-tail? tail-labels))
            (loop rest (cons `(if (result ,@r) (then ,@t*) (else ,@e*)) acc))]
           [`(if (then ,t ...) (else ,e ...))
            (define t* (rewrite-seq t ins-tail? tail-labels))
            (define e* (rewrite-seq e ins-tail? tail-labels))
            (loop rest (cons `(if (then ,@t*) (else ,@e*)) acc))]
           [`(if (then ,t ...))
            (define t* (rewrite-seq t ins-tail? tail-labels))
            (loop rest (cons `(if (then ,@t*)) acc))]
           [`(block ,lbl (result ,r ...) ,b ...)
            (define inner-labels
              (if ins-tail? (set-add tail-labels lbl) (set-remove tail-labels lbl)))
            (define b* (rewrite-seq b ins-tail? inner-labels))
            (loop rest (cons `(block ,lbl (result ,@r) ,@b*) acc))]
           [`(block ,lbl ,b ...)
            (define inner-labels
              (if ins-tail? (set-add tail-labels lbl) (set-remove tail-labels lbl)))
            (define b* (rewrite-seq b ins-tail? inner-labels))
            (loop rest (cons `(block ,lbl ,@b*) acc))]
           [`(loop ,lbl (result ,r ...) ,b ...)
            (define b* (rewrite-seq b ins-tail? (set-remove tail-labels lbl)))
            (loop rest (cons `(loop ,lbl (result ,@r) ,@b*) acc))]
           [`(loop ,lbl ,b ...)
            (define b* (rewrite-seq b ins-tail? (set-remove tail-labels lbl)))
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
      fn))

(define (optimize-wasm-module mod)
  (unless (wasm-module? mod)
    (raise-argument-error 'optimize-wasm-module "wasm-module?" mod))
  (match-define (wasm-module memory globals functions exports) mod)
  (wasm-module memory
               globals
               (map optimize-self-tail-recursion functions)
               exports))
