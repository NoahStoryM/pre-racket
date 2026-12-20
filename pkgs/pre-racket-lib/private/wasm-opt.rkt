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

;; Collect read (`local.get`) and write (`local.set`/`local.tee`) counts per local.
(define (collect-local-stats instrs)
  (define reads (make-hasheq))
  (define writes (make-hasheq))
  (let walk ([xs instrs])
    (for ([ins (in-list xs)])
      (match ins
        [`(local.get ,loc)
         (hash-update! reads loc add1 0)]
        [(or `(local.set ,loc) `(local.tee ,loc))
         (hash-update! writes loc add1 0)]
        [`(if (result ,_ ...) (then ,t ...) (else ,e ...))
         (walk t)
         (walk e)]
        [`(if (then ,t ...) (else ,e ...))
         (walk t)
         (walk e)]
        [`(if (then ,t ...))
         (walk t)]
        [`(block ,_ (result ,_ ...) ,b ...)
         (walk b)]
        [`(block ,_ ,b ...)
         (walk b)]
        [`(loop ,_ (result ,_ ...) ,b ...)
         (walk b)]
        [`(loop ,_ ,b ...)
         (walk b)]
        [_ (void)])))
  (values reads writes))

;; Collect the set of locals written anywhere inside an instruction sequence.
(define (written-locals-in instrs)
  (define written (mutable-seteq))
  (let walk ([xs instrs])
    (for ([ins (in-list xs)])
      (match ins
        [(or `(local.set ,loc) `(local.tee ,loc))
         (set-add! written loc)]
        [`(if (result ,_ ...) (then ,t ...) (else ,e ...))
         (walk t)
         (walk e)]
        [`(if (then ,t ...) (else ,e ...))
         (walk t)
         (walk e)]
        [`(if (then ,t ...))
         (walk t)]
        [`(block ,_ (result ,_ ...) ,b ...)
         (walk b)]
        [`(block ,_ ,b ...)
         (walk b)]
        [`(loop ,_ (result ,_ ...) ,b ...)
         (walk b)]
        [`(loop ,_ ,b ...)
         (walk b)]
        [_ (void)])))
  (for/seteq ([x (in-set written)]) x))

(define (drop-local env loc)
  (for/hasheq ([(k v) (in-hash env)]
               #:unless (or (eq? k loc) (eq? v loc)))
    (values k v)))

(define (drop-clobbered env clobbered)
  (for/hasheq ([(k v) (in-hash env)]
               #:unless (or (set-member? clobbered k)
                            (set-member? clobbered v)))
    (values k v)))

;; Straight-line single-assignment copy propagation.
;; Records `t -> a` on `(local.get a) (local.set t)` when `t` is a non-parameter
;; local written exactly once in the function, and substitutes `(local.get t)` ->
;; `(local.get a)` only while `a` has not been reassigned. Across `if`/`block`/`loop`,
;; any mapping whose key or source is written anywhere inside the structured construct
;; is conservatively invalidated before entering and after exiting, and mappings
;; introduced inside a structured construct never escape it.
(define (propagate-copies instrs writes param-set)
  (define (walk xs env)
    (let loop ([xs xs] [env env] [acc '()])
      (match xs
        ['() (reverse acc)]
        [(list* `(local.get ,a) `(local.set ,t) rest)
         (define a* (hash-ref env a a))
         (define env1 (drop-local env t))
         (define env2
           (if (and (not (set-member? param-set t))
                    (not (eq? t a*))
                    (= (hash-ref writes t 0) 1))
               (hash-set env1 t a*)
               env1))
         (loop rest env2 (list* `(local.set ,t) `(local.get ,a*) acc))]
        [(list* `(local.get ,a) `(local.tee ,t) rest)
         (define a* (hash-ref env a a))
         (define env1 (drop-local env t))
         (define env2
           (if (and (not (set-member? param-set t))
                    (not (eq? t a*))
                    (= (hash-ref writes t 0) 1))
               (hash-set env1 t a*)
               env1))
         (loop rest env2 (list* `(local.tee ,t) `(local.get ,a*) acc))]
        [(cons ins rest)
         (match ins
           [`(local.get ,loc)
            (loop rest env (cons `(local.get ,(hash-ref env loc loc)) acc))]
           [(or `(local.set ,loc) `(local.tee ,loc))
            (loop rest (drop-local env loc) (cons ins acc))]
           [`(if (result ,r ...) (then ,t ...) (else ,e ...))
            (define clob (set-union (written-locals-in t) (written-locals-in e)))
            (define safe-env (drop-clobbered env clob))
            (loop rest safe-env
                  (cons `(if (result ,@r) (then ,@(walk t safe-env)) (else ,@(walk e safe-env))) acc))]
           [`(if (then ,t ...) (else ,e ...))
            (define clob (set-union (written-locals-in t) (written-locals-in e)))
            (define safe-env (drop-clobbered env clob))
            (loop rest safe-env
                  (cons `(if (then ,@(walk t safe-env)) (else ,@(walk e safe-env))) acc))]
           [`(if (then ,t ...))
            (define clob (written-locals-in t))
            (define safe-env (drop-clobbered env clob))
            (loop rest safe-env (cons `(if (then ,@(walk t safe-env))) acc))]
           [`(block ,lbl (result ,r ...) ,b ...)
            (define clob (written-locals-in b))
            (define safe-env (drop-clobbered env clob))
            (loop rest safe-env (cons `(block ,lbl (result ,@r) ,@(walk b safe-env)) acc))]
           [`(block ,lbl ,b ...)
            (define clob (written-locals-in b))
            (define safe-env (drop-clobbered env clob))
            (loop rest safe-env (cons `(block ,lbl ,@(walk b safe-env)) acc))]
           [`(loop ,lbl (result ,r ...) ,b ...)
            (define clob (written-locals-in b))
            (define safe-env (drop-clobbered env clob))
            (loop rest safe-env (cons `(loop ,lbl (result ,@r) ,@(walk b safe-env)) acc))]
           [`(loop ,lbl ,b ...)
            (define clob (written-locals-in b))
            (define safe-env (drop-clobbered env clob))
            (loop rest safe-env (cons `(loop ,lbl ,@(walk b safe-env)) acc))]
           [_
            (loop rest env (cons ins acc))])])))
  (walk instrs (hasheq)))

;; Peephole local cleanup using whole-function read/write counts:
;;   - `(local.get a) (local.set t)` where `a == t` or `reads[t] == 0` -> eliminated
;;   - `(local.set t) (local.get t)` where `writes[t] == 1 && reads[t] == 1` -> eliminated
;;   - `(local.set t) (local.get t)` otherwise -> `(local.tee t)`
;;   - `(local.tee t)` where `reads[t] == 0` -> eliminated
(define (cleanup-local-peepholes instrs reads writes)
  (let walk ([xs instrs])
    (let loop ([xs xs] [acc '()])
      (match xs
        ['() (reverse acc)]
        [(list* `(local.get ,a) `(local.set ,t) rest)
         #:when (or (eq? a t) (zero? (hash-ref reads t 0)))
         (loop rest acc)]
        [(list* `(local.set ,t) `(local.get ,t2) rest)
         #:when (eq? t t2)
         (if (and (= (hash-ref writes t 0) 1)
                  (= (hash-ref reads t 0) 1))
             (loop rest acc)
             (loop rest (cons `(local.tee ,t) acc)))]
        [(list* `(local.tee ,x) `(local.set ,dead) rest)
         #:when (zero? (hash-ref reads dead 0))
         (loop rest (cons `(local.set ,x) acc))]
        [(cons `(local.tee ,t) rest)
         #:when (zero? (hash-ref reads t 0))
         (loop rest acc)]
        [(cons ins rest)
         (define ins*
           (match ins
             [`(if (result ,r ...) (then ,t ...) (else ,e ...))
              `(if (result ,@r) (then ,@(walk t)) (else ,@(walk e)))]
             [`(if (then ,t ...) (else ,e ...))
              `(if (then ,@(walk t)) (else ,@(walk e)))]
             [`(if (then ,t ...))
              `(if (then ,@(walk t)))]
             [`(block ,lbl (result ,r ...) ,b ...)
              `(block ,lbl (result ,@r) ,@(walk b))]
             [`(block ,lbl ,b ...)
              `(block ,lbl ,@(walk b))]
             [`(loop ,lbl (result ,r ...) ,b ...)
              `(loop ,lbl (result ,@r) ,@(walk b))]
             [`(loop ,lbl ,b ...)
              `(loop ,lbl ,@(walk b))]
             [_ ins]))
         (loop rest (cons ins* acc))]))))

;; Pass 2: Straight-line copy propagation, redundant set/get folding, and dead-local pruning.
;; Iterated to a fixed point so multi-slot stack shuffles like
;; `(local.get $a) (local.get $b) (local.set $t2) (local.set $t1)` collapse cleanly
;; from the inside out.
(define (optimize-locals fn)
  (match-define (wasm-func fn-id params results locals body) fn)
  (cond
    [(uses-numeric-indices? params locals body) fn]
    [else
     (define param-set (for/seteq ([p (in-list params)]) (car p)))
     (define body*
       (let fix ([cur body])
         (define-values (reads0 writes0) (collect-local-stats cur))
         (define pre (cleanup-local-peepholes cur reads0 writes0))
         (define-values (_r1 writes1) (collect-local-stats pre))
         (define prop (propagate-copies pre writes1 param-set))
         (define-values (reads2 writes2) (collect-local-stats prop))
         (define cleaned (cleanup-local-peepholes prop reads2 writes2))
         (if (equal? cleaned cur)
             cleaned
             (fix cleaned))))
     (define-values (final-reads final-writes) (collect-local-stats body*))
     (define live-locals
       (for/list ([l (in-list locals)]
                  #:when (or (hash-has-key? final-reads (car l))
                             (hash-has-key? final-writes (car l))))
         l))
     (wasm-func fn-id params results live-locals body*)]))

(define (optimize-wasm-func fn)
  (optimize-locals (optimize-self-tail-recursion fn)))

(define (optimize-wasm-module mod)
  (unless (wasm-module? mod)
    (raise-argument-error 'optimize-wasm-module "wasm-module?" mod))
  (match-define (wasm-module memory globals functions exports) mod)
  (wasm-module memory
               globals
               (map optimize-wasm-func functions)
               exports))
