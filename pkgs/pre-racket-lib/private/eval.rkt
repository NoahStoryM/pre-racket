#lang racket/base

(require racket/list
         racket/match
         "ast.rkt"
         "check.rkt"
         "structs.rkt"
         "types.rkt")

(provide (struct-out eval-ok)
         (struct-out eval-trap)
         (struct-out eval-limit)
         i32-bits
         i32-signed
         eval-pre-racket-export
         eval-pre-racket-exports)

;; Explicit 4-way outcome algebra (source rejection happens before evaluation):
;;   (eval-ok vals)     — normal return with ordered result values (+ zero-leak check on exports)
;;   (eval-trap kind)   — runtime trap: 'unreachable, 'ownership, 'leak, or 'arity
;;   (eval-limit 'fuel) — evaluation step budget exhausted (distinct from traps)
(struct eval-ok (values) #:transparent)
(struct eval-trap (kind) #:transparent)
(struct eval-limit (kind) #:transparent)

;; Abstract runtime values (strictly independent of Wasm slot/byte representation).
;; Every linear handle carries a monotonic generation token so retired handles
;; cannot become valid again if the same cell cycles through empty and full.
(struct box-val (id gen) #:transparent)
(struct ebox-val (id gen) #:transparent)
(struct view-box-val (id gen token) #:transparent)
(struct view-ebox-val (id gen token) #:transparent)
(struct vec-val (id gen) #:transparent)
(struct view-vec-val (id gen token) #:transparent)
(struct vec-tuple-val (elements) #:transparent)
(struct sum-val (tag payload) #:transparent)
(struct exn:loop-jump (target vals) #:transparent)
(struct struct-val (variant fields) #:transparent)

(define void-val (struct-val 'void '()))

;; Abstract linear heap cell with generation counter and state:
;;   state : 'empty | (full payload) | 'freed
(struct heap-cell (gen state) #:transparent)
;; Abstract linear vector heap cell with sparse element map (hasheqv):
;;   state  : 'live | 'freed
;;   cap    : immutable logical capacity (exact-nonnegative-integer?)
;;   filled : current element count (0 <= filled <= cap)
;;   elems  : sparse hasheqv mapping 0 <= idx < filled to single payload value
(struct vec-split (point left-id right-id) #:transparent)
;;   state      : 'live | 'split | 'freed
;;   parent-id  : #f for root allocation, or direct parent cell id for a slice
;;   side       : #f for root, or 'left | 'right
;;   offset     : element offset within direct parent (0 for root/left, m for right)
;;   split-info : #f when not split, or (vec-split point left-id right-id)
(struct vec-cell (gen state cap filled elems parent-id side offset split-info) #:transparent)
(struct full (payload) #:transparent)
(struct stack-payload (value) #:transparent)
(struct nominal-payload (variant fields) #:transparent)

(define default-fuel 500000)

(define (i32-bits n)
  (bitwise-and n #xffffffff))

(define (i32-signed n)
  (define u (i32-bits n))
  (if (>= u #x80000000) (- u #x100000000) u))

(define (definition-declared-arity def)
  (define-values (_type-bindings arrow) (scheme-parts (definition-scheme def)))
  (define-values (inputs _outputs) (signature-parts arrow))
  (length inputs))

(define (zero-arg-scalar-export? def)
  (and (scalar-export-scheme? (definition-scheme def))
       (zero? (definition-declared-arity def))))

(define (sum-result-type? type)
  (or (match type [`(⊕ ,_ ...) #t] [_ #f])
      (and (exact-nonnegative-integer? type) (>= type 1))))

(define (eval-pre-racket-export checked export-name [args '()] #:fuel [initial-fuel default-fuel])
  (unless (checked-module? checked)
    (raise-argument-error 'eval-pre-racket-export "checked-module?" checked))
  (unless (or (string? export-name) (symbol? export-name))
    (raise-argument-error 'eval-pre-racket-export "(or/c string? symbol?)" export-name))
  (unless (and (exact-nonnegative-integer? initial-fuel) (positive? initial-fuel))
    (raise-argument-error 'eval-pre-racket-export "exact-positive-integer?" initial-fuel))
  (match-define (checked-module definitions operations results _dead resolved-matches _vector-sizes) checked)
  ;; Note: _dead is intentionally unused so Path A independently verifies
  ;; left-to-right evaluation order and side effects before dead expressions.
  (define def-by-name
    (for/hasheq ([def (in-list definitions)])
      (values (definition-name def) def)))
  (define target-sym
    (if (symbol? export-name) export-name (string->symbol export-name)))
  (unless (and (list? args) (andmap exact-integer? args))
    (raise-argument-error 'eval-pre-racket-export "(listof exact-integer?)" args))
  (define target-def
    (hash-ref def-by-name target-sym
              (λ () (raise-arguments-error 'eval-pre-racket-export "unknown PreRacket function"
                                           "name" export-name))))
  (unless (scalar-export-scheme? (definition-scheme target-def))
    (raise-arguments-error 'eval-pre-racket-export
                           "function is not eligible for scalar host export (requires monomorphic i32-only inputs and outputs)"
                           "name" export-name
                           "scheme" (type-datum (definition-scheme target-def))))
  (define expected-arity (definition-declared-arity target-def))
  (unless (= (length args) expected-arity)
    (raise-arguments-error 'eval-pre-racket-export "argument count mismatch"
                           "expected" expected-arity
                           "got" (length args)))

  (let/ec escape
    (define heap (make-hasheqv))
    (define next-id 1)
    (define active-tokens (make-hasheqv))
    (define token-frozen-vecs (make-hasheqv))
    (define active-vec-borrows (make-hasheqv))
    (define next-token 1)
    (define fuel initial-fuel)

    (define (alloc-token!)
      (define tok next-token)
      (set! next-token (add1 next-token))
      (hash-set! active-tokens tok #t)
      (hash-set! token-frozen-vecs tok '())
      tok)

    (define (freeze-vec! id tok)
      (hash-set! active-vec-borrows id (add1 (hash-ref active-vec-borrows id 0)))
      (hash-set! token-frozen-vecs tok (cons id (hash-ref token-frozen-vecs tok '()))))

    (define (revoke-token! tok)
      (for ([id (in-list (hash-ref token-frozen-vecs tok '()))])
        (define cnt (sub1 (hash-ref active-vec-borrows id 0)))
        (if (<= cnt 0)
            (hash-remove! active-vec-borrows id)
            (hash-set! active-vec-borrows id cnt)))
      (hash-remove! token-frozen-vecs tok)
      (hash-remove! active-tokens tok))

    (define (require-token! tok)
      (unless (hash-has-key? active-tokens tok)
        (trap! 'ownership)))

    (define (project-view-val val token)
      (match val
        [(box-val id gen) (view-box-val id gen token)]
        [(ebox-val id gen) (view-ebox-val id gen token)]
        [(view-box-val id gen tok) (view-box-val id gen tok)]
        [(view-ebox-val id gen tok) (view-ebox-val id gen tok)]
        [(vec-val id gen)
         (freeze-vec! id token)
         (view-vec-val id gen token)]
        [(view-vec-val id gen tok) (view-vec-val id gen tok)]
        [(vec-tuple-val elems)
         (vec-tuple-val (map (λ (e) (project-view-val e token)) elems))]
        [(struct-val vname fields)
         (struct-val vname (map (λ (f) (project-view-val f token)) fields))]
        [(sum-val tag payload)
         (sum-val tag (project-view-val payload token))]
        [_ val]))

    (define (trap! kind)
      (escape (eval-trap kind)))

    (define (consume-fuel!)
      (when (<= fuel 0)
        (escape (eval-limit 'fuel)))
      (set! fuel (sub1 fuel)))

    (define (alloc-empty!)
      (define id next-id)
      (set! next-id (add1 next-id))
      (hash-set! heap id (heap-cell 0 'empty))
      (ebox-val id 0))

    (define (alloc-full! payload)
      (define id next-id)
      (set! next-id (add1 next-id))
      (hash-set! heap id (heap-cell 0 (full payload)))
      (box-val id 0))

    (define (require-empty! val)
      (unless (ebox-val? val) (trap! 'ownership))
      (define id (ebox-val-id val))
      (define cell (hash-ref heap id #f))
      (unless (and cell
                   (= (heap-cell-gen cell) (ebox-val-gen val))
                   (eq? (heap-cell-state cell) 'empty))
        (trap! 'ownership))
      (values id (heap-cell-gen cell)))

    (define (require-full! val)
      (unless (box-val? val) (trap! 'ownership))
      (define id (box-val-id val))
      (define cell (hash-ref heap id #f))
      (unless (and cell
                   (= (heap-cell-gen cell) (box-val-gen val))
                   (full? (heap-cell-state cell)))
        (trap! 'ownership))
      (values id (heap-cell-gen cell) (full-payload (heap-cell-state cell))))

    (define (advance-cell! id gen next-state)
      (define next-gen (add1 gen))
      (hash-set! heap id (heap-cell next-gen next-state))
      next-gen)

    (define (alloc-vec! cap [parent-id #f] [side #f] [offset 0] [filled 0] [elems (hasheqv)])
      (define id next-id)
      (set! next-id (add1 next-id))
      (hash-set! heap id (vec-cell 0 'live cap filled elems parent-id side offset #f))
      (values id (vec-val id 0)))

    (define (require-live-vec! val)
      (unless (vec-val? val) (trap! 'ownership))
      (define id (vec-val-id val))
      (define cell (hash-ref heap id #f))
      (unless (and (vec-cell? cell)
                   (eq? (vec-cell-state cell) 'live)
                   (= (vec-cell-gen cell) (vec-val-gen val))
                   (zero? (hash-ref active-vec-borrows id 0)))
        (trap! 'ownership))
      (values id cell))

    ;; Convert between single stack values and box payloads so generic put/take/swap/peek
    ;; interoperate seamlessly with nominal struct constructors, field ops, and match.
    (define (pack-box-payload val)
      (match val
        [(struct-val vname fields) (nominal-payload vname fields)]
        [_ (stack-payload val)]))

    (define (unpack-box-payload payload)
      (match payload
        [(stack-payload val) val]
        [(nominal-payload vname fields) (struct-val vname fields)]
        [_ (trap! 'ownership)]))

    (define (eval-operands exprs env)
      (for/fold ([acc '()]) ([e (in-list exprs)])
        (append acc (eval-expr e env))))

    (define (eval-single-operands exprs env)
      (for/list ([e (in-list exprs)])
        (match (eval-expr e env)
          [(list v) v]
          [_ (trap! 'arity)])))

    (define (apply-primitive callee arg-vals expr)
      (define (un1 f)
        (match arg-vals
          [(list a) (list (f a))]
          [_ (trap! 'arity)]))
      (define (bin2 f)
        (match arg-vals
          [(list a b) (list (f a b))]
          [_ (trap! 'arity)]))
      (case callee
        [(not)
         (match arg-vals
           [(list b)
            (unless (boolean? b) (trap! 'ownership))
            (list (not b))]
           [_ (trap! 'arity)])]
        [(i32+)   (bin2 (λ (a b) (i32-signed (+ a b))))]
        [(i32-)   (bin2 (λ (a b) (i32-signed (- a b))))]
        [(i32*)   (bin2 (λ (a b) (i32-signed (* a b))))]
        [(i32and) (bin2 (λ (a b) (i32-signed (bitwise-and (i32-bits a) (i32-bits b)))))]
        [(i32or)  (bin2 (λ (a b) (i32-signed (bitwise-ior (i32-bits a) (i32-bits b)))))]
        [(i32xor) (bin2 (λ (a b) (i32-signed (bitwise-xor (i32-bits a) (i32-bits b)))))]
        [(i32shl) (bin2 (λ (a b) (i32-signed (arithmetic-shift (i32-bits a) (bitwise-and b 31)))))]
        [(i32rotl)
         (bin2 (λ (a b)
                 (define u (i32-bits a))
                 (define k (bitwise-and b 31))
                 (i32-signed
                  (if (zero? k)
                      u
                      (bitwise-ior (bitwise-and (arithmetic-shift u k) #xffffffff)
                                   (arithmetic-shift u (- k 32)))))))]
        [(i32rotr)
         (bin2 (λ (a b)
                 (define u (i32-bits a))
                 (define k (bitwise-and b 31))
                 (i32-signed
                  (if (zero? k)
                      u
                      (bitwise-ior (arithmetic-shift u (- k))
                                   (bitwise-and (arithmetic-shift u (- 32 k)) #xffffffff))))))]
        [(i32clz) (un1 (λ (a) (- 32 (integer-length (i32-bits a)))))]
        [(i32ctz)
         (un1 (λ (a)
                (define u (i32-bits a))
                (if (zero? u)
                    32
                    (sub1 (integer-length (bitwise-and u (- u)))))))]
        [(i32popcnt)
         (un1 (λ (a)
                (let loop ([x (i32-bits a)] [c 0])
                  (if (zero? x)
                      c
                      (loop (bitwise-and x (sub1 x)) (add1 c))))))]
        [(boolean=?)
         (bin2 (λ (a b)
                 (unless (and (boolean? a) (boolean? b)) (trap! 'ownership))
                 (eq? a b)))]
        [(i32=)   (bin2 (λ (a b) (= (i32-bits a) (i32-bits b))))]
        [(i32!=)  (bin2 (λ (a b) (not (= (i32-bits a) (i32-bits b)))))]
        [(s32shr) (bin2 (λ (a b) (i32-signed (arithmetic-shift (i32-signed a) (- (bitwise-and b 31))))))]
        [(s32<)   (bin2 (λ (a b) (< (i32-signed a) (i32-signed b))))]
        [(s32<=)  (bin2 (λ (a b) (<= (i32-signed a) (i32-signed b))))]
        [(s32>)   (bin2 (λ (a b) (> (i32-signed a) (i32-signed b))))]
        [(s32>=)  (bin2 (λ (a b) (>= (i32-signed a) (i32-signed b))))]
        [(u32shr) (bin2 (λ (a b) (i32-signed (arithmetic-shift (i32-bits a) (- (bitwise-and b 31))))))]
        [(u32<)   (bin2 (λ (a b) (< (i32-bits a) (i32-bits b))))]
        [(u32<=)  (bin2 (λ (a b) (<= (i32-bits a) (i32-bits b))))]
        [(u32>)   (bin2 (λ (a b) (> (i32-bits a) (i32-bits b))))]
        [(u32>=)  (bin2 (λ (a b) (>= (i32-bits a) (i32-bits b))))]
        [(ebox)
         (unless (null? arg-vals) (trap! 'arity))
         (list (alloc-empty!))]
        [(debox)
         (match arg-vals
           [(list eb)
            (define-values (id gen) (require-empty! eb))
            (advance-cell! id gen 'freed)
            (list void-val)]
           [_ (trap! 'arity)])]
        [(put)
         (match arg-vals
           [(list eb payload-val)
            (define-values (id gen) (require-empty! eb))
            (define next-gen (advance-cell! id gen (full (pack-box-payload payload-val))))
            (list (box-val id next-gen))]
           [_ (trap! 'arity)])]
        [(take)
         (match arg-vals
           [(list b)
            (define-values (id gen payload) (require-full! b))
            (define out-val (unpack-box-payload payload))
            (define next-gen (advance-cell! id gen 'empty))
            (list (ebox-val id next-gen) out-val)]
           [_ (trap! 'arity)])]
        [(swap)
         (match arg-vals
           [(list b new-val)
            (define-values (id gen payload) (require-full! b))
            (define old-val (unpack-box-payload payload))
            (define next-gen (advance-cell! id gen (full (pack-box-payload new-val))))
            (list (box-val id next-gen) old-val)]
           [_ (trap! 'arity)])]
        [(peek)
         (match arg-vals
           [(list b)
            (define-values (id gen payload) (require-full! b))
            (define out-val (unpack-box-payload payload))
            (define next-gen (advance-cell! id gen (full payload)))
            (list (box-val id next-gen) out-val)]
           [_ (trap! 'arity)])]
        [(box-ref)
         (match arg-vals
           [(list vb)
            (unless (view-box-val? vb) (trap! 'ownership))
            (define tok (view-box-val-token vb))
            (require-token! tok)
            (define id (view-box-val-id vb))
            (define cell (hash-ref heap id #f))
            (unless (and cell
                         (= (heap-cell-gen cell) (view-box-val-gen vb))
                         (full? (heap-cell-state cell)))
              (trap! 'ownership))
            (define out-val (unpack-box-payload (full-payload (heap-cell-state cell))))
            (list (project-view-val out-val tok))]
           [_ (trap! 'arity)])]
        [(empty-vector)
         (unless (null? arg-vals) (trap! 'arity))
         (match (hash-ref results expr #f)
           [`((Slice ,_ ,_ ,f ,e))
            (define cap (lin-constant? (lin-add f e)))
            (unless (and cap (>= cap 0)) (trap! 'ownership))
            (define-values (_id handle) (alloc-vec! cap))
            (list handle)]
           [_ (trap! 'ownership)])]
        [(drop-empty-vector)
         (match arg-vals
           [(list v)
            (define-values (id cell) (require-live-vec! v))
            ;; Only root allocations (not slices) with filled = 0 may be freed.
            (when (vec-cell-parent-id cell) (trap! 'ownership))
            (unless (zero? (vec-cell-filled cell)) (trap! 'ownership))
            (hash-set! heap id (struct-copy vec-cell cell
                                            [gen (add1 (vec-cell-gen cell))]
                                            [state 'freed]
                                            [filled 0]
                                            [elems (hasheqv)]))
            (list void-val)]
           [_ (trap! 'arity)])]
        [(vector-push)
         (match arg-vals
           [(list v k payload-val)
            (define-values (id cell) (require-live-vec! v))
            (define filled (vec-cell-filled cell))
            (define cap (vec-cell-cap cell))
            (unless (and (exact-integer? k) (= k filled) (< filled cap))
              (trap! 'ownership))
            (define next-gen (add1 (vec-cell-gen cell)))
            (define next-elems (hash-set (vec-cell-elems cell) k payload-val))
            (hash-set! heap id (struct-copy vec-cell cell
                                            [gen next-gen]
                                            [filled (add1 filled)]
                                            [elems next-elems]))
            (list (vec-val id next-gen))]
           [_ (trap! 'arity)])]
        [(vector-pop)
         (match arg-vals
           [(list v k)
            (define-values (id cell) (require-live-vec! v))
            (define filled (vec-cell-filled cell))
            (unless (and (exact-integer? k) (= k filled) (> filled 0))
              (trap! 'ownership))
            (define idx (sub1 k))
            (define elems (vec-cell-elems cell))
            (unless (hash-has-key? elems idx) (trap! 'ownership))
            (define popped (hash-ref elems idx))
            (define next-elems (hash-remove elems idx))
            (define next-gen (add1 (vec-cell-gen cell)))
            (hash-set! heap id (struct-copy vec-cell cell
                                            [gen next-gen]
                                            [filled idx]
                                            [elems next-elems]))
            (list (vec-val id next-gen) popped)]
           [_ (trap! 'arity)])]
        [(vector-swap)
         (match arg-vals
           [(list v i new-val)
            (define-values (id cell) (require-live-vec! v))
            (define filled (vec-cell-filled cell))
            (unless (and (exact-integer? i) (<= 0 i) (< i filled))
              (trap! 'ownership))
            (define elems (vec-cell-elems cell))
            (unless (hash-has-key? elems i) (trap! 'ownership))
            (define old-val (hash-ref elems i))
            (define next-elems (hash-set elems i new-val))
            (define next-gen (add1 (vec-cell-gen cell)))
            (hash-set! heap id (struct-copy vec-cell cell
                                            [gen next-gen]
                                            [elems next-elems]))
            (list (vec-val id next-gen) old-val)]
           [_ (trap! 'arity)])]
        [(vector-split-at)
         (match arg-vals
           [(list v m)
            (define-values (id cell) (require-live-vec! v))
            (define cap (vec-cell-cap cell))
            (define filled (vec-cell-filled cell))
            (unless (and (exact-integer? m) (<= 0 m) (<= m cap))
              (trap! 'ownership))
            (define-values (left-elems right-elems)
              (for/fold ([le (hasheqv)] [re (hasheqv)]) ([(k val) (in-hash (vec-cell-elems cell))])
                (if (< k m)
                    (values (hash-set le k val) re)
                    (values le (hash-set re (- k m) val)))))
            (define left-filled (min filled m))
            (define right-filled (max 0 (- filled m)))
            (define-values (left-id left-handle) (alloc-vec! m id 'left 0 left-filled left-elems))
            (define-values (right-id right-handle) (alloc-vec! (- cap m) id 'right m right-filled right-elems))
            ;; Retire parent handle and transfer element ownership to children.
            (hash-set! heap id (struct-copy vec-cell cell
                                            [gen (add1 (vec-cell-gen cell))]
                                            [state 'split]
                                            [elems (hasheqv)]
                                            [split-info (vec-split m left-id right-id)]))
            (list left-handle right-handle)]
           [_ (trap! 'arity)])]
        [(vector-append)
         (match arg-vals
           [(list lv rv)
            (define-values (left-id left-cell) (require-live-vec! lv))
            (define-values (right-id right-cell) (require-live-vec! rv))
            (define parent-id (vec-cell-parent-id left-cell))
            (unless (and parent-id
                         (eq? (vec-cell-side left-cell) 'left)
                         (eq? (vec-cell-side right-cell) 'right)
                         (= parent-id (vec-cell-parent-id right-cell)))
              (trap! 'ownership))
            (define parent-cell (hash-ref heap parent-id #f))
            (unless (and (vec-cell? parent-cell)
                         (eq? (vec-cell-state parent-cell) 'split)
                         (vec-split? (vec-cell-split-info parent-cell)))
              (trap! 'ownership))
            (match-define (vec-split m exp-left-id exp-right-id) (vec-cell-split-info parent-cell))
            (unless (and (= left-id exp-left-id)
                         (= right-id exp-right-id)
                         (= (vec-cell-offset left-cell) 0)
                         (= (vec-cell-offset right-cell) m)
                         (= (vec-cell-cap left-cell) m)
                         (= (+ m (vec-cell-cap right-cell)) (vec-cell-cap parent-cell)))
              (trap! 'ownership))
            (define left-filled (vec-cell-filled left-cell))
            (define right-filled (vec-cell-filled right-cell))
            (unless (or (= left-filled (vec-cell-cap left-cell))
                        (zero? right-filled))
              (trap! 'ownership))
            ;; Retire both children atomically.
            (hash-set! heap left-id (struct-copy vec-cell left-cell
                                                 [gen (add1 (vec-cell-gen left-cell))]
                                                 [state 'freed]
                                                 [filled 0]
                                                 [elems (hasheqv)]))
            (hash-set! heap right-id (struct-copy vec-cell right-cell
                                                  [gen (add1 (vec-cell-gen right-cell))]
                                                  [state 'freed]
                                                  [filled 0]
                                                  [elems (hasheqv)]))
            ;; Merge sparse elements back into parent with a strictly newer generation.
            (define merged-elems
              (for/fold ([acc (vec-cell-elems left-cell)])
                        ([(k val) (in-hash (vec-cell-elems right-cell))])
                (hash-set acc (+ k m) val)))
            (define next-parent-gen (add1 (vec-cell-gen parent-cell)))
            (hash-set! heap parent-id (struct-copy vec-cell parent-cell
                                                   [gen next-parent-gen]
                                                   [state 'live]
                                                   [filled (+ left-filled right-filled)]
                                                   [elems merged-elems]
                                                   [split-info #f]))
            (list (vec-val parent-id next-parent-gen))]
           [_ (trap! 'arity)])]
        [(vector-ref)
         (match arg-vals
           [(list vv i)
            (unless (view-vec-val? vv) (trap! 'ownership))
            (define tok (view-vec-val-token vv))
            (require-token! tok)
            (define id (view-vec-val-id vv))
            (define cell (hash-ref heap id #f))
            (unless (and (vec-cell? cell)
                         (eq? (vec-cell-state cell) 'live)
                         (= (vec-cell-gen cell) (view-vec-val-gen vv)))
              (trap! 'ownership))
            (define filled (vec-cell-filled cell))
            (unless (and (exact-integer? i) (<= 0 i) (< i filled))
              (trap! 'ownership))
            (define elems (vec-cell-elems cell))
            (unless (hash-has-key? elems i) (trap! 'ownership))
            (list (project-view-val (hash-ref elems i) tok))]
           [_ (trap! 'arity)])]
        [else #f]))

    (define (apply-nominal-op op arg-vals)
      (case (nominal-operation-action op)
        [(pack)
         (define vname (nominal-operation-variant-name op))
         (list (struct-val vname arg-vals))]
        [(unpack)
         (match arg-vals
           [(list (struct-val vname fields))
            #:when (eq? vname (nominal-operation-variant-name op))
            fields]
           [_ (trap! 'ownership)])]
        [(put)
         (match arg-vals
           [(cons eb field-vals)
            (define-values (id gen) (require-empty! eb))
            (define vname (nominal-operation-variant-name op))
            (define next-gen (advance-cell! id gen (full (nominal-payload vname field-vals))))
            (list (box-val id next-gen))]
           [_ (trap! 'arity)])]
        [(take)
         (match arg-vals
           [(list b)
            (define-values (id gen payload) (require-full! b))
            (unless (nominal-payload? payload) (trap! 'ownership))
            (define next-gen (advance-cell! id gen 'empty))
            (cons (ebox-val id next-gen) (nominal-payload-fields payload))]
           [_ (trap! 'arity)])]
        [(ref)
         (match arg-vals
           [(list vb)
            (unless (view-box-val? vb) (trap! 'ownership))
            (define tok (view-box-val-token vb))
            (require-token! tok)
            (define id (view-box-val-id vb))
            (define cell (hash-ref heap id #f))
            (unless (and cell
                         (= (heap-cell-gen cell) (view-box-val-gen vb))
                         (full? (heap-cell-state cell)))
              (trap! 'ownership))
            (define payload (full-payload (heap-cell-state cell)))
            (unless (nominal-payload? payload) (trap! 'ownership))
            (define idx (nominal-operation-field-index op))
            (list (project-view-val (list-ref (nominal-payload-fields payload) idx) tok))]
           [_ (trap! 'arity)])]
        [(read)
         (match arg-vals
           [(list b)
            (define-values (id gen payload) (require-full! b))
            (unless (nominal-payload? payload) (trap! 'ownership))
            (define idx (nominal-operation-field-index op))
            (define next-gen (advance-cell! id gen (full payload)))
            (list (box-val id next-gen) (list-ref (nominal-payload-fields payload) idx))]
           [_ (trap! 'arity)])]
        [(set)
         (match arg-vals
           [(list b new-val)
            (define-values (id gen payload) (require-full! b))
            (unless (nominal-payload? payload) (trap! 'ownership))
            (define idx (nominal-operation-field-index op))
            (define updated (list-set (nominal-payload-fields payload) idx new-val))
            (define next-gen
              (advance-cell! id gen (full (nominal-payload (nominal-payload-variant payload) updated))))
            (list (box-val id next-gen))]
           [_ (trap! 'arity)])]
        [(swap)
         (match arg-vals
           [(list b new-val)
            (define-values (id gen payload) (require-full! b))
            (unless (nominal-payload? payload) (trap! 'ownership))
            (define idx (nominal-operation-field-index op))
            (define fields (nominal-payload-fields payload))
            (define old-val (list-ref fields idx))
            (define updated (list-set fields idx new-val))
            (define next-gen
              (advance-cell! id gen (full (nominal-payload (nominal-payload-variant payload) updated))))
            (list (box-val id next-gen) old-val)]
           [_ (trap! 'arity)])]))

    (define current-version-env (make-parameter #f))
    (define (lookup-val binder env)
      (hash-ref env binder
                (λ ()
                  (define venv (current-version-env))
                  (if venv (hash-ref venv binder) (trap! 'ownership)))))

    (define (call-definition def arg-vals)
      (define fixed-params (definition-params def))
      (define rest-param (definition-rest-param def))
      (define expected-arity (definition-declared-arity def))
      (define k (length fixed-params))
      (unless (= (length arg-vals) expected-arity)
        (trap! 'arity))
      (unless (if rest-param (>= expected-arity k) (= expected-arity k))
        (trap! 'arity))
      (define env1
        (for/hasheq ([param (in-list fixed-params)] [val (in-list (take arg-vals k))])
          (values param val)))
      (define env
        (if rest-param
            (hash-set env1 rest-param (vec-tuple-val (drop arg-vals k)))
            env1))
      (parameterize ([current-version-env (make-hasheq)])
        (eval-expr (definition-body def) env)))

    (define (eval-expr expr env)
      (consume-fuel!)
      (match (expression-form expr)
        [`(const ,n) (list (i32-signed n))]
        [`(bool ,b) (list b)]
        [`(var ,binder) (list (lookup-val binder env))]
        [`(ann ,value ,_) (eval-expr value env)]
        [`(set-version! ,new-ver ,_val-ty ,rhs)
         (match (eval-expr rhs env)
           [(list v)
            (when new-ver
              (hash-set! (current-version-env) new-ver v))
            (list void-val)]
           [_ (trap! 'arity)])]
        [`(with-locals ,_decls ,inner)
         (eval-expr inner env)]
        [`(branch-moves ,moves ,body)
         (define res (eval-expr body env))
         (define venv (current-version-env))
         (for ([mv (in-list moves)])
           (match-define (cons v-join v-src) mv)
           (hash-set! venv v-join (lookup-val v-src env)))
         res]
        [`(bang-op ,op ,old-ver ,new-ver ,_old-ty ,_new-ty ,args)
         (define old-val (lookup-val old-ver env))
         (define arg-vals (eval-operands args env))
         (define all-args (cons old-val arg-vals))
         (define venv (current-version-env))
         (case op
           [(put!)
            (match (apply-primitive 'put all-args expr)
              [(list new-handle)
               (hash-set! venv new-ver new-handle)
               (list void-val)]
              [_ (trap! 'arity)])]
           [(take!)
            (match (apply-primitive 'take all-args expr)
              [(list new-handle v)
               (hash-set! venv new-ver new-handle)
               (list v)]
              [_ (trap! 'arity)])]
           [(swap!)
            (match (apply-primitive 'swap all-args expr)
              [(list new-handle v)
               (hash-set! venv new-ver new-handle)
               (list v)]
              [_ (trap! 'arity)])]
           [(box-set!)
            (match (apply-primitive 'swap all-args expr)
              [(list new-handle _old)
               (hash-set! venv new-ver new-handle)
               (list void-val)]
              [_ (trap! 'arity)])]
           [(debox!)
            (apply-primitive 'debox all-args expr)]
           [(drop-empty-vector!)
            (apply-primitive 'drop-empty-vector all-args expr)]
           [(vector-push!)
            (match (apply-primitive 'vector-push all-args expr)
              [(list new-handle)
               (hash-set! venv new-ver new-handle)
               (list void-val)]
              [_ (trap! 'arity)])]
           [(vector-pop!)
            (match (apply-primitive 'vector-pop all-args expr)
              [(list new-handle v)
               (hash-set! venv new-ver new-handle)
               (list v)]
              [_ (trap! 'arity)])]
           [(vector-swap!)
            (match (apply-primitive 'vector-swap all-args expr)
              [(list new-handle v)
               (hash-set! venv new-ver new-handle)
               (list v)]
              [_ (trap! 'arity)])]
           [(vector-set!)
            (match (apply-primitive 'vector-swap all-args expr)
              [(list new-handle _old)
               (hash-set! venv new-ver new-handle)
               (list void-val)]
              [_ (trap! 'arity)])]
           [else
            (define nom-op (hash-ref operations op #f))
            (unless nom-op (trap! 'unreachable))
            (case (nominal-operation-action nom-op)
              [(put!)
               (match all-args
                 [(cons eb field-vals)
                  (define-values (id gen) (require-empty! eb))
                  (define vname (nominal-operation-variant-name nom-op))
                  (define next-gen (advance-cell! id gen (full (nominal-payload vname field-vals))))
                  (hash-set! venv new-ver (box-val id next-gen))
                  (list void-val)]
                 [_ (trap! 'arity)])]
              [(take!)
               (match all-args
                 [(list b)
                  (define-values (id gen payload) (require-full! b))
                  (unless (nominal-payload? payload) (trap! 'ownership))
                  (define next-gen (advance-cell! id gen 'empty))
                  (hash-set! venv new-ver (ebox-val id next-gen))
                  (define fields (nominal-payload-fields payload))
                  (if (null? fields) (list void-val) fields)]
                 [_ (trap! 'arity)])]
              [(set!)
               (match all-args
                 [(list b new-val)
                  (define-values (id gen payload) (require-full! b))
                  (unless (nominal-payload? payload) (trap! 'ownership))
                  (define idx (nominal-operation-field-index nom-op))
                  (define updated (list-set (nominal-payload-fields payload) idx new-val))
                  (define next-gen
                    (advance-cell! id gen (full (nominal-payload (nominal-payload-variant payload) updated))))
                  (hash-set! venv new-ver (box-val id next-gen))
                  (list void-val)]
                 [_ (trap! 'arity)])]
              [(swap!)
               (match all-args
                 [(list b new-val)
                  (define-values (id gen payload) (require-full! b))
                  (unless (nominal-payload? payload) (trap! 'ownership))
                  (define idx (nominal-operation-field-index nom-op))
                  (define fields (nominal-payload-fields payload))
                  (define old-val (list-ref fields idx))
                  (define updated (list-set fields idx new-val))
                  (define next-gen
                    (advance-cell! id gen (full (nominal-payload (nominal-payload-variant payload) updated))))
                  (hash-set! venv new-ver (box-val id next-gen))
                  (list old-val)]
                 [_ (trap! 'arity)])]
              [else (trap! 'unreachable)])])]
        [`(view ,frozen-pairs ,body)
         (define tok (alloc-token!))
         (define body-env
           (for/fold ([e env]) ([pair (in-list frozen-pairs)])
             (match-define (cons inner outer) pair)
             (hash-set e inner (project-view-val (lookup-val outer env) tok))))
         (define res (eval-expr body body-env))
         (revoke-token! tok)
         res]
        [`(values ,args) (eval-operands args env)]
        [`(list ,args) (list (vec-tuple-val (eval-single-operands args env)))]
        [`(list->values ,arg)
         (match (eval-expr arg env)
           [(list (vec-tuple-val elems)) elems]
           [_ (trap! 'ownership)])]
        [`(variant ,tag ,arg)
         (define arg-vals (eval-expr arg env))
         (define expr-types (hash-ref results expr))
         (if (and (list? expr-types)
                  (= (length expr-types) 1)
                  (sum-result-type? (car expr-types)))
             (match arg-vals
               [(list v) (list (sum-val tag v))]
               [_ (trap! 'arity)])
             arg-vals)]
        [`(named-let ,lb ,_nat-names ,params ,_param-types ,inits ,_ret-type ,body)
         (define init-vals (eval-single-operands inits env))
         (let iterate ([cur-vals init-vals])
           (define iter-env
             (for/fold ([e env]) ([p (in-list params)] [v (in-list cur-vals)])
               (hash-set e p v)))
           (with-handlers ([exn:loop-jump?
                            (λ (j)
                              (if (eq? (exn:loop-jump-target j) lb)
                                  (iterate (exn:loop-jump-vals j))
                                  (raise j)))])
             (eval-expr body iter-env)))]
        [`(loop-call ,lb ,args)
         (define arg-vals (eval-single-operands args env))
         (raise (exn:loop-jump lb arg-vals))]
        [`(let-values ,bindings ,rest-binder ,rhs ,body)
         (define rhs-vals (eval-expr rhs env))
         (define k (length bindings))
         (if rest-binder
             (unless (>= (length rhs-vals) k) (trap! 'arity))
             (unless (= (length rhs-vals) k) (trap! 'arity)))
         (define env1
           (for/fold ([e env]) ([binder (in-list bindings)] [val (in-list (take rhs-vals k))])
             (hash-set e binder val)))
         (define body-env
           (if rest-binder
               (hash-set env1 rest-binder (vec-tuple-val (drop rhs-vals k)))
               env1))
         (eval-expr body body-env)]
        [`(if ,test ,yes ,no)
         (match (eval-expr test env)
           [(list flag)
            (unless (boolean? flag) (trap! 'ownership))
            (if flag
                (eval-expr yes env)
                (eval-expr no env))]
           [_ (trap! 'arity)])]
        [`(match ,scrutinee ,arms)
         (define resolved-arms (hash-ref resolved-matches expr arms))
         (define (bind-pattern-val pat val e)
           (match pat
             [(? binding?) (hash-set e pat val)]
             [(struct-pattern ctor sub-pats _)
              (match val
                [(struct-val vname fields)
                 #:when (and (eq? vname ctor) (= (length fields) (length sub-pats)))
                 (for/fold ([e e]) ([sp (in-list sub-pats)] [fv (in-list fields)])
                   (bind-pattern-val sp fv e))]
                [_ (trap! 'ownership)])]))
         (define svals (eval-expr scrutinee env))
         (cond
           [(null? resolved-arms) (trap! 'unreachable)]
           [(and (= (length svals) 1) (sum-val? (car svals)))
            (match-define (sum-val tag payload-val) (car svals))
            (define arm
              (or (findf (λ (a) (equal? (variant-arm-tag a) tag)) resolved-arms)
                  (findf (λ (a) (eq? (variant-arm-tag a) 'else)) resolved-arms)))
            (unless arm (trap! 'unreachable))
            (define pats (variant-arm-binders arm))
            (unless (= (length pats) 1) (trap! 'arity))
            (define bound-val (if (eq? (variant-arm-tag arm) 'else) (car svals) payload-val))
            (define arm-env (bind-pattern-val (car pats) bound-val env))
            (eval-expr (variant-arm-body arm) arm-env)]
           [else
            (define arm (car resolved-arms))
            (define pats (variant-arm-binders arm))
            (unless (= (length pats) (length svals)) (trap! 'arity))
            (define arm-env
              (for/fold ([e env]) ([pat (in-list pats)] [val (in-list svals)])
                (bind-pattern-val pat val e)))
            (eval-expr (variant-arm-body arm) arm-env)])]
        [(or `(call ,callee ,args) `(inst-call ,callee ,_ ,args))
         (define arg-vals (eval-operands args env))
         (cond
           [(hash-ref operations callee #f) => (λ (op) (apply-nominal-op op arg-vals))]
           [(apply-primitive callee arg-vals expr) => values]
           [(hash-ref def-by-name callee #f) => (λ (def) (call-definition def arg-vals))]
           [else (trap! 'unreachable)])]))

    (define initial-args (map i32-signed args))
    (define final-vals (call-definition target-def initial-args))
    ;; Zero-leak invariant: on normal return of a monomorphic scalar export,
    ;; every allocated heap handle must have been explicitly freed via debox.
    (for ([(_id cell) (in-hash heap)])
      (define freed?
        (cond
          [(heap-cell? cell) (eq? (heap-cell-state cell) 'freed)]
          [(vec-cell? cell) (eq? (vec-cell-state cell) 'freed)]
          [else #f]))
      (unless freed?
        (trap! 'leak)))
    (eval-ok final-vals)))

(define (eval-pre-racket-exports checked #:fuel [fuel default-fuel])
  (unless (checked-module? checked)
    (raise-argument-error 'eval-pre-racket-exports "checked-module?" checked))
  (for/list ([def (in-list (checked-module-definitions checked))]
             #:when (zero-arg-scalar-export? def)
             #:when (checked-module-exported? checked (definition-name def)))
    (define name (definition-name def))
    (cons (symbol->string name) (eval-pre-racket-export checked name '() #:fuel fuel))))
