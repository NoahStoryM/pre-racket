#lang pre-racket/kernel

;; Irreducible `pre-racket/kernel` core tier (no base macros, no define-type).
;;
;; Highlights:
;;   - Explicit single-clause `let-values`, `values`, `variant`, `match`, `if`, `ann`
;;   - Positional type instantiation with `inst-at`
;;   - Kernel `view` + `box-ref`
;;   - Explicit signed (`s32*`) vs unsigned (`u32*`) trap-free 32-bit primitives
;;
;; Emit WAT: racket pkgs/pre-racket-test/examples/kernel-core.rkt
;; WAT snapshot: examples/wat/kernel-core.wat
;; Verified via: raco pre-racket-examples --check (+ wat2wasm / wasm-validate)

(struct pair-box ([left : (Box i32)] [right : (Box i32)]) #:type-name PairBox)

(: id-word (∀ ([a : Word]) (→ a a)))
(define (id-word x) x)

(: read-twice (→ (View (Box i32)) i32))
(define (read-twice vb)
  (i32+ (box-ref vb) (box-ref vb)))

(: signed-vs-unsigned (→ i32 (Values i32 i32)))
(define (signed-vs-unsigned x)
  (values (if (s32< x 0) 1 0)
          (if (u32< x 0) 1 0)))

;; Expected output: (42 1 0 30)
(: kernel-demo (→ (Values i32 i32 i32 i32)))
(define (kernel-demo)
  (let-values ([(b1) ((inst-at id-word 0 (Box i32)) (put (ann (ebox) (EBox i32)) 21))])
    (let-values ([(b2) (put (ann (ebox) (EBox i32)) 9)])
      (let-values ([(doubled) (view (b1) (read-twice b1))])
        (let-values ([(s-lt u-lt) (signed-vs-unsigned -1)])
          (let-values ([(pb) (pair-box b1 b2)])
            (let-values ([(l r) (pair-box->values pb)])
              (let-values ([(eb1 v1) (take l)])
                (let-values ([(eb2 v2) (take r)])
                  (let-values ([(_) (debox eb1)])
                    (let-values ([(_) (debox eb2)])
                      (values doubled s-lt u-lt (i32+ v1 v2)))))))))))))
