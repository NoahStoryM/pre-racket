#lang pre-racket

;; PreRacket Arena — Workload 1: In-place singly linked-list reversal.
;; Reference baseline: examples/in-place-reuse-and-macros.rkt (`rev-onto`).
;;
;; Node layout:
;;   (Listof i32) = (Box (⊕ Nil (Cons i32)))
;;   Each node (Cons or Nil sentinel) is a 12-byte linear heap cell:
;;     offset 0: tag (0 = Nil, 1 = Cons)
;;     offset 4: head (i32)
;;     offset 8: tail (i32 ptr)
;;
;; Reversal invariants:
;;   - `rev_onto` reuses every Cons node shell in place via `put eb ...`
;;     (0 data-node allocations, 0 data-node frees).
;;   - Sentinel cost is explicitly separated: `rev_in_place` allocates 1 Nil
;;     accumulator sentinel and `rev_onto` frees the consumed input Nil sentinel.
;;   - Linear typing guarantees every allocated node is freed before any export
;;     returns (independently checked by Path A leak detection and Wasm harness).

(struct nil () #:type-name Nil)
(struct ([a : Word]) lcons ([head : a] [tail : (Listof a)]) #:type-name Cons)
(define-type (Listof a) (Box (⊕ Nil (Cons a))))

;; Hygienic user macro: internal `val` never captures caller's bindings.
(define-syntax-rule (unbox-match [eb expr] [pat body0 body ...] ...)
  (let-values ([(eb val) (take expr)])
    (match+ val
      [pat body0 body ...] ...)))

(: mk_nil (∀ ([a : Word]) (→ (Listof a))))
(define (mk_nil)
  (put (ann (ebox) (Empty-Boxof (⊕ Nil (Cons a)))) (variant 0 (nil))))

(: mk_cons (∀ ([a : Word]) (→ a (Listof a) (Listof a))))
(define (mk_cons h t)
  (put (ann (ebox) (Empty-Boxof (⊕ Nil (Cons a)))) (variant 1 (lcons h t))))

;; Core in-place reversal kernel:
;;   - Zero data-node allocations; reuses every Cons box `eb` in place.
;;   - Under `#:opt? #t`, tail recursion lowers to a Wasm `(loop $tail ...)`
;;     (O(1) Wasm call stack); under `#:opt? #f`, emits a self-recursive call.
(: rev_onto (→ (Listof i32) (Listof i32) (Listof i32)))
(define (rev_onto xs acc)
  (unbox-match [eb xs]
    [(nil) (debox eb) acc]
    [(lcons h t) (rev_onto t (put eb (variant 1 (lcons h acc))))]))

(: rev_in_place (→ (Listof i32) (Listof i32)))
(define (rev_in_place xs)
  (rev_onto xs (mk_nil)))

;; Deterministic LCG list builder (tail-recursive):
;;   s = (s * 1664525 + 1013904223) mod 2^32
;;   v = (s >>> 16) & 31
;;   prepend v onto acc
(: build_lcg_loop (→ i32 i32 (Listof i32) (Listof i32)))
(define (build_lcg_loop rem state acc)
  (if (s32<= rem 0)
      acc
      (let* ([next-state (i32+ (i32* state 1664525) 1013904223)]
             [val (i32and (u32shr next-state 16) 31)])
        (build_lcg_loop (i32- rem 1) next-state (mk_cons val acc)))))

(: build_lcg (→ i32 i32 (Listof i32)))
(define (build_lcg len seed)
  (build_lcg_loop len seed (mk_nil)))

;; Build canonical fixture by ID (0..5).
(: build_fixture (→ i32 (Listof i32)))
(define (build_fixture fixture_id)
  (cond
    [(i32= fixture_id 0) (mk_nil)]
    [(i32= fixture_id 1) (mk_cons 42 (mk_nil))]
    [(i32= fixture_id 2)
     (mk_cons 7 (mk_cons 7 (mk_cons 3 (mk_cons 7 (mk_cons 3 (mk_cons 7 (mk_nil)))))))]
    [(i32= fixture_id 3)
     (mk_cons 10 (mk_cons 20 (mk_cons 30 (mk_cons 40 (mk_cons 50 (mk_nil))))))]
    [(i32= fixture_id 4)
     (mk_cons -1 (mk_cons 0 (mk_cons 2147483647 (mk_cons -2147483648 (mk_cons 7 (mk_nil))))))]
    [(i32= fixture_id 5) (build_lcg 64 12345)]
    [else (mk_nil)]))

;; Drain and free every node while computing order-sensitive rolling checksum:
;;   h = ((h * 31) + x + 1) mod 2^32
(: drain_checksum (→ (Listof i32) i32 i32))
(define (drain_checksum xs acc)
  (unbox-match [eb xs]
    [(nil) (debox eb) acc]
    [(lcons h t)
     (debox eb)
     (drain_checksum t (i32+ (i32+ (i32* acc 31) h) 1))]))

;; Drain and free every node while capturing the element at 0-based index `idx`.
(: drain_at (→ (Listof i32) i32 i32 i32 i32))
(define (drain_at xs idx found res)
  (unbox-match [eb xs]
    [(nil) (debox eb) (if (i32= found 1) res -1)]
    [(lcons h t)
     (debox eb)
     (if (i32= idx 0)
         (drain_at t -1 1 h)
         (drain_at t (i32- idx 1) found res))]))

;; Repeat in-place reversal `reps` times on the same list (0 data-node allocs).
(: repeat_rev (→ (Listof i32) i32 (Listof i32)))
(define (repeat_rev xs reps)
  (if (s32<= reps 0)
      xs
      (repeat_rev (rev_in_place xs) (i32- reps 1))))

;; Non-cancelling rolling accumulator step: acc = ((acc * 31) + v + 1) mod 2^32
(: mix_step (→ i32 i32 i32))
(define (mix_step acc v)
  (i32+ (i32+ (i32* acc 31) v) 1))

;; --- Shared Wasm32 Scalar Exports ---

(: fixture_len (→ i32 i32))
(define (fixture_len fixture_id)
  (cond
    [(i32= fixture_id 0) 0]
    [(i32= fixture_id 1) 1]
    [(i32= fixture_id 2) 6]
    [(i32= fixture_id 3) 5]
    [(i32= fixture_id 4) 5]
    [(i32= fixture_id 5) 64]
    [else -1]))

(: fixture_reverse_at (→ i32 i32 i32))
(define (fixture_reverse_at fixture_id idx)
  (drain_at (rev_in_place (build_fixture fixture_id)) idx 0 -1))

(: lcg_reverse_at (→ i32 i32 i32 i32))
(define (lcg_reverse_at len seed idx)
  (drain_at (rev_in_place (build_lcg len seed)) idx 0 -1))

(: fixture_checksum (→ i32 i32))
(define (fixture_checksum fixture_id)
  (drain_checksum (rev_in_place (build_fixture fixture_id)) 0))

(: lcg_checksum (→ i32 i32 i32))
(define (lcg_checksum len seed)
  (drain_checksum (rev_in_place (build_lcg len seed)) 0))

;; 0-arg smoke export combining checksums of canonical fixtures 0..5.
(: smoke_verify (→ i32))
(define (smoke_verify)
  (let* ([a0 (mix_step 0 (fixture_checksum 0))]
         [a1 (mix_step a0 (fixture_checksum 1))]
         [a2 (mix_step a1 (fixture_checksum 2))]
         [a3 (mix_step a2 (fixture_checksum 3))]
         [a4 (mix_step a3 (fixture_checksum 4))])
    (mix_step a4 (fixture_checksum 5))))

;; Kernel-only benchmark: 1 build + `reps` in-place reversals + 1 drain/destroy.
(: bench_kernel (→ i32 i32 i32 i32))
(define (bench_kernel len seed reps)
  (drain_checksum (repeat_rev (build_lcg len seed) reps) 0))

;; Build + destroy benchmark (no reversal) using non-cancelling rolling digest.
(: bench_build_destroy_loop (→ i32 i32 i32 i32 i32))
(define (bench_build_destroy_loop len seed rem acc)
  (if (s32<= rem 0)
      acc
      (let ([cs (drain_checksum (build_lcg len seed) 0)])
        (bench_build_destroy_loop len seed (i32- rem 1) (mix_step acc cs)))))

(: bench_build_destroy (→ i32 i32 i32 i32))
(define (bench_build_destroy len seed iters)
  (bench_build_destroy_loop len seed iters 0))

;; End-to-end benchmark: `iters` iterations of build + 1 reverse + drain/destroy.
(: bench_e2e_loop (→ i32 i32 i32 i32 i32))
(define (bench_e2e_loop len seed rem acc)
  (if (s32<= rem 0)
      acc
      (let ([cs (drain_checksum (rev_in_place (build_lcg len seed)) 0)])
        (bench_e2e_loop len seed (i32- rem 1) (mix_step acc cs)))))

(: bench_e2e (→ i32 i32 i32 i32))
(define (bench_e2e len seed iters)
  (bench_e2e_loop len seed iters 0))
