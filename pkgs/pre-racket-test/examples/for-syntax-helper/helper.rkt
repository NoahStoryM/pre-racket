#lang racket/base

(provide pack-flags)

;; Runs in host Racket at compile time (phase 1), never in WebAssembly.
(define (pack-flags bits)
  (for/fold ([mask 0]) ([b (in-list bits)])
    (bitwise-ior mask (arithmetic-shift 1 b))))
