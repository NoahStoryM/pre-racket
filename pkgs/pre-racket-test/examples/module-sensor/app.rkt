#lang pre-racket/base

(require "reading.rkt")
(provide sensor-demo)

(: validated-reading (→ i32 i32))
(define (validated-reading raw)
  (define reading (clamp-reading! (put (ebox) raw)))
  (define-values (shell millivolts) (take reading))
  (debox shell)
  millivolts)

(: sensor-demo (→ (Values i32 i32 i32)))
(define (sensor-demo)
  (values (validated-reading -50)
          (validated-reading 1200)
          (validated-reading 5000)))
