#lang info

(define collection "pre-racket")
(define version "0.3")
;; The shipped experiments require RackUnit outside tests/.
(define deps '("base" "rackunit-lib"))
(define pkg-desc "PreRacket: a linear systems language compiling to WebAssembly linear memory")
(define license 'MIT)

(define raco-commands
  '(("pre-racket-examples"
     (submod pre-racket/private/examples-wat raco-command)
     "Compile examples/*.rkt to optimized examples/wat/*.wat"
     #f)))
