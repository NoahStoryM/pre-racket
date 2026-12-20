#lang info
(define collection "pre-racket-test")
(define version "0.3")
(define deps '("base" "pre-racket-lib" "rackunit-lib"))
(define build-deps '("compiler-lib"))
(define compile-omit-paths '("examples"))
(define test-omit-paths '("examples"))
(define raco-commands
  '(("pre-racket-examples"
     (submod pre-racket-test/private/examples-wat raco-command)
     "Check or regenerate the optimized PreRacket example WAT snapshots"
     #f)))
(define pkg-desc "PreRacket tests and executable fixtures")
(define license 'MIT)
