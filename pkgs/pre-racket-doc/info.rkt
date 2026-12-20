#lang info
(define collection "pre-racket-doc")
(define version "0.3")
(define deps '("base"))
(define build-deps '("scribble-lib" "racket-doc" "pre-racket-lib"))
(define scribblings '(("scribblings/pre-racket.scrbl" () (language))))
(define pkg-desc "PreRacket language and compiler documentation")
(define license 'MIT)
