#lang info
(define collection 'multi)
(define version "0.3")
(define deps '("pre-racket-lib" "pre-racket-doc"))
;; Depending on the umbrella also licenses imports owned by the library.
(define implies '("pre-racket-lib"))
(define update-implies '("pre-racket-doc"))
(define pkg-desc "PreRacket language and documentation")
(define license 'MIT)
