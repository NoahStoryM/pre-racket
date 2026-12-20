#lang racket/base

(require "private/language.rkt"
         (for-syntax racket/base syntax/parse))

(provide (rename-out [base-module-begin #%module-begin])
         let let* let*-values absurd tag match* match/values match-let* match-let*-values
         cond else and or
         (for-syntax (all-from-out racket/base)
                     (all-from-out syntax/parse)))
