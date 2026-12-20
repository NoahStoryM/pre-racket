#lang pre-racket/base

;; Two independent batches use the same borrowed threshold.
;; Each call consumes its own vector, but the caller still owns the threshold.
(provide batch-report-demo)

(: report-status
   (Π ([accepted : Boolean])
      (Refine ([ok : Boolean] [code : i32])
        (and (boolean=? ok accepted)
             (i32= code (if accepted 1 9))))))
(define (report-status accepted)
  (if accepted (values #t 1) (values #f 9)))

(: report (→ (Vectorof i32 3 0) (View (Box i32)) (Values i32 i32)))
(define (report samples threshold)
  (define-values (empty total)
    (for/foldr ([sum 0]) ([sample samples])
      (i32+ sum sample)))
  (drop-empty-vector! empty)
  (define-values (ok code) (report-status (s32>= total (box-ref threshold))))
  (values (if ok total 0) code))

(: batch-report-demo (→ (Values i32 i32 i32 i32)))
(define (batch-report-demo)
  (define a (for/vector #:length 3 ([i (in-range 3)]) (i32+ 7 i)))
  (define b (for/vector #:length 3 ([i (in-range 3)]) (i32+ 2 i)))
  (define threshold (put (ebox) 20))
  (define-values (accepted accepted-code rejected rejected-code)
    (view (threshold)
      (define-values (accepted accepted-code) (report a threshold))
      (define-values (rejected rejected-code) (report b threshold))
      (values accepted accepted-code rejected rejected-code)))
  (define-values (shell _old-limit) (take threshold))
  (debox shell)
  (values accepted accepted-code rejected rejected-code))
