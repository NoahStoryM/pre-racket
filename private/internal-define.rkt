#lang racket/base

(require syntax/parse)

(provide body-seq-tag
         lower-unannotated-internal-define)

;; Private uninterned marker used only to carry the remaining sequential body
;; forms (plus in-body duplicate/pending-annotation tracking) across the
;; existing `let-values` binding path without exposing a new public grammar form.
(define body-seq-tag (string->uninterned-symbol "#%pre-racket-body-seq"))

(define-syntax-class internal-define-binder
  #:description "binding identifier"
  (pattern id:id))

;; Lower one unannotated, single-name internal definition `(define x rhs)` plus
;; its remaining sequential body into a hygienic `(let-values ([(x) rhs]) ...)`
;; syntax object for the existing `let-values` binding path in `expand.rkt`.
(define (lower-unannotated-internal-define def-stx rest-stxs seen pending-annots site)
  (define err-ctx (datum->syntax def-stx (syntax-e def-stx) site def-stx))
  (syntax-parse def-stx
    #:context err-ctx
    [(_ id:internal-define-binder rhs:expr)
     (when (null? rest-stxs)
       (raise-syntax-error 'pre-racket
                           "body cannot end with a definition; a final expression is required"
                           site))
     (define lv-id (datum->syntax #f 'let-values site))
     (define seq-id (datum->syntax #f body-seq-tag site))
     (define body-seq
       (datum->syntax def-stx
                      (list* seq-id
                             (cons #'id seen)
                             pending-annots
                             rest-stxs)
                      site))
     (values #'id
             (datum->syntax def-stx
                            (list lv-id
                                  (list (list (list #'id) #'rhs))
                                  body-seq)
                            site
                            def-stx))]))
