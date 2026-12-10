#lang racket/base

(require syntax/parse)

(provide lower-unannotated-internal-define)

(define-syntax-class internal-define-binder
  #:description "binding identifier"
  (pattern id:id))

(define (same-srcloc? a b)
  (and (equal? (syntax-source a) (syntax-source b))
       (equal? (syntax-position a) (syntax-position b))
       (equal? (syntax-span a) (syntax-span b))))

;; Lower one unannotated, single-name internal definition `(define x rhs)` plus
;; its non-empty remaining sequential body into a hygienic
;; `(let-values ([(x) rhs]) rest ...)` syntax object.
;; Handwritten and macro-forwarded bad subforms keep their original `source-key`
;; span as primary blame; macro-synthesized bad subforms blame `site`.
(define (lower-unannotated-internal-define def-stx rest-stxs site source-key)
  (define err-ctx (datum->syntax def-stx (syntax-e def-stx) site def-stx))
  (with-handlers ([exn:fail:syntax?
                   (λ (e)
                     (define raw-exprs (exn:fail:syntax-exprs e))
                     (define raw-primary (and (pair? raw-exprs) (car raw-exprs)))
                     (define marked (and (syntax? raw-primary) (syntax-property raw-primary source-key)))
                     (define primary (or marked site))
                     (define extra
                       (if (and (not marked)
                                (syntax? raw-primary)
                                (syntax-source raw-primary)
                                (not (same-srcloc? raw-primary site)))
                           (list raw-primary)
                           '()))
                     (raise (exn:fail:syntax (exn-message e)
                                             (exn-continuation-marks e)
                                             (cons primary extra))))])
    (syntax-parse def-stx
      #:context err-ctx
      [(_ id:internal-define-binder rhs:expr)
       (when (null? rest-stxs)
         (raise-syntax-error 'pre-racket
                             "body cannot end with a definition; a final expression is required"
                             site))
       (define lv-id (datum->syntax #f 'let-values site))
       (datum->syntax def-stx
                      (list* lv-id
                             (list (list (list #'id) #'rhs))
                             rest-stxs)
                      site
                      def-stx)])))
