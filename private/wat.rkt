#lang racket/base

(require racket/format
         racket/match
         racket/pretty
         racket/string
         "lower.rkt"
         "wasm-ir.rkt")

(provide emit-wat wasm-module->wat)

;; Wasm string escapes are byte-based, including for Unicode export names.
(struct wat-string (value)
  #:property prop:custom-write
  (λ (str out _mode)
    (write-char #\" out)
    (for ([byte (in-bytes (string->bytes/utf-8 (wat-string-value str)))])
      (cond
        [(and (<= 32 byte 126) (not (memv byte '(34 92))))
         (write-char (integer->char byte) out)]
        [else
         (write-char #\\ out)
         (display (~r byte #:base 16 #:min-width 2 #:pad-string "0") out)]))
    (write-char #\" out)))

(define (memory->wat mem)
  (match-define (wasm-memory min-pages max-pages) mem)
  `(memory ,min-pages ,max-pages))

(define (global->wat glob)
  (match-define (wasm-global id mutable? type init) glob)
  `(global ,id ,(if mutable? `(mut ,type) type) ,init))

(define (func->wat fn)
  (match-define (wasm-func id params results locals body) fn)
  `(func ,id
     ,@(for/list ([p (in-list params)]) `(param ,(car p) ,(cadr p)))
     ,@(if (null? results) '() `((result ,@results)))
     ,@(for/list ([l (in-list locals)]) `(local ,(car l) ,(cadr l)))
     ,@body))

(define (export->wat exp)
  (match-define (wasm-export name kind id) exp)
  `(export ,(wat-string name) (,kind ,id)))

(define (wasm-module->wat mod)
  (unless (wasm-module? mod)
    (raise-argument-error 'wasm-module->wat "wasm-module?" mod))
  (match-define (wasm-module memory globals functions exports) mod)
  (define fields
    (append (if memory (list (memory->wat memory)) '())
            (map global->wat globals)
            (map func->wat functions)
            (map export->wat exports)))
  (define out (open-output-string))
  (cond
    [(null? fields)
     (display "(module)\n" out)]
    [else
     (display "(module\n" out)
     (for ([field (in-list fields)] [idx (in-naturals)])
       (define field-out (open-output-string))
       (parameterize ([pretty-print-columns 78])
         (pretty-write field field-out))
       (define lines
         (string-split (string-trim (get-output-string field-out) #px"\n+$" #:left? #f) "\n"))
       (for ([line (in-list lines)] [lidx (in-naturals)])
         (display "  " out)
         (display line out)
         (when (< lidx (sub1 (length lines)))
           (newline out)))
       (if (< idx (sub1 (length fields)))
           (newline out)
           (display ")\n" out)))])
  (get-output-string out))

(define (emit-wat checked)
  (wasm-module->wat (lower-to-wasm checked)))
