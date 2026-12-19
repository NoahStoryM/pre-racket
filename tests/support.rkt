#lang racket/base

(require racket/file
         racket/list
         racket/port
         racket/runtime-path
         racket/string
         racket/system
         rackunit
         "../main.rkt")

(provide compile-datums compile-datums-wasm compile-datums-checked demo-wat demo-wasm demo-checked polymorphic-program climb-program
         copy-operations copy-kind-program structure-program struct-match-program
         wabt-required? require-or-find-wabt
         wasm-has-import-section? output-has-exact-line?
         assemble-wat-with-wabt run-wat-with-wabt)

(define (wabt-required?)
  (define val (getenv "PRE_RACKET_REQUIRE_WABT"))
  (and (string? val)
       (not (string=? val ""))
       (not (string=? val "0"))))

(define (require-or-find-wabt suite-label)
  (define wat2wasm (find-executable-path "wat2wasm"))
  (define wasm-validate (find-executable-path "wasm-validate"))
  (define wasm-interp (find-executable-path "wasm-interp"))
  (define missing
    (for/list ([entry (in-list (list (cons "wat2wasm" wat2wasm)
                                     (cons "wasm-validate" wasm-validate)
                                     (cons "wasm-interp" wasm-interp)))]
               #:unless (cdr entry))
      (car entry)))
  (cond
    [(null? missing)
     (values wat2wasm wasm-validate wasm-interp)]
    [(wabt-required?)
     (fail-check
      (format "~a: PRE_RACKET_REQUIRE_WABT is set, but required WABT tool(s) are missing from PATH: ~a"
              suite-label
              (string-join missing ", ")))
     (values #f #f #f)]
    [else
     ;; Optional skips are informational; DrDr counts stderr as failure.
     (printf "Skipping ~a: missing WABT tool(s) on PATH: ~a (set PRE_RACKET_REQUIRE_WABT=1 to fail instead of skipping).\n"
              suite-label
              (string-join missing ", "))
     (values #f #f #f)]))

(define (run-wabt-tool tool . args)
  (define out (open-output-string))
  (define ok?
    (parameterize ([current-output-port out] [current-error-port out])
      (apply system* tool args)))
  (define output (get-output-string out))
  (unless ok?
    (fail-check (format "~a failed: ~a" tool output)))
  output)

(define (wasm-has-import-section? wasm-bytes)
  (define len (bytes-length wasm-bytes))
  (unless (and (>= len 8)
               (bytes=? (subbytes wasm-bytes 0 8) #"\0asm\1\0\0\0"))
    (error 'wasm-has-import-section? "invalid wasm header"))
  (let loop ([i 8])
    (cond
      [(>= i len) #f]
      [else
       (define sec-id (bytes-ref wasm-bytes i))
       (let read-uleb ([j (add1 i)] [shift 0] [size 0])
         (define b (bytes-ref wasm-bytes j))
         (define next-size (bitwise-ior size (arithmetic-shift (bitwise-and b #x7f) shift)))
         (if (zero? (bitwise-and b #x80))
             (or (= sec-id 2)
                 (loop (+ (add1 j) next-size)))
             (read-uleb (add1 j) (+ shift 7) next-size)))])))

(define (output-has-exact-line? text expected-line)
  (and (member expected-line (string-split (string-replace text "\r" "") "\n")) #t))

(define (assemble-wat-with-wabt wat #:run? [run? #t] #:suite-label [suite-label "pre-racket"])
  (define-values (wat2wasm wasm-validate wasm-interp)
    (require-or-find-wabt suite-label))
  (if (and wat2wasm (or (not run?) wasm-interp))
      (let ([dir (make-temporary-file "pre-racket-wabt-~a" 'directory)])
        (dynamic-wind
          void
          (λ ()
            (define wat-path (build-path dir "program.wat"))
            (define wasm-path (build-path dir "program.wasm"))
            (display-to-file wat wat-path)
            (run-wabt-tool wat2wasm wat-path "-o" wasm-path)
            (when wasm-validate (run-wabt-tool wasm-validate wasm-path))
            (values (file->bytes wasm-path)
                    (and run?
                         (run-wabt-tool wasm-interp "-V" "200000" "--run-all-exports" wasm-path))))
          (λ () (delete-directory/files dir))))
      (values #f #f)))

(define (run-wat-with-wabt wat #:suite-label [suite-label "pre-racket"])
  (define-values (_wasm out) (assemble-wat-with-wabt wat #:run? #t #:suite-label suite-label))
  out)

(define (compile-datums forms)
  (compile-pre-racket (map (λ (form) (datum->syntax #f form)) forms)))

(define (compile-datums-wasm forms)
  (compile-pre-racket-wasm (map (λ (form) (datum->syntax #f form)) forms)))

(define (compile-datums-checked forms)
  (compile-pre-racket-checked (map (λ (form) (datum->syntax #f form)) forms)))

(define-runtime-path demo "../examples/demo.rkt")

(define (read-demo-forms)
  (call-with-input-file demo
    (λ (in)
      (port-count-lines! in)
      (read-line in)
      (port->list (λ (in) (read-syntax demo in)) in))))

;; Read the fixture independently of collection installation. Running the file
;; with Racket exercises the #lang entry point as well.
(define (demo-wat)
  (compile-pre-racket (read-demo-forms)))

(define (demo-wasm)
  (compile-pre-racket-wasm (read-demo-forms)))

(define (demo-checked)
  (compile-pre-racket-checked (read-demo-forms)))

(define polymorphic-program
  '((: box (∀ ([t : Word]) (→ t (Box t))))
    (define (box v) (put (ebox) v))

    (: unbox (∀ ([t : Word]) (→ (Box t) t)))
    (define (unbox b)
      (let*-values ([(eb v) (take b)])
        (debox eb)
        v))

    (: flip (∀ ([a : Word] [b : Word]) (→ a b (Values b a))))
    (define (flip a b) (values b a))

    (: new-slot (∀ ([t : Type]) (→ (EBox t))))
    (define (new-slot) (ann (ebox) (EBox t)))

    (: polymorphic-demo (→ (Values i32 i32 i32)))
    (define (polymorphic-demo)
      (let*-values ([(slot) (unbox (box (new-slot)))]
                    [(inner n) (flip (unbox (put slot 17)) (box 31))])
        (values n (unbox inner) (unbox (unbox (box (box 23)))))))))

;; Polymorphic recursion fixture from the review in issue #3.
(define climb-program
  '((: box (∀ ([t : Word]) (→ t (Box t))))
    (define (box v) (put (ebox) v))
    (: unbox (∀ ([t : Word]) (→ (Box t) t)))
    (define (unbox b) (let*-values ([(eb v) (take b)]) (debox eb) v))

    (: climb (∀ ([t : Word]) (→ i32 t t)))
    (define (climb n x)
      (if (i32!= n 0) (unbox (climb (i32- n 1) (box x))) (ann x t)))

    (: probe (→ (Values i32 i32)))
    (define (probe)
      (let* ([eb (ann (ebox) (EBox i32))]
             [b (put (climb 3 eb) 37)])
        (values (climb 4 11) (unbox b))))))

(define copy-operations
  '((: set-box (∀ ([t : Copy]) (→ (Box t) t (Box t))))
    (define (set-box b v)
      (let-values ([(b2 _old) (swap b v)]) b2))

    (: dup (∀ ([t : Copy]) (→ t (Values t t))))
    (define (dup x) (values x x))

    (: drop (∀ ([t : Copy]) (→ t Void)))
    (define (drop x) (void))))

(define copy-kind-program
  (append
   copy-operations
   '((: box (∀ ([t : Word]) (→ t (Box t))))
     (define (box v) (put (ebox) v))
     (: unbox (∀ ([t : Word]) (→ (Box t) t)))
     (define (unbox b) (let*-values ([(eb v) (take b)]) (debox eb) v))

     (: word-id (∀ ([t : Word]) (→ t t)))
     (define (word-id x) x)
     (: copy-round-trip (∀ ([t : Copy]) (→ t t)))
     (define (copy-round-trip x) (word-id (unbox (box x))))

     (: read-box (∀ ([t : Copy]) (→ (Box t) (Values (Box t) t))))
     (define (read-box b) (peek b))

     (: copy-probe (→ (Values i32 i32 i32)))
     (define (copy-probe)
       (let*-values ([(x y) (dup (copy-round-trip 7))]
                     [(b before) (read-box (box x))]
                     [(b) (set-box b (i32+ y 26))]
                     [(b after) (read-box b)])
         (drop (unbox b))
         (values x before after))))))

(define structure-program
  `((struct point ([x : i32] [y : i32]) #:type-name Point)
    (struct ([a : Word] [b : Word]) pair ([fst : a] [snd : b]) #:type-name Pair)
    (struct node ([val : i32] [next : (EBox Node)]) #:type-name Node)

    (: box (∀ ([t : Word]) (→ t (Box t))))
    (define (box v) (put (ebox) v))
    (: unbox (∀ ([t : Word]) (→ (Box t) t)))
    (define (unbox b) (let*-values ([(eb v) (take b)]) (debox eb) v))

    ;; Run first so the small block and guard start next to each other. Reusing
    ;; the small block for a Point would overwrite the guard's word.
    (: bucket-probe (→ (Values i32 i32 i32 i32)))
    (define (bucket-probe)
      (let*-values ([(small) (box 5)]
                    [(guard) (box 41)]
                    [(eb x y) (point-take (put (ebox) (point 11 12)))]
                    [(_) (debox eb)]
                    [(old) (unbox small)]
                    [(p) (point-put (ebox) 101 102)]
                    [(small) (box 72)]
                    [(eb x y) (point-take p)])
        (debox eb)
        (churn-points 700)
        (values (unbox guard) (unbox small) x y)))

    (: point-probe (→ (Values i32 i32 i32 i32 i32)))
    (define (point-probe)
      (let*-values ([(eb) (ann (ebox) (EBox Point))]
                    [(p) (point-put eb 10 20)]
                    [(p before) (point-x p)]
                    [(p old) (point-swap-x p 14)]
                    [(p swapped) (point-x p)]
                    [(p) (point-set-x p 19)]
                    [(eb x y) (point-take p)]
                    [(p) (point-put eb (i32+ x y) old)]
                    [(eb sum previous) (point-take p)])
        (debox eb)
        (values before swapped x sum previous)))

    (: pair-probe (→ (Values i32 i32 i32)))
    (define (pair-probe)
      (let*-values ([(p) (put (ebox) (pair 7 (box 31)))]
                    [(p fst) (pair-fst p)]
                    [(p old) (pair-swap-snd p (box 42))]
                    [(eb tag new) (pair-take p)])
        (debox eb)
        (values fst (unbox old) (unbox new))))

    (: node-probe (→ i32))
    (define (node-probe)
      (let*-values ([(node) (node-put (ebox) 77 (ebox))]
                    [(eb v tail) (node-take node)])
        (debox tail)
        (debox eb)
        v))

    (: recycle-point (→ Void))
    (define (recycle-point)
      (let-values ([(eb x y) (point-take (point-put (ebox) 1 2))])
        (debox eb)))

    (: recycle-point-probe (→ (Values)))
    (define (recycle-point-probe)
      (void->values (recycle-point)))

    ;; The probe recycles 8,400 points, too many to fit on one page with bump
    ;; allocation alone.
    (: churn-points (→ i32 Void))
    (define (churn-points n)
      (if (i32!= n 0)
          (begin ,@(make-list 12 '(recycle-point)) (churn-points (i32- n 1)))
          (void)))))

(define struct-match-program
  '((struct point ([x : i32] [y : i32]) #:type-name Point)
    (struct ([a : Word] [b : Word]) pair ([fst : a] [snd : b]) #:type-name Pair)
    (struct node ([val : i32] [next : (EBox Node)]) #:type-name Node)

    (: box (∀ ([t : Word]) (→ t (Box t))))
    (define (box v) (put (ebox) v))
    (: unbox (∀ ([t : Word]) (→ (Box t) t)))
    (define (unbox b) (let*-values ([(eb v) (take b)]) (debox eb) v))

    (: point-match-probe (→ (Values i32 i32 i32 i32)))
    (define (point-match-probe)
      (let-values ([(eb v) (take (put (ebox) (point 10 20)))])
        (match v
          [(point x y)
           (let-values ([(eb2 v2) (take (point-put eb 31 42))])
             (match v2
               [(point new-x new-y)
                (debox eb2)
                (values x y new-x new-y)]))])))

    (: flip-fields (∀ ([a : Word] [b : Word]) (→ (Box (Pair a b)) (Values (EBox (Pair a b)) b a))))
    (define (flip-fields p)
      (let-values ([(eb v) (take p)])
        (match v [(pair x y) (values eb y x)])))

    (: pair-match-probe (→ (Values i32 i32 i32 i32)))
    (define (pair-match-probe)
      (let-values ([(eb v) (take (put (ebox) (pair 7 (box 31))))])
        (match v
          [(pair n old)
           (debox eb)
           (let*-values ([(eb2 new new-n) (flip-fields (pair-put (ebox) 9 (box 42)))])
             (debox eb2)
             (values n (unbox old) new-n (unbox new)))])))

    (: node-match-probe (→ i32))
    (define (node-match-probe)
      (let-values ([(eb v) (take (put (ebox) (node 77 (ebox))))])
        (match v
          [(node value next)
           (debox next)
           (debox eb)
           value])))))
