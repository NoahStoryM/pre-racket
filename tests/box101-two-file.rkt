#lang racket/base

;; BOX101-ONE: minimal two-file resource-boundary verification for exact
;; `(-> (Box i32) (Box i32))` across PreRacket's two-file linker boundary.
;;
;; Verifies:
;; - Library `inc-box : (-> (Box i32) (Box i32))` using existing `take -> +1 -> put`
;; - Entry invoking `inc-box` through a Racket `for-syntax` macro, observing 42, and `debox`ing
;; - Handwritten single-file control parity (Path A + Wasm IR + actual WABT opt=#t/#f)
;; - Direct structural AND runtime Wasm evidence of:
;;     * identical box identity & in-place update
;;     * zero library allocations / deallocations
;;     * exactly one allocation and one deallocation across `main()`
;;     * sole `"main"` export and zero Wasm imports
;; - Macro-generated duplicate consumption rejected at originating user call site
;; - Tight boundary rejections (entry Box exports and non-exact Box library signatures)

(require racket/file
         racket/match
         racket/path
         racket/port
         racket/runtime-path
         racket/string
         rackunit
         "../main.rkt"
         "../private/eval.rkt"
         "../private/exp-two-file-link.rkt"
         "../private/wasm-ir.rkt"
         "../private/wat.rkt"
         (only-in "support.rkt"
                  wasm-has-import-section?
                  assemble-wat-with-wabt))

(define-runtime-path repo-root "..")
(define-runtime-path wasm-ir-path "../private/wasm-ir.rkt")
(define test-base-ns (current-namespace))

(define (output-lines text)
  (filter (λ (s) (not (string=? s "")))
          (string-split (string-replace text "\r" "") "\n")))

(define (with-temp-tree files proc)
  (define dir (make-temporary-file "pre-racket-box101-~a" 'directory))
  (define links-path (make-temporary-file "pre-racket-box101-links-~a.rktd"))
  (dynamic-wind
    void
    (λ ()
      (for ([entry (in-list files)])
        (define dest (build-path dir (car entry)))
        (make-parent-directory* dest)
        (display-to-file (cdr entry) dest #:exists 'truncate))
      (write-to-file (list (list "pre-racket" (path->string (simplify-path repo-root))))
                     links-path #:exists 'truncate)
      (proc dir links-path))
    (λ ()
      (delete-file links-path)
      (delete-directory/files dir))))

(define (read-file-forms path)
  (call-with-input-file path
    (λ (in)
      (port-count-lines! in)
      (define first-line (string-trim (read-line in 'any)))
      (define tier
        (cond
          [(equal? first-line "#lang pre-racket/base") 'base]
          [(equal? first-line "#lang pre-racket") 'main]
          [(equal? first-line "#lang pre-racket/kernel") 'kernel]
          [else (raise-argument-error 'read-file-forms "pre-racket #lang header" first-line)]))
      (values tier (port->list (λ (p) (read-syntax path p)) in)))))

(define (eval-lang-from-cwd cwd links-path abs-file-path)
  (define ns (make-base-namespace))
  (namespace-attach-module test-base-ns wasm-ir-path ns)
  (parameterize ([current-directory cwd]
                 [current-load-relative-directory #f]
                 [current-library-collection-links
                  (cons links-path (current-library-collection-links))]
                 [current-namespace ns]
                 [read-accept-reader #t])
    (define wat (dynamic-require abs-file-path 'wat))
    (define wasm (dynamic-require `(submod ,abs-file-path pre-racket-wasm) 'wasm))
    (values wat wasm)))

(define (func-by-id mod fid)
  (or (for/first ([f (in-list (wasm-module-functions mod))]
                  #:when (eq? (wasm-func-id f) fid))
        f)
      (fail-check (format "missing Wasm function ~a" fid))))

(define (count-matching-instrs instrs pred)
  (for/sum ([ins (in-list instrs)])
    (+ (if (pred ins) 1 0)
       (match ins
         [`(if (result ,_ ...) (then ,t ...) (else ,e ...))
          (+ (count-matching-instrs t pred) (count-matching-instrs e pred))]
         [`(if (then ,t ...) (else ,e ...))
          (+ (count-matching-instrs t pred) (count-matching-instrs e pred))]
         [`(if (then ,t ...))
          (count-matching-instrs t pred)]
         [`(block ,_ (result ,_ ...) ,body ...)
          (count-matching-instrs body pred)]
         [`(block ,_ ,body ...)
          (count-matching-instrs body pred)]
         [`(loop ,_ (result ,_ ...) ,body ...)
          (count-matching-instrs body pred)]
         [`(loop ,_ ,body ...)
          (count-matching-instrs body pred)]
         [_ 0]))))

(define (count-calls-matching instrs sym-pred)
  (count-matching-instrs
   instrs
   (λ (ins)
     (match ins
       [`(call ,target) (sym-pred target)]
       [_ #f]))))

(define (alloc-call? sym)
  (regexp-match? #rx"^\\$alloc-" (symbol->string sym)))

(define (free-call? sym)
  (regexp-match? #rx"^\\$free-" (symbol->string sym)))

(define (rewrite-call-target instrs from-id to-id)
  (for/list ([ins (in-list instrs)])
    (match ins
      [`(call ,target) #:when (eq? target from-id) `(call ,to-id)]
      [_ ins])))

;; Attach test-only observer functions to a copy of the exact compiled wasm-module
;; (without altering $alloc-4, $free-4, $lib__0__inc-box, or $main) so WABT can
;; directly verify runtime allocator state, box pointer identity, and in-place write.
(define (instrument-box101-probes mod lib-fn-id)
  (match-define (wasm-module memory globals functions _exports) mod)
  ;; Probe 1: run actual $main(), assert result == 42, $bump == 8 (4 -> 8: exactly 1 alloc),
  ;; $free-head-4 == 4 (that exact box was freed), and mem[4] == 0 (freelist length 1).
  (define probe-main-lifecycle
    (wasm-func
     '$probe-main-lifecycle
     '()
     '(i32)
     '([$res i32])
     '((call $main)
       (local.set $res)
       ;; ($res == 42) && ($bump == 8) && ($free-head-4 == 4) && (i32.load(4) == 0)
       (local.get $res)
       (i32.const 42)
       (i32.eq)
       (global.get $bump)
       (i32.const 8)
       (i32.eq)
       (i32.and)
       (global.get $free-head-4)
       (i32.const 4)
       (i32.eq)
       (i32.and)
       (i32.const 4)
       (i32.load)
       (i32.const 0)
       (i32.eq)
       (i32.and))))
  ;; Probe 2: allocate a fresh 4-byte box, store 41, record ($bump, $free-head-4),
  ;; call the actual compiled library function, and assert:
  ;;   ptr_out == ptr_in (same box identity),
  ;;   i32.load(ptr_in) == 42 (in-place update),
  ;;   $bump unchanged (0 library allocations),
  ;;   $free-head-4 unchanged (0 library deallocations).
  (define probe-lib-in-place
    (wasm-func
     '$probe-lib-in-place
     '()
     '(i32)
     '([$ptr i32] [$out i32] [$bump0 i32] [$free0 i32])
     `((call $alloc-4)
       (local.set $ptr)
       (local.get $ptr)
       (i32.const 41)
       (i32.store)
       (global.get $bump)
       (local.set $bump0)
       (global.get $free-head-4)
       (local.set $free0)
       (local.get $ptr)
       (call ,lib-fn-id)
       (local.set $out)
       (local.get $out)
       (local.get $ptr)
       (i32.eq)
       (local.get $ptr)
       (i32.load)
       (i32.const 42)
       (i32.eq)
       (i32.and)
       (global.get $bump)
       (local.get $bump0)
       (i32.eq)
       (i32.and)
       (global.get $free-head-4)
       (local.get $free0)
       (i32.eq)
       (i32.and))))
  (wasm-module
   memory
   globals
   (append functions (list probe-main-lifecycle probe-lib-in-place))
   (list (wasm-export "probe_main_lifecycle" 'func '$probe-main-lifecycle)
         (wasm-export "probe_lib_in_place" 'func '$probe-lib-in-place))))

(define macro-helper-source
  #<<HELPER
#lang racket/base
(require syntax/parse)
(provide gen-bump-call gen-dup-call)

(define (gen-bump-call stx)
  (syntax-parse stx
    [(_ f:id b:expr)
     (datum->syntax stx (list #'f #'b) stx stx)]))

(define (gen-dup-call stx)
  (syntax-parse stx
    [(_ f:id b:expr)
     (define (id s) (datum->syntax stx s stx stx))
     (datum->syntax
      stx
      (list (id 'let) (list (list (id 'b1) (list #'f #'b)))
            (list (id 'let) (list (list (id 'b2) (list #'f #'b)))
                  (list (id 'let*-values)
                        (list (list (list (id 'eb1) (id 'v1)) (list (id 'take) (id 'b1)))
                              (list (list (id 'eb2) (id 'v2)) (list (id 'take) (id 'b2))))
                        (list (id 'debox) (id 'eb1))
                        (list (id 'debox) (id 'eb2))
                        (list (id 'i32+) (id 'v1) (id 'v2)))))
      stx stx)]))
HELPER
  )

(define box-lib-source
  #<<LIB
#lang pre-racket/base
(provide inc-box)
(: inc-box (-> (Box i32) (Box i32)))
(define (inc-box b)
  (let*-values ([(eb x) (take b)])
    (put eb (i32+ x 1))))
LIB
  )

(define box-app-source
  #<<APP
#lang pre-racket/base
(require (for-syntax "macro-helper.rkt"))
(require "lib.rkt")
(define-syntax (bump-box stx) (gen-bump-call stx))
(: main (-> i32))
(define (main)
  (let ([b0 (put (ebox) 41)])
    (let ([b1 (bump-box inc-box b0)])
      (let*-values ([(eb v) (take b1)])
        (debox eb)
        v))))
APP
  )

(define single-file-control-source
  #<<SINGLE
#lang pre-racket/base
(: inc-box (-> (Box i32) (Box i32)))
(define (inc-box b)
  (let*-values ([(eb x) (take b)])
    (put eb (i32+ x 1))))
(: main (-> i32))
(define (main)
  (let ([b0 (put (ebox) 41)])
    (let ([b1 (inc-box b0)])
      (let*-values ([(eb v) (take b1)])
        (debox eb)
        v))))
SINGLE
  )

(module+ test
  (test-case "BOX101-ONE: cross-file Box i32 -> Box i32 via for-syntax macro matches single-file control (Path A + Wasm opt=#t/#f + in-place/alloc evidence)"
    (with-temp-tree
     (list (cons "macro-helper.rkt" macro-helper-source)
           (cons "lib.rkt" box-lib-source)
           (cons "app.rkt" box-app-source)
           (cons "single.rkt" single-file-control-source))
     (λ (dir links-path)
       (define app-path (simplify-path (build-path dir "app.rkt")))
       (define single-path (simplify-path (build-path dir "single.rkt")))
       (define-values (app-tier app-forms) (read-file-forms app-path))
       (define-values (single-tier single-forms) (read-file-forms single-path))

       ;; 1. Path A independent evaluation (enforces zero-leak invariant)
       (define app-checked-pub (compile-pre-racket-checked app-forms #:tier app-tier))
       (define-values (app-checked-exp _exp-exports) (compile-exp-two-file-checked app-path))
       (define single-checked (compile-pre-racket-checked single-forms #:tier single-tier))
       (check-equal? (eval-pre-racket-export app-checked-pub "main") (eval-ok '(42)))
       (check-equal? (eval-pre-racket-export app-checked-exp "main") (eval-ok '(42)))
       (check-equal? (eval-pre-racket-export single-checked "main") (eval-ok '(42)))

       ;; 2. Public #lang path
       (define-values (lang-wat lang-wasm) (eval-lang-from-cwd dir links-path app-path))
       (check-equal? (map wasm-export-name (wasm-module-exports lang-wasm)) '("main"))
       (check-equal? lang-wat (wasm-module->wat lang-wasm))

       ;; 3. Compare two-file (public API + exp linker) against handwritten single-file control
       ;;    for both opt?=#t and opt?=#f.
       (define wat-by-opt (make-hasheq))
       (for ([opt? (in-list '(#f #t))])
         (define pub-wasm (compile-pre-racket-wasm app-forms #:tier app-tier #:opt? opt?))
         (define exp-wasm (compile-exp-two-file-wasm app-path #:opt? opt?))
         (define single-wasm (compile-pre-racket-wasm single-forms #:tier single-tier #:opt? opt?))
         (define pub-wat (compile-pre-racket app-forms #:tier app-tier #:opt? opt?))
         (define exp-wat (compile-exp-two-file-wat app-path #:opt? opt?))
         (hash-set! wat-by-opt opt? pub-wat)

         ;; Exact consistency between public API and experimental linker
         (check-equal? pub-wat (wasm-module->wat pub-wasm))
         (check-equal? exp-wat pub-wat)
         (when opt?
           (check-equal? lang-wat pub-wat))

         ;; Sole expected entry export; library function is NOT exported
         (check-equal? (map wasm-export-name (wasm-module-exports pub-wasm)) '("main"))
         (check-equal? (map wasm-export-name (wasm-module-exports single-wasm)) '("main"))

         ;; Structural IR proof:
         ;; - $lib__0__inc-box performs 0 allocs, 0 frees, 1 i32.load, 1 i32.store,
         ;;   and has the exact same body as single-file $inc-box.
         ;; - $main performs 1 $alloc-4, 1 call to $lib__0__inc-box, 1 $free-4,
         ;;   and matches single-file $main modulo callee symbol.
         (define lib-fn (func-by-id pub-wasm '$lib__0__inc-box))
         (define single-lib-fn (func-by-id single-wasm '$inc-box))
         (define main-fn (func-by-id pub-wasm '$main))
         (define single-main-fn (func-by-id single-wasm '$main))

         (check-equal? (count-calls-matching (wasm-func-body lib-fn) alloc-call?) 0)
         (check-equal? (count-calls-matching (wasm-func-body lib-fn) free-call?) 0)
         (check-equal? (count-matching-instrs (wasm-func-body lib-fn) (λ (i) (equal? i '(i32.load)))) 1)
         (check-equal? (count-matching-instrs (wasm-func-body lib-fn) (λ (i) (equal? i '(i32.store)))) 1)
         (check-equal? (wasm-func-params lib-fn) (wasm-func-params single-lib-fn))
         (check-equal? (wasm-func-results lib-fn) (wasm-func-results single-lib-fn))
         (check-equal? (wasm-func-locals lib-fn) (wasm-func-locals single-lib-fn))
         (check-equal? (wasm-func-body lib-fn) (wasm-func-body single-lib-fn))

         (check-equal? (count-calls-matching (wasm-func-body main-fn) alloc-call?) 1)
         (check-equal? (count-calls-matching (wasm-func-body main-fn) (λ (s) (eq? s '$alloc-4))) 1)
         (check-equal? (count-calls-matching (wasm-func-body main-fn) free-call?) 1)
         (check-equal? (count-calls-matching (wasm-func-body main-fn) (λ (s) (eq? s '$free-4))) 1)
         (check-equal? (count-calls-matching (wasm-func-body main-fn) (λ (s) (eq? s '$lib__0__inc-box))) 1)
         (check-equal? (rewrite-call-target (wasm-func-body main-fn) '$lib__0__inc-box '$inc-box)
                       (wasm-func-body single-main-fn))

         ;; Actual WABT validation & execution of the UNMODIFIED compiled Wasm binary:
         ;; zero imports, sole export main() => i32:42.
         (define-values (wasm-bytes out)
           (assemble-wat-with-wabt pub-wat #:suite-label "tests/box101-two-file.rkt"))
         (when wasm-bytes
           (check-false (wasm-has-import-section? wasm-bytes))
           (check-equal? (output-lines out) '("main() => i32:42")))

         ;; Actual WABT runtime probe on the compiled $main and $lib__0__inc-box:
         ;; proves runtime 1-alloc/1-free lifecycle, exact pointer identity preservation,
         ;; in-place memory write (41 -> 42), and 0 library allocations/deallocations.
         (define probed-wat (wasm-module->wat (instrument-box101-probes pub-wasm '$lib__0__inc-box)))
         (define-values (probe-bytes probe-out)
           (assemble-wat-with-wabt probed-wat #:suite-label "tests/box101-two-file.rkt"))
         (when probe-bytes
           (check-false (wasm-has-import-section? probe-bytes))
           (check-equal? (output-lines probe-out)
                         '("probe_main_lifecycle() => i32:1"
                           "probe_lib_in_place() => i32:1"))))

       ;; Verify opt?=#f and opt?=#t actually produce distinct WAT
       (check-not-equal? (hash-ref wat-by-opt #f) (hash-ref wat-by-opt #t)))))

  (test-case "BOX101-ONE: macro-generated duplicate consumption is rejected at originating user call site"
    (define dup-app-source
      #<<APP
#lang pre-racket/base
(require (for-syntax "macro-helper.rkt"))
(require "lib.rkt")
(define-syntax (dup-bump stx) (gen-dup-call stx))
(: main (-> i32))
(define (main)
  (let ([b0 (put (ebox) 41)])
    (dup-bump inc-box b0)))
APP
      )
    (with-temp-tree
     (list (cons "macro-helper.rkt" macro-helper-source)
           (cons "lib.rkt" box-lib-source)
           (cons "app.rkt" dup-app-source))
     (λ (dir links-path)
       (define app-path (simplify-path (build-path dir "app.rkt")))
       (define-values (tier forms) (read-file-forms app-path))
       (define (dup-consume-at-call-site? e)
         (and (exn:fail:syntax? e)
              (regexp-match? #rx"linear binding already consumed: b0" (exn-message e))
              (pair? (exn:fail:syntax-exprs e))
              (let ([stx (car (exn:fail:syntax-exprs e))])
                (and (equal? (syntax-source stx) app-path)
                     (equal? (syntax-line stx) 8)
                     (equal? (syntax-column stx) 22)))))
       (check-exn dup-consume-at-call-site?
                  (λ () (compile-pre-racket-checked forms #:tier tier)))
       (check-exn dup-consume-at-call-site?
                  (λ () (compile-exp-two-file-checked app-path)))
       (check-exn dup-consume-at-call-site?
                  (λ () (eval-lang-from-cwd dir links-path app-path))))))

  (test-case "BOX101-ONE: boundary stays tight (entry Box export and non-exact Box library signatures remain rejected)"
    ;; 1. Entry still cannot export `(-> (Box i32) (Box i32))` as a Wasm host export
    (define entry-box-export-app
      #<<APP
#lang pre-racket/base
(require "lib.rkt")
(provide local-inc)
(: local-inc (-> (Box i32) (Box i32)))
(define (local-inc b) (inc-box b))
(: main (-> i32))
(define (main)
  (let ([b (local-inc (put (ebox) 41))])
    (let*-values ([(eb v) (take b)])
      (debox eb)
      v)))
APP
      )
    (with-temp-tree
     (list (cons "lib.rkt" box-lib-source)
           (cons "app.rkt" entry-box-export-app))
     (λ (dir _links-path)
       (define app-path (simplify-path (build-path dir "app.rkt")))
       (define-values (tier forms) (read-file-forms app-path))
       (define (entry-reject? e)
         (and (exn:fail:syntax? e)
              (regexp-match? #rx"entry exported function local-inc must have a monomorphic i32 signature"
                             (exn-message e))))
       (check-exn entry-reject? (λ () (compile-pre-racket forms #:tier tier)))
       (check-exn entry-reject? (λ () (compile-exp-two-file-wasm app-path)))))

    ;; 2. Non-exact Box signatures in library remain rejected at library provide site
    (define bad-lib-cases
      (list
       (cons "EBox i32 -> EBox i32"
             #<<LIB
#lang pre-racket/base
(provide f)
(: f (-> (EBox i32) (EBox i32)))
(define (f eb) eb)
LIB
             )
       (cons "Box i32 -> i32"
             #<<LIB
#lang pre-racket/base
(provide f)
(: f (-> (Box i32) i32))
(define (f b)
  (let*-values ([(eb v) (take b)])
    (debox eb)
    v))
LIB
             )
       (cons "i32 -> Box i32"
             #<<LIB
#lang pre-racket/base
(provide f)
(: f (-> i32 (Box i32)))
(define (f x) (put (ebox) x))
LIB
             )
       (cons "Box Boolean -> Box Boolean"
             #<<LIB
#lang pre-racket/base
(provide f)
(: f (-> (Box Boolean) (Box Boolean)))
(define (f b) b)
LIB
             )
       (cons "2-arg Box i32 -> Box i32"
             #<<LIB
#lang pre-racket/base
(provide f)
(: f (-> (Box i32) i32 (Box i32)))
(define (f b d)
  (let*-values ([(eb v) (take b)])
    (put eb (i32+ v d))))
LIB
             )
       (cons "polymorphic Box t -> Box t"
             #<<LIB
#lang pre-racket/base
(provide f)
(: f (∀ ([t : Type]) (-> (Box t) (Box t))))
(define (f b) b)
LIB
             )))
    (define dummy-app
      #<<APP
#lang pre-racket/base
(require "lib.rkt")
(: main (-> i32))
(define (main) 42)
APP
      )
    (for ([entry (in-list bad-lib-cases)])
      (with-temp-tree
       (list (cons "lib.rkt" (cdr entry))
             (cons "app.rkt" dummy-app))
       (λ (dir _links-path)
         (define app-path (simplify-path (build-path dir "app.rkt")))
         (define-values (tier forms) (read-file-forms app-path))
         (define (lib-reject? e)
           (and (exn:fail:syntax? e)
                (regexp-match? #rx"monomorphic i32 exports from library" (exn-message e))))
         (check-exn lib-reject? (λ () (compile-pre-racket-checked forms #:tier tier)))
         (check-exn lib-reject? (λ () (compile-exp-two-file-checked app-path))))))))
