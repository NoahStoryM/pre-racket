#lang racket/base

(provide (struct-out wasm-memory)
         (struct-out wasm-global)
         (struct-out wasm-func)
         (struct-out wasm-export)
         (struct-out wasm-module))

;; Fixed linear memory limits in 64 KiB Wasm pages.
(struct wasm-memory (min max) #:transparent)

;; Module-level global variable:
;;   id       : symbol (e.g. '$bump)
;;   mutable? : boolean?
;;   type     : symbol (e.g. 'i32)
;;   init     : Wasm constant instruction S-expression (e.g. '(i32.const 4))
(struct wasm-global (id mutable? type init) #:transparent)

;; Structured Wasm function:
;;   id      : symbol (e.g. '$inc-box or '$alloc-4)
;;   params  : (listof (list/c symbol? symbol?))
;;   results : (listof symbol?)
;;   locals  : (listof (list/c symbol? symbol?))
;;   body    : list of structured Wasm instruction S-expressions
(struct wasm-func (id params results locals body) #:transparent)

;; Host export with a raw unescaped Racket string name.
;; UTF-8 byte escaping is left to the WAT serializer.
(struct wasm-export (name kind id) #:transparent)

;; Shared lowered Wasm module representation consumed by WAT serialization
;; and future in-Racket execution without re-lowering or reparsing WAT.
;; `memory` is a `wasm-memory` or `#f` for pure stack-only modules.
(struct wasm-module (memory globals functions exports) #:transparent)
