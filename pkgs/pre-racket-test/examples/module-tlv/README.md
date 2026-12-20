# TLV decoder with two direct libraries

A TLV record is a tag byte, a length byte, and that many payload bytes.
This example uses the same wire format as the [single-file decoder](../tlv-decoder.rkt).

[`app.rkt`](app.rkt) owns the boxed list and defines its recursive structs.
Both the consuming decoder and the read-only `View` decoder use the same
two libraries via `(require "payload.rkt" "accounting.rkt")`:

- [`payload.rkt`](payload.rkt) takes one payload byte at a time. `payload-step`
  returns the remaining length and the running sum for this record.
- [`accounting.rkt`](accounting.rkt) adds that sum to the total only when
  the record is complete. A truncated record contributes nothing.

Only `i32` values cross the file boundaries. The entry and both libraries
compile to one Wasm module. With the repository linked and WABT installed,
run from the repository root:

```sh
out=$(mktemp -d)
racket pkgs/pre-racket-test/examples/module-tlv/app.rkt > "$out/app.wat"
wat2wasm "$out/app.wat" -o "$out/app.wasm"
wasm-validate "$out/app.wasm"
wasm-interp "$out/app.wasm" --run-all-exports
```

Expected output, one line per check:

```text
check-ok() => i32:1
check-truncated() => i32:1
check-empty() => i32:1
check-tag-only() => i32:1
check-ok-view() => i32:1
```

Each scalar wrapper checks the decoder's status, completed record count, and
payload sum. Both library functions are internal to Wasm. Only the five
checks are exported, and there are no Wasm imports.
