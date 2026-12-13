# Two-file TLV decoder

A TLV record is a tag byte, a length byte, and that many payload bytes.
This example uses the same wire format as the [single-file decoder](../tlv-decoder.rkt).

- [`app.rkt`](app.rkt) owns the boxed linked list, its recursive local structs,
  and the consuming and read-only decoder paths.
- [`accounting.rkt`](accounting.rkt) exports one scalar function that adds a
  completed record's payload sum. No list, box, or nominal type crosses the boundary.

The entry and its relative library compile to one Wasm module. With the
repository linked and WABT installed, run from the repository root:

```sh
out=$(mktemp -d)
racket examples/module-tlv/app.rkt > "$out/app.wat"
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
payload sum. The library function is internal to Wasm; only the five checks
are exported, and there are no Wasm imports.
