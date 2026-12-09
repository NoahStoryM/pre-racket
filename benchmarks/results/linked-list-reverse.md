# Results: `linked-list-reverse` (Workload 1)

**Baseline:** `v0.3.0` (`b1867fc9a579075af8f33a4708bdbaf311ce0058`)  
**Issue:** [#85](https://github.com/NoahStoryM/pre-racket/issues/85)  
**Date (UTC):** `2026-12-09T15:18:55Z`

## 1. Environment & Tool Versions

| Tool / Component | Version / Status |
|---|---|
| OS / Arch | `Linux 6.12.117+ x86_64` |
| Racket | `Welcome to Racket v9.3 [cs].` |
| WABT (`wat2wasm`, `wasm-validate`, `wasm-interp`, `wasm2wat`) | `1.0.36` |
| Wasm Engine (`node`) | `v18.20.4` (`V8 10.2.154.26-node.37`) |
| Python (`gen_fixtures.py`) | `Python 3.11.2` |
| `clang` / `wasm-ld` (`wasm32-unknown-unknown`) | `Debian clang version 14.0.6` · `Debian LLD 14.0.6` |
| `rustc` (`wasm32-unknown-unknown`, `libstd-rust-dev-wasm32`) | `rustc 1.63.0` (`cargo`: MISSING; built directly with `rustc --target wasm32-unknown-unknown --crate-type cdylib`) |
| `wasm-opt` (Binaryen) | `wasm-opt version 108` |
| `zig` (`wasm32-freestanding`) | **MISSING** (not packaged in Debian bookworm apt; blocks Zig `wasm32` and Zig `wasm-opt` builds; recipe uses `-fstrip` for Binaryen compatibility) |
| `gcc` (x86_64 native only) | `gcc (Debian 12.2.0-14+deb12u1) 12.2.0` (used ONLY for separate native C semantic sanity check; excluded from Wasm rankings) |

## 2. Commands Executed

```bash
# 1. Verify fixtures.json matches independent Python oracle
python3 benchmarks/linked-list-reverse/tests/gen_fixtures.py --check

# 2. PreRacket Path A + Path C (WABT, #:opt? #f/#t) + static WAT invariant suite
PRE_RACKET_REQUIRE_WABT=1 raco test benchmarks/linked-list-reverse/tests/linked-list-reverse.rkt

# 3. Full reproducible build + wasm32 verification + 11 negative controls + optional Binaryen track + timing + separate native C sanity check
bash benchmarks/harness/build_and_run.sh --bench --native-c-sanity
```

## 3. Acceptance & Verification Matrix

| Target | Build | `wasm-validate` | Full Output Order (`0..5` + LCG) | Physical Node Identity | 0 Data-Node Alloc/Free During Rev | Full Disposal (0 Leaks) | Status |
|---|---|---|---|---|---|---|---|
| **PreRacket Path A** (`eval.rkt`) | N/A | N/A | PASS (`0..5`, LCG `0,1,16,64`, `bench_build_destroy`/`bench_e2e` `iters=1,2,3`) | N/A (abstract linear heap) | PASS (static linearity) | PASS (Path A zero-leak check) | **RUN / PASS** |
| **PreRacket Path C (`#:opt? #f`)** | PASS (`wat2wasm`, byte-matched) | PASS | PASS (`0..5` + LCG `0..2048` + non-zero bench digests) | PASS (12/12 via isolated WAT hooks) | PASS (pointer-level: `revFree == [before.nilPtr]`, `revAlloc == [after.nilPtr]`, 0 data ptrs) | PASS (`total_allocs == total_frees`) | **RUN / PASS** |
| **PreRacket Path C (`#:opt? #t`)** | PASS (`wat2wasm`, byte-matched) | PASS | PASS (`0..5` + LCG `0..2048` + non-zero bench digests) | PASS (12/12 via isolated WAT hooks) | PASS (pointer-level: `revFree == [before.nilPtr]`, `revAlloc == [after.nilPtr]`, 0 data ptrs) | PASS (`total_allocs == total_frees`) | **RUN / PASS** |
| **C (`wasm32-unknown-unknown`)** | PASS (`clang 14.0.6 -O3 -Wall -Wextra -Werror`) | PASS | PASS (`0..5` + LCG `0..2048` + non-zero bench digests) | PASS (12/12 via shared `rev_in_place` + `g_track_allocs`) | PASS (`0` allocs, `0` frees) | PASS (`total_allocs == total_frees`) | **RUN / PASS** |
| **Safe Rust (`wasm32-unknown-unknown`)** | PASS (`rustc 1.63.0 -C opt-level=3 -C lto=fat -C panic=abort`) | PASS | PASS (`0..5` + LCG `0..2048` + non-zero bench digests) | PASS (12/12 via shared `algo::rev_in_place` + `CountingAlloc`) | PASS (`0` allocs, `0` frees) | PASS (`total_allocs == total_frees`) | **RUN / PASS** |
| **Zig (`wasm32-freestanding -fstrip`)** | BLOCKED (`zig` missing) | SKIPPED | SKIPPED | SKIPPED | SKIPPED | SKIPPED | **BLOCKED** |
| **Optional Binaryen `wasm-opt -O3` (`PreRacket`)** | SKIPPED (no WAT anchors for exact-binary invariant check) | SKIPPED | SKIPPED | SKIPPED | SKIPPED | SKIPPED | **SKIPPED** |
| **Optional Binaryen `wasm-opt -O3` (`C`, `Safe Rust`)** | PASS (`wasm-opt 108`) | PASS (2/2) | PASS (2/2) | PASS (2/2) | PASS (2/2) | PASS (2/2) | **RUN / PASS** |
| **Optional Binaryen `wasm-opt -O3` (`Zig`)** | BLOCKED (`zig` missing) | SKIPPED | SKIPPED | SKIPPED | SKIPPED | SKIPPED | **BLOCKED** |
| **Negative Controls (`tests/negative_controls.mjs`)** | PASS | N/A | PASS (rejects no-op `0` bench exports, mismatched WAT/Wasm, & ungated `--bench`) | PASS (rejects copy-node in C & Rust) | PASS (rejects extra alloc+free in PreRacket/C/Rust & matched PreRacket Cons-replacement attack) | PASS | **RUN / PASS (11/11)** |
| *[Separate, non-Wasm]* **C Native Sanity (`gcc -O2 -Wall -Wextra -Werror`)** | PASS | N/A (native) | PASS (`smoke_verify=1897259247`, all fixtures) | PASS (`invariants=0` on all 12 cases) | PASS (`invariants=0`) | PASS (`invariants=0`) | **RUN / PASS (sanity only; NOT in Wasm ranking)** |

## 4. Static Code Generation & Expressiveness

| Implementation | Source LOC (non-blank / code est.) | Wasm Bytes (`wasm32`) | Wasm Bytes (`wasm-opt -O3`) | `$rev_onto` `i32.load` | `$rev_onto` `i32.store` | `$rev_onto` branches | `$rev_onto` `$alloc-*` calls | `$rev_onto` `$free-*` calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| PreRacket (`#:opt? #f`) | 157 / 119 | 1,339 | — | 3 | 3 | 3 | 0 | 1 (`Nil` arm only) |
| PreRacket (`#:opt? #t`) | 157 / 119 | 1,348 | SKIPPED | 3 | 3 | 3 | 0 | 1 (`Nil` arm only) |
| C (`main.c`, includes `verify_*` & native test) | 329 / 259 | 6,931 | 6,925 | — | — | — | — | — |
| Zig (`main.zig`, includes `verify_*`) | 245 / 224 | BLOCKED | BLOCKED | — | — | — | — | — |
| Safe Rust (`main.rs`, `mod algo` `#![forbid(unsafe_code)]`, includes `verify_*` & `CountingAlloc`) | 347 / 275 | 84,668 | 75,717 | — | — | — | — | — |

## 5. Wasm32 Runtime Measurements (Node.js `v18.20.4` / V8 `10.2.154.26-node.37`)

Warmup: `5` iterations · Measured trials: `15` · Reported: **median** (with min / max / IQR). Mandatory `wasm-validate`, exact `--wasm`/`--pre-racket-wat` byte-matching, and resource/identity invariants run before timing.

> **Instrumentation / Observer-Guard Disclosure:** PreRacket's timed `.wasm` binaries contain **zero** instrumentation (resource evidence is collected on a separate WAT-instrumented copy of the byte-matched WAT). C, Zig, and Rust use single-binary builds that disable tracking at runtime during `bench_*` calls, so their timed binaries **still retain the runtime tracking flag check / branch in allocator/deallocator paths** (`g_track_allocs` in C/Zig; `TRACKING.load(Ordering::Relaxed)` in Rust's `CountingAlloc`). Reversal kernels themselves do not call the allocator, while `bench_build_destroy` and `bench_e2e` execute that guard branch on every node allocation/free.

### 5.1 Default Compiler Track — `N = 512` (peak live memory in PreRacket: `(512 + 2) * 12 = 6,168 B` of `65,536 B`)

| Target | `bench_kernel` (`1001` reps) median | Kernel `ns/rev` | Kernel `ns/node` | `bench_build_destroy` (`200` iters) median | `bench_e2e` (`200` iters) median |
|---|---:|---:|---:|---:|---:|
| PreRacket (`#:opt? #f`) | `5,677,362 ns` (min `5,320,513`, max `12,024,472`, IQR `358,224`) | `5,671.69` | `11.078` | `2,976,393 ns` (`14,881.97 ns/iter`) | `4,133,185 ns` (`20,665.92 ns/iter`) |
| PreRacket (`#:opt? #t`) | `863,225 ns` (min `801,240`, max `921,512`, IQR `7,328`) | `862.36` | `1.684` | `655,127 ns` (`3,275.64 ns/iter`) | `820,497 ns` (`4,102.48 ns/iter`) |
| C (`clang 14.0.6 -O3`, includes runtime guard branch in allocator) | `867,002 ns` (min `831,653`, max `935,101`, IQR `7,588`) | `866.14` | `1.692` | `332,150 ns` (`1,660.75 ns/iter`) | `502,686 ns` (`2,513.43 ns/iter`) |
| Safe Rust (`rustc 1.63.0 -C opt-level=3 -C lto=fat`, includes runtime guard branch in `CountingAlloc`) | `846,024 ns` (min `835,251`, max `855,272`, IQR `10,218`) | `845.18` | `1.651` | `979,038 ns` (`4,895.19 ns/iter`) | `1,475,670 ns` (`7,378.35 ns/iter`) |
| Zig (`wasm32-freestanding -fstrip`) | BLOCKED (`zig` missing) | — | — | — | — |

### 5.2 Default Compiler Track — `N = 2048` (peak live memory in PreRacket: `(2048 + 2) * 12 = 24,600 B` of `65,536 B`)

| Target | `bench_kernel` (`501` reps) median | Kernel `ns/rev` | Kernel `ns/node` | `bench_build_destroy` (`100` iters) median | `bench_e2e` (`100` iters) median |
|---|---:|---:|---:|---:|---:|
| PreRacket (`#:opt? #f`) | `13,035,512 ns` (min `12,269,920`, max `13,245,209`, IQR `226,828`) | `26,018.99` | `12.705` | `5,908,799 ns` (`59,087.99 ns/iter`) | `3,341,083 ns` (`33,410.83 ns/iter`) |
| PreRacket (`#:opt? #t`) | `1,703,554 ns` (min `1,625,376`, max `1,729,178`, IQR `11,459`) | `3,400.31` | `1.660` | `1,226,112 ns` (`12,261.12 ns/iter`) | `1,577,055 ns` (`15,770.55 ns/iter`) |
| C (`clang 14.0.6 -O3`, includes runtime guard branch in allocator) | `1,723,809 ns` (min `1,674,060`, max `1,771,940`, IQR `56,335`) | `3,440.74` | `1.680` | `661,864 ns` (`6,618.64 ns/iter`) | `1,000,307 ns` (`10,003.07 ns/iter`) |
| Safe Rust (`rustc 1.63.0 -C opt-level=3 -C lto=fat`, includes runtime guard branch in `CountingAlloc`) | `1,709,325 ns` (min `1,598,424`, max `1,745,295`, IQR `102,638`) | `3,411.83` | `1.666` | `1,972,555 ns` (`19,725.55 ns/iter`) | `3,299,374 ns` (`32,993.74 ns/iter`) |
| Zig (`wasm32-freestanding -fstrip`) | BLOCKED (`zig` missing) | — | — | — | — |

### 5.3 Optional Binaryen `wasm-opt -O3` Post-Optimization Track (`wasm-opt 108`)

> `PreRacket + wasm-opt` is explicitly **SKIPPED** (post-opt Wasm lacks WAT function-name anchors required for exact-binary isolated invariant verification; no pre-opt WAT fallback is permitted). `Zig + wasm-opt` is **BLOCKED** locally (`zig` missing; driver builds Zig with `-fstrip` for Binaryen compatibility).

| Target | `N = 512` Kernel median (`ns/node`) | `N = 512` `build_destroy` (`ns/iter`) | `N = 512` `e2e` (`ns/iter`) | `N = 2048` Kernel median (`ns/node`) | `N = 2048` `build_destroy` (`ns/iter`) | `N = 2048` `e2e` (`ns/iter`) |
|---|---:|---:|---:|---:|---:|---:|
| PreRacket (`#:opt? #t` + `wasm-opt -O3`) | SKIPPED | SKIPPED | SKIPPED | SKIPPED | SKIPPED | SKIPPED |
| C (`clang -O3` + `wasm-opt -O3`, includes runtime guard branch) | `868,907 ns` (`1.695`) | `347,107 ns` (`1,735.54`) | `504,471 ns` (`2,522.36`) | `1,706,225 ns` (`1.663`) | `688,098 ns` (`6,880.98`) | `1,001,227 ns` (`10,012.27`) |
| Safe Rust (`rustc -O3` + `wasm-opt -O3`, includes runtime guard branch) | `875,908 ns` (`1.709`) | `1,138,093 ns` (`5,690.47`) | `1,686,703 ns` (`8,433.51`) | `1,709,040 ns` (`1.666`) | `2,191,808 ns` (`21,918.08`) | `3,235,507 ns` (`32,355.07`) |
| Zig (`-fstrip` + `wasm-opt -O3`) | BLOCKED (`zig` missing) | — | — | — | — | — |

## 6. Observed Compiler / Representation Bottlenecks (for #46 / #81)

Inspecting the actual compiled `$rev_onto` WAT and cross-language numbers highlights three concrete observations (no compiler changes are included in this PR):

1. **Redundant unchanged-field writebacks in DPS `Cons` reuse (#46):** Inside `$rev_onto`'s `Cons` arm, `put eb (variant 1 (lcons h acc))` performs 3 loads (`tag`, `head`, `tail`) and 3 stores (`offset=0` tag `1`, `offset=4` unchanged `h`, `offset=8` new `acc`). Only `offset=8` (`tail`) changed; eliding unchanged tag/field stores would reduce per-node work from 3 loads / 3 stores to 2 loads / 1 store (matching pointer-reversal in C/Zig/Rust).
2. **Boxed `Nil` sentinel vs null-pointer niche (#46) & build/destroy cost factors:** `(Box (⊕ Nil (Cons i32)))` allocates a 12-byte heap cell for `Nil`, causing 1 sentinel allocation and 1 sentinel free per `rev_in_place` call and 12 bytes per `Cons` node instead of 8 bytes (null-pointer niche as in C/Zig/Rust `Option<Box<Node>>`). In `bench_build_destroy` / `bench_e2e`, observed differences across C (`1,661 ns/iter` at `N=512`), PreRacket (`3,276 ns/iter`), and Safe Rust (`4,895 ns/iter`) reflect a combination of allocator design (freestanding pool vs built-in free-list vs `std` `dlmalloc`), node size (8 B vs 12 B), and the runtime observer-guard branch retained in C/Zig/Rust's single-binary allocator paths — not allocator choice alone. Meanwhile, reversal-kernel throughput (`bench_kernel`) is closely clustered across PreRacket `#:opt? #t`, C, and Safe Rust (`1.651`–`1.692 ns/node` at `N=512`; `1.660`–`1.680 ns/node` at `N=2048`).
3. **Overall `#:opt? #t` vs `#:opt? #f` optimizer configuration impact:** Enabling `#:opt? #t` delivers a large kernel speedup over `#:opt? #f` (`1.684` vs `11.078 ns/node` at `N=512`; `1.660` vs `12.705 ns/node` at `N=2048` in this run; note `#:opt? #f` also exhibits higher variance under V8 due to deep self-recursion). Because `#:opt? #t` enables the full optimizer pipeline (including tail-call loop lowering—which also changes `$rev_onto` from $O(n)$ self-recursive Wasm call stack under `#:opt? #f` to $O(1)$ Wasm call stack via `(loop $tail ...)`—alongside other optimization passes), this speedup is attributable to the `#:opt? #t` configuration as a whole rather than isolated to tail-loop lowering alone.
