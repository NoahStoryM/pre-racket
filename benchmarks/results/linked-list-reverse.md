# Results: `linked-list-reverse` (Workload 1)

**Baseline:** `v0.3.0` (`b1867fc9a579075af8f33a4708bdbaf311ce0058`)  
**Issue:** [#85](https://github.com/NoahStoryM/pre-racket/issues/85)  
**Date (UTC):** `2026-12-09T14:46:25Z`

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
| `zig` (`wasm32-freestanding`) | **MISSING** (not packaged in Debian bookworm apt; blocks Zig `wasm32` build) |
| `gcc` (x86_64 native only) | `gcc (Debian 12.2.0-14+deb12u1) 12.2.0` (used ONLY for separate native C semantic sanity check; excluded from Wasm rankings) |

## 2. Commands Executed

```bash
# 1. Verify fixtures.json matches independent Python oracle
python3 benchmarks/linked-list-reverse/tests/gen_fixtures.py --check

# 2. PreRacket Path A + Path C (WABT, #:opt? #f/#t) + static WAT invariant suite
PRE_RACKET_REQUIRE_WABT=1 raco test benchmarks/linked-list-reverse/tests/linked-list-reverse.rkt

# 3. Full reproducible build + wasm32 verification + negative controls + Binaryen wasm-opt track + timing + separate native C sanity check
bash benchmarks/harness/build_and_run.sh --bench --native-c-sanity
```

## 3. Acceptance & Verification Matrix

| Target | Build | `wasm-validate` | Full Output Order (`0..5` + LCG) | Physical Node Identity | 0 Data-Node Alloc/Free During Rev | Full Disposal (0 Leaks) | Status |
|---|---|---|---|---|---|---|---|
| **PreRacket Path A** (`eval.rkt`) | N/A | N/A | PASS (`0..5`, LCG `0,1,16,64`, `bench_build_destroy`/`bench_e2e` `iters=1,2,3`) | N/A (abstract linear heap) | PASS (static linearity) | PASS (Path A zero-leak check) | **RUN / PASS** |
| **PreRacket Path C (`#:opt? #f`)** | PASS (`wat2wasm`) | PASS | PASS (`0..5` + LCG `0..2048` + non-zero bench digests) | PASS (12/12 via isolated WAT hooks) | PASS (`0` data; `1` Nil sentinel) | PASS (`total_allocs == total_frees`) | **RUN / PASS** |
| **PreRacket Path C (`#:opt? #t`)** | PASS (`wat2wasm`) | PASS | PASS (`0..5` + LCG `0..2048` + non-zero bench digests) | PASS (12/12 via isolated WAT hooks) | PASS (`0` data; `1` Nil sentinel) | PASS (`total_allocs == total_frees`) | **RUN / PASS** |
| **C (`wasm32-unknown-unknown`)** | PASS (`clang 14.0.6 -O3 -Wall -Wextra -Werror`) | PASS | PASS (`0..5` + LCG `0..2048` + non-zero bench digests) | PASS (12/12 via shared `rev_in_place` + `g_track_allocs`) | PASS (`0` allocs, `0` frees) | PASS (`total_allocs == total_frees`) | **RUN / PASS** |
| **Safe Rust (`wasm32-unknown-unknown`)** | PASS (`rustc 1.63.0 -C opt-level=3 -C lto=fat -C panic=abort`) | PASS | PASS (`0..5` + LCG `0..2048` + non-zero bench digests) | PASS (12/12 via shared `algo::rev_in_place` + `CountingAlloc`) | PASS (`0` allocs, `0` frees) | PASS (`total_allocs == total_frees`) | **RUN / PASS** |
| **Zig (`wasm32-freestanding`)** | BLOCKED (`zig` missing) | SKIPPED | SKIPPED | SKIPPED | SKIPPED | SKIPPED | **BLOCKED** |
| **Binaryen `wasm-opt -O3` track** (`PreRacket opt-on`, `C`, `Rust`) | PASS (`wasm-opt 108`) | PASS (3/3) | PASS (3/3) | PASS (3/3) | PASS (3/3) | PASS (3/3) | **RUN / PASS** |
| **Negative Controls (`tests/negative_controls.mjs`)** | PASS | N/A | PASS (rejects no-op `bench_*` returning `0` & ungated `--bench`) | PASS (rejects copy-node in C & Rust) | PASS (rejects extra alloc+free in PreRacket WAT, C & Rust) | PASS | **RUN / PASS (9/9)** |
| *[Separate, non-Wasm]* **C Native Sanity (`gcc -O2 -Wall -Wextra -Werror`)** | PASS | N/A (native) | PASS (`smoke_verify=1897259247`, all fixtures) | PASS (`invariants=0` on all 12 cases) | PASS (`invariants=0`) | PASS (`invariants=0`) | **RUN / PASS (sanity only; NOT in Wasm ranking)** |

## 4. Static Code Generation & Expressiveness

| Implementation | Source LOC (non-blank / code est.) | Wasm Bytes (`wasm32`) | Wasm Bytes (`wasm-opt -O3`) | `$rev_onto` `i32.load` | `$rev_onto` `i32.store` | `$rev_onto` branches | `$rev_onto` `$alloc-*` calls | `$rev_onto` `$free-*` calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| PreRacket (`#:opt? #f`) | 157 / 119 | 1,339 | — | 3 | 3 | 3 | 0 | 1 (`Nil` arm only) |
| PreRacket (`#:opt? #t`) | 157 / 119 | 1,348 | 1,294 | 3 | 3 | 3 | 0 | 1 (`Nil` arm only) |
| C (`main.c`, includes `verify_*` & native test) | 327 / 259 | 6,931 | 6,925 | — | — | — | — | — |
| Zig (`main.zig`, includes `verify_*`) | 243 / 224 | BLOCKED | BLOCKED | — | — | — | — | — |
| Safe Rust (`main.rs`, `mod algo` `#![forbid(unsafe_code)]`, includes `verify_*` & `CountingAlloc`) | 344 / 275 | 84,668 | 75,717 | — | — | — | — | — |

## 5. Wasm32 Runtime Measurements (Node.js `v18.20.4` / V8 `10.2.154.26-node.37`)

Warmup: `5` iterations · Measured trials: `15` · Reported: **median** (with min / max / IQR). Mandatory `wasm-validate` and invariant verification run before timing; instrumentation is strictly excluded from timed invocations.

### 5.1 Compiler Track — `N = 512` (peak live memory in PreRacket: `(512 + 2) * 12 = 6,168 B` of `65,536 B`)

| Target | `bench_kernel` (`1001` reps) median | Kernel `ns/rev` | Kernel `ns/node` | `bench_build_destroy` (`200` iters) median | `bench_e2e` (`200` iters) median |
|---|---:|---:|---:|---:|---:|
| PreRacket (`#:opt? #f`) | `1,731,905 ns` (min `1,722,581`, max `8,215,587`, IQR `152,601`) | `1,730.17` | `3.379` | `1,443,496 ns` (`7,217.48 ns/iter`) | `1,698,983 ns` (`8,494.92 ns/iter`) |
| PreRacket (`#:opt? #t`) | `815,662 ns` (min `805,329`, max `981,108`, IQR `26,736`) | `814.85` | `1.591` | `595,802 ns` (`2,979.01 ns/iter`) | `773,914 ns` (`3,869.57 ns/iter`) |
| C (`clang 14.0.6 -O3`) | `851,719 ns` (min `810,086`, max `882,989`, IQR `26,065`) | `850.87` | `1.662` | `316,800 ns` (`1,584.00 ns/iter`) | `509,472 ns` (`2,547.36 ns/iter`) |
| Safe Rust (`rustc 1.63.0 -C opt-level=3 -C lto=fat`) | `845,741 ns` (min `838,747`, max `859,318`, IQR `7,134`) | `844.90` | `1.650` | `1,137,401 ns` (`5,687.01 ns/iter`) | `1,436,421 ns` (`7,182.10 ns/iter`) |
| Zig (`wasm32-freestanding`) | BLOCKED (`zig` missing) | — | — | — | — |

### 5.2 Compiler Track — `N = 2048` (peak live memory in PreRacket: `(2048 + 2) * 12 = 24,600 B` of `65,536 B`)

| Target | `bench_kernel` (`501` reps) median | Kernel `ns/rev` | Kernel `ns/node` | `bench_build_destroy` (`100` iters) median | `bench_e2e` (`100` iters) median |
|---|---:|---:|---:|---:|---:|
| PreRacket (`#:opt? #f`) | `4,881,882 ns` (min `4,344,069`, max `4,966,427`, IQR `409,003`) | `9,744.28` | `4.758` | `2,753,565 ns` (`27,535.65 ns/iter`) | `2,993,779 ns` (`29,937.79 ns/iter`) |
| PreRacket (`#:opt? #t`) | `1,697,245 ns` (min `1,691,067`, max `1,735,816`, IQR `9,937`) | `3,387.71` | `1.654` | `1,258,291 ns` (`12,582.91 ns/iter`) | `1,604,677 ns` (`16,046.77 ns/iter`) |
| C (`clang 14.0.6 -O3`) | `1,711,954 ns` (min `1,408,417`, max `1,757,737`, IQR `152,454`) | `3,417.07` | `1.668` | `690,392 ns` (`6,903.92 ns/iter`) | `1,016,283 ns` (`10,162.83 ns/iter`) |
| Safe Rust (`rustc 1.63.0 -C opt-level=3 -C lto=fat`) | `1,605,451 ns` (min `1,595,994`, max `1,628,797`, IQR `9,391`) | `3,204.49` | `1.565` | `2,214,896 ns` (`22,148.96 ns/iter`) | `3,212,164 ns` (`32,121.64 ns/iter`) |
| Zig (`wasm32-freestanding`) | BLOCKED (`zig` missing) | — | — | — | — |

### 5.3 Binaryen `wasm-opt -O3` Common Post-Optimization Track (`wasm-opt 108`)

| Target | `N = 512` Kernel median (`ns/node`) | `N = 512` `build_destroy` (`ns/iter`) | `N = 512` `e2e` (`ns/iter`) | `N = 2048` Kernel median (`ns/node`) | `N = 2048` `build_destroy` (`ns/iter`) | `N = 2048` `e2e` (`ns/iter`) |
|---|---:|---:|---:|---:|---:|---:|
| PreRacket (`#:opt? #t` + `wasm-opt -O3`) | `883,751 ns` (`1.724`) | `447,781 ns` (`2,238.91`) | `595,940 ns` (`2,979.70`) | `1,692,025 ns` (`1.649`) | `794,041 ns` (`7,940.41`) | `1,138,855 ns` (`11,388.55`) |
| C (`clang -O3` + `wasm-opt -O3`) | `792,369 ns` (`1.546`) | `291,314 ns` (`1,456.57`) | `469,603 ns` (`2,348.01`) | `1,583,830 ns` (`1.544`) | `627,629 ns` (`6,276.29`) | `998,983 ns` (`9,989.83`) |
| Safe Rust (`rustc -O3` + `wasm-opt -O3`) | `794,700 ns` (`1.551`) | `992,397 ns` (`4,961.98`) | `1,481,784 ns` (`7,408.92`) | `1,684,721 ns` (`1.642`) | `2,329,871 ns` (`23,298.71`) | `3,182,494 ns` (`31,824.94`) |

## 6. Observed Compiler / Representation Bottlenecks (for #46 / #81)

Inspecting the actual compiled `$rev_onto` WAT and cross-language numbers highlights three concrete observations (no compiler changes are included in this PR):

1. **Redundant unchanged-field writebacks in DPS `Cons` reuse (#46):** Inside `$rev_onto`'s `Cons` arm, `put eb (variant 1 (lcons h acc))` performs 3 loads (`tag`, `head`, `tail`) and 3 stores (`offset=0` tag `1`, `offset=4` unchanged `h`, `offset=8` new `acc`). Only `offset=8` (`tail`) changed; eliding unchanged tag/field stores would reduce per-node work from 3 loads / 3 stores to 2 loads / 1 store (matching pointer-reversal in C/Zig/Rust).
2. **Boxed `Nil` sentinel vs null-pointer niche (#46):** `(Box (⊕ Nil (Cons i32)))` allocates a 12-byte heap cell for `Nil`, causing 1 sentinel allocation and 1 sentinel free per `rev_in_place` call and 12 bytes per `Cons` node instead of 8 bytes (null-pointer niche as in C/Zig/Rust `Option<Box<Node>>`). Note also the allocator separation visible in `bench_build_destroy`: C's freestanding bump/free-list pool is fastest (`1,584 ns/iter` at `N=512`), PreRacket's built-in free-list allocator sits in the middle (`2,979 ns/iter`, dropping to `2,239 ns/iter` after `wasm-opt -O3`), and Rust's general-purpose `std` `dlmalloc` allocator is slowest (`5,687 ns/iter`), whereas reversal-kernel throughput (`bench_kernel`) is within ~5% across PreRacket `#:opt? #t`, C, and Safe Rust (`1.591`–`1.662 ns/node` at `N=512`; `1.565`–`1.668 ns/node` at `N=2048`).
3. **Overall `#:opt? #t` vs `#:opt? #f` optimizer configuration impact:** Enabling `#:opt? #t` achieves a **2.12×** kernel speedup at `N=512` (`1.591` vs `3.379 ns/node`) and **2.88×** at `N=2048` (`1.654` vs `4.758 ns/node`) over `#:opt? #f`. Because `#:opt? #t` enables the full optimizer pipeline (including tail-call loop lowering—which also changes `$rev_onto` from $O(n)$ self-recursive Wasm call stack under `#:opt? #f` to $O(1)$ Wasm call stack via `(loop $tail ...)`—alongside other optimization passes), this speedup is attributable to the `#:opt? #t` configuration as a whole rather than isolated to tail-loop lowering alone.
