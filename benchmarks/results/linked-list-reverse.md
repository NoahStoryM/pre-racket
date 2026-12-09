# Results: `linked-list-reverse` (Workload 1)

**Baseline:** `v0.3.0` (`b1867fc9a579075af8f33a4708bdbaf311ce0058`)  
**Issue:** [#85](https://github.com/NoahStoryM/pre-racket/issues/85)  
**Date (UTC):** `2026-12-09T13:52:21Z`

## 1. Environment & Tool Versions

| Tool / Component | Version / Status |
|---|---|
| OS / Arch | `Linux 6.12.117+ x86_64` |
| Racket | `Welcome to Racket v9.3 [cs].` |
| WABT (`wat2wasm`, `wasm-validate`, `wasm-interp`, `wasm2wat`) | `1.0.36` |
| Wasm Engine (`node`) | `v18.20.4` (`V8 10.2.154.26-node.37`) |
| Python (`gen_fixtures.py`) | `Python 3.11.2` |
| `clang` (`wasm32` target) | **MISSING** (blocks C `wasm32` build) |
| `zig` (`wasm32-freestanding`) | **MISSING** (blocks Zig `wasm32` build) |
| `rustc` / `cargo` (`wasm32-unknown-unknown`) | **MISSING** (blocks Rust `wasm32` build) |
| `wasm-opt` (Binaryen) | **MISSING** (common post-opt track skipped) |
| `gcc` (x86_64 native only) | `gcc (Debian 12.2.0-14+deb12u1) 12.2.0` (used ONLY for separate native C semantic sanity check; excluded from Wasm benchmarks) |

## 2. Commands Executed

```bash
# 1. Verify fixtures.json matches independent Python oracle
python3 benchmarks/linked-list-reverse/tests/gen_fixtures.py --check

# 2. PreRacket Path A + Path C (WABT, #:opt? #f/#t) + static WAT invariant suite
PRE_RACKET_REQUIRE_WABT=1 raco test benchmarks/linked-list-reverse/tests/linked-list-reverse.rkt

# 3. Full reproducible build + wasm32 verification + timing + separate native C sanity check
bash benchmarks/harness/build_and_run.sh --bench --native-c-sanity
```

## 3. Acceptance & Verification Matrix

| Target | Build | `wasm-validate` | Full Output Order (`0..5` + LCG) | Physical Node Identity | 0 Data-Node Alloc During Rev | Full Disposal (0 Leaks) | Status |
|---|---|---|---|---|---|---|---|
| **PreRacket Path A** (`eval.rkt`) | N/A | N/A | PASS (`0..5`, LCG `0,1,16,64`) | N/A (abstract linear heap) | PASS (static linearity) | PASS (Path A zero-leak check) | **RUN / PASS** |
| **PreRacket Path C (`#:opt? #f`)** | PASS (`wat2wasm`) | PASS | PASS (`0..5` + LCG `0..2048`) | PASS (12/12 cases via isolated WAT hooks) | PASS (`0` data; `1` Nil sentinel) | PASS (`total_allocs == total_frees`) | **RUN / PASS** |
| **PreRacket Path C (`#:opt? #t`)** | PASS (`wat2wasm`) | PASS | PASS (`0..5` + LCG `0..2048`) | PASS (12/12 cases via isolated WAT hooks) | PASS (`0` data; `1` Nil sentinel) | PASS (`total_allocs == total_frees`) | **RUN / PASS** |
| **C (`wasm32-unknown-unknown`)** | BLOCKED (`clang` missing) | SKIPPED | SKIPPED | SKIPPED | SKIPPED | SKIPPED | **BLOCKED** |
| **Zig (`wasm32-freestanding`)** | BLOCKED (`zig` missing) | SKIPPED | SKIPPED | SKIPPED | SKIPPED | SKIPPED | **BLOCKED** |
| **Safe Rust (`wasm32-unknown-unknown`)** | BLOCKED (`rustc` missing) | SKIPPED | SKIPPED | SKIPPED | SKIPPED | SKIPPED | **BLOCKED** |
| **Binaryen `wasm-opt` track** | BLOCKED (`wasm-opt` missing) | SKIPPED | SKIPPED | SKIPPED | SKIPPED | SKIPPED | **SKIPPED** |
| *[Separate, non-Wasm]* **C Native Sanity (`gcc -O2 -Wall -Wextra -Werror`)** | PASS | N/A (native) | PASS (`smoke_verify=1897259247`, all fixtures) | PASS (`invariants=0` on all 12 cases) | PASS (`invariants=0`) | PASS (`invariants=0`) | **RUN / PASS (sanity only; NOT in Wasm ranking)** |

## 4. Static Code Generation & Expressiveness

| Implementation | Source LOC (non-blank / code est.) | Wasm Bytes (`wasm32`) | `$rev_onto` `i32.load` | `$rev_onto` `i32.store` | `$rev_onto` branches | `$rev_onto` `$alloc-*` calls | `$rev_onto` `$free-*` calls |
|---|---:|---:|---:|---:|---:|---:|---:|
| PreRacket (`#:opt? #f`) | 154 / 120 | 1,337 | 3 | 3 | 3 | 0 | 1 (`Nil` arm only) |
| PreRacket (`#:opt? #t`) | 154 / 120 | 1,346 | 3 | 3 | 3 | 0 | 1 (`Nil` arm only) |
| C (`main.c`, includes `verify_*` & native test) | 322 / 286 | BLOCKED | — | — | — | — | — |
| Zig (`main.zig`, includes `verify_*`) | 258 / 243 | BLOCKED | — | — | — | — | — |
| Safe Rust (`main.rs`, `#![forbid(unsafe_code)]`, includes `verify_*`) | 305 / 287 | BLOCKED | — | — | — | — | — |

## 5. Wasm32 Runtime Measurements (Node.js `v18.20.4` / V8 `10.2.154.26-node.37`)

Warmup: `5` iterations · Measured trials: `15` · Reported: **median** (with min / max / IQR). Instrumentation is strictly excluded from timed binaries.

### `N = 512` (peak live memory in PreRacket: `(512 + 2) * 12 = 6,168 B` of `65,536 B`)

| Target | `bench_kernel` (`1001` reps) median | Kernel `ns/rev` | Kernel `ns/node` | `bench_build_destroy` (`200` iters) median | `bench_e2e` (`200` iters) median |
|---|---:|---:|---:|---:|---:|
| PreRacket (`#:opt? #f`) | `1,793,658 ns` (min `1,691,905`, max `8,156,959`, IQR `82,728`) | `1,791.87` | `3.500` | `1,397,437 ns` (`6,987.19 ns/iter`) | `1,865,491 ns` (`9,327.45 ns/iter`) |
| PreRacket (`#:opt? #t`) | `863,142 ns` (min `859,449`, max `902,808`, IQR `37,065`) | `862.28` | `1.684` | `706,451 ns` (`3,532.26 ns/iter`) | `904,494 ns` (`4,522.47 ns/iter`) |
| C / Zig / Rust (`wasm32`) | BLOCKED (missing `clang`/`zig`/`rustc` wasm32 toolchains) | — | — | — | — |

### `N = 2048` (peak live memory in PreRacket: `(2048 + 2) * 12 = 24,600 B` of `65,536 B`)

| Target | `bench_kernel` (`501` reps) median | Kernel `ns/rev` | Kernel `ns/node` | `bench_build_destroy` (`100` iters) median | `bench_e2e` (`100` iters) median |
|---|---:|---:|---:|---:|---:|
| PreRacket (`#:opt? #f`) | `4,995,931 ns` (min `4,817,850`, max `5,088,283`, IQR `92,012`) | `9,971.92` | `4.869` | `2,753,121 ns` (`27,531.21 ns/iter`) | `3,373,788 ns` (`33,737.88 ns/iter`) |
| PreRacket (`#:opt? #t`) | `1,695,253 ns` (min `1,589,047`, max `1,743,656`, IQR `50,880`) | `3,383.74` | `1.652` | `1,365,379 ns` (`13,653.79 ns/iter`) | `1,798,722 ns` (`17,987.22 ns/iter`) |
| C / Zig / Rust (`wasm32`) | BLOCKED (missing `clang`/`zig`/`rustc` wasm32 toolchains) | — | — | — | — |

## 6. Observed Compiler / Representation Bottlenecks (for #46 / #81)

Inspecting the actual compiled `$rev_onto` WAT under `#:opt? #t` highlights three concrete, actionable optimization opportunities (no compiler changes are included in this PR):

1. **Redundant unchanged-field writebacks in DPS `Cons` reuse (#46):** Inside `$rev_onto`'s `Cons` arm, `put eb (variant 1 (lcons h acc))` performs 3 loads (`tag`, `head`, `tail`) and 3 stores (`offset=0` tag `1`, `offset=4` unchanged `h`, `offset=8` new `acc`). Only `offset=8` (`tail`) changed; eliding unchanged tag/field stores would reduce per-node work from 3 loads / 3 stores to 2 loads / 1 store (matching pointer-reversal in C/Zig/Rust).
2. **Boxed `Nil` sentinel vs null-pointer niche (#46):** `(Box (⊕ Nil (Cons i32)))` allocates a 12-byte heap cell for `Nil`, causing 1 sentinel allocation and 1 sentinel free per `rev_in_place` call and 12 bytes per `Cons` node instead of 8 bytes (null-pointer niche as in C/Zig/Rust `Option<Box<Node>>`).
3. **Tail-call loop optimization impact:** `#:opt? #t` lowers `$rev_onto` to a Wasm `(loop $tail ...)` with $O(1)$ stack space, achieving a **2.08×** speedup at `N=512` (`1.684` vs `3.500 ns/node`) and **2.95×** speedup at `N=2048` (`1.652` vs `4.869 ns/node`) over `#:opt? #f`.
