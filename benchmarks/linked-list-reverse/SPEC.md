# Workload 1 Specification: In-Place Singly Linked-List Reversal

**Issue:** [#85](https://github.com/NoahStoryM/pre-racket/issues/85) (Phase 1, Workload 1)  
**PreRacket Baseline:** `v0.3.0` (`b1867fc9a579075af8f33a4708bdbaf311ce0058`), referencing `examples/in-place-reuse-and-macros.rkt` (`rev-onto`).

## 1. Objective & Algorithm Contract

Reverse a singly linked list of 32-bit signed integers (`i32`) **in place**, reusing every existing data node cell with **zero data-node allocations** and **zero data-node frees** during the reversal phase, in $O(n)$ time.

- **Wasm call-stack space:** C, Zig, Rust, and PreRacket under `#:opt? #t` (where `$rev_onto` is lowered to an iterative Wasm `(loop $tail ...)`) execute reversal in $O(1)$ Wasm call-stack space. PreRacket under `#:opt? #f` emits a direct self-recursive `call $rev_onto` and therefore uses $O(n)$ Wasm call-stack space; `#:opt? #f` is retained as a correctness and optimization-baseline target, not as an $O(1)$-stack configuration.
- **Complete disposal:** After verification or checksum draining, **every** allocated node (data nodes and any heap-allocated sentinel) must be freed before any exported function returns.

## 2. Arithmetic & Deterministic Input Encoding

- All integer arithmetic in fixture generation, checksums, and repeat accumulators uses **32-bit two's-complement wrapping arithmetic** (`mod 2^32`, returned as signed `i32` on the Wasm boundary).
- **Deterministic LCG generator** (`build_lcg(len, seed)`):
  - Start with `acc = Nil`, `state = uint32(seed)`.
  - For `i = 0 .. len - 1`:
    - `state = (state * 1664525 + 1013904223) mod 2^32`
    - `val = (state >>> 16) & 31` (values in `[0, 31]`, guaranteeing frequent duplicate values)
    - Prepend `Cons(val, acc)` to `acc`.
  - Input order (head-to-tail) is `[val_{len-1}, ..., val_1, val_0]`.
  - Expected reversed order (head-to-tail) is `[val_0, val_1, ..., val_{len-1}]`.
- **Order-sensitive rolling checksum** (`drain_checksum(xs)`):
  - Start with `h = 0` (`uint32`).
  - For each element `x` from head to tail:
    - `h = (h * 31 + uint32(x) + 1) mod 2^32`
  - Return `int32(h)`.
  - Note: Checksums are used for anti-DCE and fast sanity digests, **never** as a sole substitute for full output sequence verification.
- **Non-cancelling repeat accumulator** (`mix_step(acc, x)`):
  - Used by `bench_build_destroy` and `bench_e2e` across repeated iterations so that even iteration counts (e.g., `200`, `100`) cannot cancel to `0` as XOR would:
    - `acc = (acc * 31 + uint32(x) + 1) mod 2^32`
  - Every `bench_build_destroy` and `bench_e2e` call is verified against independent non-zero digests in `fixtures.json` (both at `iters = 1, 2, 3` and at the measured iteration counts `200` and `100`).

## 3. Canonical Fixtures (`fixtures.json`)

Generated and independently verified by `benchmarks/linked-list-reverse/tests/gen_fixtures.py`:

| `fixture_id` | Name | Length | Input (head → tail) | Purpose |
|---:|---|---:|---|---|
| `0` | `empty` | `0` | `[]` | Empty list edge case |
| `1` | `singleton` | `1` | `[42]` | Single data node |
| `2` | `duplicates` | `6` | `[7, 7, 3, 7, 3, 7]` | Duplicate values cannot substitute for node identity |
| `3` | `distinct` | `5` | `[10, 20, 30, 40, 50]` | Distinct ascending values |
| `4` | `signed_extremes` | `5` | `[-1, 0, 2147483647, -2147483648, 7]` | Signed 32-bit boundary values |
| `5` | `lcg_64` | `64` | `build_lcg(64, 12345)` | Medium length with heavy duplicates in `[0, 31]` |

Additional parametric LCG cases verified: `(len, seed)` ∈ `{(0, 12345), (1, 12345), (16, 42), (64, 12345), (512, 12345), (2048, 12345)}`. Full element-by-element reversed outputs are checked for all canonical fixtures `0..5` and all parametric cases with `len <= 64`, alongside checksums and full physical-identity / allocator invariants for all 12 cases (including `512` and `2048`).

## 4. Shared Wasm32 Export ABI

All four implementations (`pre-racket.rkt`, `main.c`, `main.zig`, `main.rs`) target `wasm32` and export identical monomorphic `i32` scalar functions (matching PreRacket v0.3.0's host export boundary):

| Export | Signature | Contract |
|---|---|---|
| `fixture_len` | `(i32) -> i32` | Length of canonical fixture `0..5`, or `-1` if invalid. |
| `fixture_reverse_at` | `(i32, i32) -> i32` | Build fixture, reverse once in place, return element at `idx` (or `-1`), free all nodes. |
| `lcg_reverse_at` | `(i32, i32, i32) -> i32` | Build `build_lcg(len, seed)`, reverse once in place, return element at `idx`, free all nodes. |
| `fixture_checksum` | `(i32) -> i32` | Build fixture, reverse once in place, drain rolling checksum while freeing all nodes. |
| `lcg_checksum` | `(i32, i32) -> i32` | Build LCG list, reverse once in place, drain rolling checksum while freeing all nodes. |
| `smoke_verify` | `() -> i32` | 0-arg digest combining `fixture_checksum(0..5)` (`1897259247`); runnable directly by `wasm-interp --run-all-exports`. |
| `bench_kernel` | `(i32, i32, i32) -> i32` | Build ONE LCG list `(len, seed)`, reverse in place `reps` times, drain checksum and free all nodes. |
| `bench_build_destroy` | `(i32, i32, i32) -> i32` | Run `iters` iterations of build + checksum-drain/destroy **without** reversal; accumulate via `mix_step`. |
| `bench_e2e` | `(i32, i32, i32) -> i32` | Run `iters` iterations of build + 1 reversal + checksum-drain/destroy; accumulate via `mix_step`. |

C, Zig, and Rust additionally export isolated invariant-checking entry points (`verify_invariants(fixture_id) -> i32` and `verify_lcg_invariants(len, seed) -> i32`, returning `0` on full pass) that execute the **exact same reversal function** as the timed exports (`rev_in_place` in C, `revInPlace` in Zig, `algo::rev_in_place` in Rust) while observing real heap allocations and frees reachable from that kernel (`g_track_allocs` in C/Zig's single allocator; `CountingAlloc` `#[global_allocator]` wrapping `std::alloc::System` in Rust).

- **Observer-guard disclosure (important distinction from PreRacket):** PreRacket's timed `.wasm` is completely uninstrumented — its dynamic resource evidence is collected on a separate WAT-instrumented copy after `run_wasm.mjs` verifies exact byte-for-byte equality between `--wasm` and `wat2wasm(--pre-racket-wat)`. By contrast, C, Zig, and Rust use single-binary builds where tracking is disabled at runtime during `bench_*` calls, so their timed binaries **still retain the runtime tracking flag check / branch in allocator/deallocator paths** (`g_track_allocs` in C/Zig; `TRACKING.load(Ordering::Relaxed)` in Rust's `CountingAlloc`). Reversal kernels (`rev_in_place` / `revInPlace` / `algo::rev_in_place`) do not call the allocator, but `bench_build_destroy` and `bench_e2e` execute that guard branch on every node allocation and free.

## 5. Required Invariants, Pre-Timing Gate & Representation Disclosure

`benchmarks/harness/run_wasm.mjs` enforces a mandatory pre-timing gate: **`wasm-validate`, exact `--wasm`/`--pre-racket-wat` byte correspondence (when `--pre-racket-wat` is used), and all invariants must pass before any `--bench` timing executes** (passing `--bench` without verification is rejected).

1. **Full output order:** For every canonical fixture `0..5` and every parametric case with `len <= 64`, the external harness queries every index `0 .. len-1` via `fixture_reverse_at` / `lcg_reverse_at` and compares the complete sequence against `fixtures.json`, plus checks non-zero digests for `bench_build_destroy` and `bench_e2e`.
2. **Real data-node identity:** Every data node's physical heap address before reversal (`before_ptr[0..n-1]`) must match its physical heap address after reversal in exact reverse order (`after_ptr[k] == before_ptr[n - 1 - k]`). Duplicate values (`[7, 7, 3, 7, 3, 7]`, LCG values in `[0, 31]`) cannot satisfy this check via value copying or fresh allocation.
3. **Zero data-node allocation/free during reversal (pointer-level for PreRacket):**
   - C/Zig/Rust: `data_allocs_during_rev == 0` and `data_frees_during_rev == 0` observed on the actual reversal function.
   - PreRacket: `walkList` records both all data-node pointers and the terminal `Nil` pointer before and after reversal; the harness records exact `on_alloc(ptr)` / `on_free(ptr)` addresses during reversal and requires `revFreePtrs == [before.nilPtr]`, `revAllocPtrs == [after.nilPtr]`, and zero overlap with any original or resulting `Cons` data-node pointer.
4. **Complete disposal:** `total_allocs == total_frees` before any export returns (zero leaks).
5. **Negative controls (`tests/negative_controls.mjs`):** Automated negative tests verify that (a) extra allocation+free during reversal fails, (b) copying/allocating nodes during reversal fails, (c) a matched PreRacket WAT/Wasm Cons-replacement attack (free+realloc of the first `Cons` at the same free-list address while keeping the old `Nil` so total rev alloc/free stays `1/1`) fails, (d) mismatched `--wasm` and `--pre-racket-wat` pairing fails, (e) no-op `bench_build_destroy` / `bench_e2e` exports returning `0` fail, and (f) standalone `--bench` without invariant verification fails.
6. **Separated build/destroy and sentinel costs:**

| Language | Data Node Layout (`wasm32`) | Sentinel Representation | Sentinel Alloc/Free per Reversal | Allocator | Timed Observer Guard | Safety / `unsafe` |
|---|---|---|---|---|---|---|
| **PreRacket** | `(Box (⊕ Nil (Cons i32)))`: 12 B (`tag`, `head`, `tail`) | Boxed `Nil` (12 B heap cell) | **1 alloc / 1 free** (`mk_nil` / `debox`) | Built-in 1-page (64 KiB) size-class free-list + bump | None (separate WAT-instrumented copy, byte-matched to timed `.wasm`) | Statically checked linear ownership; zero `unsafe` |
| **C** | `struct Node { int32_t head; Node *tail; }`: 8 B | `NULL` pointer (0 B) | **0 / 0** | Freestanding 4096-node (32 KiB) free-list + bump pool | Runtime `g_track_allocs` branch in `alloc_node`/`free_node` | Manual memory management; no bounds/lifetime checks |
| **Zig** | `struct { head: i32, tail: ?*Node }`: 8 B | `null` optional pointer (0 B) | **0 / 0** | Freestanding 4096-node (32 KiB) free-list + bump pool | Runtime `g_track_allocs` branch in `allocNode`/`freeNode` | Optional pointer null-safety; manual lifetime management |
| **Rust** | `struct Node { head: i32, tail: Option<Box<Node>> }`: 8 B | `None` null-pointer niche (0 B) | **0 / 0** | Rust `std` global allocator (`dlmalloc` on `wasm32`) via `CountingAlloc` wrapper | Runtime `TRACKING.load` branch in `CountingAlloc` | `#![deny(unsafe_code)]` crate-wide; `#![forbid(unsafe_code)]` on `mod algo` (safe `Option<Box<Node>>` / `take()`); narrow `#[allow(unsafe_code)]` only on thin `#[no_mangle] pub extern "C" fn` ABI export shims and `GlobalAlloc` forwarding |

## 6. Memory Envelope

PreRacket v0.3.0 snapshots have a fixed 1-page (`64 KiB` = `65,536` bytes, usable `65,532` bytes) linear-memory limit:
- At 12 bytes/node, peak live capacity is `5,461` nodes.
- Primary benchmark sizes are `len = 512` (peak `6,168` bytes in PreRacket) and `len = 2048` (peak `24,600` bytes in PreRacket), fitting comfortably within 64 KiB while exercising realistic pointer-chasing and free-list recycling.

## 7. Reproducible Build & Run

```bash
# 1. Verify fixtures are in sync with the independent Python oracle
python3 benchmarks/linked-list-reverse/tests/gen_fixtures.py --check

# 2. Run PreRacket Path A + Path C (WABT opt-off/opt-on) correctness suite
PRE_RACKET_REQUIRE_WABT=1 raco test benchmarks/linked-list-reverse/tests/linked-list-reverse.rkt

# 3. Full reproducible build + verification + negative controls + timing across all available wasm32 toolchains
bash benchmarks/harness/build_and_run.sh --bench
```
