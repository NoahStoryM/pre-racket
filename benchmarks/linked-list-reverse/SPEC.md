# Workload 1 Specification: In-Place Singly Linked-List Reversal

**Issue:** [#85](https://github.com/NoahStoryM/pre-racket/issues/85) (Phase 1, Workload 1)  
**PreRacket Baseline:** `v0.3.0` (`b1867fc9a579075af8f33a4708bdbaf311ce0058`), referencing `examples/in-place-reuse-and-macros.rkt` (`rev-onto`).

## 1. Objective & Algorithm Contract

Reverse a singly linked list of 32-bit signed integers (`i32`) **in place**, reusing every existing data node cell with **zero data-node allocations** and **zero data-node frees** during the reversal phase, in $O(n)$ time and $O(1)$ call-stack space (iterative / tail-call loop).

After verification or checksum draining, **every** allocated node (data nodes and any heap-allocated sentinel) must be freed before any exported function returns.

## 2. Arithmetic & Deterministic Input Encoding

- All integer arithmetic in fixture generation and checksums uses **32-bit two's-complement wrapping arithmetic** (`mod 2^32`, returned as signed `i32` on the Wasm boundary).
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

Additional parametric LCG cases verified: `(len, seed)` ∈ `{(0, 12345), (1, 12345), (16, 42), (64, 12345), (512, 12345), (2048, 12345)}`.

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
| `bench_build_destroy` | `(i32, i32, i32) -> i32` | Run `iters` iterations of build + checksum-drain/destroy **without** reversal; XOR-accumulate checksums. |
| `bench_e2e` | `(i32, i32, i32) -> i32` | Run `iters` iterations of build + 1 reversal + checksum-drain/destroy; XOR-accumulate checksums. |

C, Zig, and Rust additionally export isolated invariant-checking entry points (`verify_invariants(fixture_id) -> i32` and `verify_lcg_invariants(len, seed) -> i32`, returning `0` on full pass) that are **never** called during timed runs. PreRacket verifies the exact same invariants via isolated WAT instrumentation in `benchmarks/harness/run_wasm.mjs`, static WAT assertions, and Path A linear leak detection.

## 5. Required Invariants & Representation Disclosure

Every implementation must pass all five invariants before any timing is considered valid:

1. **Full output order:** For every canonical fixture `0..5`, the external harness queries every index `0 .. len-1` via `fixture_reverse_at` and compares the complete sequence against `fixtures.json`.
2. **Real data-node identity:** Every data node's physical heap address before reversal (`before_ptr[0..n-1]`) must match its physical heap address after reversal in exact reverse order (`after_ptr[k] == before_ptr[n - 1 - k]`). Duplicate values (`[7, 7, 3, 7, 3, 7]`, LCG values in `[0, 31]`) cannot satisfy this check via value copying or fresh allocation.
3. **Zero data-node allocation during reversal:** `data_allocs_during_rev == 0` and `data_frees_during_rev == 0`.
4. **Complete disposal:** `total_allocs == total_frees` before any export returns (zero leaks).
5. **Separated build/destroy and sentinel costs:**

| Language | Data Node Layout (`wasm32`) | Sentinel Representation | Sentinel Alloc/Free per Reversal | Allocator | Safety / `unsafe` |
|---|---|---|---|---|---|
| **PreRacket** | `(Box (⊕ Nil (Cons i32)))`: 12 B (`tag`, `head`, `tail`) | Boxed `Nil` (12 B heap cell) | **1 alloc / 1 free** (`mk_nil` / `debox`) | Built-in 1-page (64 KiB) size-class free-list + bump | Statically checked linear ownership; zero `unsafe` |
| **C** | `struct Node { int32_t head; Node *tail; }`: 8 B | `NULL` pointer (0 B) | **0 / 0** | Freestanding 4096-node (32 KiB) free-list + bump pool | Manual memory management; no bounds/lifetime checks |
| **Zig** | `struct { head: i32, tail: ?*Node }`: 8 B | `null` optional pointer (0 B) | **0 / 0** | Freestanding 4096-node (32 KiB) free-list + bump pool | Optional pointer null-safety; manual lifetime management |
| **Rust** | `struct Node { head: i32, tail: Option<Box<Node>> }`: 8 B | `None` null-pointer niche (0 B) | **0 / 0** | Rust `std` global allocator (`dlmalloc` on `wasm32`) | `#![forbid(unsafe_code)]`; idiomatic `Option<Box<Node>>` / `take()` |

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

# 3. Full reproducible build + verification + timing across all available wasm32 toolchains
bash benchmarks/harness/build_and_run.sh --bench
```
