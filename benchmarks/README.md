# PreRacket Arena

Cross-language systems benchmarks comparing **PreRacket**, **C**, **Zig**, and **Rust** on a shared `wasm32` target (tracking issue [#85](https://github.com/NoahStoryM/pre-racket/issues/85)).

> This track is an empirical engineering and compiler-diagnostic suite — not a claim of superiority and not a compiler dependency. Foreign toolchains (`clang`, `zig`, `rustc`, `wasm-opt`) are optional; missing toolchains or targets are explicitly reported as `BLOCKED` / `SKIPPED`, never as `PASS`, while source compile/link errors fail with a non-zero exit code.

## Repository Layout

```text
benchmarks/
  README.md                  # Arena protocol and quick-start guide
  harness/
    build_and_run.sh         # Reproducible build, verification, negative-control, and timing driver
    run_wasm.mjs             # Shared Node.js V8 wasm32 validator, byte-match verifier, instrumenter, and timer
  linked-list-reverse/       # Phase 1, Workload 1
    SPEC.md                  # Shared contract, ABI, invariants, and representation table
    fixtures.json            # Deterministic shared fixtures and independent expected outputs
    pre-racket.rkt           # PreRacket implementation (based on the test package’s in-place reuse example)
    main.c                   # C wasm32-freestanding implementation (shared kernel + allocator hooks)
    main.zig                 # Zig wasm32-freestanding implementation (shared kernel + allocator hooks)
    main.rs                  # Safe Rust (mod algo #![forbid(unsafe_code)]) Option<Box<Node>> + CountingAlloc
    Cargo.toml               # Optional Cargo manifest for Rust wasm32-unknown-unknown builds
    tests/
      gen_fixtures.py        # Independent Python reference oracle & fixture generator
      linked-list-reverse.rkt # RackUnit Path A + Path C (WABT) + static WAT invariant suite
      negative_controls.mjs  # Automated negative-control tests (alloc/copy/Cons-replace, mismatch, no-op, ungated bench)
  results/
    linked-list-reverse.md   # Recorded environment, commands, verification matrix, and measurements
```

## Fair Comparison Protocol (Summary of #85)

1. **Verify before measuring (same exact binary):** Every executed `.wasm` binary must pass `wasm-validate` and full invariant verification against the independent `fixtures.json` oracle (full output sequences, physical node identity, pointer-level zero data-node allocations/frees during reversal, complete disposal, and non-cancelling `bench_build_destroy`/`bench_e2e` digests) before any timing runs. For PreRacket, `run_wasm.mjs` reassembles `--pre-racket-wat` via `wat2wasm` and requires exact byte-for-byte equality with `--wasm`.
2. **Observe the actual reversal kernel & test negative controls:** C, Zig, and Rust checked entry points run the exact same reversal function as timed exports and observe real heap allocations/frees; `tests/negative_controls.mjs` verifies that invalid implementations (extra alloc/free, node copying, matched Cons-replacement at the same free-list address, mismatched WAT/Wasm pairing, no-op `0` bench exports, or ungated `--bench`) fail verification.
3. **Disclose instrumentation boundaries:** PreRacket's timed `.wasm` is completely uninstrumented (verified on a separate WAT-instrumented copy of the byte-matched WAT). C, Zig, and Rust disable tracking at runtime during `bench_*` calls, so their single-binary timed builds still retain the runtime tracking-flag branch in allocator/deallocator paths (disclosed in `SPEC.md` and `results/linked-list-reverse.md`).
4. **Same `wasm32` boundary and engine:** All four implementations export identical scalar `i32` signatures and run on the same Wasm engine (Node.js V8 in `run_wasm.mjs`). Native binaries (e.g., `gcc` sanity checks) are **never** mixed into Wasm rankings.
5. **Separate costs transparently:** Reversal kernel (`bench_kernel`), build+destroy (`bench_build_destroy`), end-to-end (`bench_e2e`), and sentinel representation/allocation costs are reported separately.
6. **No single composite winner:** Correctness, runtime, memory, static codegen, safety, and expressiveness are reported independently.

## Quick Start

Run from a repository checkout with the `pre-racket-lib` and `pre-racket-test`
packages installed (linked or copied). See [package installation](../docs/packaging.md).

```bash
# Correctness & WABT verification (PreRacket Path A + Path C opt-off/opt-on)
PRE_RACKET_REQUIRE_WABT=1 raco test benchmarks/linked-list-reverse/tests/linked-list-reverse.rkt

# Build, verify, run negative controls, and benchmark all available wasm32 toolchains
bash benchmarks/harness/build_and_run.sh --bench
```

## Workload Status

| Phase | Workload | Status | Spec & Results |
|---|---|---|---|
| Phase 1 | `linked-list-reverse` | Implemented (PreRacket opt-off/opt-on, C, Safe Rust, C/Rust Binaryen `wasm-opt`, and 11/11 negative controls verified & measured on `wasm32`; PreRacket `wasm-opt` explicitly skipped; Zig source ready with `-fstrip`, `BLOCKED` locally without `zig`) | [SPEC.md](linked-list-reverse/SPEC.md) · [Results](results/linked-list-reverse.md) |
