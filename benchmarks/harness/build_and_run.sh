#!/usr/bin/env bash
# Reproducible build, verification, negative-control, and optional benchmark runner
# for PreRacket Arena — Workload 1: linked-list-reverse.
#
# Usage:
#   bash benchmarks/harness/build_and_run.sh [--bench] [--native-c-sanity]
#
# Guarantees:
#   - Verification and resource invariants ALWAYS run before timing.
#   - Missing tools or missing wasm32 targets are reported as BLOCKED.
#   - Source compilation/link errors when a tool+target IS installed FAIL (non-zero exit).
#   - Native C sanity checks (if enabled) are strictly separated from Wasm results.

set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
WORKLOAD_DIR="$ROOT_DIR/benchmarks/linked-list-reverse"
FIXTURES="$WORKLOAD_DIR/fixtures.json"
HARNESS="$ROOT_DIR/benchmarks/harness/run_wasm.mjs"
NEG_CONTROLS="$WORKLOAD_DIR/tests/negative_controls.mjs"
BUILD_DIR="${TMPDIR:-/tmp}/pre-racket-arena-llr"

BENCH_FLAG=""
NATIVE_C_SANITY=0
for arg in "$@"; do
  case "$arg" in
    --bench) BENCH_FLAG="--bench" ;;
    --native-c-sanity) NATIVE_C_SANITY=1 ;;
    *) echo "Unknown argument: $arg" >&2; exit 2 ;;
  esac
done

mkdir -p "$BUILD_DIR"

echo "=== Environment ==="
echo "Date (UTC): $(date -u +%Y-%m-%dT%H:%M:%SZ)"
echo "Git HEAD:   $(git -C "$ROOT_DIR" rev-parse HEAD)"
echo "OS/Arch:    $(uname -srm)"
for tool in racket wat2wasm wasm-validate wasm-interp wasm2wat node python3 clang wasm-ld zig rustc cargo wasm-opt gcc; do
  if command -v "$tool" >/dev/null 2>&1; then
    ver="$("$tool" --version 2>&1 | head -n 1 || true)"
    echo "  $tool: $ver"
  else
    echo "  $tool: MISSING"
  fi
done

echo ""
echo "=== 1. Independent Fixture Check ==="
python3 "$WORKLOAD_DIR/tests/gen_fixtures.py" --check

echo ""
echo "=== 2. PreRacket Path A + Path C (WABT) Correctness Suite ==="
PRE_RACKET_REQUIRE_WABT=1 raco test "$WORKLOAD_DIR/tests/linked-list-reverse.rkt"

echo ""
echo "=== 3. PreRacket Wasm32 Build (opt-off & opt-on) + Shared Harness ==="
racket -e "(require (file \"$ROOT_DIR/main.rkt\") racket/port)
  (define p \"$WORKLOAD_DIR/pre-racket.rkt\")
  (define forms (call-with-input-file p (lambda (in) (port-count-lines! in) (read-line in) (port->list (lambda (q) (read-syntax p q)) in))))
  (call-with-output-file \"$BUILD_DIR/pre-racket-opt-off.wat\" (lambda (o) (display (compile-pre-racket forms #:opt? #f) o)) #:exists 'truncate)
  (call-with-output-file \"$BUILD_DIR/pre-racket-opt-on.wat\" (lambda (o) (display (compile-pre-racket forms #:opt? #t) o)) #:exists 'truncate)"

wat2wasm "$BUILD_DIR/pre-racket-opt-off.wat" -o "$BUILD_DIR/pre-racket-opt-off.wasm"
wat2wasm "$BUILD_DIR/pre-racket-opt-on.wat" -o "$BUILD_DIR/pre-racket-opt-on.wasm"

node "$HARNESS" \
  --name pre-racket-opt-off \
  --wasm "$BUILD_DIR/pre-racket-opt-off.wasm" \
  --pre-racket-wat "$BUILD_DIR/pre-racket-opt-off.wat" \
  --fixtures "$FIXTURES" \
  --json-out "$BUILD_DIR/pre-racket-opt-off.json" \
  $BENCH_FLAG

node "$HARNESS" \
  --name pre-racket-opt-on \
  --wasm "$BUILD_DIR/pre-racket-opt-on.wasm" \
  --pre-racket-wat "$BUILD_DIR/pre-racket-opt-on.wat" \
  --fixtures "$FIXTURES" \
  --json-out "$BUILD_DIR/pre-racket-opt-on.json" \
  $BENCH_FLAG

BUILT_WASMS=("pre-racket-opt-on:$BUILD_DIR/pre-racket-opt-on.wasm:$BUILD_DIR/pre-racket-opt-on.wat")

echo ""
echo "=== 4. C (wasm32-unknown-unknown) ==="
if ! command -v clang >/dev/null 2>&1 || ! command -v wasm-ld >/dev/null 2>&1; then
  echo "BLOCKED: clang and/or wasm-ld not installed (cannot build C wasm32 target)."
else
  printf 'int _probe(void) { return 0; }\n' > "$BUILD_DIR/probe.c"
  if ! clang --target=wasm32 -O2 -nostdlib -Wl,--no-entry -Wl,--export=_probe \
       -o "$BUILD_DIR/probe_c.wasm" "$BUILD_DIR/probe.c" 2>/dev/null; then
    echo "BLOCKED: clang present but wasm32 target support is unavailable."
  else
    # Target works: any failure compiling main.c is a real source/build FAIL!
    clang --target=wasm32 -O3 -Wall -Wextra -Werror -nostdlib -Wl,--no-entry \
      -Wl,--export=fixture_len -Wl,--export=fixture_reverse_at \
      -Wl,--export=lcg_reverse_at -Wl,--export=fixture_checksum \
      -Wl,--export=lcg_checksum -Wl,--export=smoke_verify \
      -Wl,--export=bench_kernel -Wl,--export=bench_build_destroy \
      -Wl,--export=bench_e2e -Wl,--export=verify_invariants \
      -Wl,--export=verify_lcg_invariants \
      -o "$BUILD_DIR/c.wasm" "$WORKLOAD_DIR/main.c"
    node "$HARNESS" \
      --name c-wasm32 \
      --wasm "$BUILD_DIR/c.wasm" \
      --fixtures "$FIXTURES" \
      --json-out "$BUILD_DIR/c.json" \
      $BENCH_FLAG
    BUILT_WASMS+=("c-wasm32:$BUILD_DIR/c.wasm:")
  fi
fi

echo ""
echo "=== 5. Zig (wasm32-freestanding) ==="
if ! command -v zig >/dev/null 2>&1; then
  echo "BLOCKED: zig not installed (cannot build Zig wasm32 target)."
else
  # Zig bundles wasm32-freestanding; any failure compiling main.zig is a real FAIL!
  zig build-exe "$WORKLOAD_DIR/main.zig" \
    -target wasm32-freestanding -O ReleaseFast -fno-entry -rdynamic \
    -femit-bin="$BUILD_DIR/zig.wasm"
  node "$HARNESS" \
    --name zig-wasm32 \
    --wasm "$BUILD_DIR/zig.wasm" \
    --fixtures "$FIXTURES" \
    --json-out "$BUILD_DIR/zig.json" \
    $BENCH_FLAG
  BUILT_WASMS+=("zig-wasm32:$BUILD_DIR/zig.wasm:")
fi

echo ""
echo "=== 6. Safe Rust (wasm32-unknown-unknown) ==="
if ! command -v rustc >/dev/null 2>&1; then
  echo "BLOCKED: rustc not installed (cannot build Rust wasm32 target)."
else
  printf 'pub extern "C" fn _probe() -> i32 { 0 }\n' > "$BUILD_DIR/probe.rs"
  if ! rustc --edition=2021 --crate-type=cdylib --target=wasm32-unknown-unknown \
       -o "$BUILD_DIR/probe_rs.wasm" "$BUILD_DIR/probe.rs" 2>/dev/null; then
    echo "BLOCKED: rustc present but wasm32-unknown-unknown std target is not installed."
  else
    # Target works: any failure compiling main.rs is a real source/build FAIL!
    rustc --edition=2021 --crate-type=cdylib --target=wasm32-unknown-unknown \
      -C opt-level=3 -C lto=fat -C panic=abort \
      -o "$BUILD_DIR/rust.wasm" "$WORKLOAD_DIR/main.rs"
    node "$HARNESS" \
      --name rust-wasm32 \
      --wasm "$BUILD_DIR/rust.wasm" \
      --fixtures "$FIXTURES" \
      --json-out "$BUILD_DIR/rust.json" \
      $BENCH_FLAG
    BUILT_WASMS+=("rust-wasm32:$BUILD_DIR/rust.wasm:")
  fi
fi

echo ""
echo "=== 7. Negative Controls (Must Reject Invalid Variants) ==="
node "$NEG_CONTROLS" --pre-racket-wat "$BUILD_DIR/pre-racket-opt-on.wat"

echo ""
echo "=== 8. Binaryen Common Post-Optimization Track (wasm-opt -O3) ==="
if ! command -v wasm-opt >/dev/null 2>&1; then
  echo "SKIPPED: wasm-opt not installed."
else
  for entry in "${BUILT_WASMS[@]}"; do
    IFS=':' read -r label src_wasm src_wat <<< "$entry"
    opt_wasm="$BUILD_DIR/${label}.wasm-opt.wasm"
    wasm-opt -O3 "$src_wasm" -o "$opt_wasm"
    if [ -n "$src_wat" ]; then
      # PreRacket post-opt: invariants verified on source WAT; verify full outputs & timing on post-opt Wasm
      # Preserve debug names for invariant check on a separate -g copy so run_wasm.mjs runs full invariants!
      opt_g_wasm="$BUILD_DIR/${label}.wasm-opt-g.wasm"
      opt_g_wat="$BUILD_DIR/${label}.wasm-opt-g.wat"
      wasm-opt -O3 -g "$src_wasm" -o "$opt_g_wasm"
      wasm2wat "$opt_g_wasm" -o "$opt_g_wat"
      # Check if debug-named copy retains $rev_in_place/$alloc-12/$free-12; otherwise use source WAT for invariant gate
      if grep -q '\$rev_in_place' "$opt_g_wat" && grep -q '\$alloc-12' "$opt_g_wat" && grep -q '\$free-12' "$opt_g_wat"; then
        wat_arg="$opt_g_wat"
      else
        wat_arg="$src_wat"
      fi
      node "$HARNESS" \
        --name "${label}+wasm-opt" \
        --wasm "$opt_wasm" \
        --pre-racket-wat "$wat_arg" \
        --fixtures "$FIXTURES" \
        --json-out "$BUILD_DIR/${label}.wasm-opt.json" \
        $BENCH_FLAG
    else
      node "$HARNESS" \
        --name "${label}+wasm-opt" \
        --wasm "$opt_wasm" \
        --fixtures "$FIXTURES" \
        --json-out "$BUILD_DIR/${label}.wasm-opt.json" \
        $BENCH_FLAG
    fi
  done
fi

if [ "$NATIVE_C_SANITY" -eq 1 ]; then
  echo ""
  echo "=== [Separate] Native C Semantic & Invariant Sanity Check (NOT a Wasm benchmark) ==="
  if command -v gcc >/dev/null 2>&1; then
    gcc -O2 -Wall -Wextra -Werror -DPR_ARENA_NATIVE_TEST \
      "$WORKLOAD_DIR/main.c" -o "$BUILD_DIR/c_native_sanity"
    "$BUILD_DIR/c_native_sanity"
  else
    echo "SKIPPED: gcc not installed."
  fi
fi

echo ""
echo "Done. Temporary build artifacts stored in: $BUILD_DIR"
