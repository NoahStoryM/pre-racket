#!/usr/bin/env node
/**
 * Negative-control verification suite for benchmarks/linked-list-reverse.
 *
 * Proves that our verification harness ACTUALLY REJECTS:
 *   1. Extra allocation+free performed inside the reversal kernel
 *   2. Node copying (allocating fresh nodes instead of reusing existing ones)
 *   3. No-op `bench_build_destroy` / `bench_e2e` exports returning 0
 *   4. Attempting `--bench` without invariant verification
 *
 * Usage:
 *   node benchmarks/linked-list-reverse/tests/negative_controls.mjs \
 *     --pre-racket-wat <path-to-pre-racket-opt-on.wat>
 */

import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { execFileSync, spawnSync } from "node:child_process";

const ROOT_DIR = path.resolve(path.dirname(new URL(import.meta.url).pathname), "../../..");
const WORKLOAD_DIR = path.join(ROOT_DIR, "benchmarks/linked-list-reverse");
const FIXTURES = path.join(WORKLOAD_DIR, "fixtures.json");
const HARNESS = path.join(ROOT_DIR, "benchmarks/harness/run_wasm.mjs");

function parseArgs(argv) {
  let preRacketWat = null;
  for (let i = 2; i < argv.length; i++) {
    if (argv[i] === "--pre-racket-wat") preRacketWat = argv[++i];
  }
  if (!preRacketWat) {
    throw new Error("Required: --pre-racket-wat <path>");
  }
  return { preRacketWat };
}

function runHarnessExpectFail(label, harnessArgs, expectedSubstring) {
  const res = spawnSync("node", [HARNESS, ...harnessArgs], { encoding: "utf8" });
  if (res.status === 0) {
    throw new Error(`NEGATIVE CONTROL FAILED (${label}): harness unexpectedly PASSED!`);
  }
  const combined = `${res.stdout}\n${res.stderr}`;
  if (expectedSubstring && !combined.includes(expectedSubstring)) {
    throw new Error(
      `NEGATIVE CONTROL FAILED (${label}): failed, but missing expected diagnostic "${expectedSubstring}". Output:\n${combined}`
    );
  }
  console.log(`PASS (rejected as expected): ${label}`);
}

function hasTool(cmd) {
  const res = spawnSync("which", [cmd], { encoding: "utf8" });
  return res.status === 0;
}

function main() {
  const { preRacketWat } = parseArgs(process.argv);
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "pr-arena-neg-"));
  try {
    const baseWat = fs.readFileSync(preRacketWat, "utf8");

    // 1. PreRacket WAT negative control: extra alloc+free inside $rev_onto
    const negAllocWat = baseWat.replace(
      "(loop\n    $tail",
      "(call $alloc-12)\n   (call $free-12)\n   (loop\n    $tail"
    );
    if (negAllocWat === baseWat) {
      throw new Error("Failed to inject extra alloc/free into PreRacket $rev_onto");
    }
    const negAllocWatPath = path.join(tmpDir, "pr_neg_alloc.wat");
    const negAllocWasmPath = path.join(tmpDir, "pr_neg_alloc.wasm");
    fs.writeFileSync(negAllocWatPath, negAllocWat, "utf8");
    execFileSync("wat2wasm", [negAllocWatPath, "-o", negAllocWasmPath]);
    runHarnessExpectFail(
      "PreRacket WAT extra alloc+free in $rev_onto",
      ["--name", "neg-pr-alloc", "--wasm", negAllocWasmPath, "--pre-racket-wat", negAllocWatPath, "--fixtures", FIXTURES],
      "total allocs during rev"
    );

    // 2. PreRacket WAT negative control: no-op bench_build_destroy returning 0
    const negNoopWat = baseWat.replace(
      /\(func\s+\$bench_build_destroy\b[\s\S]*?\(call \$bench_build_destroy_loop\)\)/,
      "(func $bench_build_destroy (param $v0 i32) (param $v1 i32) (param $v2 i32) (result i32) (i32.const 0))"
    );
    if (negNoopWat === baseWat) {
      throw new Error("Failed to replace $bench_build_destroy in PreRacket WAT");
    }
    const negNoopWatPath = path.join(tmpDir, "pr_neg_noop.wat");
    const negNoopWasmPath = path.join(tmpDir, "pr_neg_noop.wasm");
    fs.writeFileSync(negNoopWatPath, negNoopWat, "utf8");
    execFileSync("wat2wasm", [negNoopWatPath, "-o", negNoopWasmPath]);
    runHarnessExpectFail(
      "PreRacket WAT no-op bench_build_destroy returning 0",
      ["--name", "neg-pr-noop", "--wasm", negNoopWasmPath, "--pre-racket-wat", negNoopWatPath, "--fixtures", FIXTURES],
      "bench_build_destroy"
    );

    // 3. PreRacket negative control: --bench without invariant verification must fail
    const baseWasmPath = path.join(tmpDir, "pr_base.wasm");
    execFileSync("wat2wasm", [preRacketWat, "-o", baseWasmPath]);
    runHarnessExpectFail(
      "Standalone --bench without invariant verification",
      ["--name", "neg-no-invariants", "--wasm", baseWasmPath, "--fixtures", FIXTURES, "--bench"],
      "invariant verification missing"
    );

    // 4. C wasm32 negative controls (when clang + wasm-ld available)
    if (hasTool("clang") && hasTool("wasm-ld")) {
      const cCommonFlags = [
        "--target=wasm32",
        "-O3",
        "-nostdlib",
        "-Wl,--no-entry",
        "-Wl,--export=fixture_len",
        "-Wl,--export=fixture_reverse_at",
        "-Wl,--export=lcg_reverse_at",
        "-Wl,--export=fixture_checksum",
        "-Wl,--export=lcg_checksum",
        "-Wl,--export=smoke_verify",
        "-Wl,--export=bench_kernel",
        "-Wl,--export=bench_build_destroy",
        "-Wl,--export=bench_e2e",
        "-Wl,--export=verify_invariants",
        "-Wl,--export=verify_lcg_invariants",
      ];
      for (const [macro, label, diag] of [
        ["-DPR_ARENA_NEG_ALLOC_IN_REV", "C wasm32 extra alloc+free in rev_in_place", "verify_invariants"],
        ["-DPR_ARENA_NEG_COPY_NODE", "C wasm32 copy-node allocation in rev_in_place", "verify_invariants"],
        ["-DPR_ARENA_NEG_NOOP_BENCH", "C wasm32 no-op bench_build_destroy/bench_e2e returning 0", "bench_build_destroy"],
      ]) {
        const outWasm = path.join(tmpDir, `c_${macro.slice(2)}.wasm`);
        execFileSync("clang", [...cCommonFlags, macro, "-o", outWasm, path.join(WORKLOAD_DIR, "main.c")]);
        runHarnessExpectFail(label, ["--name", `neg-${macro}`, "--wasm", outWasm, "--fixtures", FIXTURES], diag);
      }
    } else {
      console.log("SKIPPED: C wasm32 negative controls (clang/wasm-ld not installed)");
    }

    // 5. Safe Rust wasm32 negative controls (when rustc + wasm32 std available)
    if (hasTool("rustc")) {
      const probeRs = path.join(tmpDir, "probe.rs");
      const probeWasm = path.join(tmpDir, "probe.wasm");
      fs.writeFileSync(probeRs, "pub extern \"C\" fn _p() -> i32 { 0 }\n");
      const probe = spawnSync(
        "rustc",
        ["--edition=2021", "--crate-type=cdylib", "--target=wasm32-unknown-unknown", "-o", probeWasm, probeRs],
        { encoding: "utf8" }
      );
      if (probe.status === 0) {
        for (const [cfg, label, diag] of [
          ["neg_alloc_in_rev", "Rust wasm32 extra Box alloc+drop in algo::rev_in_place", "verify_invariants"],
          ["neg_copy_node", "Rust wasm32 copy-node Box::new in algo::rev_in_place", "verify_invariants"],
          ["neg_noop_bench", "Rust wasm32 no-op bench_build_destroy/bench_e2e returning 0", "bench_build_destroy"],
        ]) {
          const outWasm = path.join(tmpDir, `rs_${cfg}.wasm`);
          execFileSync("rustc", [
            "--edition=2021",
            "--crate-type=cdylib",
            "--target=wasm32-unknown-unknown",
            "-C", "opt-level=3",
            "-C", "lto=fat",
            "-C", "panic=abort",
            "--cfg", cfg,
            "-o", outWasm,
            path.join(WORKLOAD_DIR, "main.rs"),
          ]);
          runHarnessExpectFail(label, ["--name", `neg-rs-${cfg}`, "--wasm", outWasm, "--fixtures", FIXTURES], diag);
        }
      } else {
        console.log("SKIPPED: Rust wasm32 negative controls (wasm32-unknown-unknown std not installed)");
      }
    } else {
      console.log("SKIPPED: Rust wasm32 negative controls (rustc not installed)");
    }

    console.log("ALL EXECUTED NEGATIVE CONTROLS PASSED (every invalid variant rejected).");
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
