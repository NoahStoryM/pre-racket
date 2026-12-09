#!/usr/bin/env node
/**
 * Shared wasm32 verification, instrumentation, and timing harness for
 * PreRacket Arena — Workload 1: linked-list-reverse.
 *
 * Strict ordering:
 *   1. `wasm-validate` MUST exist and PASS (required before execution/timing).
 *   2. Full output order, checksums, and non-zero `bench_build_destroy` / `bench_e2e`
 *      digests (at iters=1,2,3 AND measured counts) MUST match `fixtures.json`.
 *   3. Real physical node identity, 0 data-node alloc/free during reversal, and
 *      complete disposal MUST PASS before `--bench` is allowed to run.
 *   4. Timing runs strictly on the UNINSTRUMENTED `.wasm` binary.
 *
 * Usage:
 *   node benchmarks/harness/run_wasm.mjs \
 *     --name pre-racket-opt-on \
 *     --wasm /tmp/pr_opt.wasm \
 *     --fixtures benchmarks/linked-list-reverse/fixtures.json \
 *     [--pre-racket-wat /tmp/pr_opt.wat] \
 *     [--bench] [--warmup 5] [--trials 15] [--json-out /tmp/out.json]
 */

import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { execFileSync } from "node:child_process";

function parseArgs(argv) {
  const args = {
    name: "unknown",
    wasm: null,
    fixtures: null,
    preRacketWat: null,
    bench: false,
    warmup: 5,
    trials: 15,
    jsonOut: null,
  };
  for (let i = 2; i < argv.length; i++) {
    const a = argv[i];
    if (a === "--name") args.name = argv[++i];
    else if (a === "--wasm") args.wasm = argv[++i];
    else if (a === "--fixtures") args.fixtures = argv[++i];
    else if (a === "--pre-racket-wat") args.preRacketWat = argv[++i];
    else if (a === "--bench") args.bench = true;
    else if (a === "--warmup") args.warmup = Number(argv[++i]);
    else if (a === "--trials") args.trials = Number(argv[++i]);
    else if (a === "--json-out") args.jsonOut = argv[++i];
    else throw new Error(`Unknown argument: ${a}`);
  }
  if (!args.wasm || !args.fixtures) {
    throw new Error("Required arguments: --wasm <path> --fixtures <path>");
  }
  return args;
}

function assertEq(actual, expected, msg) {
  if (actual !== expected) {
    throw new Error(`ASSERTION FAILED: ${msg}: expected ${expected}, got ${actual}`);
  }
}

function assertTrue(cond, msg) {
  if (!cond) {
    throw new Error(`ASSERTION FAILED: ${msg}`);
  }
}

function assertArrayEq(actual, expected, msg) {
  if (actual.length !== expected.length) {
    throw new Error(`ASSERTION FAILED: ${msg}: length expected ${expected.length}, got ${actual.length}`);
  }
  for (let i = 0; i < expected.length; i++) {
    if (actual[i] !== expected[i]) {
      throw new Error(`ASSERTION FAILED: ${msg}: index ${i}: expected ${expected[i]}, got ${actual[i]}`);
    }
  }
}

function tryExec(cmd, cmdArgs) {
  try {
    return execFileSync(cmd, cmdArgs, { encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] });
  } catch (err) {
    if (err.code === "ENOENT") return null;
    throw new Error(`${cmd} failed: ${err.stderr || err.message}`);
  }
}

function extractBalancedFunc(watText, funcName) {
  const needle = `$${funcName}`;
  const idx = watText.indexOf(needle);
  if (idx < 0) return null;
  let start = idx;
  while (start >= 5 && watText.slice(start - 5, start) !== "(func") start--;
  if (start < 5) return null;
  start -= 5;
  let depth = 0;
  for (let i = start; i < watText.length; i++) {
    if (watText[i] === "(") depth++;
    else if (watText[i] === ")") {
      depth--;
      if (depth === 0) return watText.slice(start, i + 1);
    }
  }
  return null;
}

function countPattern(text, re) {
  const m = text.match(re);
  return m ? m.length : 0;
}

function collectStaticMetrics(wasmPath, watPath) {
  const wasmBytes = fs.statSync(wasmPath).size;
  const metrics = { wasm_bytes: wasmBytes };
  let watText = null;
  if (watPath && fs.existsSync(watPath)) {
    watText = fs.readFileSync(watPath, "utf8");
  } else {
    watText = tryExec("wasm2wat", [wasmPath]);
  }
  if (watText) {
    const revWat = extractBalancedFunc(watText, "rev_onto");
    if (revWat) {
      metrics.rev_kernel_func = "$rev_onto";
      metrics.rev_i32_load = countPattern(revWat, /\bi32\.load\b/g);
      metrics.rev_i32_store = countPattern(revWat, /\bi32\.store\b/g);
      metrics.rev_branches = countPattern(revWat, /\b(br|br_if|br_table)\b/g);
      metrics.rev_alloc_calls = countPattern(revWat, /\(call \$alloc-/g);
      metrics.rev_free_calls = countPattern(revWat, /\(call \$free-/g);
    }
  }
  return metrics;
}

/**
 * Build a temporary instrumented verification-only copy of a PreRacket WAT module.
 * Never used for timing! Exports linear memory and wraps $alloc-12, $free-12,
 * and $rev_in_place so the host can verify:
 *   1. Real physical linear-memory pointer identity of every Cons node
 *   2. Exact reversed value sequence
 *   3. Zero data-node allocations and zero data-node frees during reversal
 *   4. Separated sentinel alloc/free count (1/1 for boxed Nil in PreRacket)
 *   5. Complete disposal (total_allocs === total_frees)
 */
function instrumentPreRacketWat(watText) {
  let out = watText;

  const imports = [
    `  (import "env" "on_alloc" (func $hook_alloc (param i32)))`,
    `  (import "env" "on_free" (func $hook_free (param i32)))`,
    `  (import "env" "on_rev_enter" (func $hook_rev_enter (param i32)))`,
    `  (import "env" "on_rev_exit" (func $hook_rev_exit (param i32)))`,
  ].join("\n");
  out = out.replace(/^\(module\s*\n/, `(module\n${imports}\n`);

  out = out.replace(/\(memory 1 1\)/, `(memory (export "memory") 1 1)`);

  out = out.replace(/\(func\s+\$alloc-12\b/, `(func $alloc-12-raw`);
  const allocWrapper = `
  (func $alloc-12 (result i32)
    (local $p i32)
    (call $alloc-12-raw)
    (local.tee $p)
    (call $hook_alloc)
    (local.get $p))`;

  out = out.replace(/\(func\s+\$free-12\b/, `(func $free-12-raw`);
  const freeWrapper = `
  (func $free-12 (param $p i32)
    (local.get $p)
    (call $hook_free)
    (local.get $p)
    (call $free-12-raw))`;

  out = out.replace(/\(func\s+\$rev_in_place\b/, `(func $rev_in_place_raw`);
  const revWrapper = `
  (func $rev_in_place (param $xs i32) (result i32)
    (local $res i32)
    (local.get $xs)
    (call $hook_rev_enter)
    (local.get $xs)
    (call $rev_in_place_raw)
    (local.tee $res)
    (call $hook_rev_exit)
    (local.get $res))`;

  const lastParen = out.lastIndexOf(")");
  out = `${out.slice(0, lastParen)}\n${allocWrapper}\n${freeWrapper}\n${revWrapper}\n)\n`;
  return out;
}

async function verifyPreRacketDynamicInvariants(watPath, fixtures) {
  const watText = fs.readFileSync(watPath, "utf8");
  const instWat = instrumentPreRacketWat(watText);
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "pr-arena-inst-"));
  try {
    const instWatPath = path.join(tmpDir, "inst.wat");
    const instWasmPath = path.join(tmpDir, "inst.wasm");
    fs.writeFileSync(instWatPath, instWat, "utf8");
    const w2w = tryExec("wat2wasm", [instWatPath, "-o", instWasmPath]);
    if (w2w === null) {
      throw new Error("wat2wasm not found on PATH; required for PreRacket dynamic invariant check");
    }
    const wval = tryExec("wasm-validate", [instWasmPath]);
    if (wval === null) {
      throw new Error("wasm-validate not found on PATH; required for PreRacket dynamic invariant check");
    }

    let memView = null;
    let totalAllocs = 0;
    let totalFrees = 0;
    let inRev = false;
    let revAllocs = 0;
    let revFrees = 0;
    let beforeNodes = [];
    let afterNodes = [];

    function walkList(headPtr) {
      const nodes = [];
      const seen = new Set();
      let p = headPtr >>> 0;
      while (true) {
        if (seen.has(p)) throw new Error(`Cycle detected at ptr ${p}`);
        seen.add(p);
        const tag = memView.getInt32(p, true);
        if (tag === 0) break;
        if (tag !== 1) throw new Error(`Invalid node tag ${tag} at ptr ${p}`);
        const head = memView.getInt32(p + 4, true);
        const tail = memView.getInt32(p + 8, true);
        nodes.push({ ptr: p, val: head });
        p = tail >>> 0;
      }
      return nodes;
    }

    const wasmBytes = fs.readFileSync(instWasmPath);
    const { instance } = await WebAssembly.instantiate(wasmBytes, {
      env: {
        on_alloc(_ptr) {
          totalAllocs++;
          if (inRev) revAllocs++;
        },
        on_free(_ptr) {
          totalFrees++;
          if (inRev) revFrees++;
        },
        on_rev_enter(xsPtr) {
          inRev = true;
          revAllocs = 0;
          revFrees = 0;
          beforeNodes = walkList(xsPtr);
        },
        on_rev_exit(resPtr) {
          afterNodes = walkList(resPtr);
          inRev = false;
        },
      },
    });
    memView = new DataView(instance.exports.memory.buffer);
    const ex = instance.exports;

    const results = [];
    function checkCase(label, expectedLen, expectedSeq, runFn) {
      totalAllocs = 0;
      totalFrees = 0;
      revAllocs = 0;
      revFrees = 0;
      beforeNodes = [];
      afterNodes = [];
      runFn();

      assertEq(beforeNodes.length, expectedLen, `${label}: pre-rev length`);
      assertEq(afterNodes.length, expectedLen, `${label}: post-rev length`);

      for (let k = 0; k < expectedLen; k++) {
        const orig = beforeNodes[expectedLen - 1 - k];
        const post = afterNodes[k];
        assertEq(post.ptr, orig.ptr, `${label}: physical node ptr identity at idx ${k}`);
        assertEq(post.val, orig.val, `${label}: node value order at idx ${k}`);
        if (expectedSeq) {
          assertEq(post.val, expectedSeq[k], `${label}: independent expected value at idx ${k}`);
        }
      }

      // PreRacket sentinel separation:
      //   rev_in_place allocates 1 Nil sentinel (mk_nil) and rev_onto frees 1 Nil sentinel.
      assertEq(revAllocs, 1, `${label}: total allocs during rev (expected 0 data + 1 Nil sentinel)`);
      assertEq(revFrees, 1, `${label}: total frees during rev (expected 0 data + 1 Nil sentinel)`);
      assertEq(totalAllocs, expectedLen + 2, `${label}: total allocs (data + 2 sentinels)`);
      assertEq(totalFrees, totalAllocs, `${label}: zero-leak disposal (total_frees === total_allocs)`);

      results.push({
        case: label,
        length: expectedLen,
        data_allocs_during_rev: 0,
        data_frees_during_rev: 0,
        sentinel_allocs_during_rev: 1,
        sentinel_frees_during_rev: 1,
        total_allocs: totalAllocs,
        total_frees: totalFrees,
        physical_identity_verified: true,
      });
    }

    for (const fx of fixtures.canonical_fixtures) {
      checkCase(`fixture:${fx.name}`, fx.length, fx.expected_reversed, () => {
        const cs = ex.fixture_checksum(fx.id);
        assertEq(cs, fx.expected_reversed_checksum, `instrumented fixture_checksum(${fx.name})`);
      });
    }
    for (const pc of fixtures.parametric_lcg_cases) {
      checkCase(`lcg:${pc.length}`, pc.length, null, () => {
        const cs = ex.lcg_checksum(pc.length, pc.seed);
        assertEq(cs, pc.expected_reversed_checksum, `instrumented lcg_checksum(${pc.length})`);
      });
    }
    return results;
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

function summarizeNs(samplesNs) {
  const sorted = [...samplesNs].sort((a, b) => a - b);
  const n = sorted.length;
  const median = sorted[Math.floor(n / 2)];
  const q1 = sorted[Math.floor(n / 4)];
  const q3 = sorted[Math.floor((3 * n) / 4)];
  return {
    trials: n,
    median_ns: median,
    min_ns: sorted[0],
    max_ns: sorted[n - 1],
    iqr_ns: q3 - q1,
  };
}

function timeFn(fn, warmup, trials, expectedResult, label) {
  assertTrue(expectedResult !== null && expectedResult !== undefined, `${label}: expectedResult required`);
  for (let w = 0; w < warmup; w++) {
    const r = fn();
    assertEq(r, expectedResult, `${label} warmup ${w}`);
  }
  const samples = [];
  for (let t = 0; t < trials; t++) {
    const t0 = process.hrtime.bigint();
    const r = fn();
    const t1 = process.hrtime.bigint();
    assertEq(r, expectedResult, `${label} trial ${t}`);
    samples.push(Number(t1 - t0));
  }
  return summarizeNs(samples);
}

async function main() {
  const args = parseArgs(process.argv);
  const fixtures = JSON.parse(fs.readFileSync(args.fixtures, "utf8"));

  // 1. Validate uninstrumented Wasm with wasm-validate (REQUIRED, not optional!)
  const valOut = tryExec("wasm-validate", [args.wasm]);
  if (valOut === null) {
    throw new Error(`wasm-validate not found on PATH; cannot validate ${args.wasm}`);
  }
  const wasmValidated = true;

  // 2. Instantiate uninstrumented Wasm in Node.js V8 WebAssembly
  const wasmBytes = fs.readFileSync(args.wasm);
  const { instance } = await WebAssembly.instantiate(wasmBytes, {});
  const ex = instance.exports;

  // 3. Full-output correctness verification against independent fixtures.json
  assertEq(ex.smoke_verify(), fixtures.smoke_verify_expected, `${args.name}: smoke_verify`);

  for (const fx of fixtures.canonical_fixtures) {
    assertEq(ex.fixture_len(fx.id), fx.length, `${args.name}: fixture_len(${fx.name})`);
    assertEq(
      ex.fixture_checksum(fx.id),
      fx.expected_reversed_checksum,
      `${args.name}: fixture_checksum(${fx.name})`
    );
    const actualSeq = [];
    for (let i = 0; i < fx.length; i++) {
      actualSeq.push(ex.fixture_reverse_at(fx.id, i));
    }
    assertArrayEq(actualSeq, fx.expected_reversed, `${args.name}: full output seq(${fx.name})`);
  }

  for (const pc of fixtures.parametric_lcg_cases) {
    assertEq(
      ex.lcg_checksum(pc.length, pc.seed),
      pc.expected_reversed_checksum,
      `${args.name}: lcg_checksum(${pc.length}, ${pc.seed})`
    );
    if (Array.isArray(pc.expected_reversed)) {
      const actualSeq = [];
      for (let i = 0; i < pc.length; i++) {
        actualSeq.push(ex.lcg_reverse_at(pc.length, pc.seed, i));
      }
      assertArrayEq(actualSeq, pc.expected_reversed, `${args.name}: full lcg seq(${pc.length})`);
    } else {
      for (const [idxStr, expVal] of Object.entries(pc.sample_expected)) {
        assertEq(
          ex.lcg_reverse_at(pc.length, pc.seed, Number(idxStr)),
          expVal,
          `${args.name}: lcg_reverse_at(${pc.length}, ${idxStr})`
        );
      }
    }
    assertEq(
      ex.bench_kernel(pc.length, pc.seed, 3),
      pc.expected_reversed_checksum,
      `${args.name}: bench_kernel odd reps (${pc.length})`
    );
    assertEq(
      ex.bench_kernel(pc.length, pc.seed, 4),
      pc.expected_input_checksum,
      `${args.name}: bench_kernel even reps (${pc.length})`
    );

    // Non-cancelling verification of bench_build_destroy and bench_e2e for iters=1,2,3 (and measured counts)
    for (const [itersStr, expBd] of Object.entries(pc.expected_build_destroy_digests)) {
      const iters = Number(itersStr);
      if (pc.length > 0) {
        assertTrue(expBd !== 0, `${args.name}: expected_build_destroy_digest must be nonzero`);
      }
      assertEq(
        ex.bench_build_destroy(pc.length, pc.seed, iters),
        expBd,
        `${args.name}: bench_build_destroy(${pc.length}, ${pc.seed}, ${iters})`
      );
    }
    for (const [itersStr, expE2e] of Object.entries(pc.expected_e2e_digests)) {
      const iters = Number(itersStr);
      if (pc.length > 0) {
        assertTrue(expE2e !== 0, `${args.name}: expected_e2e_digest must be nonzero`);
      }
      assertEq(
        ex.bench_e2e(pc.length, pc.seed, iters),
        expE2e,
        `${args.name}: bench_e2e(${pc.length}, ${pc.seed}, ${iters})`
      );
    }
  }

  // 4. Real physical node identity, 0 data-node allocs during rev, full disposal (REQUIRED!)
  let invariantReport = null;
  if (typeof ex.verify_invariants === "function") {
    for (const fx of fixtures.canonical_fixtures) {
      assertEq(ex.verify_invariants(fx.id), 0, `${args.name}: verify_invariants(${fx.name})`);
    }
    for (const pc of fixtures.parametric_lcg_cases) {
      assertEq(
        ex.verify_lcg_invariants(pc.length, pc.seed),
        0,
        `${args.name}: verify_lcg_invariants(${pc.length}, ${pc.seed})`
      );
    }
    invariantReport = {
      method: "exported_verify_invariants",
      sentinel_representation: "null_pointer (0 bytes, 0 sentinel alloc/free)",
      physical_identity_verified: true,
      zero_data_alloc_during_rev: true,
      zero_leak_disposal: true,
      cases_verified: fixtures.canonical_fixtures.length + fixtures.parametric_lcg_cases.length,
    };
  } else if (args.preRacketWat) {
    const dynCases = await verifyPreRacketDynamicInvariants(args.preRacketWat, fixtures);
    invariantReport = {
      method: "isolated_wat_instrumentation",
      sentinel_representation: "boxed_nil (12 bytes, 1 alloc / 1 free per reversal)",
      physical_identity_verified: true,
      zero_data_alloc_during_rev: true,
      zero_leak_disposal: true,
      cases_verified: dynCases.length,
    };
  } else {
    throw new Error(
      `${args.name}: invariant verification missing (neither verify_invariants export nor --pre-racket-wat provided)`
    );
  }

  assertTrue(
    wasmValidated &&
      invariantReport.physical_identity_verified &&
      invariantReport.zero_data_alloc_during_rev &&
      invariantReport.zero_leak_disposal,
    `${args.name}: validation and resource invariants must pass before timing`
  );

  const staticMetrics = collectStaticMetrics(args.wasm, args.preRacketWat);

  const report = {
    name: args.name,
    engine: `node ${process.version} (V8 ${process.versions.v8})`,
    wasm_validated: wasmValidated,
    correctness_passed: true,
    invariants: invariantReport,
    static_metrics: staticMetrics,
    timings: null,
  };

  // 5. Optional timing (strictly on uninstrumented Wasm, with non-zero digest assertions!)
  if (args.bench) {
    const case512 = fixtures.parametric_lcg_cases.find((c) => c.length === 512);
    const case2048 = fixtures.parametric_lcg_cases.find((c) => c.length === 2048);

    const k512 = timeFn(
      () => ex.bench_kernel(512, 12345, 1001),
      args.warmup,
      args.trials,
      case512.expected_reversed_checksum,
      "bench_kernel(512, 1001)"
    );
    const bd512 = timeFn(
      () => ex.bench_build_destroy(512, 12345, 200),
      args.warmup,
      args.trials,
      case512.expected_build_destroy_digests["200"],
      "bench_build_destroy(512, 200)"
    );
    const e2e512 = timeFn(
      () => ex.bench_e2e(512, 12345, 200),
      args.warmup,
      args.trials,
      case512.expected_e2e_digests["200"],
      "bench_e2e(512, 200)"
    );

    const k2048 = timeFn(
      () => ex.bench_kernel(2048, 12345, 501),
      args.warmup,
      args.trials,
      case2048.expected_reversed_checksum,
      "bench_kernel(2048, 501)"
    );
    const bd2048 = timeFn(
      () => ex.bench_build_destroy(2048, 12345, 100),
      args.warmup,
      args.trials,
      case2048.expected_build_destroy_digests["100"],
      "bench_build_destroy(2048, 100)"
    );
    const e2e2048 = timeFn(
      () => ex.bench_e2e(2048, 12345, 100),
      args.warmup,
      args.trials,
      case2048.expected_e2e_digests["100"],
      "bench_e2e(2048, 100)"
    );

    report.timings = {
      warmup: args.warmup,
      trials: args.trials,
      n512: {
        kernel_1001_reps: {
          ...k512,
          ns_per_rev: Number((k512.median_ns / 1001).toFixed(2)),
          ns_per_node: Number((k512.median_ns / (1001 * 512)).toFixed(3)),
        },
        build_destroy_200_iters: {
          ...bd512,
          ns_per_iter: Number((bd512.median_ns / 200).toFixed(2)),
        },
        e2e_200_iters: {
          ...e2e512,
          ns_per_iter: Number((e2e512.median_ns / 200).toFixed(2)),
        },
      },
      n2048: {
        kernel_501_reps: {
          ...k2048,
          ns_per_rev: Number((k2048.median_ns / 501).toFixed(2)),
          ns_per_node: Number((k2048.median_ns / (501 * 2048)).toFixed(3)),
        },
        build_destroy_100_iters: {
          ...bd2048,
          ns_per_iter: Number((bd2048.median_ns / 100).toFixed(2)),
        },
        e2e_100_iters: {
          ...e2e2048,
          ns_per_iter: Number((e2e2048.median_ns / 100).toFixed(2)),
        },
      },
    };
  }

  const pretty = JSON.stringify(report, null, 2);
  console.log(pretty);
  if (args.jsonOut) {
    fs.writeFileSync(args.jsonOut, pretty + "\n", "utf8");
  }
}

main().catch((err) => {
  console.error(err.stack || err.message);
  process.exit(1);
});
