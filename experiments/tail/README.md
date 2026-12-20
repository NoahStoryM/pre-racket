# Independent self-tail elimination trial

**Decision — keep production unchanged.** This is a handoff experiment for
#138 and #139 at d9554c1. Nothing in the compiler imports this directory.
The implementer saw the §6 task card, the Wasm structure declarations and
a handwritten countdown example. The reviewer had access to both passes.
A later compatibility edit chose $tail as the first fresh label because
`pkgs/pre-racket-test/tests/wasm-opt.rkt` checks that spelling. We kept that check.

## Reproduce from the repository root

```sh
PRE_RACKET_REQUIRE_WABT=1 raco test experiments/tail/standalone.rkt experiments/tail/review.rkt
PRE_RACKET_REQUIRE_WABT=1 racket experiments/tail/review.rkt
```

Only the reviewer harness reaches into private modules. It uses module
namespaces to avoid adding test-only exports. It runs the original IR,
the two passes alone and both followed by the same local cleanup, using
wat2wasm, wasm-validate and wasm-interp. The comparison set includes
a global effect trace with ordered multiple results, a partial-result
block, read-before-write and 16 generated control contexts (seed 138).
The 20,000-deep run applies only to transformed functions.

The standalone tests specify this candidate's choices more tightly than
the semantic contract. In scratch copies they caught all three mutations
tested (omit local reset, pop arguments forward, treat a loop label as
a block exit). Those checks include structural assertions. Differential
execution is separate evidence.

## What the task card left open

* Input uses flat instructions and WAT-style control trees. The candidate
  expects symbolic $ names and four scalar local types. Numeric depths,
  numeric locals and unsupported shapes can cause conservative refusal.
  A future card should enumerate the supported instruction grammar.
* The experiment resets every local at loop entry. Precise liveness is
  optional for semantic correctness but affects cleanup and emitted code.
  It also leaves dead return/br instructions after an unconditional jump.
* The exact generated label is observable to a structural regression test.
  Specify whether future replacements require stable WAT or allow alpha
  equivalence. An unchanged result alone cannot settle this.

## Integration check in a separate working copy

In private/wasm-opt.rkt temporarily require
`"../experiments/tail/candidate.rkt"` and in optimize-wasm-func replace only
the call to optimize-self-tail-recursion with eliminate-self-tail. Leave
optimize-locals and the production pass definition alone. Run the strict
the test package’s `tests/wasm-opt.rkt` and `tests/examples.rkt` suites without refreshing snapshots.

All seven optimizer tests and 14 example execution cases passed. The
remaining snapshot test failed on three of 15 examples. The following
counts were collected by compiling each example with optimization,
assembling its WAT without debug names and summing declared function
locals separately from parameters.

| Example | Original Wasm bytes | Candidate | Original locals | Candidate |
|---|---:|---:|---:|---:|
| in-place-reuse-and-macros | 826 | 866 | 38 | 40 |
| tlv-decoder | 977 | 1027 | 30 | 31 |
| vectors-and-tlv | 979 | 991 | 47 | 49 |
| All 15 | 8693 | 8795 | 406 | 411 |

## Measurement

Racket CS 8.16 and WABT 1.0.36 on Linux x86-64. Timings are indicative
on this shared worker. Five warm-up batches, 30 measured batches in
alternating order. Each pass-only batch repeated the function corpus
4096 times. Times are milliseconds per batch, including allocation.

| Pass | Median | p95 | Corpus Wasm bytes |
|---|---:|---:|---:|
| Original | 259.0 | 300.5 | 1608 |
| Candidate | 802.2 | 1325.7 | 1616 |

The pass alone took about 3.1 times as long, exceeding the proposed
10% review threshold. Two runs before the label compatibility edit
also exceeded the threshold. The result does not establish a slowdown
of that magnitude for whole builds or generated programs.

A separate end-to-end check timed compile-pre-racket with optimization
on the 15 examples as one batch, from previously read syntax to WAT.
Two working copies were loaded in the same process, each using its own
main.rkt and files. After five warm-ups, 30 alternating batches gave
median/p95 of 1135.7/1660.4 ms for production and 1074.6/1711.2 ms for
the candidate. Other tests were running, and the median and p95 moved
in opposite directions. There is no clear whole-compiler speed result.

Keep the experiment separate. Before another trial, profile the scan
and reset policy, agree on the snapshot contract and rerun on a quiet
worker. Passing a local optimizer experiment would say nothing about
whether the type checker can yet be replaced independently.
