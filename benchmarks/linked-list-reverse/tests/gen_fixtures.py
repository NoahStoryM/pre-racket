#!/usr/bin/env python3
"""Independent reference oracle and deterministic fixture generator for
benchmarks/linked-list-reverse.

Computes exact input sequences, expected reversed sequences, order-sensitive
rolling checksums (32-bit wrapping arithmetic), and smoke digest independently
of all four benchmark implementations (PreRacket, C, Zig, Rust).
"""

import json
import os
import sys

MASK32 = 0xFFFFFFFF


def to_s32(x: int) -> int:
    x &= MASK32
    return x - 0x100000000 if x >= 0x80000000 else x


def lcg_step(state: int) -> int:
    return ((state * 1664525) + 1013904223) & MASK32


def lcg_input_sequence(length: int, seed: int) -> list[int]:
    """Generate the input linked list (head-to-tail) built by pushing `length`
    LCG outputs onto Nil.

    Build order:
      s = seed
      acc = []
      for i in 0..length-1:
        s = lcg_step(s)
        v = (s >> 16) & 31
        acc.prepend(v)
    So head is v_{length-1} and tail is v_0.
    Reversing this list yields [v_0, v_1, ..., v_{length-1}].
    """
    vals = []
    s = seed & MASK32
    for _ in range(length):
        s = lcg_step(s)
        vals.append((s >> 16) & 31)
    # Pushing vals[0], vals[1], ... onto Nil puts vals[-1] at head.
    return list(reversed(vals))


def rolling_checksum(seq: list[int]) -> int:
    h = 0
    for x in seq:
        h = ((h * 31) + (x & MASK32) + 1) & MASK32
    return to_s32(h)


def make_fixture(fixture_id: int, name: str, description: str, inp: list[int], lcg=None) -> dict:
    expected = list(reversed(inp))
    entry = {
        "id": fixture_id,
        "name": name,
        "description": description,
        "length": len(inp),
        "input": inp,
        "expected_reversed": expected,
        "expected_input_checksum": rolling_checksum(inp),
        "expected_reversed_checksum": rolling_checksum(expected),
    }
    if lcg is not None:
        entry["lcg"] = lcg
    return entry


def build_fixtures() -> dict:
    canonical = [
        make_fixture(0, "empty", "Empty list (0 data nodes)", []),
        make_fixture(1, "singleton", "Single data node", [42]),
        make_fixture(
            2,
            "duplicates",
            "Repeated values to ensure values cannot substitute for node identity",
            [7, 7, 3, 7, 3, 7],
        ),
        make_fixture(3, "distinct", "Strictly distinct 5-node sequence", [10, 20, 30, 40, 50]),
        make_fixture(
            4,
            "signed_extremes",
            "Signed 32-bit boundary values (INT32_MIN, INT32_MAX, -1, 0)",
            [-1, 0, 2147483647, -2147483648, 7],
        ),
        make_fixture(
            5,
            "lcg_64",
            "Deterministic 64-node LCG list with heavy duplicates in [0, 31]",
            lcg_input_sequence(64, 12345),
            lcg={"length": 64, "seed": 12345},
        ),
    ]

    smoke_acc = 0
    for fx in canonical:
        smoke_acc = ((smoke_acc * 31) + (fx["expected_reversed_checksum"] & MASK32) + 1) & MASK32
    smoke_digest = to_s32(smoke_acc)

    parametric_cases = []
    for length, seed in [(0, 12345), (1, 12345), (16, 42), (64, 12345), (512, 12345), (2048, 12345)]:
        inp = lcg_input_sequence(length, seed)
        rev = list(reversed(inp))
        parametric_cases.append(
            {
                "length": length,
                "seed": seed,
                "expected_input_checksum": rolling_checksum(inp),
                "expected_reversed_checksum": rolling_checksum(rev),
                "sample_indices": sorted(
                    set(
                        idx
                        for idx in [0, 1, length // 2, length - 2, length - 1]
                        if 0 <= idx < length
                    )
                ),
                "sample_expected": {
                    str(idx): rev[idx]
                    for idx in sorted(
                        set(
                            i
                            for i in [0, 1, length // 2, length - 2, length - 1]
                            if 0 <= i < length
                        )
                    )
                },
            }
        )

    return {
        "schema_version": 1,
        "workload": "linked-list-reverse",
        "checksum_formula": "h = 0; for x in seq: h = ((h * 31) + x + 1) mod 2^32; signed i32",
        "lcg_formula": "s = (s * 1664525 + 1013904223) mod 2^32; val = (s >>> 16) & 31; prepend onto Nil",
        "canonical_fixtures": canonical,
        "smoke_verify_expected": smoke_digest,
        "parametric_lcg_cases": parametric_cases,
    }


def main() -> int:
    data = build_fixtures()
    out_path = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "fixtures.json")
    if "--check" in sys.argv:
        with open(out_path, "r", encoding="utf-8") as f:
            existing = json.load(f)
        if existing != data:
            sys.stderr.write("ERROR: fixtures.json is out of sync with gen_fixtures.py\n")
            return 1
        print("OK: fixtures.json matches gen_fixtures.py")
        return 0
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)
        f.write("\n")
    print(f"Wrote {out_path} (smoke_verify_expected={data['smoke_verify_expected']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
