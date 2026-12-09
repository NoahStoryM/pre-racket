//! PreRacket Arena — Workload 1: In-place singly linked-list reversal (Safe Rust).
//!
//! Target: wasm32-unknown-unknown
//!   rustc --edition=2021 --crate-type=cdylib --target=wasm32-unknown-unknown \
//!     -C opt-level=3 -C lto=fat -C panic=abort -o linked-list-reverse-rust.wasm main.rs
//!   (or `cargo build --release --target wasm32-unknown-unknown`)
//!
//! Safety & representation baseline:
//!   - All algorithm, data-structure, fixture, draining, and physical identity
//!     verification code lives in `mod algo` under `#![forbid(unsafe_code)]`
//!     (100% safe Rust; idiomatic `Option<Box<Node>>` with `Option::take()`).
//!   - `None` uses null-pointer niche optimization (0 bytes, 0 sentinel alloc/free).
//!   - Narrow `#[allow(unsafe_code)]` is strictly confined to:
//!       1. The thin `#[no_mangle] pub extern "C" fn` Wasm ABI export shims
//!          (required by newer Rust toolchains where `#[no_mangle]` is linted
//!          under `unsafe_code`).
//!       2. `CountingAlloc` (`#[global_allocator]` wrapping `std::alloc::System`),
//!          which observes EVERY real heap allocation/deallocation made by the
//!          EXACT SAME `algo::rev_in_place` during `verify_*` exports. During
//!          timed `bench_*` calls `TRACKING` is false, but this single-binary
//!          build still retains the runtime `TRACKING.load` guard branch in
//!          allocator/deallocator paths (while `algo::rev_in_place` performs
//!          zero heap allocations/deallocations).
//!
//! Negative control `--cfg` flags (must be rejected by verifier/harness):
//!   --cfg neg_alloc_in_rev  (allocates+drops an extra Box<Node> in algo::rev_in_place)
//!   --cfg neg_copy_node     (allocates fresh Box<Node> copies in algo::rev_in_place)
//!   --cfg neg_noop_bench    (bench_build_destroy and bench_e2e return 0)

#![deny(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

// --- Thin GlobalAlloc observer (strictly for verify_* allocator accounting) ---

static TRACKING: AtomicBool = AtomicBool::new(false);
static ALLOC_COUNT: AtomicUsize = AtomicUsize::new(0);
static FREE_COUNT: AtomicUsize = AtomicUsize::new(0);

struct CountingAlloc;

#[allow(unsafe_code)]
unsafe impl GlobalAlloc for CountingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if TRACKING.load(Ordering::Relaxed) {
            ALLOC_COUNT.fetch_add(1, Ordering::Relaxed);
        }
        System.alloc(layout)
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        if TRACKING.load(Ordering::Relaxed) {
            FREE_COUNT.fetch_add(1, Ordering::Relaxed);
        }
        System.dealloc(ptr, layout)
    }
}

#[global_allocator]
static GLOBAL: CountingAlloc = CountingAlloc;

// --- 100% Safe Rust Algorithm & Invariant Core ---

mod algo {
    #![forbid(unsafe_code)]

    use std::sync::atomic::Ordering;

    use crate::{ALLOC_COUNT, FREE_COUNT, TRACKING};

    pub struct Node {
        pub head: i32,
        pub tail: Option<Box<Node>>,
    }

    #[inline]
    pub fn mk_cons(head: i32, tail: Option<Box<Node>>) -> Option<Box<Node>> {
        Some(Box::new(Node { head, tail }))
    }

    #[inline]
    pub fn mix_step(acc: u32, v: u32) -> u32 {
        acc.wrapping_mul(31).wrapping_add(v).wrapping_add(1)
    }

    /// Core in-place reversal kernel shared by BOTH timed exports and verify_* exports:
    /// iterative, O(1) Wasm call stack, 0 allocations, 0 frees.
    pub fn rev_in_place(mut xs: Option<Box<Node>>) -> Option<Box<Node>> {
        #[cfg(neg_alloc_in_rev)]
        {
            let extra = Box::new(Node { head: 0, tail: None });
            drop(extra);
        }
        let mut acc: Option<Box<Node>> = None;
        while let Some(mut node) = xs {
            xs = node.tail.take();
            #[cfg(neg_copy_node)]
            {
                let fresh = Box::new(Node {
                    head: node.head,
                    tail: acc,
                });
                drop(node);
                acc = Some(fresh);
            }
            #[cfg(not(neg_copy_node))]
            {
                node.tail = acc;
                acc = Some(node);
            }
        }
        acc
    }

    pub fn build_lcg(len: i32, seed: i32) -> Option<Box<Node>> {
        let mut acc: Option<Box<Node>> = None;
        let mut state = seed as u32;
        for _ in 0..len {
            state = state.wrapping_mul(1664525).wrapping_add(1013904223);
            let val = ((state >> 16) & 31) as i32;
            acc = mk_cons(val, acc);
        }
        acc
    }

    pub fn build_fixture(fixture_id: i32) -> Option<Box<Node>> {
        match fixture_id {
            0 => None,
            1 => mk_cons(42, None),
            2 => mk_cons(
                7,
                mk_cons(7, mk_cons(3, mk_cons(7, mk_cons(3, mk_cons(7, None))))),
            ),
            3 => mk_cons(
                10,
                mk_cons(20, mk_cons(30, mk_cons(40, mk_cons(50, None)))),
            ),
            4 => mk_cons(
                -1,
                mk_cons(
                    0,
                    mk_cons(2147483647, mk_cons(-2147483648, mk_cons(7, None))),
                ),
            ),
            5 => build_lcg(64, 12345),
            _ => None,
        }
    }

    pub fn drain_checksum(mut xs: Option<Box<Node>>) -> i32 {
        let mut acc: u32 = 0;
        while let Some(mut node) = xs {
            xs = node.tail.take();
            acc = mix_step(acc, node.head as u32);
            drop(node);
        }
        acc as i32
    }

    pub fn drain_at(mut xs: Option<Box<Node>>, idx: i32) -> i32 {
        let mut found = false;
        let mut res = -1;
        let mut cur = 0;
        while let Some(mut node) = xs {
            xs = node.tail.take();
            if cur == idx {
                found = true;
                res = node.head;
            }
            drop(node);
            cur += 1;
        }
        if found { res } else { -1 }
    }

    pub fn fixture_len(fixture_id: i32) -> i32 {
        match fixture_id {
            0 => 0,
            1 => 1,
            2 => 6,
            3 => 5,
            4 => 5,
            5 => 64,
            _ => -1,
        }
    }

    pub fn smoke_verify() -> i32 {
        let mut acc: u32 = 0;
        for id in 0..=5 {
            let cs = drain_checksum(rev_in_place(build_fixture(id))) as u32;
            acc = mix_step(acc, cs);
        }
        acc as i32
    }

    pub fn bench_kernel(len: i32, seed: i32, reps: i32) -> i32 {
        let mut xs = build_lcg(len, seed);
        for _ in 0..reps {
            xs = rev_in_place(xs);
        }
        drain_checksum(xs)
    }

    pub fn bench_build_destroy(len: i32, seed: i32, iters: i32) -> i32 {
        #[cfg(neg_noop_bench)]
        {
            let _ = (len, seed, iters);
            0
        }
        #[cfg(not(neg_noop_bench))]
        {
            let mut acc: u32 = 0;
            for _ in 0..iters {
                acc = mix_step(acc, drain_checksum(build_lcg(len, seed)) as u32);
            }
            acc as i32
        }
    }

    pub fn bench_e2e(len: i32, seed: i32, iters: i32) -> i32 {
        #[cfg(neg_noop_bench)]
        {
            let _ = (len, seed, iters);
            0
        }
        #[cfg(not(neg_noop_bench))]
        {
            let mut acc: u32 = 0;
            for _ in 0..iters {
                acc = mix_step(acc, drain_checksum(rev_in_place(build_lcg(len, seed))) as u32);
            }
            acc as i32
        }
    }

    /// Verifies physical node identity, zero alloc/free during the EXACT same
    /// `rev_in_place`, and complete disposal via `CountingAlloc`.
    pub fn verify_with_builder<F>(expected_len: usize, build_fn: F) -> i32
    where
        F: FnOnce() -> Option<Box<Node>>,
    {
        // Pre-allocate observation buffer BEFORE enabling global allocator tracking.
        let mut before: Vec<(usize, i32)> = Vec::with_capacity(expected_len);

        ALLOC_COUNT.store(0, Ordering::Relaxed);
        FREE_COUNT.store(0, Ordering::Relaxed);
        TRACKING.store(true, Ordering::Relaxed);

        let xs = build_fn();

        let mut errs: i32 = 0;
        {
            let mut cur = xs.as_deref();
            while let Some(node) = cur {
                let addr = (node as *const Node) as usize;
                if before.len() < expected_len {
                    before.push((addr, node.head));
                } else {
                    errs |= 4;
                }
                cur = node.tail.as_deref();
            }
        }
        if before.len() != expected_len {
            errs |= 4;
        }

        let allocs_before = ALLOC_COUNT.load(Ordering::Relaxed);
        let frees_before = FREE_COUNT.load(Ordering::Relaxed);

        let mut rev = rev_in_place(xs);

        if ALLOC_COUNT.load(Ordering::Relaxed) != allocs_before {
            errs |= 1;
        }
        if FREE_COUNT.load(Ordering::Relaxed) != frees_before {
            errs |= 2;
        }

        {
            let mut m = 0usize;
            let mut cur = rev.as_deref();
            while let Some(node) = cur {
                if m < before.len() {
                    let (orig_addr, orig_val) = before[before.len() - 1 - m];
                    let addr = (node as *const Node) as usize;
                    if addr != orig_addr {
                        errs |= 8;
                    }
                    if node.head != orig_val {
                        errs |= 16;
                    }
                }
                m += 1;
                cur = node.tail.as_deref();
            }
            if m != before.len() {
                errs |= 4;
            }
        }

        // Iterative drop so large lists never overflow the call stack.
        while let Some(mut node) = rev {
            rev = node.tail.take();
            drop(node);
        }

        TRACKING.store(false, Ordering::Relaxed);

        let total_allocs = ALLOC_COUNT.load(Ordering::Relaxed);
        let total_frees = FREE_COUNT.load(Ordering::Relaxed);
        if total_allocs != total_frees || total_allocs != expected_len {
            errs |= 32;
        }
        drop(before);
        errs
    }
}

// --- Thin Wasm32 Scalar ABI Export Adapter ---

#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn fixture_len(fixture_id: i32) -> i32 {
    algo::fixture_len(fixture_id)
}

#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn fixture_reverse_at(fixture_id: i32, idx: i32) -> i32 {
    algo::drain_at(algo::rev_in_place(algo::build_fixture(fixture_id)), idx)
}

#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn lcg_reverse_at(len: i32, seed: i32, idx: i32) -> i32 {
    algo::drain_at(algo::rev_in_place(algo::build_lcg(len, seed)), idx)
}

#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn fixture_checksum(fixture_id: i32) -> i32 {
    algo::drain_checksum(algo::rev_in_place(algo::build_fixture(fixture_id)))
}

#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn lcg_checksum(len: i32, seed: i32) -> i32 {
    algo::drain_checksum(algo::rev_in_place(algo::build_lcg(len, seed)))
}

#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn smoke_verify() -> i32 {
    algo::smoke_verify()
}

#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn bench_kernel(len: i32, seed: i32, reps: i32) -> i32 {
    algo::bench_kernel(len, seed, reps)
}

#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn bench_build_destroy(len: i32, seed: i32, iters: i32) -> i32 {
    algo::bench_build_destroy(len, seed, iters)
}

#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn bench_e2e(len: i32, seed: i32, iters: i32) -> i32 {
    algo::bench_e2e(len, seed, iters)
}

#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn verify_invariants(fixture_id: i32) -> i32 {
    let len = algo::fixture_len(fixture_id);
    if len < 0 {
        return -1;
    }
    algo::verify_with_builder(len as usize, || algo::build_fixture(fixture_id))
}

#[allow(unsafe_code)]
#[no_mangle]
pub extern "C" fn verify_lcg_invariants(len: i32, seed: i32) -> i32 {
    if len < 0 {
        return -1;
    }
    algo::verify_with_builder(len as usize, || algo::build_lcg(len, seed))
}
