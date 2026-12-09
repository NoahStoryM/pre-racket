//! PreRacket Arena — Workload 1: In-place singly linked-list reversal (Safe Rust).
//!
//! Target: wasm32-unknown-unknown
//!   rustc --edition=2021 --crate-type=cdylib --target=wasm32-unknown-unknown \
//!     -C opt-level=3 -C lto=fat -o linked-list-reverse-rust.wasm main.rs
//!   (or `cargo build --release --target wasm32-unknown-unknown`)
//!
//! Safety & representation baseline:
//!   - `#![forbid(unsafe_code)]`: 100% safe Rust; no unsafe pointer tricks or
//!     bypassed safety checks.
//!   - Idiomatic `Option<Box<Node>>` with `Option::take()`.
//!   - `None` uses null-pointer niche optimization (0 bytes, 0 sentinel alloc/free).
//!   - Physical node identity is verified safely via `(&*node as *const _) as usize`.
//!   - Allocator: Rust standard global allocator on wasm32 (`dlmalloc` via `std`).

#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicUsize, Ordering};

struct Node {
    head: i32,
    tail: Option<Box<Node>>,
}

#[inline]
fn mk_cons(head: i32, tail: Option<Box<Node>>) -> Option<Box<Node>> {
    Some(Box::new(Node { head, tail }))
}

/// Core in-place reversal kernel: iterative, O(1) stack, 0 allocations, 0 frees.
fn rev_in_place(mut xs: Option<Box<Node>>) -> Option<Box<Node>> {
    let mut acc: Option<Box<Node>> = None;
    while let Some(mut node) = xs {
        xs = node.tail.take();
        node.tail = acc;
        acc = Some(node);
    }
    acc
}

fn build_lcg(len: i32, seed: i32) -> Option<Box<Node>> {
    let mut acc: Option<Box<Node>> = None;
    let mut state = seed as u32;
    for _ in 0..len {
        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
        let val = ((state >> 16) & 31) as i32;
        acc = mk_cons(val, acc);
    }
    acc
}

fn build_fixture(fixture_id: i32) -> Option<Box<Node>> {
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

fn drain_checksum(mut xs: Option<Box<Node>>) -> i32 {
    let mut acc: u32 = 0;
    while let Some(mut node) = xs {
        xs = node.tail.take();
        acc = acc
            .wrapping_mul(31)
            .wrapping_add(node.head as u32)
            .wrapping_add(1);
        drop(node);
    }
    acc as i32
}

fn drain_at(mut xs: Option<Box<Node>>, idx: i32) -> i32 {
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

// --- Shared Wasm32 Scalar Exports ---

#[no_mangle]
pub extern "C" fn fixture_len(fixture_id: i32) -> i32 {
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

#[no_mangle]
pub extern "C" fn fixture_reverse_at(fixture_id: i32, idx: i32) -> i32 {
    drain_at(rev_in_place(build_fixture(fixture_id)), idx)
}

#[no_mangle]
pub extern "C" fn lcg_reverse_at(len: i32, seed: i32, idx: i32) -> i32 {
    drain_at(rev_in_place(build_lcg(len, seed)), idx)
}

#[no_mangle]
pub extern "C" fn fixture_checksum(fixture_id: i32) -> i32 {
    drain_checksum(rev_in_place(build_fixture(fixture_id)))
}

#[no_mangle]
pub extern "C" fn lcg_checksum(len: i32, seed: i32) -> i32 {
    drain_checksum(rev_in_place(build_lcg(len, seed)))
}

#[no_mangle]
pub extern "C" fn smoke_verify() -> i32 {
    let mut acc: u32 = 0;
    for id in 0..=5 {
        let cs = fixture_checksum(id) as u32;
        acc = acc.wrapping_mul(31).wrapping_add(cs).wrapping_add(1);
    }
    acc as i32
}

#[no_mangle]
pub extern "C" fn bench_kernel(len: i32, seed: i32, reps: i32) -> i32 {
    let mut xs = build_lcg(len, seed);
    for _ in 0..reps {
        xs = rev_in_place(xs);
    }
    drain_checksum(xs)
}

#[no_mangle]
pub extern "C" fn bench_build_destroy(len: i32, seed: i32, iters: i32) -> i32 {
    let mut acc: u32 = 0;
    for _ in 0..iters {
        acc ^= drain_checksum(build_lcg(len, seed)) as u32;
    }
    acc as i32
}

#[no_mangle]
pub extern "C" fn bench_e2e(len: i32, seed: i32, iters: i32) -> i32 {
    let mut acc: u32 = 0;
    for _ in 0..iters {
        acc ^= drain_checksum(rev_in_place(build_lcg(len, seed))) as u32;
    }
    acc as i32
}

// --- Isolated Invariant Verification (never called during timing) ---

static DATA_ALLOCS: AtomicUsize = AtomicUsize::new(0);
static DATA_FREES: AtomicUsize = AtomicUsize::new(0);

struct TrackedNode {
    head: i32,
    tail: Option<Box<TrackedNode>>,
}

impl TrackedNode {
    fn cons(head: i32, tail: Option<Box<TrackedNode>>) -> Option<Box<TrackedNode>> {
        DATA_ALLOCS.fetch_add(1, Ordering::Relaxed);
        Some(Box::new(TrackedNode { head, tail }))
    }
}

impl Drop for TrackedNode {
    fn drop(&mut self) {
        DATA_FREES.fetch_add(1, Ordering::Relaxed);
    }
}

fn rev_in_place_tracked(mut xs: Option<Box<TrackedNode>>) -> Option<Box<TrackedNode>> {
    let mut acc: Option<Box<TrackedNode>> = None;
    while let Some(mut node) = xs {
        xs = node.tail.take();
        node.tail = acc;
        acc = Some(node);
    }
    acc
}

fn build_lcg_tracked(len: i32, seed: i32) -> Option<Box<TrackedNode>> {
    let mut acc = None;
    let mut state = seed as u32;
    for _ in 0..len {
        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
        let val = ((state >> 16) & 31) as i32;
        acc = TrackedNode::cons(val, acc);
    }
    acc
}

fn build_fixture_tracked(fixture_id: i32) -> Option<Box<TrackedNode>> {
    match fixture_id {
        0 => None,
        1 => TrackedNode::cons(42, None),
        2 => TrackedNode::cons(
            7,
            TrackedNode::cons(
                7,
                TrackedNode::cons(
                    3,
                    TrackedNode::cons(7, TrackedNode::cons(3, TrackedNode::cons(7, None))),
                ),
            ),
        ),
        3 => TrackedNode::cons(
            10,
            TrackedNode::cons(
                20,
                TrackedNode::cons(30, TrackedNode::cons(40, TrackedNode::cons(50, None))),
            ),
        ),
        4 => TrackedNode::cons(
            -1,
            TrackedNode::cons(
                0,
                TrackedNode::cons(
                    2147483647,
                    TrackedNode::cons(-2147483648, TrackedNode::cons(7, None)),
                ),
            ),
        ),
        5 => build_lcg_tracked(64, 12345),
        _ => None,
    }
}

fn verify_list_invariants(xs: Option<Box<TrackedNode>>, expected_len: usize) -> i32 {
    let mut errs: i32 = 0;
    let mut before: Vec<(usize, i32)> = Vec::with_capacity(expected_len);
    {
        let mut cur = xs.as_deref();
        while let Some(node) = cur {
            let addr = (node as *const TrackedNode) as usize;
            before.push((addr, node.head));
            cur = node.tail.as_deref();
        }
    }
    if before.len() != expected_len {
        errs |= 4;
    }

    let allocs_before = DATA_ALLOCS.load(Ordering::Relaxed);
    let frees_before = DATA_FREES.load(Ordering::Relaxed);

    let mut rev = rev_in_place_tracked(xs);

    if DATA_ALLOCS.load(Ordering::Relaxed) != allocs_before {
        errs |= 1;
    }
    if DATA_FREES.load(Ordering::Relaxed) != frees_before {
        errs |= 2;
    }

    {
        let mut m = 0usize;
        let mut cur = rev.as_deref();
        while let Some(node) = cur {
            if m < before.len() {
                let (orig_addr, orig_val) = before[before.len() - 1 - m];
                let addr = (node as *const TrackedNode) as usize;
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

    let total_allocs = DATA_ALLOCS.load(Ordering::Relaxed);
    let total_frees = DATA_FREES.load(Ordering::Relaxed);
    if total_allocs != total_frees || total_allocs != expected_len {
        errs |= 32;
    }
    errs
}

#[no_mangle]
pub extern "C" fn verify_invariants(fixture_id: i32) -> i32 {
    let len = fixture_len(fixture_id);
    if len < 0 {
        return -1;
    }
    DATA_ALLOCS.store(0, Ordering::Relaxed);
    DATA_FREES.store(0, Ordering::Relaxed);
    let xs = build_fixture_tracked(fixture_id);
    verify_list_invariants(xs, len as usize)
}

#[no_mangle]
pub extern "C" fn verify_lcg_invariants(len: i32, seed: i32) -> i32 {
    if len < 0 {
        return -1;
    }
    DATA_ALLOCS.store(0, Ordering::Relaxed);
    DATA_FREES.store(0, Ordering::Relaxed);
    let xs = build_lcg_tracked(len, seed);
    verify_list_invariants(xs, len as usize)
}
