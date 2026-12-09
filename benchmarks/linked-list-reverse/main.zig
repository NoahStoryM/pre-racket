// PreRacket Arena — Workload 1: In-place singly linked-list reversal (Zig).
//
// Target: wasm32-freestanding
//   zig build-exe main.zig -target wasm32-freestanding -O ReleaseFast \
//     -fno-entry -rdynamic -femit-bin=linked-list-reverse-zig.wasm
//
// Node layout:
//   const Node = struct { head: i32, tail: ?*Node };
//   - wasm32: 8 bytes per data node; `null` sentinel (0 bytes, 0 sentinel alloc/free).
//   - Allocator: size-class free-list + bump pool over a fixed 64 KiB envelope
//     (4096 nodes = 32 KiB on wasm32), zero libc / WASI dependencies.

const POOL_CAPACITY: usize = 4096;

const Node = struct {
    head: i32,
    tail: ?*Node,
};

var g_pool: [POOL_CAPACITY]Node = undefined;
var g_bump: usize = 0;
var g_free_head: ?*Node = null;

// Instrumentation counters — used ONLY by verify_* exports, never by bench_*.
var g_data_allocs: u32 = 0;
var g_data_frees: u32 = 0;

inline fn allocNodeFast() *Node {
    if (g_free_head) |n| {
        g_free_head = n.tail;
        return n;
    }
    if (g_bump >= POOL_CAPACITY) {
        @trap();
    }
    const n = &g_pool[g_bump];
    g_bump += 1;
    return n;
}

inline fn freeNodeFast(n: *Node) void {
    n.tail = g_free_head;
    g_free_head = n;
}

inline fn mkConsFast(h: i32, t: ?*Node) *Node {
    const n = allocNodeFast();
    n.* = .{ .head = h, .tail = t };
    return n;
}

// Core in-place reversal kernel: O(n) time, O(1) stack, 0 allocations, 0 frees.
fn revInPlace(xs_in: ?*Node) ?*Node {
    var xs = xs_in;
    var acc: ?*Node = null;
    while (xs) |node| {
        const next = node.tail;
        node.tail = acc;
        acc = node;
        xs = next;
    }
    return acc;
}

fn buildLcgFast(len: i32, seed: i32) ?*Node {
    var acc: ?*Node = null;
    var state: u32 = @bitCast(seed);
    var i: i32 = 0;
    while (i < len) : (i += 1) {
        state = state *% 1664525 +% 1013904223;
        const val: i32 = @intCast((state >> 16) & 31);
        acc = mkConsFast(val, acc);
    }
    return acc;
}

fn buildFixtureFast(fixture_id: i32) ?*Node {
    return switch (fixture_id) {
        0 => null,
        1 => mkConsFast(42, null),
        2 => mkConsFast(7, mkConsFast(7, mkConsFast(3, mkConsFast(7, mkConsFast(3, mkConsFast(7, null)))))),
        3 => mkConsFast(10, mkConsFast(20, mkConsFast(30, mkConsFast(40, mkConsFast(50, null))))),
        4 => mkConsFast(-1, mkConsFast(0, mkConsFast(2147483647, mkConsFast(-2147483648, mkConsFast(7, null))))),
        5 => buildLcgFast(64, 12345),
        else => null,
    };
}

fn drainChecksumFast(xs_in: ?*Node) i32 {
    var xs = xs_in;
    var acc: u32 = 0;
    while (xs) |node| {
        const next = node.tail;
        const h: u32 = @bitCast(node.head);
        acc = acc *% 31 +% h +% 1;
        freeNodeFast(node);
        xs = next;
    }
    return @bitCast(acc);
}

fn drainAtFast(xs_in: ?*Node, idx: i32) i32 {
    var xs = xs_in;
    var found = false;
    var res: i32 = -1;
    var cur: i32 = 0;
    while (xs) |node| {
        const next = node.tail;
        if (cur == idx) {
            found = true;
            res = node.head;
        }
        freeNodeFast(node);
        xs = next;
        cur += 1;
    }
    return if (found) res else -1;
}

// --- Shared Wasm32 Scalar Exports ---

export fn fixture_len(fixture_id: i32) i32 {
    return switch (fixture_id) {
        0 => 0,
        1 => 1,
        2 => 6,
        3 => 5,
        4 => 5,
        5 => 64,
        else => -1,
    };
}

export fn fixture_reverse_at(fixture_id: i32, idx: i32) i32 {
    return drainAtFast(revInPlace(buildFixtureFast(fixture_id)), idx);
}

export fn lcg_reverse_at(len: i32, seed: i32, idx: i32) i32 {
    return drainAtFast(revInPlace(buildLcgFast(len, seed)), idx);
}

export fn fixture_checksum(fixture_id: i32) i32 {
    return drainChecksumFast(revInPlace(buildFixtureFast(fixture_id)));
}

export fn lcg_checksum(len: i32, seed: i32) i32 {
    return drainChecksumFast(revInPlace(buildLcgFast(len, seed)));
}

export fn smoke_verify() i32 {
    var acc: u32 = 0;
    var id: i32 = 0;
    while (id <= 5) : (id += 1) {
        const cs: u32 = @bitCast(fixture_checksum(id));
        acc = acc *% 31 +% cs +% 1;
    }
    return @bitCast(acc);
}

export fn bench_kernel(len: i32, seed: i32, reps: i32) i32 {
    var xs = buildLcgFast(len, seed);
    var r: i32 = 0;
    while (r < reps) : (r += 1) {
        xs = revInPlace(xs);
    }
    return drainChecksumFast(xs);
}

export fn bench_build_destroy(len: i32, seed: i32, iters: i32) i32 {
    var acc: u32 = 0;
    var i: i32 = 0;
    while (i < iters) : (i += 1) {
        const cs: u32 = @bitCast(drainChecksumFast(buildLcgFast(len, seed)));
        acc ^= cs;
    }
    return @bitCast(acc);
}

export fn bench_e2e(len: i32, seed: i32, iters: i32) i32 {
    var acc: u32 = 0;
    var i: i32 = 0;
    while (i < iters) : (i += 1) {
        const cs: u32 = @bitCast(drainChecksumFast(revInPlace(buildLcgFast(len, seed))));
        acc ^= cs;
    }
    return @bitCast(acc);
}

// --- Isolated Invariant Verification (never called during timing) ---

fn allocNodeTracked() *Node {
    g_data_allocs += 1;
    return allocNodeFast();
}

fn freeNodeTracked(n: *Node) void {
    g_data_frees += 1;
    freeNodeFast(n);
}

fn mkConsTracked(h: i32, t: ?*Node) *Node {
    const n = allocNodeTracked();
    n.* = .{ .head = h, .tail = t };
    return n;
}

fn buildLcgTracked(len: i32, seed: i32) ?*Node {
    var acc: ?*Node = null;
    var state: u32 = @bitCast(seed);
    var i: i32 = 0;
    while (i < len) : (i += 1) {
        state = state *% 1664525 +% 1013904223;
        const val: i32 = @intCast((state >> 16) & 31);
        acc = mkConsTracked(val, acc);
    }
    return acc;
}

fn buildFixtureTracked(fixture_id: i32) ?*Node {
    return switch (fixture_id) {
        0 => null,
        1 => mkConsTracked(42, null),
        2 => mkConsTracked(7, mkConsTracked(7, mkConsTracked(3, mkConsTracked(7, mkConsTracked(3, mkConsTracked(7, null)))))),
        3 => mkConsTracked(10, mkConsTracked(20, mkConsTracked(30, mkConsTracked(40, mkConsTracked(50, null))))),
        4 => mkConsTracked(-1, mkConsTracked(0, mkConsTracked(2147483647, mkConsTracked(-2147483648, mkConsTracked(7, null))))),
        5 => buildLcgTracked(64, 12345),
        else => null,
    };
}

var g_before_addrs: [POOL_CAPACITY]usize = undefined;
var g_before_vals: [POOL_CAPACITY]i32 = undefined;

fn verifyListInvariants(xs: ?*Node, expected_len: i32) i32 {
    var errs: i32 = 0;
    var n: usize = 0;
    var cur = xs;
    while (cur) |node| {
        if (n < POOL_CAPACITY) {
            g_before_addrs[n] = @intFromPtr(node);
            g_before_vals[n] = node.head;
        }
        n += 1;
        cur = node.tail;
    }
    if (n != @as(usize, @intCast(expected_len))) errs |= 4;

    const allocs_before = g_data_allocs;
    const frees_before = g_data_frees;

    var rev = revInPlace(xs);

    if (g_data_allocs != allocs_before) errs |= 1;
    if (g_data_frees != frees_before) errs |= 2;

    var m: usize = 0;
    var p = rev;
    while (p) |node| {
        if (m < n) {
            const orig_idx = n - 1 - m;
            if (@intFromPtr(node) != g_before_addrs[orig_idx]) errs |= 8;
            if (node.head != g_before_vals[orig_idx]) errs |= 16;
        }
        m += 1;
        p = node.tail;
    }
    if (m != n) errs |= 4;

    while (rev) |node| {
        const next = node.tail;
        freeNodeTracked(node);
        rev = next;
    }

    if (g_data_allocs != g_data_frees or g_data_allocs != @as(u32, @intCast(expected_len))) {
        errs |= 32;
    }
    return errs;
}

export fn verify_invariants(fixture_id: i32) i32 {
    const len = fixture_len(fixture_id);
    if (len < 0) return -1;
    g_data_allocs = 0;
    g_data_frees = 0;
    const xs = buildFixtureTracked(fixture_id);
    return verifyListInvariants(xs, len);
}

export fn verify_lcg_invariants(len: i32, seed: i32) i32 {
    if (len < 0 or len > @as(i32, @intCast(POOL_CAPACITY))) return -1;
    g_data_allocs = 0;
    g_data_frees = 0;
    const xs = buildLcgTracked(len, seed);
    return verifyListInvariants(xs, len);
}
