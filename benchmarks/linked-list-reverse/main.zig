// PreRacket Arena — Workload 1: In-place singly linked-list reversal (Zig).
//
// Target: wasm32-freestanding
//   zig build-exe main.zig -target wasm32-freestanding -O ReleaseFast \
//     -fno-entry -rdynamic -fstrip -femit-bin=linked-list-reverse-zig.wasm
//
// Node layout & allocator:
//   const Node = struct { head: i32, tail: ?*Node };
//   - wasm32: 8 bytes per data node; `null` sentinel (0 bytes, 0 sentinel alloc/free).
//   - Single unified allocator (`allocNode` / `freeNode`) shared by build, destroy,
//     and any path reachable from `revInPlace`. Tracking is active ONLY during
//     `verify_*` exports (`g_track_allocs = true`). Because this single-binary
//     build shares the allocator, timed `bench_*` runs still execute the runtime
//     `g_track_allocs` guard branch in `allocNode`/`freeNode` (whereas
//     `revInPlace` itself never calls the allocator).

const POOL_CAPACITY: usize = 4096;

const Node = struct {
    head: i32,
    tail: ?*Node,
};

var g_pool: [POOL_CAPACITY]Node = undefined;
var g_bump: usize = 0;
var g_free_head: ?*Node = null;

// Unified allocator/free observation state — active ONLY during verify_*.
var g_track_allocs: bool = false;
var g_data_allocs: u32 = 0;
var g_data_frees: u32 = 0;

inline fn allocNode() *Node {
    if (g_track_allocs) {
        g_data_allocs += 1;
    }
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

inline fn freeNode(n: *Node) void {
    if (g_track_allocs) {
        g_data_frees += 1;
    }
    n.tail = g_free_head;
    g_free_head = n;
}

inline fn mkCons(h: i32, t: ?*Node) *Node {
    const n = allocNode();
    n.* = .{ .head = h, .tail = t };
    return n;
}

inline fn mixStep(acc: u32, v: u32) u32 {
    return acc *% 31 +% v +% 1;
}

// Core in-place reversal kernel shared by BOTH timed exports and verify_* exports:
// O(n) time, O(1) Wasm call stack, 0 allocations, 0 frees.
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

fn buildLcg(len: i32, seed: i32) ?*Node {
    var acc: ?*Node = null;
    var state: u32 = @bitCast(seed);
    var i: i32 = 0;
    while (i < len) : (i += 1) {
        state = state *% 1664525 +% 1013904223;
        const val: i32 = @intCast((state >> 16) & 31);
        acc = mkCons(val, acc);
    }
    return acc;
}

fn buildFixture(fixture_id: i32) ?*Node {
    return switch (fixture_id) {
        0 => null,
        1 => mkCons(42, null),
        2 => mkCons(7, mkCons(7, mkCons(3, mkCons(7, mkCons(3, mkCons(7, null)))))),
        3 => mkCons(10, mkCons(20, mkCons(30, mkCons(40, mkCons(50, null))))),
        4 => mkCons(-1, mkCons(0, mkCons(2147483647, mkCons(-2147483648, mkCons(7, null))))),
        5 => buildLcg(64, 12345),
        else => null,
    };
}

fn drainChecksum(xs_in: ?*Node) i32 {
    var xs = xs_in;
    var acc: u32 = 0;
    while (xs) |node| {
        const next = node.tail;
        const h: u32 = @bitCast(node.head);
        acc = mixStep(acc, h);
        freeNode(node);
        xs = next;
    }
    return @bitCast(acc);
}

fn drainAt(xs_in: ?*Node, idx: i32) i32 {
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
        freeNode(node);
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
    return drainAt(revInPlace(buildFixture(fixture_id)), idx);
}

export fn lcg_reverse_at(len: i32, seed: i32, idx: i32) i32 {
    return drainAt(revInPlace(buildLcg(len, seed)), idx);
}

export fn fixture_checksum(fixture_id: i32) i32 {
    return drainChecksum(revInPlace(buildFixture(fixture_id)));
}

export fn lcg_checksum(len: i32, seed: i32) i32 {
    return drainChecksum(revInPlace(buildLcg(len, seed)));
}

export fn smoke_verify() i32 {
    var acc: u32 = 0;
    var id: i32 = 0;
    while (id <= 5) : (id += 1) {
        const cs: u32 = @bitCast(fixture_checksum(id));
        acc = mixStep(acc, cs);
    }
    return @bitCast(acc);
}

export fn bench_kernel(len: i32, seed: i32, reps: i32) i32 {
    var xs = buildLcg(len, seed);
    var r: i32 = 0;
    while (r < reps) : (r += 1) {
        xs = revInPlace(xs);
    }
    return drainChecksum(xs);
}

export fn bench_build_destroy(len: i32, seed: i32, iters: i32) i32 {
    var acc: u32 = 0;
    var i: i32 = 0;
    while (i < iters) : (i += 1) {
        const cs: u32 = @bitCast(drainChecksum(buildLcg(len, seed)));
        acc = mixStep(acc, cs);
    }
    return @bitCast(acc);
}

export fn bench_e2e(len: i32, seed: i32, iters: i32) i32 {
    var acc: u32 = 0;
    var i: i32 = 0;
    while (i < iters) : (i += 1) {
        const cs: u32 = @bitCast(drainChecksum(revInPlace(buildLcg(len, seed))));
        acc = mixStep(acc, cs);
    }
    return @bitCast(acc);
}

// --- Isolated Invariant Verification (observes the EXACT same revInPlace & allocator) ---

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
        freeNode(node);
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
    g_track_allocs = true;
    const xs = buildFixture(fixture_id);
    const errs = verifyListInvariants(xs, len);
    g_track_allocs = false;
    return errs;
}

export fn verify_lcg_invariants(len: i32, seed: i32) i32 {
    if (len < 0 or len > @as(i32, @intCast(POOL_CAPACITY))) return -1;
    g_data_allocs = 0;
    g_data_frees = 0;
    g_track_allocs = true;
    const xs = buildLcg(len, seed);
    const errs = verifyListInvariants(xs, len);
    g_track_allocs = false;
    return errs;
}
