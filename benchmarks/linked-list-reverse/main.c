/*
 * PreRacket Arena — Workload 1: In-place singly linked-list reversal (C).
 *
 * Target: wasm32-unknown-unknown (freestanding, -nostdlib)
 *   clang --target=wasm32 -O3 -nostdlib -Wl,--no-entry \
 *     -Wl,--export=fixture_len -Wl,--export=fixture_reverse_at \
 *     -Wl,--export=lcg_reverse_at -Wl,--export=fixture_checksum \
 *     -Wl,--export=lcg_checksum -Wl,--export=smoke_verify \
 *     -Wl,--export=bench_kernel -Wl,--export=bench_build_destroy \
 *     -Wl,--export=bench_e2e -Wl,--export=verify_invariants \
 *     -Wl,--export=verify_lcg_invariants \
 *     -o linked-list-reverse-c.wasm main.c
 *
 * Native semantic/invariant sanity test ONLY (never mixed into Wasm rankings):
 *   gcc -O2 -Wall -Wextra -Werror -DPR_ARENA_NATIVE_TEST -o /tmp/llr_c main.c
 *
 * Negative control build flags (must be rejected by verifier/harness):
 *   -DPR_ARENA_NEG_ALLOC_IN_REV  (allocates+frees an extra node inside rev_in_place)
 *   -DPR_ARENA_NEG_COPY_NODE     (copies nodes into fresh allocations inside rev_in_place)
 *   -DPR_ARENA_NEG_NOOP_BENCH    (bench_build_destroy and bench_e2e return 0)
 *
 * Node layout & allocator:
 *   struct Node { int32_t head; struct Node *tail; };
 *   - wasm32: 8 bytes per data node; NULL sentinel (0 bytes, 0 sentinel alloc/free).
 *   - Single unified allocator (`alloc_node` / `free_node`) shared by build,
 *     destroy, and any path reachable from `rev_in_place`. Tracking is enabled
 *     only inside `verify_*` exports (`g_track_allocs = 1`). Because this
 *     single-binary build shares the allocator, timed `bench_*` runs still
 *     execute the runtime `g_track_allocs` guard branch in `alloc_node`/`free_node`
 *     (whereas `rev_in_place` itself never calls the allocator).
 */

#include <stdint.h>
#include <stddef.h>

#if defined(__wasm__)
#define WASM_EXPORT __attribute__((visibility("default")))
#else
#define WASM_EXPORT
#endif

typedef struct Node {
    int32_t head;
    struct Node *tail;
} Node;

/* Fixed-size node pool matching the 64 KiB linear-memory envelope.
 * 4096 nodes * sizeof(Node) = 32 KiB on wasm32 (64 KiB on 64-bit native). */
#define POOL_CAPACITY 4096

static Node g_pool[POOL_CAPACITY];
static uint32_t g_bump = 0;
static Node *g_free_head = NULL;

/* Unified allocator/free observation state — active ONLY during verify_*. */
static int32_t g_track_allocs = 0;
static uint32_t g_data_allocs = 0;
static uint32_t g_data_frees = 0;

static inline Node *alloc_node(void) {
    if (g_track_allocs) {
        g_data_allocs += 1;
    }
    if (g_free_head != NULL) {
        Node *n = g_free_head;
        g_free_head = n->tail;
        return n;
    }
    if (g_bump >= POOL_CAPACITY) {
        __builtin_trap();
    }
    return &g_pool[g_bump++];
}

static inline void free_node(Node *n) {
    if (g_track_allocs) {
        g_data_frees += 1;
    }
    n->tail = g_free_head;
    g_free_head = n;
}

static inline Node *mk_cons(int32_t h, Node *t) {
    Node *n = alloc_node();
    n->head = h;
    n->tail = t;
    return n;
}

static inline uint32_t mix_step(uint32_t acc, uint32_t v) {
    return acc * 31u + v + 1u;
}

/* Core in-place reversal kernel shared by BOTH timed exports and verify_* exports:
 * O(n) time, O(1) Wasm call stack, 0 allocations, 0 frees. */
static Node *rev_in_place(Node *xs) {
#if defined(PR_ARENA_NEG_ALLOC_IN_REV)
    Node *extra = alloc_node();
    extra->head = 0;
    extra->tail = NULL;
    free_node(extra);
#endif
    Node *acc = NULL;
    while (xs != NULL) {
        Node *next = xs->tail;
#if defined(PR_ARENA_NEG_COPY_NODE)
        Node *fresh = mk_cons(xs->head, acc);
        free_node(xs);
        acc = fresh;
#else
        xs->tail = acc;
        acc = xs;
#endif
        xs = next;
    }
    return acc;
}

static Node *build_lcg(int32_t len, int32_t seed) {
    Node *acc = NULL;
    uint32_t state = (uint32_t)seed;
    for (int32_t i = 0; i < len; ++i) {
        state = state * 1664525u + 1013904223u;
        int32_t val = (int32_t)((state >> 16) & 31u);
        acc = mk_cons(val, acc);
    }
    return acc;
}

static Node *build_fixture(int32_t fixture_id) {
    switch (fixture_id) {
        case 0:
            return NULL;
        case 1:
            return mk_cons(42, NULL);
        case 2:
            return mk_cons(7, mk_cons(7, mk_cons(3,
                   mk_cons(7, mk_cons(3, mk_cons(7, NULL))))));
        case 3:
            return mk_cons(10, mk_cons(20, mk_cons(30,
                   mk_cons(40, mk_cons(50, NULL)))));
        case 4:
            return mk_cons(-1, mk_cons(0, mk_cons(2147483647,
                   mk_cons((int32_t)0x80000000u, mk_cons(7, NULL)))));
        case 5:
            return build_lcg(64, 12345);
        default:
            return NULL;
    }
}

static int32_t drain_checksum(Node *xs) {
    uint32_t acc = 0;
    while (xs != NULL) {
        Node *next = xs->tail;
        acc = mix_step(acc, (uint32_t)xs->head);
        free_node(xs);
        xs = next;
    }
    return (int32_t)acc;
}

static int32_t drain_at(Node *xs, int32_t idx) {
    int32_t found = 0;
    int32_t res = -1;
    int32_t cur = 0;
    while (xs != NULL) {
        Node *next = xs->tail;
        if (cur == idx) {
            found = 1;
            res = xs->head;
        }
        free_node(xs);
        xs = next;
        cur += 1;
    }
    return found ? res : -1;
}

/* --- Shared Wasm32 Scalar Exports --- */

WASM_EXPORT int32_t fixture_len(int32_t fixture_id) {
    switch (fixture_id) {
        case 0: return 0;
        case 1: return 1;
        case 2: return 6;
        case 3: return 5;
        case 4: return 5;
        case 5: return 64;
        default: return -1;
    }
}

WASM_EXPORT int32_t fixture_reverse_at(int32_t fixture_id, int32_t idx) {
    return drain_at(rev_in_place(build_fixture(fixture_id)), idx);
}

WASM_EXPORT int32_t lcg_reverse_at(int32_t len, int32_t seed, int32_t idx) {
    return drain_at(rev_in_place(build_lcg(len, seed)), idx);
}

WASM_EXPORT int32_t fixture_checksum(int32_t fixture_id) {
    return drain_checksum(rev_in_place(build_fixture(fixture_id)));
}

WASM_EXPORT int32_t lcg_checksum(int32_t len, int32_t seed) {
    return drain_checksum(rev_in_place(build_lcg(len, seed)));
}

WASM_EXPORT int32_t smoke_verify(void) {
    uint32_t acc = 0;
    for (int32_t id = 0; id <= 5; ++id) {
        acc = mix_step(acc, (uint32_t)fixture_checksum(id));
    }
    return (int32_t)acc;
}

WASM_EXPORT int32_t bench_kernel(int32_t len, int32_t seed, int32_t reps) {
    Node *xs = build_lcg(len, seed);
    for (int32_t r = 0; r < reps; ++r) {
        xs = rev_in_place(xs);
    }
    return drain_checksum(xs);
}

WASM_EXPORT int32_t bench_build_destroy(int32_t len, int32_t seed, int32_t iters) {
#if defined(PR_ARENA_NEG_NOOP_BENCH)
    (void)len; (void)seed; (void)iters;
    return 0;
#else
    uint32_t acc = 0;
    for (int32_t i = 0; i < iters; ++i) {
        acc = mix_step(acc, (uint32_t)drain_checksum(build_lcg(len, seed)));
    }
    return (int32_t)acc;
#endif
}

WASM_EXPORT int32_t bench_e2e(int32_t len, int32_t seed, int32_t iters) {
#if defined(PR_ARENA_NEG_NOOP_BENCH)
    (void)len; (void)seed; (void)iters;
    return 0;
#else
    uint32_t acc = 0;
    for (int32_t i = 0; i < iters; ++i) {
        acc = mix_step(acc, (uint32_t)drain_checksum(rev_in_place(build_lcg(len, seed))));
    }
    return (int32_t)acc;
#endif
}

/* --- Isolated Invariant Verification (observes the EXACT same rev_in_place & allocator) --- */

static uintptr_t g_before_addrs[POOL_CAPACITY];
static int32_t g_before_vals[POOL_CAPACITY];

/* Returns 0 if all invariants hold; otherwise bitmask:
 *   bit 0 (1): allocation occurred during reversal
 *   bit 1 (2): free occurred during reversal
 *   bit 2 (4): length mismatch after reversal
 *   bit 3 (8): physical node pointer identity mismatch
 *   bit 4 (16): node value order mismatch
 *   bit 5 (32): leak or free/alloc mismatch after disposal
 */
static int32_t verify_list_invariants(Node *xs, int32_t expected_len) {
    int32_t errs = 0;
    int32_t n = 0;
    for (Node *p = xs; p != NULL; p = p->tail) {
        if (n < POOL_CAPACITY) {
            g_before_addrs[n] = (uintptr_t)p;
            g_before_vals[n] = p->head;
        }
        n += 1;
    }
    if (n != expected_len) errs |= 4;

    uint32_t allocs_before = g_data_allocs;
    uint32_t frees_before = g_data_frees;

    Node *rev = rev_in_place(xs);

    if (g_data_allocs != allocs_before) errs |= 1;
    if (g_data_frees != frees_before) errs |= 2;

    int32_t m = 0;
    for (Node *p = rev; p != NULL; p = p->tail) {
        if (m < n) {
            int32_t orig_idx = n - 1 - m;
            if ((uintptr_t)p != g_before_addrs[orig_idx]) errs |= 8;
            if (p->head != g_before_vals[orig_idx]) errs |= 16;
        }
        m += 1;
    }
    if (m != n) errs |= 4;

    while (rev != NULL) {
        Node *next = rev->tail;
        free_node(rev);
        rev = next;
    }

    if (g_data_allocs != g_data_frees || g_data_allocs != (uint32_t)expected_len) {
        errs |= 32;
    }
    return errs;
}

WASM_EXPORT int32_t verify_invariants(int32_t fixture_id) {
    int32_t len = fixture_len(fixture_id);
    if (len < 0) return -1;
    g_data_allocs = 0;
    g_data_frees = 0;
    g_track_allocs = 1;
    Node *xs = build_fixture(fixture_id);
    int32_t errs = verify_list_invariants(xs, len);
    g_track_allocs = 0;
    return errs;
}

WASM_EXPORT int32_t verify_lcg_invariants(int32_t len, int32_t seed) {
    if (len < 0 || len > POOL_CAPACITY) return -1;
    g_data_allocs = 0;
    g_data_frees = 0;
    g_track_allocs = 1;
    Node *xs = build_lcg(len, seed);
    int32_t errs = verify_list_invariants(xs, len);
    g_track_allocs = 0;
    return errs;
}

#if defined(PR_ARENA_NATIVE_TEST)
#include <stdio.h>
#include <stdlib.h>

int main(void) {
    printf("smoke_verify=%d\n", smoke_verify());
    for (int32_t id = 0; id <= 5; ++id) {
        int32_t len = fixture_len(id);
        int32_t inv = verify_invariants(id);
        int32_t cs = fixture_checksum(id);
        printf("fixture %d: len=%d checksum=%d invariants=%d seq=[", id, len, cs, inv);
        for (int32_t i = 0; i < len; ++i) {
            if (i > 0) printf(",");
            printf("%d", fixture_reverse_at(id, i));
        }
        printf("]\n");
        if (inv != 0) {
            fprintf(stderr, "FAIL: fixture %d invariants=%d\n", id, inv);
            return 1;
        }
    }
    int32_t sizes[] = {0, 1, 16, 64, 512, 2048};
    for (size_t s = 0; s < sizeof(sizes) / sizeof(sizes[0]); ++s) {
        int32_t n = sizes[s];
        int32_t seed = (n == 16) ? 42 : 12345;
        int32_t inv = verify_lcg_invariants(n, seed);
        int32_t cs = lcg_checksum(n, seed);
        printf("lcg len=%d seed=%d checksum=%d invariants=%d\n", n, seed, cs, inv);
        if (inv != 0) {
            fprintf(stderr, "FAIL: lcg len=%d invariants=%d\n", n, inv);
            return 1;
        }
    }
    return 0;
}
#endif
