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
 * Node layout:
 *   struct Node { int32_t head; struct Node *tail; };
 *   - wasm32: 8 bytes per data node; NULL sentinel (0 bytes, 0 sentinel alloc/free).
 *   - Allocator: size-class free-list + bump pool over a fixed 64 KiB static arena
 *     (matching PreRacket's 1-page 64 KiB linear-memory budget, with zero libc dep).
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

/* Instrumentation counters — used ONLY by verify_* exports, never by bench_*. */
static uint32_t g_data_allocs = 0;
static uint32_t g_data_frees = 0;

static inline Node *alloc_node_fast(void) {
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

static inline void free_node_fast(Node *n) {
    n->tail = g_free_head;
    g_free_head = n;
}

static inline Node *mk_cons_fast(int32_t h, Node *t) {
    Node *n = alloc_node_fast();
    n->head = h;
    n->tail = t;
    return n;
}

/* Core in-place reversal kernel: O(n) time, O(1) stack, 0 allocations, 0 frees. */
static Node *rev_in_place(Node *xs) {
    Node *acc = NULL;
    while (xs != NULL) {
        Node *next = xs->tail;
        xs->tail = acc;
        acc = xs;
        xs = next;
    }
    return acc;
}

static Node *build_lcg_fast(int32_t len, int32_t seed) {
    Node *acc = NULL;
    uint32_t state = (uint32_t)seed;
    for (int32_t i = 0; i < len; ++i) {
        state = state * 1664525u + 1013904223u;
        int32_t val = (int32_t)((state >> 16) & 31u);
        acc = mk_cons_fast(val, acc);
    }
    return acc;
}

static Node *build_fixture_fast(int32_t fixture_id) {
    switch (fixture_id) {
        case 0:
            return NULL;
        case 1:
            return mk_cons_fast(42, NULL);
        case 2:
            return mk_cons_fast(7, mk_cons_fast(7, mk_cons_fast(3,
                   mk_cons_fast(7, mk_cons_fast(3, mk_cons_fast(7, NULL))))));
        case 3:
            return mk_cons_fast(10, mk_cons_fast(20, mk_cons_fast(30,
                   mk_cons_fast(40, mk_cons_fast(50, NULL)))));
        case 4:
            return mk_cons_fast(-1, mk_cons_fast(0, mk_cons_fast(2147483647,
                   mk_cons_fast((int32_t)0x80000000u, mk_cons_fast(7, NULL)))));
        case 5:
            return build_lcg_fast(64, 12345);
        default:
            return NULL;
    }
}

static int32_t drain_checksum_fast(Node *xs) {
    uint32_t acc = 0;
    while (xs != NULL) {
        Node *next = xs->tail;
        acc = acc * 31u + (uint32_t)xs->head + 1u;
        free_node_fast(xs);
        xs = next;
    }
    return (int32_t)acc;
}

static int32_t drain_at_fast(Node *xs, int32_t idx) {
    int32_t found = 0;
    int32_t res = -1;
    int32_t cur = 0;
    while (xs != NULL) {
        Node *next = xs->tail;
        if (cur == idx) {
            found = 1;
            res = xs->head;
        }
        free_node_fast(xs);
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
    return drain_at_fast(rev_in_place(build_fixture_fast(fixture_id)), idx);
}

WASM_EXPORT int32_t lcg_reverse_at(int32_t len, int32_t seed, int32_t idx) {
    return drain_at_fast(rev_in_place(build_lcg_fast(len, seed)), idx);
}

WASM_EXPORT int32_t fixture_checksum(int32_t fixture_id) {
    return drain_checksum_fast(rev_in_place(build_fixture_fast(fixture_id)));
}

WASM_EXPORT int32_t lcg_checksum(int32_t len, int32_t seed) {
    return drain_checksum_fast(rev_in_place(build_lcg_fast(len, seed)));
}

WASM_EXPORT int32_t smoke_verify(void) {
    uint32_t acc = 0;
    for (int32_t id = 0; id <= 5; ++id) {
        uint32_t cs = (uint32_t)fixture_checksum(id);
        acc = acc * 31u + cs + 1u;
    }
    return (int32_t)acc;
}

WASM_EXPORT int32_t bench_kernel(int32_t len, int32_t seed, int32_t reps) {
    Node *xs = build_lcg_fast(len, seed);
    for (int32_t r = 0; r < reps; ++r) {
        xs = rev_in_place(xs);
    }
    return drain_checksum_fast(xs);
}

WASM_EXPORT int32_t bench_build_destroy(int32_t len, int32_t seed, int32_t iters) {
    uint32_t acc = 0;
    for (int32_t i = 0; i < iters; ++i) {
        acc ^= (uint32_t)drain_checksum_fast(build_lcg_fast(len, seed));
    }
    return (int32_t)acc;
}

WASM_EXPORT int32_t bench_e2e(int32_t len, int32_t seed, int32_t iters) {
    uint32_t acc = 0;
    for (int32_t i = 0; i < iters; ++i) {
        acc ^= (uint32_t)drain_checksum_fast(rev_in_place(build_lcg_fast(len, seed)));
    }
    return (int32_t)acc;
}

/* --- Isolated Invariant Verification (never called during timing) --- */

static Node *alloc_node_tracked(void) {
    g_data_allocs += 1;
    return alloc_node_fast();
}

static void free_node_tracked(Node *n) {
    g_data_frees += 1;
    free_node_fast(n);
}

static Node *mk_cons_tracked(int32_t h, Node *t) {
    Node *n = alloc_node_tracked();
    n->head = h;
    n->tail = t;
    return n;
}

static Node *build_lcg_tracked(int32_t len, int32_t seed) {
    Node *acc = NULL;
    uint32_t state = (uint32_t)seed;
    for (int32_t i = 0; i < len; ++i) {
        state = state * 1664525u + 1013904223u;
        int32_t val = (int32_t)((state >> 16) & 31u);
        acc = mk_cons_tracked(val, acc);
    }
    return acc;
}

static Node *build_fixture_tracked(int32_t fixture_id) {
    switch (fixture_id) {
        case 0: return NULL;
        case 1: return mk_cons_tracked(42, NULL);
        case 2:
            return mk_cons_tracked(7, mk_cons_tracked(7, mk_cons_tracked(3,
                   mk_cons_tracked(7, mk_cons_tracked(3, mk_cons_tracked(7, NULL))))));
        case 3:
            return mk_cons_tracked(10, mk_cons_tracked(20, mk_cons_tracked(30,
                   mk_cons_tracked(40, mk_cons_tracked(50, NULL)))));
        case 4:
            return mk_cons_tracked(-1, mk_cons_tracked(0, mk_cons_tracked(2147483647,
                   mk_cons_tracked((int32_t)0x80000000u, mk_cons_tracked(7, NULL)))));
        case 5: return build_lcg_tracked(64, 12345);
        default: return NULL;
    }
}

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
        free_node_tracked(rev);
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
    Node *xs = build_fixture_tracked(fixture_id);
    return verify_list_invariants(xs, len);
}

WASM_EXPORT int32_t verify_lcg_invariants(int32_t len, int32_t seed) {
    if (len < 0 || len > POOL_CAPACITY) return -1;
    g_data_allocs = 0;
    g_data_frees = 0;
    Node *xs = build_lcg_tracked(len, seed);
    return verify_list_invariants(xs, len);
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
