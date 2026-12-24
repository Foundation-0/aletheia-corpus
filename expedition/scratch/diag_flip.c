#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_RANK 72
#define MAX_EDGES 4096

typedef struct {
    int m, n, p, rank;
    uint16_t u[MAX_RANK], v[MAX_RANK], w[MAX_RANK];
} Scheme16;

typedef struct { uint8_t i, j, mode; } Edge;

typedef struct {
    Scheme16 s;
    Edge edges[MAX_EDGES];
    int ne;
} FastState;

static uint64_t rng_state = 0x243f6a8885a308d3ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}
static inline int pop16(uint16_t x) { return __builtin_popcount((unsigned int)x); }

static int verify_scheme(const Scheme16 *s) {
    for (int a = 0; a < s->m; a++)
        for (int b = 0; b < s->n; b++) {
            uint16_t bit1 = (uint16_t)(1u << (a * s->n + b));
            for (int c = 0; c < s->n; c++)
                for (int d = 0; d < s->p; d++) {
                    uint16_t bit2 = (uint16_t)(1u << (c * s->p + d));
                    uint16_t acc = 0;
                    for (int r = 0; r < s->rank; r++)
                        if ((s->u[r] & bit1) && (s->v[r] & bit2)) acc ^= s->w[r];
                    uint16_t expected = (b == c) ? (uint16_t)(1u << (a * s->p + d)) : 0u;
                    if (acc != expected) return 0;
                }
        }
    return 1;
}

static void init_standard(Scheme16 *s, int m, int n, int p) {
    s->m = m; s->n = n; s->p = p; s->rank = 0;
    for (int i = 0; i < m; i++)
        for (int j = 0; j < n; j++)
            for (int k = 0; k < p; k++) {
                s->u[s->rank] = (uint16_t)(1u << (i * n + j));
                s->v[s->rank] = (uint16_t)(1u << (j * p + k));
                s->w[s->rank] = (uint16_t)(1u << (i * p + k));
                s->rank++;
            }
}

static inline void delete_term(Scheme16 *s, int idx) {
    s->rank--;
    s->u[idx] = s->u[s->rank]; s->v[idx] = s->v[s->rank]; s->w[idx] = s->w[s->rank];
}

static int reduce_scheme(Scheme16 *s) {
    int reduced = 0, changed = 1;
    while (changed) {
        changed = 0;
        for (int i = 0; i < s->rank; ) {
            if (!s->u[i] || !s->v[i] || !s->w[i]) { delete_term(s, i); changed = 1; reduced = 1; }
            else i++;
        }
        for (int i = 0; i < s->rank && !changed; i++) {
            uint16_t ui = s->u[i], vi = s->v[i], wi = s->w[i];
            for (int j = i + 1; j < s->rank; j++) {
                if (ui == s->u[j] && vi == s->v[j]) { s->w[i] ^= s->w[j]; delete_term(s, j); changed = 1; reduced = 1; break; }
                if (ui == s->u[j] && wi == s->w[j]) { s->v[i] ^= s->v[j]; delete_term(s, j); changed = 1; reduced = 1; break; }
                if (vi == s->v[j] && wi == s->w[j]) { s->u[i] ^= s->u[j]; delete_term(s, j); changed = 1; reduced = 1; break; }
            }
        }
    }
    return reduced;
}

static void rebuild_edges(FastState *fs) {
    const Scheme16 *s = &fs->s;
    int R = s->rank, ne = 0;
    for (int i = 0; i < R; i++) {
        uint16_t ui = s->u[i], vi = s->v[i], wi = s->w[i];
        for (int j = i + 1; j < R; j++) {
            if (ui == s->u[j] && ne < MAX_EDGES) fs->edges[ne++] = (Edge){(uint8_t)i, (uint8_t)j, 0};
            if (vi == s->v[j] && ne < MAX_EDGES) fs->edges[ne++] = (Edge){(uint8_t)i, (uint8_t)j, 1};
            if (wi == s->w[j] && ne < MAX_EDGES) fs->edges[ne++] = (Edge){(uint8_t)i, (uint8_t)j, 2};
        }
    }
    fs->ne = ne;
}

static inline int step_flip(FastState *fs, int max_pop) {
    if (fs->ne == 0) return 0;
    Scheme16 *s = &fs->s;
    Edge e = fs->edges[0];
    int dir = 0, i = 0, j = 0;
    if (max_pop < 16) {
        int ok = 0;
        for (int a = 0; a < 8; a++) {
            uint64_t r = xorshift64();
            e = fs->edges[r % (uint64_t)fs->ne];
            dir = (int)((r >> 32) & 1ULL);
            i = e.i; j = e.j;
            uint16_t nv1, nv2;
            if (e.mode == 0)      { nv1 = dir ? (s->v[j]^s->v[i]) : (s->v[i]^s->v[j]); nv2 = dir ? (s->w[i]^s->w[j]) : (s->w[j]^s->w[i]); }
            else if (e.mode == 1) { nv1 = dir ? (s->u[j]^s->u[i]) : (s->u[i]^s->u[j]); nv2 = dir ? (s->w[i]^s->w[j]) : (s->w[j]^s->w[i]); }
            else                  { nv1 = dir ? (s->u[j]^s->u[i]) : (s->u[i]^s->u[j]); nv2 = dir ? (s->v[i]^s->v[j]) : (s->v[j]^s->v[i]); }
            if (pop16(nv1) <= max_pop && pop16(nv2) <= max_pop) { ok = 1; break; }
        }
        if (!ok) return 1;
    } else {
        uint64_t r = xorshift64();
        e = fs->edges[r % (uint64_t)fs->ne];
        dir = (int)((r >> 32) & 1ULL);
        i = e.i; j = e.j;
    }

    int ch1_idx, ch1_mode, ch2_idx, ch2_mode;
    if (e.mode == 0) {
        if (dir == 0) { s->v[i] ^= s->v[j]; s->w[j] ^= s->w[i]; ch1_idx = i; ch1_mode = 1; ch2_idx = j; ch2_mode = 2; }
        else          { s->v[j] ^= s->v[i]; s->w[i] ^= s->w[j]; ch1_idx = j; ch1_mode = 1; ch2_idx = i; ch2_mode = 2; }
    } else if (e.mode == 1) {
        if (dir == 0) { s->u[i] ^= s->u[j]; s->w[j] ^= s->w[i]; ch1_idx = i; ch1_mode = 0; ch2_idx = j; ch2_mode = 2; }
        else          { s->u[j] ^= s->u[i]; s->w[i] ^= s->w[j]; ch1_idx = j; ch1_mode = 0; ch2_idx = i; ch2_mode = 2; }
    } else {
        if (dir == 0) { s->u[i] ^= s->u[j]; s->v[j] ^= s->v[i]; ch1_idx = i; ch1_mode = 0; ch2_idx = j; ch2_mode = 1; }
        else          { s->u[j] ^= s->u[i]; s->v[i] ^= s->v[j]; ch1_idx = j; ch1_mode = 0; ch2_idx = i; ch2_mode = 1; }
    }

    if (!s->u[ch1_idx] || !s->v[ch1_idx] || !s->w[ch1_idx] ||
        !s->u[ch2_idx] || !s->v[ch2_idx] || !s->w[ch2_idx]) {
        reduce_scheme(s); rebuild_edges(fs); return 2;
    }

    int ne = fs->ne, out = 0;
    Edge *edges = fs->edges;
    for (int k = 0; k < ne; k++) {
        Edge ek = edges[k];
        if ((ek.mode == ch1_mode && (ek.i == ch1_idx || ek.j == ch1_idx)) ||
            (ek.mode == ch2_mode && (ek.i == ch2_idx || ek.j == ch2_idx))) continue;
        edges[out++] = ek;
    }
    int R = s->rank, hit_red = 0;
    uint16_t *arr1 = (ch1_mode == 0) ? s->u : ((ch1_mode == 1) ? s->v : s->w);
    uint16_t val1 = arr1[ch1_idx];
    for (int k = 0; k < R; k++) {
        if (k == ch1_idx) continue;
        if (arr1[k] == val1) {
            if ((s->u[k]==s->u[ch1_idx]) + (s->v[k]==s->v[ch1_idx]) + (s->w[k]==s->w[ch1_idx]) >= 2) { hit_red = 1; break; }
            if (out < MAX_EDGES) edges[out++] = (Edge){(uint8_t)(k<ch1_idx?k:ch1_idx), (uint8_t)(k<ch1_idx?ch1_idx:k), (uint8_t)ch1_mode};
        }
    }
    if (!hit_red) {
        uint16_t *arr2 = (ch2_mode == 0) ? s->u : ((ch2_mode == 1) ? s->v : s->w);
        uint16_t val2 = arr2[ch2_idx];
        for (int k = 0; k < R; k++) {
            if (k == ch2_idx) continue;
            if (arr2[k] == val2) {
                if ((s->u[k]==s->u[ch2_idx]) + (s->v[k]==s->v[ch2_idx]) + (s->w[k]==s->w[ch2_idx]) >= 2) { hit_red = 1; break; }
                if (out < MAX_EDGES) edges[out++] = (Edge){(uint8_t)(k<ch2_idx?k:ch2_idx), (uint8_t)(k<ch2_idx?ch2_idx:k), (uint8_t)ch2_mode};
            }
        }
    }
    if (hit_red) { reduce_scheme(s); rebuild_edges(fs); return 2; }
    fs->ne = out;
    return 1;
}

int main(void) {
    /* Quick diagnostic: 20 independent continuous walks of 500k steps each! */
    int caps[3] = { 16, 4, 5 };
    for (int ci = 0; ci < 3; ci++) {
        int cap = caps[ci];
        int global_best = 64;
        struct timespec t0, t1;
        clock_gettime(CLOCK_MONOTONIC, &t0);
        for (int w = 0; w < 20; w++) {
            FastState fs;
            init_standard(&fs.s, 4, 4, 4);
            rebuild_edges(&fs);
            for (int st = 0; st < 500000; st++) {
                int rc = step_flip(&fs, cap);
                if (rc == 0) break;
                if (fs.s.rank < global_best) global_best = fs.s.rank;
            }
        }
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
        printf("cap=%2d | 20x500k continuous walks -> best_rank=%d (time=%.2fs)\n", cap, global_best, el);
        fflush(stdout);
    }
    return 0;
}
