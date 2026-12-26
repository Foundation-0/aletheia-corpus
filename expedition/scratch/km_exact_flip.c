#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_RANK 64
#define MAX_EDGES 4096
#define POOL_CAP 2048

typedef struct {
    int m, n, p, rank;
    uint16_t f[3][MAX_RANK]; /* f[0]=u, f[1]=v, f[2]=w */
} Scheme16;

typedef struct { uint8_t i, j, mode; } Edge;

typedef struct {
    Scheme16 s;
    Edge edges[MAX_EDGES];
    uint64_t adj[3][MAX_RANK]; /* bitmask of k != i with f[mode][k] == f[mode][i] */
    int ne;
} FastState;

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

static uint64_t scheme_hash(const Scheme16 *s) {
    uint64_t h = 0;
    for (int i = 0; i < s->rank; i++) {
        uint64_t t = ((uint64_t)s->f[0][i] << 32) | ((uint64_t)s->f[1][i] << 16) | (uint64_t)s->f[2][i];
        t ^= t >> 33; t *= 0xff51afd7ed558ccdULL; t ^= t >> 33;
        h ^= t;
    }
    return h;
}

static int verify_scheme(const Scheme16 *s) {
    for (int a = 0; a < s->m; a++)
        for (int b = 0; b < s->n; b++) {
            uint16_t bit1 = (uint16_t)(1u << (a * s->n + b));
            for (int c = 0; c < s->n; c++)
                for (int d = 0; d < s->p; d++) {
                    uint16_t bit2 = (uint16_t)(1u << (c * s->p + d));
                    uint16_t acc = 0;
                    for (int r = 0; r < s->rank; r++)
                        if ((s->f[0][r] & bit1) && (s->f[1][r] & bit2)) acc ^= s->f[2][r];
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
                s->f[0][s->rank] = (uint16_t)(1u << (i * n + j));
                s->f[1][s->rank] = (uint16_t)(1u << (j * p + k));
                s->f[2][s->rank] = (uint16_t)(1u << (i * p + k));
                s->rank++;
            }
}

static inline void delete_term(Scheme16 *s, int idx) {
    s->rank--;
    s->f[0][idx] = s->f[0][s->rank];
    s->f[1][idx] = s->f[1][s->rank];
    s->f[2][idx] = s->f[2][s->rank];
}

static int reduce_scheme(Scheme16 *s) {
    int reduced = 0, changed = 1;
    while (changed) {
        changed = 0;
        for (int i = 0; i < s->rank; ) {
            if (!s->f[0][i] || !s->f[1][i] || !s->f[2][i]) {
                delete_term(s, i); changed = 1; reduced = 1;
            } else i++;
        }
        for (int i = 0; i < s->rank && !changed; i++) {
            uint16_t u = s->f[0][i], v = s->f[1][i], w = s->f[2][i];
            for (int j = i + 1; j < s->rank; j++) {
                if (u == s->f[0][j] && v == s->f[1][j]) { s->f[2][i] ^= s->f[2][j]; delete_term(s, j); changed = 1; reduced = 1; break; }
                if (u == s->f[0][j] && w == s->f[2][j]) { s->f[1][i] ^= s->f[1][j]; delete_term(s, j); changed = 1; reduced = 1; break; }
                if (v == s->f[1][j] && w == s->f[2][j]) { s->f[0][i] ^= s->f[0][j]; delete_term(s, j); changed = 1; reduced = 1; break; }
            }
        }
    }
    return reduced;
}

static void rebuild_state(FastState *fs) {
    const Scheme16 *s = &fs->s;
    int R = s->rank, ne = 0;
    for (int m = 0; m < 3; m++)
        for (int i = 0; i < R; i++)
            fs->adj[m][i] = 0ULL;

    for (int i = 0; i < R; i++) {
        uint16_t u = s->f[0][i], v = s->f[1][i], w = s->f[2][i];
        for (int j = i + 1; j < R; j++) {
            if (u == s->f[0][j]) {
                fs->adj[0][i] |= (1ULL << j); fs->adj[0][j] |= (1ULL << i);
                if (ne < MAX_EDGES) fs->edges[ne++] = (Edge){(uint8_t)i, (uint8_t)j, 0};
            }
            if (v == s->f[1][j]) {
                fs->adj[1][i] |= (1ULL << j); fs->adj[1][j] |= (1ULL << i);
                if (ne < MAX_EDGES) fs->edges[ne++] = (Edge){(uint8_t)i, (uint8_t)j, 1};
            }
            if (w == s->f[2][j]) {
                fs->adj[2][i] |= (1ULL << j); fs->adj[2][j] |= (1ULL << i);
                if (ne < MAX_EDGES) fs->edges[ne++] = (Edge){(uint8_t)i, (uint8_t)j, 2};
            }
        }
    }
    fs->ne = ne;
}

/* Exact Kauers-Moosbauer Algorithm 1 Line 4:
 * Check if ANY edge touching `dirty` yields a reducible neighbor!
 * If found, immediately apply that flip + reduce + rebuild and return 1.
 */
static inline int check_reducible_neighbors(FastState *fs, uint64_t dirty) {
    Scheme16 *s = &fs->s;
    const Edge *edges = fs->edges;
    int ne = fs->ne;
    for (int idx = 0; idx < ne; idx++) {
        Edge e = edges[idx];
        int a = e.i, b = e.j;
        if (!((dirty >> a) & 1ULL) && !((dirty >> b) & 1ULL)) continue;
        int m = e.mode;
        int m1 = (m == 0) ? 1 : 0;
        int m2 = (m == 2) ? 1 : 2;
        uint16_t x1 = s->f[m1][a] ^ s->f[m1][b];
        uint16_t x2 = s->f[m2][a] ^ s->f[m2][b];

        /* dir=0: f[m1][a] ^= f[m1][b] (=x1), f[m2][b] ^= f[m2][a] (=x2) */
        uint64_t c = (fs->adj[m][a] | fs->adj[m2][a]) & ~(1ULL << b);
        while (c) {
            int k = __builtin_ctzll(c);
            c &= c - 1;
            if (s->f[m1][k] == x1) {
                s->f[m1][a] = x1; s->f[m2][b] = x2;
                reduce_scheme(s); rebuild_state(fs); return 1;
            }
        }
        c = (fs->adj[m][b] | fs->adj[m1][b]) & ~(1ULL << a);
        while (c) {
            int k = __builtin_ctzll(c);
            c &= c - 1;
            if (s->f[m2][k] == x2) {
                s->f[m1][a] = x1; s->f[m2][b] = x2;
                reduce_scheme(s); rebuild_state(fs); return 1;
            }
        }
        /* dir=1: f[m1][b] ^= f[m1][a] (=x1), f[m2][a] ^= f[m2][b] (=x2) */
        c = (fs->adj[m][b] | fs->adj[m2][b]) & ~(1ULL << a);
        while (c) {
            int k = __builtin_ctzll(c);
            c &= c - 1;
            if (s->f[m1][k] == x1) {
                s->f[m1][b] = x1; s->f[m2][a] = x2;
                reduce_scheme(s); rebuild_state(fs); return 1;
            }
        }
        c = (fs->adj[m][a] | fs->adj[m1][a]) & ~(1ULL << b);
        while (c) {
            int k = __builtin_ctzll(c);
            c &= c - 1;
            if (s->f[m2][k] == x2) {
                s->f[m1][b] = x1; s->f[m2][a] = x2;
                reduce_scheme(s); rebuild_state(fs); return 1;
            }
        }
    }
    return 0;
}

/* Incremental flip + exact Line-4 reducible-neighbor check!
 * Returns: 0=stuck, 1=flipped (no red), 2=reduced!
 */
static inline int km_step(FastState *fs) {
    if (fs->ne == 0) return 0;
    Scheme16 *s = &fs->s;
    uint64_t r = xorshift64();
    Edge e = fs->edges[r % (uint64_t)fs->ne];
    int dir = (int)((r >> 32) & 1ULL);
    int m = e.mode;
    int m1 = (m == 0) ? 1 : 0;
    int m2 = (m == 2) ? 1 : 2;
    int ch1 = (dir == 0) ? e.i : e.j;
    int ch2 = (dir == 0) ? e.j : e.i;

    s->f[m1][ch1] ^= s->f[m1][ch2];
    s->f[m2][ch2] ^= s->f[m2][ch1];

    if (!s->f[m1][ch1] || !s->f[m2][ch2]) {
        reduce_scheme(s); rebuild_state(fs); return 2;
    }

    /* Update adj[m1][ch1] and adj[m2][ch2] incrementally */
    uint64_t old1 = fs->adj[m1][ch1];
    while (old1) {
        int k = __builtin_ctzll(old1); old1 &= old1 - 1;
        fs->adj[m1][k] &= ~(1ULL << ch1);
    }
    fs->adj[m1][ch1] = 0ULL;

    uint64_t old2 = fs->adj[m2][ch2];
    while (old2) {
        int k = __builtin_ctzll(old2); old2 &= old2 - 1;
        fs->adj[m2][k] &= ~(1ULL << ch2);
    }
    fs->adj[m2][ch2] = 0ULL;

    /* Prune removed edges */
    int ne = fs->ne, out = 0;
    Edge *edges = fs->edges;
    for (int k = 0; k < ne; k++) {
        Edge ek = edges[k];
        if ((ek.mode == m1 && (ek.i == ch1 || ek.j == ch1)) ||
            (ek.mode == m2 && (ek.i == ch2 || ek.j == ch2))) continue;
        edges[out++] = ek;
    }

    /* Insert new edges for (ch1, m1) and (ch2, m2), checking direct 2-match reduction */
    int R = s->rank, hit_red = 0;
    uint16_t val1 = s->f[m1][ch1];
    for (int k = 0; k < R; k++) {
        if (k == ch1) continue;
        if (s->f[m1][k] == val1) {
            if (((fs->adj[m][ch1] | fs->adj[m2][ch1]) >> k) & 1ULL) { hit_red = 1; break; }
            fs->adj[m1][ch1] |= (1ULL << k); fs->adj[m1][k] |= (1ULL << ch1);
            if (out < MAX_EDGES) edges[out++] = (Edge){(uint8_t)(k<ch1?k:ch1), (uint8_t)(k<ch1?ch1:k), (uint8_t)m1};
        }
    }
    if (!hit_red) {
        uint16_t val2 = s->f[m2][ch2];
        for (int k = 0; k < R; k++) {
            if (k == ch2) continue;
            if (s->f[m2][k] == val2) {
                if (((fs->adj[m][ch2] | fs->adj[m1][ch2]) >> k) & 1ULL) { hit_red = 1; break; }
                fs->adj[m2][ch2] |= (1ULL << k); fs->adj[m2][k] |= (1ULL << ch2);
                if (out < MAX_EDGES) edges[out++] = (Edge){(uint8_t)(k<ch2?k:ch2), (uint8_t)(k<ch2?ch2:k), (uint8_t)m2};
            }
        }
    }
    if (hit_red) {
        reduce_scheme(s); rebuild_state(fs); return 2;
    }
    fs->ne = out;

    /* Exact Algorithm 1 Line 4: check all newly-affected edges for a reducible neighbor! */
    uint64_t dirty = (1ULL << ch1) | (1ULL << ch2)
                   | fs->adj[0][ch1] | fs->adj[1][ch1] | fs->adj[2][ch1]
                   | fs->adj[0][ch2] | fs->adj[1][ch2] | fs->adj[2][ch2];
    if (check_reducible_neighbors(fs, dirty)) return 2;
    return 1;
}

typedef struct {
    Scheme16 items[POOL_CAP];
    uint64_t hashes[POOL_CAP];
    int sz;
} Pool;

static int pool_add(Pool *p, const Scheme16 *s) {
    uint64_t h = scheme_hash(s);
    for (int i = 0; i < p->sz; i++) if (p->hashes[i] == h) return 0;
    if (p->sz < POOL_CAP) {
        p->items[p->sz] = *s; p->hashes[p->sz] = h; p->sz++;
        return 1;
    }
    int idx = (int)(xorshift64() % (uint64_t)POOL_CAP);
    p->items[idx] = *s; p->hashes[idx] = h;
    return 1;
}

static void save_scheme(const char *path, const Scheme16 *s) {
    FILE *fp = fopen(path, "w");
    if (!fp) return;
    fprintf(fp, "%d %d %d %d\n", s->m, s->n, s->p, s->rank);
    for (int i = 0; i < s->rank; i++)
        fprintf(fp, "%u %u %u\n", s->f[0][i], s->f[1][i], s->f[2][i]);
    fclose(fp);
}

static Scheme16 km_search(int m, int n, int p, int target, int pool_target, int max_steps, double max_sec, const char *save_path) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    Pool *pools = (Pool *)calloc(MAX_RANK + 1, sizeof(Pool));
    Scheme16 start;
    init_standard(&start, m, n, p);
    pool_add(&pools[start.rank], &start);

    int cur_rank = start.rank;
    int best_rank = start.rank;
    Scheme16 best = start;
    long long total_steps = 0;

    while (cur_rank > target) {
        Pool *cp = &pools[cur_rank];
        if (cp->sz == 0) break;
        /* Keep small pool at high ranks to descend FAST, widen pool near target! */
        int p_need = (cur_rank <= target + 5) ? pool_target : ((cur_rank <= target + 10) ? 128 : 32);
        int wlen = (cur_rank <= target + 3) ? max_steps : ((cur_rank <= target + 6) ? 100000 : 20000);
        int max_w = (cur_rank <= target + 3) ? (p_need * 20) : (p_need * 8);

        for (int w = 0; w < max_w && best_rank > target; w++) {
            FastState fs;
            fs.s = cp->items[w % cp->sz];
            rebuild_state(&fs);
            /* Drain any immediate reducible neighbor */
            if (check_reducible_neighbors(&fs, ~0ULL)) {
                while (check_reducible_neighbors(&fs, ~0ULL)) {}
                if (fs.s.rank < cur_rank) {
                    pool_add(&pools[fs.s.rank], &fs.s);
                    if (fs.s.rank < best_rank) { best_rank = fs.s.rank; best = fs.s; }
                    if (pools[cur_rank - 1].sz >= p_need) break;
                    continue;
                }
            }
            for (int st = 0; st < wlen; st++) {
                total_steps++;
                int rc = km_step(&fs);
                if (rc == 0) break;
                if (rc == 2) {
                    while (check_reducible_neighbors(&fs, ~0ULL)) {}
                    if (fs.s.rank < cur_rank) {
                        pool_add(&pools[fs.s.rank], &fs.s);
                        if (fs.s.rank < best_rank) { best_rank = fs.s.rank; best = fs.s; }
                        break;
                    }
                }
            }
            if (pools[cur_rank - 1].sz >= p_need) break;
            if ((w & 31) == 31) {
                clock_gettime(CLOCK_MONOTONIC, &t1);
                double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
                if (el > max_sec) break;
            }
        }
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
        if (best_rank <= target) {
            printf("  BOOM! <%d,%d,%d> HIT TARGET rank=%d steps=%lld (%.1fM/s) t=%.3fs verify=%s\n",
                   m, n, p, best_rank, total_steps, (double)total_steps / (el * 1e6 + 1e-9),
                   el, verify_scheme(&best) ? "PASS" : "FAIL");
            fflush(stdout);
            break;
        }
        int nxt = cur_rank - 1;
        while (nxt > best_rank && pools[nxt].sz == 0) nxt--;
        if (pools[nxt].sz == 0 || el > max_sec) break;
        cur_rank = nxt;
        printf("  <%d,%d,%d> rank=%2d pool=%4d best=%2d steps=%lld (%.1fM/s) t=%.2fs\n",
               m, n, p, cur_rank, pools[cur_rank].sz, best_rank, total_steps,
               (double)total_steps / (el * 1e6 + 1e-9), el);
        fflush(stdout);
    }

    if (save_path && verify_scheme(&best)) {
        save_scheme(save_path, &best);
    }
    free(pools);
    return best;
}

int main(void) {
    /* 1. Fast checks on <3,3,4> -> 29 and <3,4,4> -> 38 */
    Scheme16 s334 = km_search(3, 3, 4, 29, 256, 200000, 10.0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/scheme_334_f2.txt");
    printf("SUMMARY <3,3,4>: rank=%d verify=%s\n", s334.rank, verify_scheme(&s334) ? "PASS" : "FAIL");

    Scheme16 s344 = km_search(3, 4, 4, 38, 512, 300000, 15.0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/scheme_344_f2.txt");
    printf("SUMMARY <3,4,4>: rank=%d verify=%s\n", s344.rank, verify_scheme(&s344) ? "PASS" : "FAIL");

    /* 2. Crown jewel: <4,4,4> -> 47 over F2! */
    Scheme16 s444 = km_search(4, 4, 4, 47, 1024, 500000, 60.0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/scheme_444_f2.txt");
    printf("SUMMARY <4,4,4>: rank=%d verify=%s\n", s444.rank, verify_scheme(&s444) ? "PASS" : "FAIL");
    return 0;
}
