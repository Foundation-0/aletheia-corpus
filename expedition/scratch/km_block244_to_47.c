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
    uint16_t f[3][MAX_RANK];
} Scheme16;

typedef struct { uint8_t i, j, mode; } Edge;

typedef struct {
    Scheme16 s;
    Edge edges[MAX_EDGES];
    uint64_t adj[3][MAX_RANK];
    int ne;
} FastState;

static uint64_t rng_state = 0x517cc1b727220a95ULL;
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

static void stack_244_to_444(Scheme16 *out, const Scheme16 *s244) {
    out->m = 4; out->n = 4; out->p = 4;
    out->rank = 2 * s244->rank;
    for (int i = 0; i < s244->rank; i++) {
        out->f[0][i] = s244->f[0][i];
        out->f[1][i] = s244->f[1][i];
        out->f[2][i] = s244->f[2][i];
        out->f[0][s244->rank + i] = (uint16_t)(s244->f[0][i] << 8);
        out->f[1][s244->rank + i] = s244->f[1][i];
        out->f[2][s244->rank + i] = (uint16_t)(s244->f[2][i] << 8);
    }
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

        uint64_t c = (fs->adj[m][a] | fs->adj[m2][a]) & ~(1ULL << b);
        while (c) {
            int k = __builtin_ctzll(c); c &= c - 1;
            if (s->f[m1][k] == x1) { s->f[m1][a] = x1; s->f[m2][b] = x2; reduce_scheme(s); rebuild_state(fs); return 1; }
        }
        c = (fs->adj[m][b] | fs->adj[m1][b]) & ~(1ULL << a);
        while (c) {
            int k = __builtin_ctzll(c); c &= c - 1;
            if (s->f[m2][k] == x2) { s->f[m1][a] = x1; s->f[m2][b] = x2; reduce_scheme(s); rebuild_state(fs); return 1; }
        }
        c = (fs->adj[m][b] | fs->adj[m2][b]) & ~(1ULL << a);
        while (c) {
            int k = __builtin_ctzll(c); c &= c - 1;
            if (s->f[m1][k] == x1) { s->f[m1][b] = x1; s->f[m2][a] = x2; reduce_scheme(s); rebuild_state(fs); return 1; }
        }
        c = (fs->adj[m][a] | fs->adj[m1][a]) & ~(1ULL << b);
        while (c) {
            int k = __builtin_ctzll(c); c &= c - 1;
            if (s->f[m2][k] == x2) { s->f[m1][b] = x1; s->f[m2][a] = x2; reduce_scheme(s); rebuild_state(fs); return 1; }
        }
    }
    return 0;
}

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

    uint64_t old1 = fs->adj[m1][ch1];
    while (old1) { int k = __builtin_ctzll(old1); old1 &= old1 - 1; fs->adj[m1][k] &= ~(1ULL << ch1); }
    fs->adj[m1][ch1] = 0ULL;
    uint64_t old2 = fs->adj[m2][ch2];
    while (old2) { int k = __builtin_ctzll(old2); old2 &= old2 - 1; fs->adj[m2][k] &= ~(1ULL << ch2); }
    fs->adj[m2][ch2] = 0ULL;

    int ne = fs->ne, out = 0;
    Edge *edges = fs->edges;
    for (int k = 0; k < ne; k++) {
        Edge ek = edges[k];
        if ((ek.mode == m1 && (ek.i == ch1 || ek.j == ch1)) ||
            (ek.mode == m2 && (ek.i == ch2 || ek.j == ch2))) continue;
        edges[out++] = ek;
    }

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
    if (hit_red) { reduce_scheme(s); rebuild_state(fs); return 2; }
    fs->ne = out;

    uint64_t dirty = (1ULL << ch1) | (1ULL << ch2)
                   | fs->adj[0][ch1] | fs->adj[1][ch1] | fs->adj[2][ch1]
                   | fs->adj[0][ch2] | fs->adj[1][ch2] | fs->adj[2][ch2];
    if (check_reducible_neighbors(fs, dirty)) return 2;
    return 1;
}

typedef struct {
    Scheme16 items[POOL_CAP];
    uint64_t hashes[POOL_CAP];
    int degs[POOL_CAP];
    int sz;
} Pool;

static int pool_add(Pool *p, const Scheme16 *s, int ne) {
    uint64_t h = scheme_hash(s);
    for (int i = 0; i < p->sz; i++) if (p->hashes[i] == h) return 0;
    if (p->sz < POOL_CAP) {
        p->items[p->sz] = *s; p->hashes[p->sz] = h; p->degs[p->sz] = ne; p->sz++;
        return 1;
    }
    int min_i = 0;
    for (int i = 1; i < p->sz; i++) if (p->degs[i] < p->degs[min_i]) min_i = i;
    if (ne > p->degs[min_i]) {
        p->items[min_i] = *s; p->hashes[min_i] = h; p->degs[min_i] = ne;
        return 1;
    }
    return 0;
}

static void save_scheme(const char *path, const Scheme16 *s) {
    FILE *fp = fopen(path, "w");
    if (!fp) return;
    fprintf(fp, "%d %d %d %d\n", s->m, s->n, s->p, s->rank);
    for (int i = 0; i < s->rank; i++)
        fprintf(fp, "%u %u %u\n", s->f[0][i], s->f[1][i], s->f[2][i]);
    fclose(fp);
}

int main(void) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    /* Step 1: <2,4,4> from Standard(32) -> 26 via Algorithm 2 */
    Scheme16 s32;
    init_standard(&s32, 2, 4, 4);
    Pool *p244 = (Pool *)calloc(35, sizeof(Pool));
    {
        FastState fs; fs.s = s32; rebuild_state(&fs);
        pool_add(&p244[32], &s32, fs.ne);
    }
    for (int cur = 32; cur > 26; cur--) {
        if (p244[cur].sz == 0) break;
        int need = (cur <= 28) ? 96 : 64;
        int wlen = (cur <= 28) ? 40000 : 10000;
        for (int w = 0; w < 2000 && p244[cur - 1].sz < need; w++) {
            FastState fs;
            fs.s = p244[cur].items[w % p244[cur].sz];
            rebuild_state(&fs);
            for (int st = 0; st < wlen; st++) {
                int rc = km_step(&fs);
                if (rc == 0) break;
                if (rc == 2) {
                    while (check_reducible_neighbors(&fs, ~0ULL)) {}
                    if (fs.s.rank < cur) {
                        pool_add(&p244[fs.s.rank], &fs.s, fs.ne);
                        break;
                    }
                }
            }
        }
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
        printf("  <2,4,4> rank=%d pool=%d t=%.3fs\n", cur - 1, p244[cur - 1].sz, el);
        fflush(stdout);
    }
    if (p244[26].sz > 0) save_scheme("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/scheme_244_f2.txt", &p244[26].items[0]);

    /* Step 2: Stack <2,4,4> rank-26 -> <4,4,4> rank-52 (AND rank-27 -> 54 fallback!) */
    Pool *pools = (Pool *)calloc(MAX_RANK + 1, sizeof(Pool));
    int start_r = (p244[26].sz > 0) ? 52 : 54;
    Pool *src = (p244[26].sz > 0) ? &p244[26] : &p244[27];
    for (int i = 0; i < src->sz; i++) {
        Scheme16 s4;
        stack_244_to_444(&s4, &src->items[i]);
        if (!verify_scheme(&s4)) { printf("STACK BUG!\n"); return 1; }
        FastState fs; fs.s = s4; rebuild_state(&fs);
        pool_add(&pools[s4.rank], &s4, fs.ne);
    }
    printf("Step 2: Seeded <4,4,4> pools[%d]=%d (sample ne=%d) — descending to 47!\n",
           start_r, pools[start_r].sz, pools[start_r].degs[0]);
    fflush(stdout);

    int cur_rank = start_r;
    int best_rank = start_r;
    Scheme16 best = pools[start_r].items[0];
    long long total_steps = 0;

    while (cur_rank > 47) {
        Pool *cp = &pools[cur_rank];
        if (cp->sz == 0) break;
        int p_need = (cur_rank <= 49) ? 1024 : 256;
        int wlen = (cur_rank <= 49) ? 300000 : ((cur_rank == 50) ? 150000 : 50000);
        int max_w = (cur_rank <= 49) ? 6000 : 2000;

        for (int w = 0; w < max_w && best_rank > 47; w++) {
            int idx = w % cp->sz;
            if (cp->degs[idx] == 0) continue;
            FastState fs;
            fs.s = cp->items[idx];
            rebuild_state(&fs);
            for (int st = 0; st < wlen; st++) {
                total_steps++;
                int rc = km_step(&fs);
                if (rc == 0) break;
                if (rc == 2) {
                    while (check_reducible_neighbors(&fs, ~0ULL)) {}
                    if (fs.s.rank < cur_rank) {
                        pool_add(&pools[fs.s.rank], &fs.s, fs.ne);
                        if (fs.s.rank < best_rank) {
                            best_rank = fs.s.rank;
                            best = fs.s;
                            clock_gettime(CLOCK_MONOTONIC, &t1);
                            double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
                            printf("  NEW BEST <4,4,4> rank=%d ne=%d steps=%lld (%.1fM/s) t=%.2fs verify=%s\n",
                                   best_rank, fs.ne, total_steps,
                                   (double)total_steps / (el * 1e6 + 1e-9), el,
                                   verify_scheme(&best) ? "PASS" : "FAIL");
                            fflush(stdout);
                            if (best_rank <= 47) break;
                        }
                        break;
                    }
                }
            }
            if (pools[cur_rank - 1].sz >= p_need) break;
            if ((w & 31) == 31) {
                clock_gettime(CLOCK_MONOTONIC, &t1);
                double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
                if (el > 45.0) break;
            }
        }
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
        if (best_rank <= 47) break;
        int nxt = cur_rank - 1;
        while (nxt > best_rank && pools[nxt].sz == 0) nxt--;
        if (pools[nxt].sz == 0 || el > 45.0) break;
        cur_rank = nxt;
        int nonzero_d = 0, max_d = 0;
        for (int i = 0; i < pools[cur_rank].sz; i++) {
            if (pools[cur_rank].degs[i] > 0) nonzero_d++;
            if (pools[cur_rank].degs[i] > max_d) max_d = pools[cur_rank].degs[i];
        }
        printf("  [Level] <4,4,4> rank=%2d pool=%4d (deg>0: %4d, max_d=%3d) best=%2d steps=%lld (%.1fM/s) t=%.2fs\n",
               cur_rank, pools[cur_rank].sz, nonzero_d, max_d, best_rank,
               total_steps, (double)total_steps / (el * 1e6 + 1e-9), el);
        fflush(stdout);
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
    printf("FINAL <4,4,4>: rank=%d verify=%s steps=%lld (%.1fM/s) time=%.3fs\n",
           best.rank, verify_scheme(&best) ? "PASS" : "FAIL", total_steps,
           (double)total_steps / (el * 1e6 + 1e-9), el);
    if (verify_scheme(&best)) {
        save_scheme("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/scheme_444_f2.txt", &best);
        printf("SAVED EXACT <4,4,4> RANK-%d SCHEME!\n", best.rank);
    }
    free(p244);
    free(pools);
    return 0;
}
