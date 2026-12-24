#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_RANK 72
#define MAX_EDGES 4096
#define POOL_CAP 2048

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

static uint64_t scheme_hash(const Scheme16 *s) {
    uint64_t h = 0;
    for (int i = 0; i < s->rank; i++) {
        uint64_t t = ((uint64_t)s->u[i] << 32) | ((uint64_t)s->v[i] << 16) | (uint64_t)s->w[i];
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

static inline int step_flip(FastState *fs) {
    if (fs->ne == 0) return 0;
    Scheme16 *s = &fs->s;
    uint64_t r = xorshift64();
    Edge e = fs->edges[r % (uint64_t)fs->ne];
    int dir = (int)((r >> 32) & 1ULL);
    int i = e.i, j = e.j;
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

/* Random Kauers-Moosbauer plus move */
static void plus_move(FastState *fs) {
    Scheme16 *s = &fs->s;
    int R = s->rank;
    if (R + 1 >= MAX_RANK) return;
    int i = (int)(xorshift64() % (uint64_t)R);
    int j = (i + 1 + (int)(xorshift64() % (uint64_t)(R - 1))) % R;
    uint16_t u1 = s->u[i], v1 = s->v[i], w1 = s->w[i];
    uint16_t u2 = s->u[j], v2 = s->v[j], w2 = s->w[j];
    int k = s->rank++;
    int perm = (int)(xorshift64() % 6ULL);
    switch (perm) {
        case 0:
            s->u[i] = u1;       s->v[i] = v1 ^ v2; s->w[i] = w1;
            s->u[j] = u1;       s->v[j] = v2;      s->w[j] = w1 ^ w2;
            s->u[k] = u1 ^ u2;  s->v[k] = v2;      s->w[k] = w2;
            break;
        case 1:
            s->u[i] = u1;       s->v[i] = v1;      s->w[i] = w1 ^ w2;
            s->u[j] = u1;       s->v[j] = v1 ^ v2; s->w[j] = w2;
            s->u[k] = u1 ^ u2;  s->v[k] = v2;      s->w[k] = w2;
            break;
        case 2:
            s->u[i] = u1 ^ u2;  s->v[i] = v1;      s->w[i] = w1;
            s->u[j] = u2;       s->v[j] = v1;      s->w[j] = w1 ^ w2;
            s->u[k] = u2;       s->v[k] = v1 ^ v2; s->w[k] = w2;
            break;
        case 3:
            s->u[i] = u1;       s->v[i] = v1;      s->w[i] = w1 ^ w2;
            s->u[j] = u1 ^ u2;  s->v[j] = v1;      s->w[j] = w2;
            s->u[k] = u2;       s->v[k] = v1 ^ v2; s->w[k] = w2;
            break;
        case 4:
            s->u[i] = u1 ^ u2;  s->v[i] = v1;      s->w[i] = w1;
            s->u[j] = u2;       s->v[j] = v1 ^ v2; s->w[j] = w1;
            s->u[k] = u2;       s->v[k] = v2;      s->w[k] = w1 ^ w2;
            break;
        default:
            s->u[i] = u1;       s->v[i] = v1 ^ v2; s->w[i] = w1;
            s->u[j] = u1 ^ u2;  s->v[j] = v2;      s->w[j] = w1;
            s->u[k] = u2;       s->v[k] = v2;      s->w[k] = w1 ^ w2;
            break;
    }
    reduce_scheme(s);
    rebuild_edges(fs);
}

/* Split move: pick a random term i and a random term j (j != i),
 * split u_i = (u_i ^ u_j) ^ u_j (or v or w), immediately creating a bridge to j!
 */
static void split_bridge_move(FastState *fs) {
    Scheme16 *s = &fs->s;
    int R = s->rank;
    if (R + 1 >= MAX_RANK) return;
    int i = (int)(xorshift64() % (uint64_t)R);
    int j = (i + 1 + (int)(xorshift64() % (uint64_t)(R - 1))) % R;
    int mode = (int)(xorshift64() % 3ULL);
    int k = s->rank++;
    if (mode == 0) {
        if (s->u[i] == s->u[j]) { s->rank--; return; }
        s->u[k] = s->u[j]; s->v[k] = s->v[i]; s->w[k] = s->w[i];
        s->u[i] ^= s->u[j];
    } else if (mode == 1) {
        if (s->v[i] == s->v[j]) { s->rank--; return; }
        s->u[k] = s->u[i]; s->v[k] = s->v[j]; s->w[k] = s->w[i];
        s->v[i] ^= s->v[j];
    } else {
        if (s->w[i] == s->w[j]) { s->rank--; return; }
        s->u[k] = s->u[i]; s->v[k] = s->v[i]; s->w[k] = s->w[j];
        s->w[i] ^= s->w[j];
    }
    /* Flip immediately across the new bridge so reduce doesn't undo the split! */
    if (mode == 0) { s->v[k] ^= s->v[j]; s->w[j] ^= s->w[k]; }
    else if (mode == 1) { s->u[k] ^= s->u[j]; s->w[j] ^= s->w[k]; }
    else { s->u[k] ^= s->u[j]; s->v[j] ^= s->v[k]; }
    reduce_scheme(s);
    rebuild_edges(fs);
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
        fprintf(fp, "%u %u %u\n", s->u[i], s->v[i], s->w[i]);
    fclose(fp);
}

int main(void) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    Pool *pools = (Pool *)calloc(MAX_RANK + 1, sizeof(Pool));
    int best_rank = 64;
    Scheme16 best;
    init_standard(&best, 4, 4, 4);
    long long total_steps = 0;

    /* Phase 1: 80 fast continuous walks from Standard(4,4,4) (500k steps each, ~8s total)
     * Harvest every scheme of rank <= 53 into pools!
     */
    for (int w = 0; w < 80 && best_rank > 47; w++) {
        FastState fs;
        init_standard(&fs.s, 4, 4, 4);
        rebuild_edges(&fs);
        for (int st = 0; st < 500000; st++) {
            total_steps++;
            int rc = step_flip(&fs);
            if (rc == 0) break;
            if (rc == 2 && fs.s.rank <= 53) {
                pool_add(&pools[fs.s.rank], &fs.s);
                if (fs.s.rank < best_rank) {
                    best_rank = fs.s.rank;
                    best = fs.s;
                    clock_gettime(CLOCK_MONOTONIC, &t1);
                    double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
                    printf("  [Phase1 w=%2d] NEW BEST rank=%d ne=%d steps=%lld t=%.2fs verify=%s\n",
                           w, best_rank, fs.ne, total_steps, el, verify_scheme(&best) ? "PASS" : "FAIL");
                    fflush(stdout);
                    if (best_rank <= 47) break;
                }
            }
        }
    }
    printf("Phase1 done: best=%d | pools[48..53]=%d,%d,%d,%d,%d,%d\n",
           best_rank, pools[48].sz, pools[49].sz, pools[50].sz,
           pools[51].sz, pools[52].sz, pools[53].sz);
    fflush(stdout);

    /* Phase 2: Deep continuous walks + plus/split-bridge escapes from lowest populated pools! */
    for (int round = 0; round < 3000 && best_rank > 47; round++) {
        /* Pick from best_rank, best_rank+1, or best_rank+2 */
        int pick_r = best_rank;
        uint64_t rr = xorshift64() % 10ULL;
        if (rr >= 6 && best_rank + 1 <= 53 && pools[best_rank + 1].sz > 0) pick_r = best_rank + 1;
        else if (rr >= 9 && best_rank + 2 <= 53 && pools[best_rank + 2].sz > 0) pick_r = best_rank + 2;
        if (pools[pick_r].sz == 0) pick_r = best_rank;

        FastState fs;
        fs.s = pools[pick_r].items[xorshift64() % (uint64_t)pools[pick_r].sz];
        rebuild_edges(&fs);

        /* Apply 0, 1, or 2 split-bridge/plus moves on some rounds to explore new components! */
        if (fs.ne < 5 || (round % 3 == 2)) {
            if (xorshift64() & 1ULL) split_bridge_move(&fs);
            else plus_move(&fs);
            if (fs.ne < 5) split_bridge_move(&fs);
        }

        int no_imp = 0;
        for (int st = 0; st < 200000; st++) {
            total_steps++;
            int rc = step_flip(&fs);
            if (rc == 0) {
                if (fs.s.rank <= best_rank + 2) split_bridge_move(&fs);
                else break;
            } else if (rc == 2) {
                if (fs.s.rank <= best_rank + 2) pool_add(&pools[fs.s.rank], &fs.s);
                if (fs.s.rank < best_rank) {
                    best_rank = fs.s.rank;
                    best = fs.s;
                    no_imp = 0;
                    clock_gettime(CLOCK_MONOTONIC, &t1);
                    double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
                    printf("  [Phase2 r=%4d] NEW BEST rank=%d ne=%d steps=%lld (%.1fM/s) t=%.2fs verify=%s\n",
                           round, best_rank, fs.ne, total_steps,
                           (double)total_steps / (el * 1e6 + 1e-9), el,
                           verify_scheme(&best) ? "PASS" : "FAIL");
                    fflush(stdout);
                    if (best_rank <= 47) break;
                }
            }
            no_imp++;
            if (no_imp > 60000 && fs.s.rank <= best_rank + 1) {
                split_bridge_move(&fs);
                no_imp = 0;
            }
        }

        if ((round + 1) % 100 == 0) {
            clock_gettime(CLOCK_MONOTONIC, &t1);
            double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
            printf("  [P2 prog r=%4d] best=%d pools[48..51]=%d,%d,%d,%d steps=%lld (%.1fM/s) t=%.1fs\n",
                   round + 1, best_rank, pools[48].sz, pools[49].sz, pools[50].sz, pools[51].sz,
                   total_steps, (double)total_steps / (el * 1e6 + 1e-9), el);
            fflush(stdout);
            if (el > 45.0) break;
        }
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
    printf("FINAL <4,4,4> rank=%d verify=%s steps=%lld (%.1fM/s) time=%.3fs\n",
           best.rank, verify_scheme(&best) ? "PASS" : "FAIL", total_steps,
           (double)total_steps / (el * 1e6 + 1e-9), el);
    if (best.rank <= 47 && verify_scheme(&best)) {
        save_scheme("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/scheme_444_47.txt", &best);
        printf("SAVED EXACT <4,4,4> RANK-%d SCHEME!\n", best.rank);
    } else {
        save_scheme("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/scheme_444_best.txt", &best);
    }
    free(pools);
    return 0;
}
