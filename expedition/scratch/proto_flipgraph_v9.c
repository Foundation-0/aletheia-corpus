#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_RANK 72
#define MAX_EDGES 4096
#define POOL_CAP 1024

typedef struct {
    int m, n, p;
    int rank;
    uint16_t u[MAX_RANK];
    uint16_t v[MAX_RANK];
    uint16_t w[MAX_RANK];
} Scheme16;

typedef struct {
    uint8_t i, j, mode;
} Edge;

typedef struct {
    Scheme16 s;
    Edge edges[MAX_EDGES];
    int ne;
} FastState;

static uint64_t rng_state = 0x243f6a8885a308d3ULL;

static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

static inline int pop16(uint16_t x) {
    return __builtin_popcount((unsigned int)x);
}

static uint64_t scheme_hash(const Scheme16 *s) {
    uint64_t h = 0;
    for (int i = 0; i < s->rank; i++) {
        uint64_t t = ((uint64_t)s->u[i] << 32) | ((uint64_t)s->v[i] << 16) | (uint64_t)s->w[i];
        t ^= t >> 33;
        t *= 0xff51afd7ed558ccdULL;
        t ^= t >> 33;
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
    s->m = m; s->n = n; s->p = p;
    s->rank = 0;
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
    s->u[idx] = s->u[s->rank];
    s->v[idx] = s->v[s->rank];
    s->w[idx] = s->w[s->rank];
}

static int reduce_scheme(Scheme16 *s) {
    int reduced = 0;
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int i = 0; i < s->rank; ) {
            if (!s->u[i] || !s->v[i] || !s->w[i]) {
                delete_term(s, i);
                changed = 1; reduced = 1;
            } else i++;
        }
        for (int i = 0; i < s->rank && !changed; i++) {
            uint16_t ui = s->u[i], vi = s->v[i], wi = s->w[i];
            for (int j = i + 1; j < s->rank; j++) {
                if (ui == s->u[j] && vi == s->v[j]) {
                    s->w[i] ^= s->w[j]; delete_term(s, j);
                    changed = 1; reduced = 1; break;
                }
                if (ui == s->u[j] && wi == s->w[j]) {
                    s->v[i] ^= s->v[j]; delete_term(s, j);
                    changed = 1; reduced = 1; break;
                }
                if (vi == s->v[j] && wi == s->w[j]) {
                    s->u[i] ^= s->u[j]; delete_term(s, j);
                    changed = 1; reduced = 1; break;
                }
            }
        }
    }
    return reduced;
}

static void rebuild_edges(FastState *fs) {
    const Scheme16 *s = &fs->s;
    int R = s->rank;
    int ne = 0;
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

/* Metropolis Hamming-weight-guided flip step!
 * Keeps vectors in the sparse low-weight ball in F2^16 (popcount <= max_pop),
 * dramatically boosting flip-graph edge density and reduction rate!
 * max_pop: soft cap; accept_num/256: prob of accepting +1 popcount increase.
 */
static inline int sparse_flip_step(FastState *fs, int max_pop, int temp_lvl) {
    if (fs->ne == 0) return 0;
    Scheme16 *s = &fs->s;

    /* Try up to 4 candidate random edges to find a sparse-friendly flip */
    Edge e = fs->edges[0];
    int dir = 0;
    int i = 0, j = 0;
    int accepted = 0;
    for (int attempt = 0; attempt < 6; attempt++) {
        uint64_t r = xorshift64();
        e = fs->edges[r % (uint64_t)fs->ne];
        dir = (int)((r >> 32) & 1ULL);
        i = e.i; j = e.j;
        uint16_t nv1, nv2, ov1, ov2;
        if (e.mode == 0) {
            if (dir == 0) { ov1 = s->v[i]; ov2 = s->w[j]; nv1 = ov1 ^ s->v[j]; nv2 = ov2 ^ s->w[i]; }
            else          { ov1 = s->v[j]; ov2 = s->w[i]; nv1 = ov1 ^ s->v[i]; nv2 = ov2 ^ s->w[j]; }
        } else if (e.mode == 1) {
            if (dir == 0) { ov1 = s->u[i]; ov2 = s->w[j]; nv1 = ov1 ^ s->u[j]; nv2 = ov2 ^ s->w[i]; }
            else          { ov1 = s->u[j]; ov2 = s->w[i]; nv1 = ov1 ^ s->u[i]; nv2 = ov2 ^ s->w[j]; }
        } else {
            if (dir == 0) { ov1 = s->u[i]; ov2 = s->v[j]; nv1 = ov1 ^ s->u[j]; nv2 = ov2 ^ s->v[i]; }
            else          { ov1 = s->u[j]; ov2 = s->v[i]; nv1 = ov1 ^ s->u[i]; nv2 = ov2 ^ s->v[j]; }
        }
        int p1 = pop16(nv1), p2 = pop16(nv2);
        if (p1 == 0 || p2 == 0) { accepted = 1; break; } /* instant reduction! */
        if (p1 > max_pop || p2 > max_pop) continue;
        int dw = (p1 + p2) - (pop16(ov1) + pop16(ov2));
        if (dw <= 0) { accepted = 1; break; }
        /* Metropolis acceptance for dw > 0 */
        int prob = (dw == 1) ? temp_lvl : ((dw == 2) ? (temp_lvl >> 2) : (temp_lvl >> 4));
        if ((int)(xorshift64() & 255ULL) < prob) { accepted = 1; break; }
    }
    if (!accepted) return 1; /* rejected move, keep walking */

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
        reduce_scheme(s);
        rebuild_edges(fs);
        return 2;
    }

    int ne = fs->ne;
    int out = 0;
    Edge *edges = fs->edges;
    for (int k = 0; k < ne; k++) {
        Edge ek = edges[k];
        if ((ek.mode == ch1_mode && (ek.i == ch1_idx || ek.j == ch1_idx)) ||
            (ek.mode == ch2_mode && (ek.i == ch2_idx || ek.j == ch2_idx))) {
            continue;
        }
        edges[out++] = ek;
    }

    int R = s->rank;
    int hit_red = 0;
    uint16_t *arr1 = (ch1_mode == 0) ? s->u : ((ch1_mode == 1) ? s->v : s->w);
    uint16_t val1 = arr1[ch1_idx];
    for (int k = 0; k < R; k++) {
        if (k == ch1_idx) continue;
        if (arr1[k] == val1) {
            int match = (s->u[k] == s->u[ch1_idx]) + (s->v[k] == s->v[ch1_idx]) + (s->w[k] == s->w[ch1_idx]);
            if (match >= 2) { hit_red = 1; break; }
            if (out < MAX_EDGES) {
                uint8_t a = (uint8_t)(k < ch1_idx ? k : ch1_idx);
                uint8_t b = (uint8_t)(k < ch1_idx ? ch1_idx : k);
                edges[out++] = (Edge){a, b, (uint8_t)ch1_mode};
            }
        }
    }
    if (!hit_red) {
        uint16_t *arr2 = (ch2_mode == 0) ? s->u : ((ch2_mode == 1) ? s->v : s->w);
        uint16_t val2 = arr2[ch2_idx];
        for (int k = 0; k < R; k++) {
            if (k == ch2_idx) continue;
            if (arr2[k] == val2) {
                int match = (s->u[k] == s->u[ch2_idx]) + (s->v[k] == s->v[ch2_idx]) + (s->w[k] == s->w[ch2_idx]);
                if (match >= 2) { hit_red = 1; break; }
                if (out < MAX_EDGES) {
                    uint8_t a = (uint8_t)(k < ch2_idx ? k : ch2_idx);
                    uint8_t b = (uint8_t)(k < ch2_idx ? ch2_idx : k);
                    edges[out++] = (Edge){a, b, (uint8_t)ch2_mode};
                }
            }
        }
    }
    if (hit_red) {
        reduce_scheme(s);
        rebuild_edges(fs);
        return 2;
    }
    fs->ne = out;
    return 1;
}

static void random_plus_move(FastState *fs) {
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

typedef struct {
    Scheme16 items[POOL_CAP];
    uint64_t hashes[POOL_CAP];
    int scores[POOL_CAP];
    int sz;
} Pool;

static int total_pop(const Scheme16 *s) {
    int p = 0;
    for (int i = 0; i < s->rank; i++)
        p += pop16(s->u[i]) + pop16(s->v[i]) + pop16(s->w[i]);
    return p;
}

static int pool_add(Pool *p, const Scheme16 *s, int ne) {
    uint64_t h = scheme_hash(s);
    for (int i = 0; i < p->sz; i++) if (p->hashes[i] == h) return 0;
    /* Higher score = higher degree - sparsity penalty */
    int sc = ne * 4 - total_pop(s);
    if (p->sz < POOL_CAP) {
        p->items[p->sz] = *s;
        p->hashes[p->sz] = h;
        p->scores[p->sz] = sc;
        p->sz++;
        return 1;
    }
    int min_i = 0;
    for (int i = 1; i < p->sz; i++) if (p->scores[i] < p->scores[min_i]) min_i = i;
    if (sc > p->scores[min_i]) {
        p->items[min_i] = *s;
        p->hashes[min_i] = h;
        p->scores[min_i] = sc;
        return 1;
    }
    return 0;
}

static void save_scheme(const char *path, const Scheme16 *s) {
    FILE *fp = fopen(path, "w");
    if (!fp) return;
    fprintf(fp, "%d %d %d %d\n", s->m, s->n, s->p, s->rank);
    for (int i = 0; i < s->rank; i++)
        fprintf(fp, "%u %u %u\n", s->u[i], s->v[i], s->w[i]);
    fclose(fp);
}

int main(int argc, char **argv) {
    int max_pop = (argc > 1) ? atoi(argv[1]) : 5;
    int temp_lvl = (argc > 2) ? atoi(argv[2]) : 96;
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    Scheme16 start;
    init_standard(&start, 4, 4, 4);
    Pool *pools = (Pool *)calloc(MAX_RANK + 1, sizeof(Pool));
    FastState fs0;
    fs0.s = start;
    rebuild_edges(&fs0);
    pool_add(&pools[start.rank], &start, fs0.ne);

    int cur_rank = 64;
    int best_rank = 64;
    Scheme16 best = start;
    long long total_steps = 0;

    printf("Sparse FlipGraph <4,4,4> max_pop=%d temp=%d/256\n", max_pop, temp_lvl);
    fflush(stdout);

    while (cur_rank > 47) {
        Pool *cp = &pools[cur_rank];
        if (cp->sz == 0) break;

        /* Relax max_pop slightly as rank approaches 47 so dense-ish rank-47 solutions are reachable */
        int eff_pop = (cur_rank <= 50) ? (max_pop + 2) : ((cur_rank <= 53) ? (max_pop + 1) : max_pop);
        int eff_temp = (cur_rank <= 50) ? (temp_lvl + 64) : temp_lvl;
        if (eff_temp > 240) eff_temp = 240;

        int target_pool = (cur_rank <= 51) ? 768 : 384;
        int wlen = (cur_rank <= 49) ? 120000 : ((cur_rank <= 52) ? 40000 : 8000);
        int max_w = (cur_rank <= 49) ? 6000 : ((cur_rank <= 52) ? 3000 : 2000);

        for (int w = 0; w < max_w && best_rank > 47; w++) {
            FastState fs;
            fs.s = cp->items[w % cp->sz];
            rebuild_edges(&fs);

            if (cur_rank <= 49 && (fs.ne == 0 || (w % 4 == 3))) {
                random_plus_move(&fs);
            }

            for (int st = 0; st < wlen; st++) {
                total_steps++;
                int rc = sparse_flip_step(&fs, eff_pop, eff_temp);
                if (rc == 0) break;
                if (rc == 2 && fs.s.rank < cur_rank) {
                    pool_add(&pools[fs.s.rank], &fs.s, fs.ne);
                    if (fs.s.rank < best_rank) {
                        best_rank = fs.s.rank;
                        best = fs.s;
                    }
                    break;
                }
            }
            if (pools[cur_rank - 1].sz >= target_pool) break;
            if ((w & 63) == 63) {
                clock_gettime(CLOCK_MONOTONIC, &t1);
                double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
                if (el > 40.0) break;
            }
        }

        clock_gettime(CLOCK_MONOTONIC, &t1);
        double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
        if (best_rank <= 47) {
            printf("  BOOM! HIT <4,4,4> rank=%d steps=%lld (%.1fM/s) t=%.3fs verify=%s\n",
                   best_rank, total_steps, (double)total_steps / (el * 1e6 + 1e-9),
                   el, verify_scheme(&best) ? "PASS" : "FAIL");
            fflush(stdout);
            break;
        }
        int nxt = cur_rank - 1;
        while (nxt > best_rank && pools[nxt].sz == 0) nxt--;
        if (pools[nxt].sz == 0 || el > 40.0) break;
        cur_rank = nxt;
        printf("  <4,4,4> rank=%2d pool=%4d best=%2d avg_pop=%.1f steps=%lld (%.1fM/s) t=%.2fs\n",
               cur_rank, pools[cur_rank].sz, best_rank,
               (double)total_pop(&pools[cur_rank].items[0]) / (3.0 * cur_rank),
               total_steps, (double)total_steps / (el * 1e6 + 1e-9), el);
        fflush(stdout);
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double el = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
    printf("FINAL <4,4,4> best=%d verify=%s steps=%lld t=%.3fs\n",
           best.rank, verify_scheme(&best) ? "PASS" : "FAIL", total_steps, el);
    if (best.rank <= 47 && verify_scheme(&best)) {
        save_scheme("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/scheme_444_47.txt", &best);
        printf("SAVED EXACT <4,4,4> RANK-%d SCHEME!\n", best.rank);
    }
    free(pools);
    return 0;
}
