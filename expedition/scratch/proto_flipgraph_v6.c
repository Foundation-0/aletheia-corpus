#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_RANK 72
#define MAX_MOVES 2048
#define POOL_CAP 512

typedef struct {
    int m, n, p;
    int rank;
    uint16_t u[MAX_RANK];
    uint16_t v[MAX_RANK];
    uint16_t w[MAX_RANK];
} Scheme16;

static uint64_t rng_state = 0x1337c0de9e3779b9ULL;

static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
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

static int count_flips(const Scheme16 *s) {
    int nm = 0;
    int R = s->rank;
    for (int i = 0; i < R; i++) {
        uint16_t ui = s->u[i], vi = s->v[i], wi = s->w[i];
        for (int j = i + 1; j < R; j++) {
            nm += (ui == s->u[j]) + (vi == s->v[j]) + (wi == s->w[j]);
        }
    }
    return nm;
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
            if (s->u[i] == 0 || s->v[i] == 0 || s->w[i] == 0) {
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
        /* 3-term linear-dependence reduction on shared factor! */
        if (!changed) {
            for (int i = 0; i < s->rank && !changed; i++) {
                for (int j = i + 1; j < s->rank && !changed; j++) {
                    if (s->u[i] == s->u[j]) {
                        uint16_t xv = s->v[i] ^ s->v[j];
                        uint16_t xw = s->w[i] ^ s->w[j];
                        for (int k = j + 1; k < s->rank; k++) {
                            if (s->u[k] == s->u[i]) {
                                if (s->v[k] == xv) {
                                    s->w[i] ^= s->w[k]; s->w[j] ^= s->w[k];
                                    delete_term(s, k); changed = 1; reduced = 1; break;
                                }
                                if (s->w[k] == xw) {
                                    s->v[i] ^= s->v[k]; s->v[j] ^= s->v[k];
                                    delete_term(s, k); changed = 1; reduced = 1; break;
                                }
                            }
                        }
                    } else if (s->v[i] == s->v[j]) {
                        uint16_t xu = s->u[i] ^ s->u[j];
                        uint16_t xw = s->w[i] ^ s->w[j];
                        for (int k = j + 1; k < s->rank; k++) {
                            if (s->v[k] == s->v[i]) {
                                if (s->u[k] == xu) {
                                    s->w[i] ^= s->w[k]; s->w[j] ^= s->w[k];
                                    delete_term(s, k); changed = 1; reduced = 1; break;
                                }
                                if (s->w[k] == xw) {
                                    s->u[i] ^= s->u[k]; s->u[j] ^= s->u[k];
                                    delete_term(s, k); changed = 1; reduced = 1; break;
                                }
                            }
                        }
                    } else if (s->w[i] == s->w[j]) {
                        uint16_t xu = s->u[i] ^ s->u[j];
                        uint16_t xv = s->v[i] ^ s->v[j];
                        for (int k = j + 1; k < s->rank; k++) {
                            if (s->w[k] == s->w[i]) {
                                if (s->u[k] == xu) {
                                    s->v[i] ^= s->v[k]; s->v[j] ^= s->v[k];
                                    delete_term(s, k); changed = 1; reduced = 1; break;
                                }
                                if (s->v[k] == xv) {
                                    s->u[i] ^= s->u[k]; s->u[j] ^= s->u[k];
                                    delete_term(s, k); changed = 1; reduced = 1; break;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    return reduced;
}

typedef struct { uint8_t i, j, mode; } Move;

static inline int flip_step(Scheme16 *s) {
    Move moves[MAX_MOVES];
    int nm = 0;
    int R = s->rank;
    const uint16_t *u = s->u, *v = s->v, *w = s->w;
    for (int i = 0; i < R; i++) {
        uint16_t ui = u[i], vi = v[i], wi = w[i];
        for (int j = i + 1; j < R; j++) {
            if (ui == u[j] && nm < MAX_MOVES) moves[nm++] = (Move){(uint8_t)i, (uint8_t)j, 0};
            if (vi == v[j] && nm < MAX_MOVES) moves[nm++] = (Move){(uint8_t)i, (uint8_t)j, 1};
            if (wi == w[j] && nm < MAX_MOVES) moves[nm++] = (Move){(uint8_t)i, (uint8_t)j, 2};
        }
    }
    if (nm == 0) return 0;

    Move mv = moves[xorshift64() % (uint64_t)nm];
    int dir = (int)(xorshift64() & 1ULL);
    int i = mv.i, j = mv.j;
    if (mv.mode == 0) {
        if (dir == 0) { s->v[i] ^= s->v[j]; s->w[j] ^= s->w[i]; }
        else          { s->v[j] ^= s->v[i]; s->w[i] ^= s->w[j]; }
    } else if (mv.mode == 1) {
        if (dir == 0) { s->u[i] ^= s->u[j]; s->w[j] ^= s->w[i]; }
        else          { s->u[j] ^= s->u[i]; s->w[i] ^= s->w[j]; }
    } else {
        if (dir == 0) { s->u[i] ^= s->u[j]; s->v[j] ^= s->v[i]; }
        else          { s->u[j] ^= s->u[i]; s->v[i] ^= s->v[j]; }
    }
    uint16_t ui = s->u[i], vi = s->v[i], wi = s->w[i];
    uint16_t uj = s->u[j], vj = s->v[j], wj = s->w[j];
    if (!ui || !vi || !wi || !uj || !vj || !wj) { reduce_scheme(s); return 1; }
    for (int k = 0; k < R; k++) {
        if (k != i && ((s->u[k]==ui) + (s->v[k]==vi) + (s->w[k]==wi) >= 2)) { reduce_scheme(s); return 1; }
        if (k != j && ((s->u[k]==uj) + (s->v[k]==vj) + (s->w[k]==wj) >= 2)) { reduce_scheme(s); return 1; }
    }
    return 1;
}

/* Pure flip WITHOUT reducing (for mixing!) or normal flip */
typedef struct {
    Scheme16 items[POOL_CAP];
    uint64_t hashes[POOL_CAP];
    int degs[POOL_CAP];
    int sz;
} DegPool;

static void degpool_add(DegPool *p, const Scheme16 *s) {
    uint64_t h = scheme_hash(s);
    for (int i = 0; i < p->sz; i++) if (p->hashes[i] == h) return;
    int deg = count_flips(s);
    if (p->sz < POOL_CAP) {
        p->items[p->sz] = *s;
        p->hashes[p->sz] = h;
        p->degs[p->sz] = deg;
        p->sz++;
    } else {
        /* Replace lowest-degree entry if new scheme has strictly higher flip-graph degree! */
        int min_i = 0;
        for (int i = 1; i < p->sz; i++) if (p->degs[i] < p->degs[min_i]) min_i = i;
        if (deg > p->degs[min_i]) {
            p->items[min_i] = *s;
            p->hashes[min_i] = h;
            p->degs[min_i] = deg;
        }
    }
}

static Scheme16 degree_beam_search(const char *label, Scheme16 start, int target_rank,
                                   int beam_w, int walk_len, int walks_per_level) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    DegPool *pools = (DegPool *)calloc(MAX_RANK + 1, sizeof(DegPool));
    degpool_add(&pools[start.rank], &start);
    int cur_rank = start.rank;
    int best_rank = start.rank;
    long long total_steps = 0;

    while (cur_rank > target_rank) {
        DegPool *cp = &pools[cur_rank];
        if (cp->sz == 0) break;
        int target_collect = (cur_rank <= target_rank + 5) ? beam_w : (beam_w / 2);
        int max_w = (cur_rank <= target_rank + 4) ? (walks_per_level * 4) : walks_per_level;
        int wlen = (cur_rank <= target_rank + 4) ? (walk_len * 3) : walk_len;
        int collected_this_level = 0;

        for (int w = 0; w < max_w; w++) {
            /* Pick from current pool (top-half degree biased on odd w) */
            Scheme16 s = cp->items[w % cp->sz];
            for (int st = 0; st < wlen; st++) {
                total_steps++;
                if (!flip_step(&s)) break;
                if (s.rank < cur_rank) {
                    degpool_add(&pools[s.rank], &s);
                    if (s.rank < best_rank) best_rank = s.rank;
                    collected_this_level++;
                    if (best_rank <= target_rank) break;
                    /* Continue walking! Do NOT stop early — cascades often jump 2-3 ranks! */
                    if (s.rank < cur_rank - 1) continue;
                    if (st > 600) break;
                }
            }
            if (best_rank <= target_rank) break;
            if (pools[cur_rank - 1].sz >= target_collect && collected_this_level >= target_collect * 2) break;
        }
        if (best_rank <= target_rank) break;
        int nxt = cur_rank - 1;
        while (nxt > best_rank && pools[nxt].sz == 0) nxt--;
        if (pools[nxt].sz == 0) break;
        cur_rank = nxt;
        int max_deg = 0, sum_deg = 0;
        for (int i = 0; i < pools[cur_rank].sz; i++) {
            if (pools[cur_rank].degs[i] > max_deg) max_deg = pools[cur_rank].degs[i];
            sum_deg += pools[cur_rank].degs[i];
        }
        printf("  [%s] rank=%2d (pool=%3d, max_deg=%3d, avg_deg=%.1f, best=%2d, steps=%lld)\n",
               label, cur_rank, pools[cur_rank].sz, max_deg,
               (double)sum_deg / pools[cur_rank].sz, best_rank, total_steps);
        fflush(stdout);
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
    Scheme16 best = pools[best_rank].items[0];
    int ok = verify_scheme(&best);
    printf("%-12s start=%2d -> best=%2d (target=%2d) | verify=%s | steps=%lld | time=%.3fs\n",
           label, start.rank, best.rank, target_rank, ok ? "PASS" : "FAIL", total_steps, elapsed);
    free(pools);
    return best;
}

int main(void) {
    Scheme16 s, b;
    init_standard(&s, 4, 4, 4);
    b = degree_beam_search("<4,4,4>", s, 47, 384, 3000, 1500);
    if (b.rank <= 47) {
        FILE *fp = fopen("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/scheme_444_47.txt", "w");
        if (fp) {
            fprintf(fp, "%d\n", b.rank);
            for (int i = 0; i < b.rank; i++)
                fprintf(fp, "%u %u %u\n", b.u[i], b.v[i], b.w[i]);
            fclose(fp);
        }
        printf("SAVED EXACT <4,4,4> RANK-%d SCHEME!\n", b.rank);
    }
    return 0;
}
