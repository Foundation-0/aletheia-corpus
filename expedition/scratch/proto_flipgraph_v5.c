#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_RANK 72
#define MAX_MOVES 2048
#define POOL_CAP 256

typedef struct {
    int m, n, p;
    int rank;
    uint16_t u[MAX_RANK];
    uint16_t v[MAX_RANK];
    uint16_t w[MAX_RANK];
} Scheme16;

static uint64_t rng_state = 0x243f6a8885a308d3ULL;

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

static int verify_scheme(const Scheme16 *s) {
    for (int a = 0; a < s->m; a++) {
        for (int b = 0; b < s->n; b++) {
            uint16_t bit1 = (uint16_t)(1u << (a * s->n + b));
            for (int c = 0; c < s->n; c++) {
                for (int d = 0; d < s->p; d++) {
                    uint16_t bit2 = (uint16_t)(1u << (c * s->p + d));
                    uint16_t acc = 0;
                    for (int r = 0; r < s->rank; r++) {
                        if ((s->u[r] & bit1) && (s->v[r] & bit2)) acc ^= s->w[r];
                    }
                    uint16_t expected = (b == c) ? (uint16_t)(1u << (a * s->p + d)) : 0u;
                    if (acc != expected) return 0;
                }
            }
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

/* Standard(2x2x2) kron Strassen(2x2x2) = rank 56 exact <4,4,4> with rich shared factors! */
static void init_std_kron_strassen_444(Scheme16 *s) {
    const uint16_t su[7] = {9, 12, 1, 8, 3, 5, 10};
    const uint16_t sv[7] = {9, 1, 10, 5, 8, 3, 12};
    const uint16_t sw[7] = {9, 12, 10, 5, 3, 8, 1};
    s->m = 4; s->n = 4; s->p = 4;
    s->rank = 0;
    for (int i1 = 0; i1 < 2; i1++)
    for (int j1 = 0; j1 < 2; j1++)
    for (int k1 = 0; k1 < 2; k1++) {
        for (int r2 = 0; r2 < 7; r2++) {
            uint16_t u = 0, v = 0, w = 0;
            for (int a2 = 0; a2 < 2; a2++) for (int b2 = 0; b2 < 2; b2++) {
                int k2 = 2 * a2 + b2;
                if ((su[r2] >> k2) & 1) u |= (uint16_t)(1u << ((2*i1 + a2)*4 + (2*j1 + b2)));
                if ((sv[r2] >> k2) & 1) v |= (uint16_t)(1u << ((2*j1 + a2)*4 + (2*k1 + b2)));
                if ((sw[r2] >> k2) & 1) w |= (uint16_t)(1u << ((2*i1 + a2)*4 + (2*k1 + b2)));
            }
            s->u[s->rank] = u; s->v[s->rank] = v; s->w[s->rank] = w;
            s->rank++;
        }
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
            } else {
                i++;
            }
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

/* Check 1-step reduction across shared-factor triples AND take random flip if none! */
typedef struct { uint8_t i, j, mode; } Move;

static inline int flip_step(Scheme16 *s) {
    Move moves[MAX_MOVES];
    int nm = 0;
    int R = s->rank;
    const uint16_t *u = s->u, *v = s->v, *w = s->w;
    for (int i = 0; i < R; i++) {
        uint16_t ui = u[i], vi = v[i], wi = w[i];
        for (int j = i + 1; j < R; j++) {
            if (ui == u[j]) moves[nm++] = (Move){(uint8_t)i, (uint8_t)j, 0};
            if (vi == v[j]) moves[nm++] = (Move){(uint8_t)i, (uint8_t)j, 1};
            if (wi == w[j]) moves[nm++] = (Move){(uint8_t)i, (uint8_t)j, 2};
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

static int targeted_plus(Scheme16 *s) {
    if (s->rank + 1 >= MAX_RANK) return 0;
    int R = s->rank;
    for (int tries = 0; tries < 80; tries++) {
        int i = (int)(xorshift64() % (uint64_t)R);
        int j = (int)(xorshift64() % (uint64_t)(R - 1));
        if (j >= i) j++;
        uint16_t ui = s->u[i], vi = s->v[i], wi = s->w[i];
        uint16_t uj = s->u[j], vj = s->v[j], wj = s->w[j];
        if (ui == uj || vi == vj || wi == wj) continue;
        uint16_t xu = ui ^ uj, xv = vi ^ vj, xw = wi ^ wj;
        int mode = -1;
        for (int m = 0; m < R; m++) {
            if (m == i || m == j) continue;
            if (s->u[m] == xu) { mode = 0; break; }
            if (s->v[m] == xv) { mode = 1; break; }
            if (s->w[m] == xw) { mode = 2; break; }
        }
        if (mode < 0 && tries < 60) continue;
        if (mode < 0) mode = (int)(xorshift64() % 3ULL);
        int k = s->rank++;
        if (mode == 0) {
            s->u[i] = xu; s->v[i] = vi; s->w[i] = wi;
            s->u[j] = uj; s->v[j] = xv; s->w[j] = wi;
            s->u[k] = uj; s->v[k] = vj; s->w[k] = xw;
        } else if (mode == 1) {
            s->u[i] = ui; s->v[i] = xv; s->w[i] = wi;
            s->u[j] = ui; s->v[j] = vj; s->w[j] = xw;
            s->u[k] = xu; s->v[k] = vj; s->w[k] = wj;
        } else {
            s->u[i] = ui; s->v[i] = vi; s->w[i] = xw;
            s->u[j] = xu; s->v[j] = vi; s->w[j] = wj;
            s->u[k] = uj; s->v[k] = xv; s->w[k] = wj;
        }
        reduce_scheme(s);
        return 1;
    }
    return 0;
}

typedef struct {
    Scheme16 items[POOL_CAP];
    uint64_t hashes[POOL_CAP];
    int sz;
} Pool;

static void pool_add(Pool *p, const Scheme16 *s) {
    uint64_t h = scheme_hash(s);
    for (int i = 0; i < p->sz; i++) if (p->hashes[i] == h) return;
    if (p->sz < POOL_CAP) {
        p->items[p->sz] = *s;
        p->hashes[p->sz] = h;
        p->sz++;
    } else {
        int slot = (int)(xorshift64() % (uint64_t)POOL_CAP);
        p->items[slot] = *s;
        p->hashes[slot] = h;
    }
}

static Scheme16 level_beam_search(const char *label, Scheme16 start, int target_rank,
                                  int beam_w, int walk_len, int walks_per_level) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    Pool *pools = (Pool *)calloc(MAX_RANK + 1, sizeof(Pool));
    pool_add(&pools[start.rank], &start);
    int cur_rank = start.rank;
    int best_rank = start.rank;
    long long total_steps = 0;

    while (cur_rank > target_rank) {
        Pool *cp = &pools[cur_rank];
        if (cp->sz == 0) {
            cur_rank++;
            if (cur_rank > start.rank) break;
            continue;
        }
        int found_lower = 0;
        int max_w = (cur_rank <= target_rank + 3) ? (walks_per_level * 3) : walks_per_level;
        int wlen = (cur_rank <= target_rank + 3) ? (walk_len * 2) : walk_len;
        for (int w = 0; w < max_w; w++) {
            Scheme16 s = cp->items[w % cp->sz];
            /* If stuck at low rank, try targeted plus kick on half the walks after first quarter */
            if (cur_rank <= target_rank + 3 && w >= max_w / 4 && (w & 1)) {
                targeted_plus(&s);
            }
            for (int st = 0; st < wlen; st++) {
                total_steps++;
                if (!flip_step(&s)) {
                    if (s.rank <= cur_rank && !targeted_plus(&s)) break;
                }
                if (s.rank < cur_rank) {
                    pool_add(&pools[s.rank], &s);
                    if (s.rank < best_rank) best_rank = s.rank;
                    found_lower = 1;
                    if (best_rank <= target_rank) break;
                    /* Allow continuing walk if it cascades further, stop after reaching lower rank */
                    if (pools[cur_rank - 1].sz >= beam_w) break;
                }
            }
            if (best_rank <= target_rank) break;
            if (pools[cur_rank - 1].sz >= beam_w) break;
        }
        if (best_rank <= target_rank) break;
        if (found_lower) {
            int nxt = cur_rank - 1;
            while (nxt > best_rank && pools[nxt].sz == 0) nxt--;
            cur_rank = nxt;
            printf("  [%s] rank=%d (pool=%d, best=%d, steps=%lld)\n",
                   label, cur_rank, pools[cur_rank].sz, best_rank, total_steps);
            fflush(stdout);
        } else {
            break;
        }
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
    Scheme16 best = pools[best_rank].items[0];
    int ok = verify_scheme(&best);
    printf("%-14s start=%2d -> best=%2d (target=%2d) | verify=%s | steps=%lld | time=%.3fs\n",
           label, start.rank, best.rank, target_rank, ok ? "PASS" : "FAIL", total_steps, elapsed);
    free(pools);
    return best;
}

int main(void) {
    Scheme16 s, b;
    init_std_kron_strassen_444(&s);
    b = level_beam_search("<4,4,4> 8x7", s, 47, 128, 2500, 1500);
    if (b.rank <= 47) {
        FILE *fp = fopen("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/scheme_444_47.txt", "w");
        if (fp) {
            fprintf(fp, "%d\n", b.rank);
            for (int i = 0; i < b.rank; i++)
                fprintf(fp, "%u %u %u\n", b.u[i], b.v[i], b.w[i]);
            fclose(fp);
        }
    }
    init_standard(&s, 3, 3, 4);
    level_beam_search("<3,3,4> std", s, 29, 128, 2000, 1500);
    init_standard(&s, 3, 4, 4);
    level_beam_search("<3,4,4> std", s, 38, 128, 2500, 2000);
    return 0;
}
