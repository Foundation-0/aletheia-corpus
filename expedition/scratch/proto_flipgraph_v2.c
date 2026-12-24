#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_RANK 96
#define MAX_MOVES 4096

typedef struct {
    int m, n, p;
    int rank;
    uint64_t u[MAX_RANK];
    uint64_t v[MAX_RANK];
    uint64_t w[MAX_RANK];
} Scheme;

static uint64_t rng_state = 0x243f6a8885a308d3ULL;

static uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

static int verify_scheme(const Scheme *s) {
    for (int a = 0; a < s->m; a++) {
        for (int b = 0; b < s->n; b++) {
            uint64_t bit1 = 1ULL << (a * s->n + b);
            for (int c = 0; c < s->n; c++) {
                for (int d = 0; d < s->p; d++) {
                    uint64_t bit2 = 1ULL << (c * s->p + d);
                    uint64_t acc = 0;
                    for (int r = 0; r < s->rank; r++) {
                        if ((s->u[r] & bit1) && (s->v[r] & bit2)) {
                            acc ^= s->w[r];
                        }
                    }
                    uint64_t expected = (b == c) ? (1ULL << (a * s->p + d)) : 0ULL;
                    if (acc != expected) return 0;
                }
            }
        }
    }
    return 1;
}

static void init_standard(Scheme *s, int m, int n, int p) {
    s->m = m; s->n = n; s->p = p;
    s->rank = 0;
    for (int i = 0; i < m; i++)
        for (int j = 0; j < n; j++)
            for (int k = 0; k < p; k++) {
                s->u[s->rank] = 1ULL << (i * n + j);
                s->v[s->rank] = 1ULL << (j * p + k);
                s->w[s->rank] = 1ULL << (i * p + k);
                s->rank++;
            }
}

static void init_strassen_444(Scheme *s) {
    const uint64_t su[7] = {9, 12, 1, 8, 3, 5, 10};
    const uint64_t sv[7] = {9, 1, 10, 5, 8, 3, 12};
    const uint64_t sw[7] = {9, 12, 10, 5, 3, 8, 1};
    s->m = 4; s->n = 4; s->p = 4;
    s->rank = 0;
    for (int r1 = 0; r1 < 7; r1++) {
        for (int r2 = 0; r2 < 7; r2++) {
            uint64_t u = 0, v = 0, w = 0;
            for (int a1 = 0; a1 < 2; a1++) for (int b1 = 0; b1 < 2; b1++) {
                int k1 = 2 * a1 + b1;
                for (int a2 = 0; a2 < 2; a2++) for (int b2 = 0; b2 < 2; b2++) {
                    int k2 = 2 * a2 + b2;
                    int pos = (2 * a1 + a2) * 4 + (2 * b1 + b2);
                    if (((su[r1] >> k1) & 1) && ((su[r2] >> k2) & 1)) u |= 1ULL << pos;
                    if (((sv[r1] >> k1) & 1) && ((sv[r2] >> k2) & 1)) v |= 1ULL << pos;
                    if (((sw[r1] >> k1) & 1) && ((sw[r2] >> k2) & 1)) w |= 1ULL << pos;
                }
            }
            s->u[s->rank] = u; s->v[s->rank] = v; s->w[s->rank] = w;
            s->rank++;
        }
    }
}

static void delete_term(Scheme *s, int idx) {
    s->rank--;
    s->u[idx] = s->u[s->rank];
    s->v[idx] = s->v[s->rank];
    s->w[idx] = s->w[s->rank];
}

static int reduce_scheme(Scheme *s) {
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
            for (int j = i + 1; j < s->rank; j++) {
                if (s->u[i] == s->u[j] && s->v[i] == s->v[j]) {
                    s->w[i] ^= s->w[j]; delete_term(s, j);
                    changed = 1; reduced = 1; break;
                }
                if (s->u[i] == s->u[j] && s->w[i] == s->w[j]) {
                    s->v[i] ^= s->v[j]; delete_term(s, j);
                    changed = 1; reduced = 1; break;
                }
                if (s->v[i] == s->v[j] && s->w[i] == s->w[j]) {
                    s->u[i] ^= s->u[j]; delete_term(s, j);
                    changed = 1; reduced = 1; break;
                }
            }
        }
    }
    return reduced;
}

/* Kauers-Moosbauer plus move: rank R -> R+1 (creates shared factors across modes!) */
static int plus_move(Scheme *s) {
    if (s->rank + 1 >= MAX_RANK || s->rank < 2) return 0;
    for (int tries = 0; tries < 20; tries++) {
        int i = (int)(xorshift64() % (uint64_t)s->rank);
        int j = (int)(xorshift64() % (uint64_t)(s->rank - 1));
        if (j >= i) j++;
        if (s->u[i] == s->u[j] || s->v[i] == s->v[j] || s->w[i] == s->w[j]) continue;
        uint64_t ui = s->u[i], vi = s->v[i], wi = s->w[i];
        uint64_t uj = s->u[j], vj = s->v[j], wj = s->w[j];
        int perm = (int)(xorshift64() % 3ULL);
        int k = s->rank++;
        if (perm == 0) {
            /* (ui^uj) vi wi + uj (vi^vj) wi + uj vj (wi^wj) */
            s->u[i] = ui ^ uj; s->v[i] = vi;      s->w[i] = wi;
            s->u[j] = uj;      s->v[j] = vi ^ vj; s->w[j] = wi;
            s->u[k] = uj;      s->v[k] = vj;      s->w[k] = wi ^ wj;
        } else if (perm == 1) {
            /* ui (vi^vj) wi + ui vj (wi^wj) + (ui^uj) vj wj */
            s->u[i] = ui;      s->v[i] = vi ^ vj; s->w[i] = wi;
            s->u[j] = ui;      s->v[j] = vj;      s->w[j] = wi ^ wj;
            s->u[k] = ui ^ uj; s->v[k] = vj;      s->w[k] = wj;
        } else {
            /* ui vi (wi^wj) + (ui^uj) vi wj + uj (vi^vj) wj */
            s->u[i] = ui;      s->v[i] = vi;      s->w[i] = wi ^ wj;
            s->u[j] = ui ^ uj; s->v[j] = vi;      s->w[j] = wj;
            s->u[k] = uj;      s->v[k] = vi ^ vj; s->w[k] = wj;
        }
        reduce_scheme(s);
        return 1;
    }
    return 0;
}

typedef struct { uint8_t i, j, mode; } Move;

static int flip_step(Scheme *s) {
    Move moves[MAX_MOVES];
    int nm = 0;
    for (int i = 0; i < s->rank; i++) {
        for (int j = i + 1; j < s->rank; j++) {
            if (s->u[i] == s->u[j] && nm < MAX_MOVES) moves[nm++] = (Move){(uint8_t)i, (uint8_t)j, 0};
            if (s->v[i] == s->v[j] && nm < MAX_MOVES) moves[nm++] = (Move){(uint8_t)i, (uint8_t)j, 1};
            if (s->w[i] == s->w[j] && nm < MAX_MOVES) moves[nm++] = (Move){(uint8_t)i, (uint8_t)j, 2};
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
    reduce_scheme(s);
    return 1;
}

static Scheme search_with_plus(const char *label, Scheme start, int target_rank, int max_epochs, int steps_per_epoch, int allow_plus) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    if (!verify_scheme(&start)) {
        printf("%s: INVALID START!\n", label);
        return start;
    }
    /* Small pool of diverse best schemes */
    Scheme pool[32];
    int pool_sz = 1;
    pool[0] = start;
    int best_rank = start.rank;
    long long total_steps = 0;

    for (int ep = 0; ep < max_epochs && best_rank > target_rank; ep++) {
        Scheme cur = pool[xorshift64() % (uint64_t)pool_sz];
        if (allow_plus && (ep % 3 == 1 || cur.rank == best_rank)) {
            /* If no flips or periodic kick, apply 1 plus move */
            int has_flip = 0;
            for (int i = 0; i < cur.rank && !has_flip; i++)
                for (int j = i + 1; j < cur.rank && !has_flip; j++)
                    if (cur.u[i] == cur.u[j] || cur.v[i] == cur.v[j] || cur.w[i] == cur.w[j]) has_flip = 1;
            if (!has_flip || (allow_plus && (ep % 4 == 2))) {
                plus_move(&cur);
            }
        }
        for (int st = 0; st < steps_per_epoch; st++) {
            total_steps++;
            if (!flip_step(&cur)) {
                if (allow_plus && cur.rank <= best_rank + 1) {
                    if (!plus_move(&cur)) break;
                } else {
                    break;
                }
            }
            if (cur.rank < best_rank) {
                best_rank = cur.rank;
                pool[0] = cur;
                pool_sz = 1;
                if (best_rank <= target_rank) break;
            } else if (cur.rank == best_rank && (st % 500 == 499)) {
                if (pool_sz < 32) {
                    pool[pool_sz++] = cur;
                } else {
                    pool[xorshift64() % 32ULL] = cur;
                }
            }
        }
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
    int ok = verify_scheme(&pool[0]);
    printf("%-14s start=%2d -> best=%2d (target=%2d) | verify=%s | steps=%lld | time=%.3fs\n",
           label, start.rank, pool[0].rank, target_rank, ok ? "PASS" : "FAIL", total_steps, elapsed);
    return pool[0];
}

int main(void) {
    Scheme s, res;
    /* 1. <4,4,4> from Standard(64) pure flip-graph! */
    init_standard(&s, 4, 4, 4);
    res = search_with_plus("<4,4,4> std", s, 47, 400, 30000, 1);
    if (res.rank <= 47) {
        printf("  FOUND <4,4,4> rank=%d from standard!\n", res.rank);
    }
    /* 2. <4,4,4> from Strassen(49) + plus/flip! */
    init_strassen_444(&s);
    res = search_with_plus("<4,4,4> SxS", s, 47, 400, 30000, 1);
    if (res.rank <= 47) {
        printf("  FOUND <4,4,4> rank=%d from Strassen x Strassen!\n", res.rank);
    }
    /* 3. <3,3,4> target 29 */
    init_standard(&s, 3, 3, 4);
    search_with_plus("<3,3,4> std", s, 29, 300, 25000, 1);
    /* 4. <3,4,4> target 38 */
    init_standard(&s, 3, 4, 4);
    search_with_plus("<3,4,4> std", s, 38, 300, 25000, 1);
    return 0;
}
