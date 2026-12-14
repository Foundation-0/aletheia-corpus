#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_RANK 96

typedef struct {
    int m, n, p;
    int rank;
    uint64_t u[MAX_RANK];
    uint64_t v[MAX_RANK];
    uint64_t w[MAX_RANK];
} Scheme;

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;

static uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

static int verify_scheme(const Scheme *s) {
    int mn = s->m * s->n;
    int np = s->n * s->p;
    for (int a = 0; a < s->m; a++) {
        for (int b = 0; b < s->n; b++) {
            int p1 = a * s->n + b;
            uint64_t bit1 = 1ULL << p1;
            for (int c = 0; c < s->n; c++) {
                for (int d = 0; d < s->p; d++) {
                    int p2 = c * s->p + d;
                    uint64_t bit2 = 1ULL << p2;
                    uint64_t acc = 0;
                    for (int r = 0; r < s->rank; r++) {
                        if ((s->u[r] & bit1) && (s->v[r] & bit2)) {
                            acc ^= s->w[r];
                        }
                    }
                    uint64_t expected = (b == c) ? (1ULL << (a * s->p + d)) : 0ULL;
                    if (acc != expected) {
                        (void)mn; (void)np;
                        return 0;
                    }
                }
            }
        }
    }
    return 1;
}

static void init_standard(Scheme *s, int m, int n, int p) {
    s->m = m; s->n = n; s->p = p;
    s->rank = 0;
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < n; j++) {
            for (int k = 0; k < p; k++) {
                s->u[s->rank] = 1ULL << (i * n + j);
                s->v[s->rank] = 1ULL << (j * p + k);
                s->w[s->rank] = 1ULL << (i * p + k);
                s->rank++;
            }
        }
    }
}

static void init_strassen_444(Scheme *s) {
    /* Strassen 2x2x2 over F2: bit (2i+j) */
    const uint64_t su[7] = {
        (1u<<0)|(1u<<3), /* A00+A11 */
        (1u<<2)|(1u<<3), /* A10+A11 */
        (1u<<0),         /* A00 */
        (1u<<3),         /* A11 */
        (1u<<0)|(1u<<1), /* A00+A01 */
        (1u<<2)|(1u<<0), /* A10+A00 */
        (1u<<1)|(1u<<3)  /* A01+A11 */
    };
    const uint64_t sv[7] = {
        (1u<<0)|(1u<<3), /* B00+B11 */
        (1u<<0),         /* B00 */
        (1u<<1)|(1u<<3), /* B01+B11 */
        (1u<<2)|(1u<<0), /* B10+B00 */
        (1u<<3),         /* B11 */
        (1u<<0)|(1u<<1), /* B00+B01 */
        (1u<<2)|(1u<<3)  /* B10+B11 */
    };
    const uint64_t sw[7] = {
        (1u<<0)|(1u<<3), /* C00, C11 */
        (1u<<2)|(1u<<3), /* C10, C11 */
        (1u<<1)|(1u<<3), /* C01, C11 */
        (1u<<0)|(1u<<2), /* C00, C10 */
        (1u<<0)|(1u<<1), /* C00, C01 */
        (1u<<3),         /* C11 */
        (1u<<0)          /* C00 */
    };
    s->m = 4; s->n = 4; s->p = 4;
    s->rank = 0;
    for (int r1 = 0; r1 < 7; r1++) {
        for (int r2 = 0; r2 < 7; r2++) {
            uint64_t u = 0, v = 0, w = 0;
            for (int a1 = 0; a1 < 2; a1++) for (int b1 = 0; b1 < 2; b1++) {
                if (!((su[r1] >> (2*a1+b1)) & 1ULL)) continue;
                for (int a2 = 0; a2 < 2; a2++) for (int b2 = 0; b2 < 2; b2++) {
                    if ((su[r2] >> (2*a2+b2)) & 1ULL) {
                        u |= 1ULL << ((2*a1 + a2)*4 + (2*b1 + b2));
                    }
                }
            }
            for (int a1 = 0; a1 < 2; a1++) for (int b1 = 0; b1 < 2; b1++) {
                if (!((sv[r1] >> (2*a1+b1)) & 1ULL)) continue;
                for (int a2 = 0; a2 < 2; a2++) for (int b2 = 0; b2 < 2; b2++) {
                    if ((sv[r2] >> (2*a2+b2)) & 1ULL) {
                        v |= 1ULL << ((2*a1 + a2)*4 + (2*b1 + b2));
                    }
                }
            }
            for (int a1 = 0; a1 < 2; a1++) for (int b1 = 0; b1 < 2; b1++) {
                if (!((sw[r1] >> (2*a1+b1)) & 1ULL)) continue;
                for (int a2 = 0; a2 < 2; a2++) for (int b2 = 0; b2 < 2; b2++) {
                    if ((sw[r2] >> (2*a2+b2)) & 1ULL) {
                        w |= 1ULL << ((2*a1 + a2)*4 + (2*b1 + b2));
                    }
                }
            }
            s->u[s->rank] = u;
            s->v[s->rank] = v;
            s->w[s->rank] = w;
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
        /* Remove zero terms */
        for (int i = 0; i < s->rank; ) {
            if (s->u[i] == 0 || s->v[i] == 0 || s->w[i] == 0) {
                delete_term(s, i);
                changed = 1;
                reduced = 1;
            } else {
                i++;
            }
        }
        /* Merge pairs matching on 2 modes */
        for (int i = 0; i < s->rank && !changed; i++) {
            for (int j = i + 1; j < s->rank; j++) {
                if (s->u[i] == s->u[j] && s->v[i] == s->v[j]) {
                    s->w[i] ^= s->w[j];
                    delete_term(s, j);
                    changed = 1; reduced = 1; break;
                }
                if (s->u[i] == s->u[j] && s->w[i] == s->w[j]) {
                    s->v[i] ^= s->v[j];
                    delete_term(s, j);
                    changed = 1; reduced = 1; break;
                }
                if (s->v[i] == s->v[j] && s->w[i] == s->w[j]) {
                    s->u[i] ^= s->u[j];
                    delete_term(s, j);
                    changed = 1; reduced = 1; break;
                }
            }
        }
    }
    return reduced;
}

typedef struct { uint8_t i, j, mode; } Move;

static int flip_step(Scheme *s) {
    Move moves[MAX_RANK * 8];
    int nm = 0;
    for (int i = 0; i < s->rank; i++) {
        for (int j = i + 1; j < s->rank; j++) {
            if (s->u[i] == s->u[j] && nm < (int)(sizeof(moves)/sizeof(moves[0]))) {
                moves[nm++] = (Move){(uint8_t)i, (uint8_t)j, 0};
            }
            if (s->v[i] == s->v[j] && nm < (int)(sizeof(moves)/sizeof(moves[0]))) {
                moves[nm++] = (Move){(uint8_t)i, (uint8_t)j, 1};
            }
            if (s->w[i] == s->w[j] && nm < (int)(sizeof(moves)/sizeof(moves[0]))) {
                moves[nm++] = (Move){(uint8_t)i, (uint8_t)j, 2};
            }
        }
    }
    if (nm == 0) return 0;
    Move mv = moves[xorshift64() % (uint64_t)nm];
    int dir = (int)(xorshift64() & 1ULL);
    int i = mv.i, j = mv.j;
    if (mv.mode == 0) {
        /* u[i] == u[j] */
        if (dir == 0) { s->v[i] ^= s->v[j]; s->w[j] ^= s->w[i]; }
        else          { s->v[j] ^= s->v[i]; s->w[i] ^= s->w[j]; }
    } else if (mv.mode == 1) {
        /* v[i] == v[j] */
        if (dir == 0) { s->u[i] ^= s->u[j]; s->w[j] ^= s->w[i]; }
        else          { s->u[j] ^= s->u[i]; s->w[i] ^= s->w[j]; }
    } else {
        /* w[i] == w[j] */
        if (dir == 0) { s->u[i] ^= s->u[j]; s->v[j] ^= s->v[i]; }
        else          { s->u[j] ^= s->u[i]; s->v[i] ^= s->v[j]; }
    }
    reduce_scheme(s);
    return 1;
}

static void search_target(const char *label, Scheme start, int target_rank, int max_restarts, int steps_per_restart) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    if (!verify_scheme(&start)) {
        printf("%s: INVALID START SCHEME!\n", label);
        return;
    }
    Scheme best = start;
    int total_steps = 0;
    for (int r = 0; r < max_restarts && best.rank > target_rank; r++) {
        Scheme cur = best;
        for (int st = 0; st < steps_per_restart; st++) {
            total_steps++;
            if (!flip_step(&cur)) break;
            if (cur.rank < best.rank) {
                best = cur;
                if (best.rank <= target_rank) break;
            }
        }
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
    int ok = verify_scheme(&best);
    printf("%-10s start=%2d -> best=%2d (target=%2d) | verify=%s | steps=%d | time=%.3fs\n",
           label, start.rank, best.rank, target_rank, ok ? "PASS" : "FAIL", total_steps, elapsed);
}

int main(void) {
    Scheme s;
    init_standard(&s, 2, 2, 2); search_target("<2,2,2>", s, 7, 50, 2000);
    init_standard(&s, 2, 2, 3); search_target("<2,2,3>", s, 11, 100, 3000);
    init_standard(&s, 2, 3, 3); search_target("<2,3,3>", s, 15, 200, 5000);
    init_standard(&s, 3, 3, 3); search_target("<3,3,3>", s, 23, 300, 8000);
    init_standard(&s, 3, 3, 4); search_target("<3,3,4>", s, 29, 400, 15000);
    init_strassen_444(&s);      search_target("<4,4,4>", s, 47, 500, 25000);
    return 0;
}
