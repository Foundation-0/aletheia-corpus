#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_RANK 72
#define MAX_MOVES 4096
#define BEAM_CAP 512

typedef struct {
    int m, n, p;
    int rank;
    uint64_t u[MAX_RANK];
    uint64_t v[MAX_RANK];
    uint64_t w[MAX_RANK];
} Scheme;

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;

static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

static uint64_t scheme_hash(const Scheme *s) {
    uint64_t h = 0;
    for (int i = 0; i < s->rank; i++) {
        uint64_t t = s->u[i] * 0x9e3779b97f4a7c15ULL
                   ^ s->v[i] * 0xbf58476d1ce4e5b9ULL
                   ^ s->w[i] * 0x94d049bb133111ebULL;
        t ^= t >> 31;
        t *= 0x369dea0f31a53f85ULL;
        h ^= t;
    }
    return h;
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
                        if ((s->u[r] & bit1) && (s->v[r] & bit2)) acc ^= s->w[r];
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

static inline void delete_term(Scheme *s, int idx) {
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
            uint64_t ui = s->u[i], vi = s->v[i], wi = s->w[i];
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

/* Targeted plus move: find (i, j) where ui^uj == u[m] (or v or w), bridging to existing term m! */
static int targeted_plus_move(Scheme *s) {
    if (s->rank + 1 >= MAX_RANK || s->rank < 3) return 0;
    int R = s->rank;
    /* Try up to 40 random pairs to find a bridge */
    for (int tries = 0; tries < 60; tries++) {
        int i = (int)(xorshift64() % (uint64_t)R);
        int j = (int)(xorshift64() % (uint64_t)(R - 1));
        if (j >= i) j++;
        uint64_t ui = s->u[i], vi = s->v[i], wi = s->w[i];
        uint64_t uj = s->u[j], vj = s->v[j], wj = s->w[j];
        if (ui == uj || vi == vj || wi == wj) continue;
        uint64_t xu = ui ^ uj, xv = vi ^ vj, xw = wi ^ wj;
        int mode = -1;
        for (int m = 0; m < R; m++) {
            if (m == i || m == j) continue;
            if (s->u[m] == xu) { mode = 0; break; }
            if (s->v[m] == xv) { mode = 1; break; }
            if (s->w[m] == xw) { mode = 2; break; }
        }
        if (mode < 0 && tries < 45) continue;
        if (mode < 0) mode = (int)(xorshift64() % 3ULL);
        int k = s->rank++;
        if (mode == 0) {
            /* (ui^uj) vi wi + uj (vi^vj) wi + uj vj (wi^wj) -> term i shares u with m! */
            s->u[i] = xu; s->v[i] = vi; s->w[i] = wi;
            s->u[j] = uj; s->v[j] = xv; s->w[j] = wi;
            s->u[k] = uj; s->v[k] = vj; s->w[k] = xw;
        } else if (mode == 1) {
            /* ui (vi^vj) wi + ui vj (wi^wj) + (ui^uj) vj wj -> term i shares v with m! */
            s->u[i] = ui; s->v[i] = xv; s->w[i] = wi;
            s->u[j] = ui; s->v[j] = vj; s->w[j] = xw;
            s->u[k] = xu; s->v[k] = vj; s->w[k] = wj;
        } else {
            /* ui vi (wi^wj) + (ui^uj) vi wj + uj (vi^vj) wj -> term i shares w with m! */
            s->u[i] = ui; s->v[i] = vi; s->w[i] = xw;
            s->u[j] = xu; s->v[j] = vi; s->w[j] = wj;
            s->u[k] = uj; s->v[k] = xv; s->w[k] = wj;
        }
        reduce_scheme(s);
        return 1;
    }
    return 0;
}

typedef struct { uint8_t i, j, mode; } Move;

static inline int flip_step_fast(Scheme *s) {
    Move moves[MAX_MOVES];
    int nm = 0;
    int R = s->rank;
    for (int i = 0; i < R; i++) {
        uint64_t ui = s->u[i], vi = s->v[i], wi = s->w[i];
        for (int j = i + 1; j < R; j++) {
            if (ui == s->u[j] && nm < MAX_MOVES) moves[nm++] = (Move){(uint8_t)i, (uint8_t)j, 0};
            if (vi == s->v[j] && nm < MAX_MOVES) moves[nm++] = (Move){(uint8_t)i, (uint8_t)j, 1};
            if (wi == s->w[j] && nm < MAX_MOVES) moves[nm++] = (Move){(uint8_t)i, (uint8_t)j, 2};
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
    /* Fast check: only call reduce_scheme if i or j collides with any k or becomes 0! */
    uint64_t ui = s->u[i], vi = s->v[i], wi = s->w[i];
    uint64_t uj = s->u[j], vj = s->v[j], wj = s->w[j];
    if (ui == 0 || vi == 0 || wi == 0 || uj == 0 || vj == 0 || wj == 0) {
        reduce_scheme(s);
        return 1;
    }
    for (int k = 0; k < R; k++) {
        if (k != i) {
            int eq = (s->u[k] == ui) + (s->v[k] == vi) + (s->w[k] == wi);
            if (eq >= 2) { reduce_scheme(s); return 1; }
        }
        if (k != j) {
            int eq = (s->u[k] == uj) + (s->v[k] == vj) + (s->w[k] == wj);
            if (eq >= 2) { reduce_scheme(s); return 1; }
        }
    }
    return 1;
}

static Scheme beam_search(const char *label, Scheme start, int target_rank,
                          int beam_width, int walk_len, int max_walks, int plus_on_stall) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    Scheme *cur_beam = (Scheme *)malloc(sizeof(Scheme) * (size_t)BEAM_CAP);
    Scheme *nxt_beam = (Scheme *)malloc(sizeof(Scheme) * (size_t)BEAM_CAP);
    uint64_t nxt_hashes[BEAM_CAP];
    cur_beam[0] = start;
    int cur_sz = 1;
    int cur_rank = start.rank;
    long long total_steps = 0;

    while (cur_rank > target_rank) {
        int nxt_sz = 0;
        int min_found = cur_rank;
        for (int w = 0; w < max_walks && nxt_sz < beam_width; w++) {
            Scheme s = cur_beam[w % cur_sz];
            if (plus_on_stall && (cur_rank <= target_rank + 2 || (w >= max_walks / 2 && nxt_sz == 0))) {
                /* Apply 1 or 2 targeted plus moves when stuck at low rank (e.g. Strassen 49 -> 50 -> 48 -> 47!) */
                targeted_plus_move(&s);
                if (w % 3 == 2) targeted_plus_move(&s);
            }
            for (int st = 0; st < walk_len; st++) {
                total_steps++;
                if (!flip_step_fast(&s)) {
                    if (plus_on_stall && s.rank <= cur_rank + 1) {
                        if (!targeted_plus_move(&s)) break;
                    } else break;
                }
                if (s.rank < cur_rank) {
                    if (s.rank < min_found) {
                        min_found = s.rank;
                        nxt_sz = 0;
                    }
                    if (s.rank == min_found) {
                        uint64_t h = scheme_hash(&s);
                        int dup = 0;
                        for (int k = 0; k < nxt_sz; k++) if (nxt_hashes[k] == h) { dup = 1; break; }
                        if (!dup && nxt_sz < beam_width) {
                            nxt_hashes[nxt_sz] = h;
                            nxt_beam[nxt_sz++] = s;
                        }
                    }
                    if (min_found <= target_rank) break;
                    break;
                }
            }
            if (min_found <= target_rank) break;
        }
        if (nxt_sz == 0) {
            /* If we stalled without plus_on_stall, break */
            break;
        }
        Scheme *tmp = cur_beam; cur_beam = nxt_beam; nxt_beam = tmp;
        cur_sz = nxt_sz;
        cur_rank = min_found;
        printf("  [%s] reached rank=%d (pool=%d, steps=%lld)\n", label, cur_rank, cur_sz, total_steps);
        fflush(stdout);
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
    Scheme best = cur_beam[0];
    int ok = verify_scheme(&best);
    printf("%-12s start=%2d -> best=%2d (target=%2d) | verify=%s | steps=%lld | time=%.3fs\n",
           label, start.rank, best.rank, target_rank, ok ? "PASS" : "FAIL", total_steps, elapsed);
    free(cur_beam);
    free(nxt_beam);
    return best;
}

int main(void) {
    Scheme s, b;
    init_strassen_444(&s);
    b = beam_search("<4,4,4> SxS", s, 47, 256, 4000, 12000, 1);
    if (b.rank <= 47) {
        FILE *fp = fopen("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/scheme_444_47.txt", "w");
        if (fp) {
            fprintf(fp, "%d\n", b.rank);
            for (int i = 0; i < b.rank; i++) {
                fprintf(fp, "%llu %llu %llu\n",
                        (unsigned long long)b.u[i],
                        (unsigned long long)b.v[i],
                        (unsigned long long)b.w[i]);
            }
            fclose(fp);
        }
        return 0;
    }
    init_standard(&s, 4, 4, 4);
    b = beam_search("<4,4,4> std", s, 47, 256, 4000, 12000, 1);
    if (b.rank <= 47) {
        FILE *fp = fopen("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/scheme_444_47.txt", "w");
        if (fp) {
            fprintf(fp, "%d\n", b.rank);
            for (int i = 0; i < b.rank; i++) {
                fprintf(fp, "%llu %llu %llu\n",
                        (unsigned long long)b.u[i],
                        (unsigned long long)b.v[i],
                        (unsigned long long)b.w[i]);
            }
            fclose(fp);
        }
    }
    return 0;
}
