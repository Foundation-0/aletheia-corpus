#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_RANK 72
#define MAX_MOVES 2048
#define BEAM_CAP 256

typedef struct {
    int m, n, p;
    int rank;
    uint64_t u[MAX_RANK];
    uint64_t v[MAX_RANK];
    uint64_t w[MAX_RANK];
} Scheme;

static uint64_t rng_state = 0x517cc1b727220a95ULL;

static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

static uint64_t scheme_hash(const Scheme *s) {
    /* Order-independent hash over terms */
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

typedef struct { uint8_t i, j, mode; } Move;

/* Fast flip step WITH immediate 1-step reduction detection! */
static int flip_step_greedy(Scheme *s) {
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

    /* Check if any move immediately triggers a reduction (i.e. creates a matching pair with some k)! */
    for (int m = 0; m < nm; m++) {
        int i = moves[m].i, j = moves[m].j, mode = moves[m].mode;
        if (mode == 0) {
            uint64_t nv = s->v[i] ^ s->v[j];
            uint64_t nw = s->w[i] ^ s->w[j];
            for (int k = 0; k < R; k++) {
                if (k == i || k == j) continue;
                /* dir 0: (ui, nv, wi) & (ui, vj, nw) */
                if ((s->u[k] == s->u[i] && s->v[k] == nv) || (s->v[k] == nv && s->w[k] == s->w[i]) ||
                    (s->u[k] == s->u[j] && s->w[k] == nw) || (s->v[k] == s->v[j] && s->w[k] == nw)) {
                    s->v[i] = nv; s->w[j] = nw; reduce_scheme(s); return 1;
                }
                /* dir 1: (ui, vi, nw) & (ui, nv, wj) */
                if ((s->u[k] == s->u[i] && s->w[k] == nw) || (s->v[k] == s->v[i] && s->w[k] == nw) ||
                    (s->u[k] == s->u[j] && s->v[k] == nv) || (s->v[k] == nv && s->w[k] == s->w[j])) {
                    s->v[j] = nv; s->w[i] = nw; reduce_scheme(s); return 1;
                }
            }
        } else if (mode == 1) {
            uint64_t nu = s->u[i] ^ s->u[j];
            uint64_t nw = s->w[i] ^ s->w[j];
            for (int k = 0; k < R; k++) {
                if (k == i || k == j) continue;
                if ((s->u[k] == nu && s->v[k] == s->v[i]) || (s->u[k] == nu && s->w[k] == s->w[i]) ||
                    (s->u[k] == s->u[j] && s->w[k] == nw) || (s->v[k] == s->v[j] && s->w[k] == nw)) {
                    s->u[i] = nu; s->w[j] = nw; reduce_scheme(s); return 1;
                }
                if ((s->u[k] == s->u[i] && s->w[k] == nw) || (s->v[k] == s->v[i] && s->w[k] == nw) ||
                    (s->u[k] == nu && s->v[k] == s->v[j]) || (s->u[k] == nu && s->w[k] == s->w[j])) {
                    s->u[j] = nu; s->w[i] = nw; reduce_scheme(s); return 1;
                }
            }
        } else {
            uint64_t nu = s->u[i] ^ s->u[j];
            uint64_t nv = s->v[i] ^ s->v[j];
            for (int k = 0; k < R; k++) {
                if (k == i || k == j) continue;
                if ((s->u[k] == nu && s->v[k] == s->v[i]) || (s->u[k] == nu && s->w[k] == s->w[i]) ||
                    (s->u[k] == s->u[j] && s->v[k] == nv) || (s->v[k] == nv && s->w[k] == s->w[j])) {
                    s->u[i] = nu; s->v[j] = nv; reduce_scheme(s); return 1;
                }
                if ((s->u[k] == s->u[i] && s->v[k] == nv) || (s->v[k] == nv && s->w[k] == s->w[i]) ||
                    (s->u[k] == nu && s->v[k] == s->v[j]) || (s->u[k] == nu && s->w[k] == s->w[j])) {
                    s->u[j] = nu; s->v[i] = nv; reduce_scheme(s); return 1;
                }
            }
        }
    }

    /* Otherwise take a random flip */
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

static Scheme beam_search(const char *label, Scheme start, int target_rank, int beam_width, int walk_len, int max_walks_per_level) {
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
        for (int w = 0; w < max_walks_per_level && nxt_sz < beam_width; w++) {
            Scheme s = cur_beam[w % cur_sz];
            for (int st = 0; st < walk_len; st++) {
                total_steps++;
                if (!flip_step_greedy(&s)) break;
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
        if (nxt_sz == 0) break;
        Scheme *tmp = cur_beam; cur_beam = nxt_beam; nxt_beam = tmp;
        cur_sz = nxt_sz;
        cur_rank = min_found;
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
    Scheme best = cur_beam[0];
    int ok = verify_scheme(&best);
    printf("%-10s start=%2d -> best=%2d (target=%2d) | verify=%s | steps=%lld | time=%.3fs\n",
           label, start.rank, best.rank, target_rank, ok ? "PASS" : "FAIL", total_steps, elapsed);
    free(cur_beam);
    free(nxt_beam);
    return best;
}

int main(void) {
    Scheme s;
    init_standard(&s, 3, 3, 4); beam_search("<3,3,4>", s, 29, 128, 1500, 3000);
    init_standard(&s, 3, 4, 4); beam_search("<3,4,4>", s, 38, 128, 2000, 4000);
    init_standard(&s, 4, 4, 4);
    Scheme b444 = beam_search("<4,4,4>", s, 47, 256, 3000, 8000);
    if (b444.rank <= 47) {
        FILE *fp = fopen("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/scheme_444_47.txt", "w");
        if (fp) {
            fprintf(fp, "%d\n", b444.rank);
            for (int i = 0; i < b444.rank; i++) {
                fprintf(fp, "%llu %llu %llu\n",
                        (unsigned long long)b444.u[i],
                        (unsigned long long)b444.v[i],
                        (unsigned long long)b444.w[i]);
            }
            fclose(fp);
        }
    }
    return 0;
}
