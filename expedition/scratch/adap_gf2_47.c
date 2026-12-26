/*
 * Exact Arai-Ichikawa-Hukushima (2024) Adaptive Flip Graph Algorithm over F_2
 * WITH full Definition 2.6 GF(2) Gaussian-elimination clique reduction (handles |I| >= 2,3,4,...!)
 * + Definition 4.1 Plus transition + Algorithm 4 Edge Constraints.
 * Zero floats; exact 4096-entry verification.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXR 64

typedef struct {
    int R;
    uint32_t v[3][MAXR];      /* 16-bit bitmasks for 4x4 matrices */
    uint64_t adj[3][MAXR];    /* bit j set iff j!=i and v[m][j]==v[m][i] */
    uint64_t has_adj[3];      /* bit i set iff adj[m][i] != 0 */
} Scheme;

static uint64_t rng_s[2] = { 0x9e3779b97f4a7c15ULL, 0xd1b54a32d192ed03ULL };
static inline uint64_t xorshift128p(void) {
    uint64_t x = rng_s[0], y = rng_s[1];
    rng_s[0] = y;
    x ^= x << 23;
    rng_s[1] = x ^ y ^ (x >> 17) ^ (y >> 26);
    return rng_s[1] + y;
}

static void rebuild_adj(Scheme *s) {
    int R = s->R;
    for (int m = 0; m < 3; m++) {
        s->has_adj[m] = 0;
        for (int i = 0; i < R; i++) s->adj[m][i] = 0;
        for (int i = 0; i < R; i++) {
            uint32_t vi = s->v[m][i];
            for (int j = i + 1; j < R; j++) {
                if (s->v[m][j] == vi) {
                    s->adj[m][i] |= (1ULL << j);
                    s->adj[m][j] |= (1ULL << i);
                }
            }
            if (s->adj[m][i]) s->has_adj[m] |= (1ULL << i);
        }
    }
}

static inline void set_vec(Scheme *s, int m, int idx, uint32_t newval) {
    uint32_t oldval = s->v[m][idx];
    if (oldval == newval) return;
    uint64_t bit = 1ULL << idx;
    uint64_t old_eq = s->adj[m][idx];
    if (old_eq) {
        uint64_t tmp = old_eq;
        while (tmp) {
            int k = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            s->adj[m][k] &= ~bit;
            if (!s->adj[m][k]) s->has_adj[m] &= ~(1ULL << k);
        }
        s->adj[m][idx] = 0;
        s->has_adj[m] &= ~bit;
    }
    s->v[m][idx] = newval;
    uint64_t new_eq = 0;
    int R = s->R;
    for (int k = 0; k < R; k++) {
        if (k != idx && s->v[m][k] == newval) {
            new_eq |= (1ULL << k);
            s->adj[m][k] |= bit;
            s->has_adj[m] |= (1ULL << k);
        }
    }
    s->adj[m][idx] = new_eq;
    if (new_eq) s->has_adj[m] |= bit;
}

static void remove_term(Scheme *s, int idx) {
    int last = s->R - 1;
    if (idx != last) {
        s->v[0][idx] = s->v[0][last];
        s->v[1][idx] = s->v[1][last];
        s->v[2][idx] = s->v[2][last];
    }
    s->R = last;
    rebuild_adj(s);
}

/* Full Definition 2.6 GF(2) Gaussian-elimination reduction on a single equal-mode clique!
 * Given a clique mask `clique` of terms all sharing v[m][*], check if {v[dep_m][r] : r in clique}
 * is linearly dependent over F_2. If so, express one pivot p as XOR of remaining subset J,
 * XOR v[oth_m][p] into v[oth_m][r] for all r in J, and delete term p!
 */
static int reduce_clique_on_mode(Scheme *s, uint64_t clique, int dep_m, int oth_m) {
    uint32_t basis_vec[16];
    uint64_t basis_comb[16];
    int nb = 0;
    uint64_t tmp = clique;
    while (tmp) {
        int r = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        uint32_t vec = s->v[dep_m][r];
        uint64_t comb = 1ULL << r;
        for (int b = 0; b < nb; b++) {
            uint32_t msb = 1u << (31 - __builtin_clz(basis_vec[b]));
            if (vec & msb) {
                vec ^= basis_vec[b];
                comb ^= basis_comb[b];
            }
        }
        if (vec == 0) {
            /* Exact linear dependency found! comb has all indices in J (including r).
             * Pick pivot p = r, remove p from comb, XOR v[oth_m][p] into v[oth_m][q] for q in comb,
             * then remove term p! */
            uint64_t others = comb & ~(1ULL << r);
            uint32_t oth_p = s->v[oth_m][r];
            while (others) {
                int q = __builtin_ctzll(others);
                others &= others - 1;
                s->v[oth_m][q] ^= oth_p;
            }
            remove_term(s, r);
            return 1;
        }
        /* Insert into basis (keep pivot bit clear? Standard elimination works since we check msb of basis_vec[b];
         * maintain descending msb order so previous basis vectors don't need back-substitution) */
        int pos = nb;
        uint32_t new_msb = 1u << (31 - __builtin_clz(vec));
        while (pos > 0 && (1u << (31 - __builtin_clz(basis_vec[pos - 1]))) < new_msb) {
            basis_vec[pos] = basis_vec[pos - 1];
            basis_comb[pos] = basis_comb[pos - 1];
            pos--;
        }
        basis_vec[pos] = vec;
        basis_comb[pos] = comb;
        nb++;
    }
    return 0;
}

/* Complete Definition 2.6 Reduction: eliminates all zero terms and ALL linear-dependence
 * reductions across EVERY equal-mode clique (|I| = 2, 3, 4, ..., R) on all 3 modes! */
static int reduce_all_full(Scheme *s, uint64_t touched_mask) {
    int reduced = 0;
    int full_scan = 0;
    for (;;) {
        int found = 0;
        /* 1. Zero-vector check */
        for (int i = 0; i < s->R; i++) {
            if (s->v[0][i] == 0 || s->v[1][i] == 0 || s->v[2][i] == 0) {
                remove_term(s, i);
                reduced = 1;
                found = 1;
                full_scan = 1;
                break;
            }
        }
        if (found) continue;

        /* 2. Fast check: pairwise duplicate in two modes (most common |I|=2 case) */
        for (int m = 0; m < 3 && !found; m++) {
            int a = (m + 1) % 3, b = (m + 2) % 3;
            uint64_t cand = s->has_adj[a] & s->has_adj[b];
            if (!full_scan) cand &= touched_mask;
            while (cand) {
                int i = __builtin_ctzll(cand);
                cand &= cand - 1;
                uint64_t common = s->adj[a][i] & s->adj[b][i];
                if (common) {
                    int j = __builtin_ctzll(common);
                    uint32_t x = s->v[m][i] ^ s->v[m][j];
                    if (x == 0) {
                        int hi = i > j ? i : j, lo = i < j ? i : j;
                        remove_term(s, hi);
                        remove_term(s, lo);
                    } else {
                        s->v[m][i] = x;
                        remove_term(s, j);
                    }
                    reduced = 1;
                    found = 1;
                    full_scan = 1;
                    break;
                }
            }
        }
        if (found) continue;

        /* 3. Full Definition 2.6 GF(2) clique check for |I| >= 3! */
        for (int m = 0; m < 3 && !found; m++) {
            uint64_t todo = s->has_adj[m];
            if (!full_scan) todo &= touched_mask;
            uint64_t seen = 0;
            while (todo && !found) {
                int i = __builtin_ctzll(todo);
                uint64_t clique = s->adj[m][i] | (1ULL << i);
                todo &= ~clique;
                if (seen & (1ULL << i)) continue;
                seen |= clique;
                if (__builtin_popcountll(clique) < 3) continue; /* |I|=2 already handled in step 2! */
                int m1 = (m + 1) % 3, m2 = (m + 2) % 3;
                if (reduce_clique_on_mode(s, clique, m1, m2) ||
                    reduce_clique_on_mode(s, clique, m2, m1)) {
                    reduced = 1;
                    found = 1;
                    full_scan = 1;
                }
            }
        }
        if (!found) break;
    }
    return reduced;
}

static int do_plus_transition(Scheme *s, int max_rank) {
    if (s->R >= max_rank || s->R >= MAXR) return 0;
    int R = s->R;
    for (int tries = 0; tries < 64; tries++) {
        int i = (int)(xorshift128p() % (uint64_t)R);
        int j = (int)(xorshift128p() % (uint64_t)R);
        if (i == j) continue;
        if (s->v[0][i] == s->v[0][j] || s->v[1][i] == s->v[1][j] || s->v[2][i] == s->v[2][j])
            continue;
        static const int perms[6][3] = {
            {0,1,2}, {0,2,1}, {1,0,2}, {1,2,0}, {2,0,1}, {2,1,0}
        };
        int p = (int)(xorshift128p() % 6ULL);
        int a = perms[p][0], b = perms[p][1], c = perms[p][2];
        uint32_t Ai = s->v[a][i], Bi = s->v[b][i], Ci = s->v[c][i];
        uint32_t Aj = s->v[a][j], Bj = s->v[b][j], Cj = s->v[c][j];
        int k = s->R++;
        s->v[a][i] = Ai;      s->v[b][i] = Bi ^ Bj; s->v[c][i] = Ci;
        s->v[a][j] = Ai;      s->v[b][j] = Bj;      s->v[c][j] = Cj ^ Ci;
        s->v[a][k] = Aj ^ Ai; s->v[b][k] = Bj;      s->v[c][k] = Cj;
        rebuild_adj(s);
        return 1;
    }
    return 0;
}

static void init_standard_444(Scheme *s) {
    s->R = 64;
    int idx = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            for (int k = 0; k < 4; k++) {
                s->v[0][idx] = 1u << (i*4 + j);
                s->v[1][idx] = 1u << (j*4 + k);
                s->v[2][idx] = 1u << (i*4 + k);
                idx++;
            }
    rebuild_adj(s);
}

static void init_strassen_444(Scheme *s) {
    static const uint32_t su[7] = {
        (1u<<0)|(1u<<3), (1u<<2)|(1u<<3), (1u<<0), (1u<<3),
        (1u<<0)|(1u<<1), (1u<<0)|(1u<<2), (1u<<1)|(1u<<3)
    };
    static const uint32_t sv[7] = {
        (1u<<0)|(1u<<3), (1u<<0), (1u<<1)|(1u<<3), (1u<<2)|(1u<<0),
        (1u<<3), (1u<<0)|(1u<<1), (1u<<2)|(1u<<3)
    };
    static const uint32_t sw[7] = {
        (1u<<0)|(1u<<3), (1u<<2)|(1u<<3), (1u<<1)|(1u<<3), (1u<<0)|(1u<<2),
        (1u<<0)|(1u<<1), (1u<<3), (1u<<0)
    };
    s->R = 49;
    int idx = 0;
    for (int r1 = 0; r1 < 7; r1++) {
        for (int r2 = 0; r2 < 7; r2++) {
            uint32_t u = 0, v = 0, w = 0;
            for (int a1 = 0; a1 < 2; a1++) for (int b1 = 0; b1 < 2; b1++)
                if ((su[r1] >> (a1*2 + b1)) & 1u)
                    for (int a2 = 0; a2 < 2; a2++) for (int b2 = 0; b2 < 2; b2++)
                        if ((su[r2] >> (a2*2 + b2)) & 1u)
                            u |= 1u << ((a1*2+a2)*4 + (b1*2+b2));
            for (int a1 = 0; a1 < 2; a1++) for (int b1 = 0; b1 < 2; b1++)
                if ((sv[r1] >> (a1*2 + b1)) & 1u)
                    for (int a2 = 0; a2 < 2; a2++) for (int b2 = 0; b2 < 2; b2++)
                        if ((sv[r2] >> (a2*2 + b2)) & 1u)
                            v |= 1u << ((a1*2+a2)*4 + (b1*2+b2));
            for (int a1 = 0; a1 < 2; a1++) for (int b1 = 0; b1 < 2; b1++)
                if ((sw[r1] >> (a1*2 + b1)) & 1u)
                    for (int a2 = 0; a2 < 2; a2++) for (int b2 = 0; b2 < 2; b2++)
                        if ((sw[r2] >> (a2*2 + b2)) & 1u)
                            w |= 1u << ((a1*2+a2)*4 + (b1*2+b2));
            s->v[0][idx] = u; s->v[1][idx] = v; s->v[2][idx] = w;
            idx++;
        }
    }
    rebuild_adj(s);
}

static int verify_444(const Scheme *s) {
    int errs = 0;
    for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++) {
        uint32_t ubit = 1u << (i*4 + j);
        for (int k = 0; k < 4; k++)
        for (int l = 0; l < 4; l++) {
            uint32_t vbit = 1u << (k*4 + l);
            for (int p = 0; p < 4; p++)
            for (int q = 0; q < 4; q++) {
                uint32_t wbit = 1u << (p*4 + q);
                int acc = 0;
                for (int r = 0; r < s->R; r++) {
                    if ((s->v[0][r] & ubit) && (s->v[1][r] & vbit) && (s->v[2][r] & wbit))
                        acc ^= 1;
                }
                int expected = (j == k && i == p && l == q) ? 1 : 0;
                if (acc != expected) errs++;
            }
        }
    }
    return errs;
}

static void save_scheme(const char *path, const Scheme *s) {
    FILE *fp = fopen(path, "w");
    if (!fp) return;
    fprintf(fp, "4 4 4 %d\n", s->R);
    for (int r = 0; r < s->R; r++)
        fprintf(fp, "%04x %04x %04x\n", s->v[0][r], s->v[1][r], s->v[2][r]);
    fclose(fp);
}

/* Uniform edge selection over E_1! */
static int random_flip(Scheme *s, uint64_t *touched_out) {
    int modes[3], nm = 0;
    for (int m = 0; m < 3; m++) if (s->has_adj[m]) modes[nm++] = m;
    if (nm == 0) return 0;
    int m = modes[xorshift128p() % (uint64_t)nm];
    uint64_t act = s->has_adj[m];
    int cnt = __builtin_popcountll(act);
    int pick = (int)(xorshift128p() % (uint64_t)cnt);
    int i = 0;
    uint64_t tmp = act;
    for (int t = 0; t <= pick; t++) {
        i = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
    }
    uint64_t peers = s->adj[m][i];
    int pcnt = __builtin_popcountll(peers);
    int ppick = (int)(xorshift128p() % (uint64_t)pcnt);
    int j = 0;
    tmp = peers;
    for (int t = 0; t <= ppick; t++) {
        j = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
    }
    int dir = (int)(xorshift128p() & 1ULL);
    int m1 = dir ? (m + 1) % 3 : (m + 2) % 3;
    int m2 = dir ? (m + 2) % 3 : (m + 1) % 3;
    uint32_t new_i = s->v[m1][i] ^ s->v[m1][j];
    uint32_t new_j = s->v[m2][j] ^ s->v[m2][i];
    set_vec(s, m1, i, new_i);
    set_vec(s, m2, j, new_j);
    /* Both i and j (and their cliques on m, m1, m2) may now have new linear dependencies! */
    *touched_out = (1ULL << i) | (1ULL << j);
    return 1;
}

static void init_edge_constrained_444(Scheme *s, uint64_t L_plus) {
    static const int dims[7][3] = {
        {2,2,2}, {2,2,3}, {2,3,3}, {3,3,3}, {3,3,4}, {3,4,4}, {4,4,4}
    };
    static const int targets[7] = { 7, 11, 15, 23, 29, 38, 47 };
    static const uint64_t budgets[7] = { 20000, 40000, 100000, 500000, 2000000, 10000000, 0 };
    s->R = 0;
    int pi = 0, pj = 0, pk = 0;
    for (int st = 0; st < 7; st++) {
        int ni = dims[st][0], nj = dims[st][1], nk = dims[st][2];
        for (int i = 0; i < ni; i++)
        for (int j = 0; j < nj; j++)
        for (int k = 0; k < nk; k++) {
            if (i < pi && j < pj && k < pk) continue;
            int idx = s->R++;
            s->v[0][idx] = 1u << (i*4 + j);
            s->v[1][idx] = 1u << (j*4 + k);
            s->v[2][idx] = 1u << (i*4 + k);
        }
        rebuild_adj(s);
        pi = ni; pj = nj; pk = nk;
        if (st == 6) break;
        Scheme best_st = *s;
        uint64_t no_red = 0;
        for (uint64_t step = 0; step < budgets[st] && best_st.R > targets[st]; step++) {
            uint64_t touched = 0;
            if (!random_flip(s, &touched)) {
                do_plus_transition(s, best_st.R + 4);
                no_red = 0;
                continue;
            }
            if (reduce_all_full(s, touched)) {
                no_red = 0;
                if (s->R < best_st.R) best_st = *s;
            } else {
                no_red++;
                if (no_red >= L_plus) {
                    if (s->R < best_st.R + 4) do_plus_transition(s, best_st.R + 4);
                    else { *s = best_st; do_plus_transition(s, best_st.R + 4); }
                    no_red = 0;
                }
            }
        }
        *s = best_st;
    }
    rebuild_adj(s);
}

int main(int argc, char **argv) {
    int mode = (argc > 1) ? atoi(argv[1]) : 1; /* 0=Strassen49, 1=Standard64, 2=EdgeConstrained */
    uint64_t L_plus = (argc > 2) ? (uint64_t)atoll(argv[2]) : 5000ULL;
    int max_above = (argc > 3) ? atoi(argv[3]) : 6;
    uint64_t seed = (argc > 4) ? (uint64_t)atoll(argv[4]) : 20261214ULL;
    int target_rank = (argc > 5) ? atoi(argv[5]) : 47;
    double max_sec = (argc > 6) ? atof(argv[6]) : 60.0;
    const char *out_path = (argc > 7) ? argv[7] : "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/scheme_444_47.txt";
    const char *flag_path = (argc > 8) ? argv[8] : NULL;

    rng_s[0] ^= seed * 0x9e3779b97f4a7c15ULL;
    rng_s[1] ^= seed * 0xbf58476d1ce4e5b9ULL;

    struct timespec t0, now;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    Scheme cur, best;
    if (mode == 0) {
        init_strassen_444(&cur);
        best = cur;
        for (int p = 0; p < 3; p++) do_plus_transition(&cur, MAXR);
    } else if (mode == 1) {
        init_standard_444(&cur);
        best = cur;
    } else {
        init_edge_constrained_444(&cur, L_plus);
        best = cur;
    }

    if (verify_444(&cur) != 0) {
        fprintf(stderr, "INIT VERIFY FAILED!\n");
        return 1;
    }
    clock_gettime(CLOCK_MONOTONIC, &now);
    double dt_init = (now.tv_sec - t0.tv_sec) + 1e-9 * (now.tv_nsec - t0.tv_nsec);
    printf("START mode=%d init_cur_R=%d best_R=%d L_plus=%llu max_above=%d seed=%llu init_t=%.2fs\n",
           mode, cur.R, best.R, (unsigned long long)L_plus, max_above,
           (unsigned long long)seed, dt_init);
    fflush(stdout);

    uint64_t steps = 0, no_red = 0, plus_cnt = 0, restarts = 0;
    for (;;) {
        uint64_t touched = 0;
        if (!random_flip(&cur, &touched)) {
            int cap = best.R + max_above;
            if (cap > MAXR) cap = MAXR;
            if (!do_plus_transition(&cur, cap)) {
                cur = best;
                restarts++;
                do_plus_transition(&cur, cap);
            }
            plus_cnt++;
            no_red = 0;
            continue;
        }
        steps++;
        if (reduce_all_full(&cur, touched)) {
            no_red = 0;
            if (cur.R < best.R) {
                int errs = verify_444(&cur);
                clock_gettime(CLOCK_MONOTONIC, &now);
                double dt = (now.tv_sec - t0.tv_sec) + 1e-9 * (now.tv_nsec - t0.tv_nsec);
                best = cur;
                printf("NEW_BEST seed=%llu R=%d errs=%d steps=%llu plus=%llu restarts=%llu t=%.3fs (%.2fM/s)\n",
                       (unsigned long long)seed, best.R, errs, (unsigned long long)steps,
                       (unsigned long long)plus_cnt, (unsigned long long)restarts,
                       dt, dt > 0 ? (steps / 1e6) / dt : 0.0);
                fflush(stdout);
                if (errs == 0 && best.R <= target_rank) {
                    save_scheme(out_path, &best);
                    if (flag_path) {
                        FILE *ff = fopen(flag_path, "w");
                        if (ff) { fprintf(ff, "%d %llu\n", best.R, (unsigned long long)seed); fclose(ff); }
                    }
                    printf("TARGET_HIT seed=%llu R=%d saved=%s\n", (unsigned long long)seed, best.R, out_path);
                    return 0;
                }
            }
        } else {
            no_red++;
            if (no_red >= L_plus) {
                int cap = best.R + max_above;
                if (cap > MAXR) cap = MAXR;
                if (cur.R < cap) {
                    do_plus_transition(&cur, cap);
                    plus_cnt++;
                } else {
                    cur = best;
                    restarts++;
                    do_plus_transition(&cur, cap);
                    plus_cnt++;
                }
                no_red = 0;
            }
        }
        if ((steps & 0xFFFFFULL) == 0) {
            if (flag_path) {
                FILE *ff = fopen(flag_path, "r");
                if (ff) { fclose(ff); return 0; }
            }
            clock_gettime(CLOCK_MONOTONIC, &now);
            double dt = (now.tv_sec - t0.tv_sec) + 1e-9 * (now.tv_nsec - t0.tv_nsec);
            if (dt >= max_sec) {
                printf("TIMEOUT seed=%llu best_R=%d cur_R=%d steps=%llu plus=%llu restarts=%llu t=%.2fs (%.2fM/s)\n",
                       (unsigned long long)seed, best.R, cur.R, (unsigned long long)steps,
                       (unsigned long long)plus_cnt, (unsigned long long)restarts,
                       dt, (steps / 1e6) / dt);
                return 0;
            }
        }
    }
}
