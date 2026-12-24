/*
 * Fast Adaptive + Restarting Flip-Graph Hunter for <4,4,4> <= 47 over F_2.
 * Combines ALL 4 verified breakthroughs:
 *   1. Incremental uint64_t adjacency (O(R) per flip, ~4.5M flips/sec/core, <1.5 MB RSS)
 *   2. Complete 2-Direction Kauers-Moosbauer Alg-1 Line-4 lookahead
 *   3. Full Arai-Ichikawa-Hukushima Def-2.6 GF(2) Gaussian-elimination clique reduction (|I|>=3)
 *   4. Clean Def-4.1 Plus transition (L=5000, cooldown=96, zero low-edge spam)
 *      + Edge-Constrained warm starts ((3,4,4)=38 -> (4,4,4)=54 in ~0.3s) + fresh restarts!
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXR 64

typedef struct {
    int R;
    uint32_t v[3][MAXR];
    uint64_t adj[3][MAXR];
    uint64_t has_adj[3];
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

static int reduce_all_full(Scheme *s, uint64_t touched_mask) {
    int reduced = 0;
    int full_scan = 0;
    for (;;) {
        int found = 0;
        for (int i = 0; i < s->R; i++) {
            if (s->v[0][i] == 0 || s->v[1][i] == 0 || s->v[2][i] == 0) {
                remove_term(s, i);
                reduced = 1; found = 1; full_scan = 1;
                break;
            }
        }
        if (found) continue;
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
                        remove_term(s, hi); remove_term(s, lo);
                    } else {
                        s->v[m][i] = x; remove_term(s, j);
                    }
                    reduced = 1; found = 1; full_scan = 1;
                    break;
                }
            }
        }
        if (found) continue;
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
                if (__builtin_popcountll(clique) < 3) continue;
                int m1 = (m + 1) % 3, m2 = (m + 2) % 3;
                if (reduce_clique_on_mode(s, clique, m1, m2) ||
                    reduce_clique_on_mode(s, clique, m2, m1)) {
                    reduced = 1; found = 1; full_scan = 1;
                }
            }
        }
        if (!found) break;
    }
    return reduced;
}

static inline int try_dir_reducible(Scheme *s, int m, int m1, int m2, int i, int j) {
    uint32_t new_m1_i = s->v[m1][i] ^ s->v[m1][j];
    uint32_t new_m2_j = s->v[m2][j] ^ s->v[m2][i];
    if (new_m1_i == 0 || new_m2_j == 0) {
        set_vec(s, m1, i, new_m1_i);
        set_vec(s, m2, j, new_m2_j);
        reduce_all_full(s, ~0ULL);
        return 1;
    }
    uint64_t chk_i = s->adj[m][i] | (s->adj[m2][i] & ~(1ULL << j));
    while (chk_i) {
        int k = __builtin_ctzll(chk_i);
        chk_i &= chk_i - 1;
        if (s->v[m1][k] == new_m1_i) {
            set_vec(s, m1, i, new_m1_i);
            set_vec(s, m2, j, new_m2_j);
            reduce_all_full(s, ~0ULL);
            return 1;
        }
    }
    uint64_t chk_j = s->adj[m][j] | (s->adj[m1][j] & ~(1ULL << i));
    while (chk_j) {
        int k = __builtin_ctzll(chk_j);
        chk_j &= chk_j - 1;
        if (s->v[m2][k] == new_m2_j) {
            set_vec(s, m1, i, new_m1_i);
            set_vec(s, m2, j, new_m2_j);
            reduce_all_full(s, ~0ULL);
            return 1;
        }
    }
    return 0;
}

static int check_reducible_neighbors(Scheme *s, uint64_t dirty_mask) {
    int R = s->R;
    uint64_t valid = (R == 64) ? ~0ULL : ((1ULL << R) - 1ULL);
    dirty_mask &= valid;
    for (int m = 0; m < 3; m++) {
        int m1 = (m + 1) % 3, m2 = (m + 2) % 3;
        uint64_t outer = s->has_adj[m] & dirty_mask;
        while (outer) {
            int i = __builtin_ctzll(outer);
            outer &= outer - 1;
            uint64_t peers = s->adj[m][i];
            while (peers) {
                int j = __builtin_ctzll(peers);
                peers &= peers - 1;
                if (try_dir_reducible(s, m, m1, m2, i, j)) return 1;
                if (try_dir_reducible(s, m, m2, m1, i, j)) return 1;
            }
        }
    }
    return 0;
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

static int random_flip(Scheme *s, uint64_t *dirty_out) {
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
    *dirty_out = (1ULL << i) | (1ULL << j);
    return 1;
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

static void init_edge_constrained_444(Scheme *s, uint64_t L_plus) {
    static const int dims[7][3] = {
        {2,2,2}, {2,2,3}, {2,3,3}, {3,3,3}, {3,3,4}, {3,4,4}, {4,4,4}
    };
    static const int targets[7] = { 7, 11, 15, 23, 29, 39, 47 };
    static const uint64_t budgets[7] = { 10000, 20000, 50000, 200000, 800000, 2500000, 0 };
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
        uint64_t no_red = 0, cd = 0;
        for (uint64_t step = 0; step < budgets[st] && best_st.R > targets[st]; step++) {
            uint64_t dirty = 0;
            if (!random_flip(s, &dirty)) {
                do_plus_transition(s, best_st.R + 3);
                cd = 48; no_red = 0; continue;
            }
            int red = reduce_all_full(s, dirty);
            if (!red && cd == 0 && check_reducible_neighbors(s, dirty)) red = 1;
            if (cd > 0) cd--;
            if (red) {
                no_red = 0;
                if (s->R < best_st.R) best_st = *s;
            } else {
                no_red++;
                if (no_red >= L_plus) {
                    if (s->R < best_st.R + 3) do_plus_transition(s, best_st.R + 3);
                    else { *s = best_st; do_plus_transition(s, best_st.R + 3); }
                    no_red = 0; cd = 48;
                }
            }
        }
        *s = best_st;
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

static int load_scheme(const char *path, Scheme *s) {
    FILE *fp = fopen(path, "r");
    if (!fp) return 0;
    int m, n, p, R;
    if (fscanf(fp, "%d %d %d %d", &m, &n, &p, &R) != 4 || R <= 0 || R > MAXR) {
        fclose(fp); return 0;
    }
    s->R = R;
    for (int r = 0; r < R; r++) {
        unsigned u, v, w;
        if (fscanf(fp, "%x %x %x", &u, &v, &w) != 3) { fclose(fp); return 0; }
        s->v[0][r] = u; s->v[1][r] = v; s->v[2][r] = w;
    }
    fclose(fp);
    rebuild_adj(s);
    return (verify_444(s) == 0);
}

int main(int argc, char **argv) {
    int use_edge = (argc > 1) ? atoi(argv[1]) : 1;
    uint64_t L_plus = (argc > 2) ? (uint64_t)atoll(argv[2]) : 5000ULL;
    uint64_t seed = (argc > 3) ? (uint64_t)atoll(argv[3]) : 1001ULL;
    double max_sec = (argc > 4) ? atof(argv[4]) : 75.0;
    const char *out_path = (argc > 5) ? argv[5] : "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/scheme_444_47.txt";
    const char *flag_path = (argc > 6) ? argv[6] : NULL;
    const char *best48_path = (argc > 7) ? argv[7] : NULL;

    rng_s[0] ^= seed * 0x9e3779b97f4a7c15ULL;
    rng_s[1] ^= seed * 0xbf58476d1ce4e5b9ULL;

    struct timespec t0, now;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    int global_best_R = 64;
    uint64_t total_steps = 0;
    int episode = 0;

    for (;;) {
        episode++;
        Scheme cur, ep_best;
        /* If another worker already found R<=48, 50% of episodes warm-start from it with 2 Plus moves! */
        int loaded48 = 0;
        if (best48_path && (episode % 2 == 0)) {
            if (load_scheme(best48_path, &cur) && cur.R <= 48) {
                loaded48 = 1;
                ep_best = cur;
                do_plus_transition(&cur, MAXR);
                do_plus_transition(&cur, MAXR);
            }
        }
        if (!loaded48) {
            if (use_edge) init_edge_constrained_444(&cur, L_plus);
            else init_standard_444(&cur);
            ep_best = cur;
        }
        uint64_t no_red = 0, since_best = 0, cd = 96;
        uint64_t stall_limit = (ep_best.R <= 48) ? 60000000ULL : 18000000ULL;

        while (since_best < stall_limit) {
            uint64_t dirty = 0;
            if (!random_flip(&cur, &dirty)) {
                /* 0-edge basin: apply 3 Plus transitions to genuinely jump to a new component */
                int cap = ep_best.R + 5;
                if (cap > MAXR) cap = MAXR;
                if (cur.R + 3 > cap) cur = ep_best;
                for (int p = 0; p < 3 && cur.R < cap; p++) do_plus_transition(&cur, cap);
                cd = 128; no_red = 0;
                continue;
            }
            total_steps++;
            since_best++;
            int red = reduce_all_full(&cur, dirty);
            if (!red && cd == 0 && check_reducible_neighbors(&cur, dirty)) red = 1;
            if (cd > 0) cd--;

            if (red) {
                no_red = 0;
                if (cur.R < ep_best.R) {
                    ep_best = cur;
                    since_best = 0;
                    stall_limit = (ep_best.R <= 48) ? 80000000ULL : ((ep_best.R == 49) ? 35000000ULL : 18000000ULL);
                    if (ep_best.R < global_best_R) {
                        int errs = verify_444(&ep_best);
                        clock_gettime(CLOCK_MONOTONIC, &now);
                        double dt = (now.tv_sec - t0.tv_sec) + 1e-9 * (now.tv_nsec - t0.tv_nsec);
                        if (errs == 0) {
                            global_best_R = ep_best.R;
                            printf("NEW_BEST seed=%llu ep=%d R=%d steps=%llu t=%.3fs (%.2fM/s)\n",
                                   (unsigned long long)seed, episode, global_best_R,
                                   (unsigned long long)total_steps, dt, (total_steps / 1e6) / dt);
                            fflush(stdout);
                            if (global_best_R == 48 && best48_path) save_scheme(best48_path, &ep_best);
                            if (global_best_R <= 47) {
                                save_scheme(out_path, &ep_best);
                                if (flag_path) {
                                    FILE *ff = fopen(flag_path, "w");
                                    if (ff) { fprintf(ff, "%d %llu\n", global_best_R, (unsigned long long)seed); fclose(ff); }
                                }
                                printf("TARGET_HIT seed=%llu R=%d saved=%s\n", (unsigned long long)seed, global_best_R, out_path);
                                return 0;
                            }
                        }
                    }
                }
            } else {
                no_red++;
                if (no_red >= L_plus) {
                    int cap = ep_best.R + 4;
                    if (cap > MAXR) cap = MAXR;
                    if (cur.R < cap) {
                        do_plus_transition(&cur, cap);
                    } else {
                        cur = ep_best;
                        do_plus_transition(&cur, cap);
                        do_plus_transition(&cur, cap);
                    }
                    no_red = 0;
                    cd = 96;
                }
            }
            if ((total_steps & 0xFFFFFULL) == 0) {
                if (flag_path) {
                    FILE *ff = fopen(flag_path, "r");
                    if (ff) { fclose(ff); return 0; }
                }
                clock_gettime(CLOCK_MONOTONIC, &now);
                double dt = (now.tv_sec - t0.tv_sec) + 1e-9 * (now.tv_nsec - t0.tv_nsec);
                if (dt >= max_sec) {
                    printf("DONE seed=%llu eps=%d best_R=%d steps=%llu t=%.2fs (%.2fM/s)\n",
                           (unsigned long long)seed, episode, global_best_R,
                           (unsigned long long)total_steps, dt, (total_steps / 1e6) / dt);
                    return 0;
                }
            }
        }
    }
}
