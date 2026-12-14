/*
 * Exact Kauers-Moosbauer (2022) Algorithm 2 (Level-by-Level Pool Flip Graph) over F_2
 * + Complete 2-Direction Algorithm 1 Line 4 (reducible-neighbor lookahead)
 * + Full Definition 2.6 GF(2) Gaussian-Elimination Clique Reduction (|I| >= 2,3,...)
 * Memory footprint: < 2 MB RSS! Zero floats; exact 4096-entry verification.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXR 64
#define MAXPOOL 2048

typedef struct {
    uint8_t R;
    uint16_t v[3][MAXR]; /* compact 386 bytes per scheme! */
} CompactScheme;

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

static void pack_scheme(const Scheme *src, CompactScheme *dst) {
    dst->R = (uint8_t)src->R;
    for (int m = 0; m < 3; m++)
        for (int i = 0; i < src->R; i++)
            dst->v[m][i] = (uint16_t)src->v[m][i];
}

static void unpack_scheme(const CompactScheme *src, Scheme *dst) {
    dst->R = (int)src->R;
    for (int m = 0; m < 3; m++)
        for (int i = 0; i < dst->R; i++)
            dst->v[m][i] = (uint32_t)src->v[m][i];
    rebuild_adj(dst);
}

/* Order-independent hash of scheme terms for pool diversity deduplication */
static uint64_t hash_scheme(const Scheme *s) {
    uint64_t h = (uint64_t)s->R * 0x9e3779b97f4a7c15ULL;
    for (int i = 0; i < s->R; i++) {
        uint64_t t = ((uint64_t)s->v[0][i] << 32) | ((uint64_t)s->v[1][i] << 16) | (uint64_t)s->v[2][i];
        t ^= t >> 30;
        t *= 0xbf58476d1ce4e5b9ULL;
        t ^= t >> 27;
        t *= 0x94d049bb133111ebULL;
        t ^= t >> 31;
        h ^= t;
    }
    return h;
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

/* Complete 2-Direction Algorithm 1 Line 4: check BOTH flip orientations for every pair (i,j)
 * touching dirty_mask! */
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

static CompactScheme pool_cur[MAXPOOL];
static CompactScheme pool_nxt[MAXPOOL];
static uint64_t seen_hash[MAXPOOL];

static int hash_exists(uint64_t h, int n) {
    for (int i = 0; i < n; i++) if (seen_hash[i] == h) return 1;
    return 0;
}

/* Algorithm 1: from scheme s (rank r), random walk up to max_len steps until rank <= r-1. */
static int alg1_reduce(Scheme *s, int start_r, uint64_t max_len, uint64_t *steps_acc) {
    if (!s->has_adj[0] && !s->has_adj[1] && !s->has_adj[2]) return 0;
    if (reduce_all_full(s, ~0ULL)) return (s->R < start_r);
    if (check_reducible_neighbors(s, ~0ULL)) return (s->R < start_r);
    for (uint64_t step = 0; step < max_len; step++) {
        uint64_t dirty = 0;
        if (!random_flip(s, &dirty)) return 0;
        (*steps_acc)++;
        if (reduce_all_full(s, dirty)) {
            if (s->R < start_r) return 1;
        }
        if (check_reducible_neighbors(s, dirty)) {
            if (s->R < start_r) return 1;
        }
    }
    return 0;
}

int main(int argc, char **argv) {
    uint64_t seed = (argc > 1) ? (uint64_t)atoll(argv[1]) : 20261214ULL;
    double max_sec = (argc > 2) ? atof(argv[2]) : 90.0;
    const char *out_path = (argc > 3) ? argv[3] : "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/scheme_444_47.txt";
    const char *flag_path = (argc > 4) ? argv[4] : NULL;

    rng_s[0] ^= seed * 0x9e3779b97f4a7c15ULL;
    rng_s[1] ^= seed * 0xbf58476d1ce4e5b9ULL;

    struct timespec t0, now;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    Scheme init;
    init_standard_444(&init);
    pack_scheme(&init, &pool_cur[0]);
    int cur_sz = 1;
    int cur_r = 64;
    uint64_t total_steps = 0;

    printf("ALG2_START seed=%llu\n", (unsigned long long)seed);
    fflush(stdout);

    while (cur_r > 47) {
        /* Adaptive pool size & walk length per rank:
         * Fast small pools at high rank (64->54), wide diverse pools at low rank (53->48)! */
        int target_pool;
        uint64_t walk_len;
        if (cur_r >= 58)      { target_pool = 64;   walk_len = 50000;   }
        else if (cur_r >= 54) { target_pool = 128;  walk_len = 100000;  }
        else if (cur_r >= 52) { target_pool = 256;  walk_len = 200000;  }
        else if (cur_r >= 50) { target_pool = 512;  walk_len = 400000;  }
        else if (cur_r == 49) { target_pool = 1024; walk_len = 800000;  }
        else                  { target_pool = 1;    walk_len = 1500000; } /* 48->47: stop on FIRST hit! */

        int nxt_sz = 0;
        int best_found_r = cur_r;
        int attempts = 0;
        while (nxt_sz < target_pool) {
            if (flag_path && (attempts & 15) == 0) {
                FILE *ff = fopen(flag_path, "r");
                if (ff) { fclose(ff); return 0; }
            }
            clock_gettime(CLOCK_MONOTONIC, &now);
            double dt = (now.tv_sec - t0.tv_sec) + 1e-9 * (now.tv_nsec - t0.tv_nsec);
            if (dt >= max_sec) {
                printf("TIMEOUT seed=%llu level=%d nxt=%d/%d steps=%llu t=%.2fs (%.2fM/s)\n",
                       (unsigned long long)seed, cur_r, nxt_sz, target_pool,
                       (unsigned long long)total_steps, dt, (total_steps / 1e6) / dt);
                return 0;
            }
            int idx = (int)(xorshift128p() % (uint64_t)cur_sz);
            Scheme s;
            unpack_scheme(&pool_cur[idx], &s);
            attempts++;
            if (alg1_reduce(&s, cur_r, walk_len, &total_steps)) {
                if (s.R <= 47) {
                    int errs = verify_444(&s);
                    clock_gettime(CLOCK_MONOTONIC, &now);
                    double dt2 = (now.tv_sec - t0.tv_sec) + 1e-9 * (now.tv_nsec - t0.tv_nsec);
                    printf("TARGET_HIT seed=%llu R=%d errs=%d steps=%llu t=%.3fs (%.2fM/s)\n",
                           (unsigned long long)seed, s.R, errs, (unsigned long long)total_steps,
                           dt2, (total_steps / 1e6) / dt2);
                    fflush(stdout);
                    if (errs == 0) {
                        save_scheme(out_path, &s);
                        if (flag_path) {
                            FILE *ff = fopen(flag_path, "w");
                            if (ff) { fprintf(ff, "%d %llu\n", s.R, (unsigned long long)seed); fclose(ff); }
                        }
                        return 0;
                    }
                }
                /* If we skipped a level (e.g., dropped by 2!), prefer keeping the lowest rank */
                if (s.R < best_found_r) {
                    best_found_r = s.R;
                }
                if (s.R <= cur_r - 1) {
                    uint64_t h = hash_scheme(&s);
                    if (!hash_exists(h, nxt_sz)) {
                        seen_hash[nxt_sz] = h;
                        pack_scheme(&s, &pool_nxt[nxt_sz]);
                        nxt_sz++;
                    }
                }
            }
        }
        /* Keep schemes of rank == best_found_r if enough, else all nxt_sz (all <= cur_r - 1) */
        int cnt_best = 0;
        for (int i = 0; i < nxt_sz; i++) if ((int)pool_nxt[i].R == best_found_r) cnt_best++;
        if (cnt_best >= 32 || best_found_r == cur_r - 1) {
            cur_sz = 0;
            for (int i = 0; i < nxt_sz; i++) {
                if ((int)pool_nxt[i].R == best_found_r) pool_cur[cur_sz++] = pool_nxt[i];
            }
            cur_r = best_found_r;
        } else {
            memcpy(pool_cur, pool_nxt, (size_t)nxt_sz * sizeof(CompactScheme));
            cur_sz = nxt_sz;
            cur_r = cur_r - 1;
        }
        clock_gettime(CLOCK_MONOTONIC, &now);
        double dt = (now.tv_sec - t0.tv_sec) + 1e-9 * (now.tv_nsec - t0.tv_nsec);
        printf("LEVEL seed=%llu R=%d pool=%d attempts=%d steps=%llu t=%.3fs (%.2fM/s)\n",
               (unsigned long long)seed, cur_r, cur_sz, attempts,
               (unsigned long long)total_steps, dt, dt > 0 ? (total_steps / 1e6) / dt : 0.0);
        fflush(stdout);
    }
    return 0;
}
