/*
 * Adversarial brute-force cross-check + High-budget exact distance closure
 * + Matched Random Null Control for finite-length qLDPC codes.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Include the core structs/functions from qldpc_sweep.c by compiling standalone copy via #define main sweep_main_unused */
#define main sweep_main_unused
#include "qldpc_sweep.c"
#undef main

static int brute_force_dist(const Bits256 *h_check, int m_check,
                            const Bits256 *h_stab, int m_stab, int n) {
    Bits256 ker[MAX_N];
    int kdim = f2_kernel_basis(h_check, m_check, n, ker);
    Bits256 srref[MAX_M];
    int spiv[MAX_M];
    int srk = f2_rref(h_stab, m_stab, n, srref, spiv);
    if (kdim > 18) return -1; /* too large for brute force */
    int best = n + 1;
    Bits256 cur;
    b_zero(&cur);
    uint32_t lim = 1U << kdim;
    for (uint32_t mask = 1; mask < lim; ++mask) {
        int lsb = __builtin_ctz(mask);
        b_xor_inplace(&cur, &ker[lsb]);
        int w = b_popcount(&cur);
        if (w < best) {
            Bits256 red = cur;
            for (int i = 0; i < srk; ++i) {
                if (b_get(&red, spiv[i])) b_xor_inplace(&red, &srref[i]);
            }
            if (!b_is_zero(&red)) best = w;
        }
    }
    return best;
}

static void run_bruteforce_adversarial_check(void) {
    printf("=== 1. ADVERSARIAL BRUTE-FORCE vs ORBIT-SYMMETRY B&B CROSS-CHECK ===\n");
    FiniteGroup gs[6];
    grp_perm(&gs[0], 4, 1, "A4");            /* n=24, non-abelian */
    grp_dihedral(&gs[1], 6);                 /* n=24, non-abelian */
    grp_q8(&gs[2]);                          /* n=16, non-abelian */
    grp_bb(&gs[3], 3, 4);                    /* n=24, abelian */
    grp_cyclic(&gs[4], 12);                  /* n=24, abelian */
    grp_semidirect(&gs[5], 7, 3, 2);         /* n=42, non-abelian */

    uint64_t st = 0x123456789ABCDEF0ULL;
    int checked = 0, mismatches = 0, asym_checked = 0;

    /* Explicit asymmetric A4 witness first! */
    {
        int sa[3] = {0, 6, 7}, sb[3] = {0, 9, 6};
        CSSCode code;
        build_2bga_with_orbits(&code, &gs[0], sa, 3, sb, 3);
        Bits256 lx[MAX_N], lz[MAX_N];
        int rx = 0, rz = 0;
        int k = build_logical_dual(code.hx, code.mx, code.hz, code.mz, code.n, lx, &rx, &rz);
        build_logical_dual(code.hz, code.mz, code.hx, code.mx, code.n, lz, &rz, &rx);
        int bf_dz = brute_force_dist(code.hx, code.mx, code.hz, code.mz, code.n);
        int bf_dx = brute_force_dist(code.hz, code.mz, code.hx, code.mx, code.n);
        DistResult r_dz = certify_dist_orbits(code.hx, code.mx, code.n, lx, k,
            code.num_orbits, code.orbit_rep, code.orbit_mask, 16, 1000000ULL, 111ULL);
        DistResult r_dx = certify_dist_orbits(code.hz, code.mz, code.n, lz, k,
            code.num_orbits, code.orbit_rep, code.orbit_mask, 16, 1000000ULL, 222ULL);
        printf("A4 asymmetric witness: n=%d k=%d orb=%d | BF=(dX=%d,dZ=%d) vs Orbits=(dX=%d%s,dZ=%d%s)\n",
               code.n, k, code.num_orbits, bf_dx, bf_dz,
               r_dx.d_ub, r_dx.exact?"*":"?", r_dz.d_ub, r_dz.exact?"*":"?");
        if (!r_dx.exact || !r_dz.exact || r_dx.d_ub != bf_dx || r_dz.d_ub != bf_dz) ++mismatches;
        if (bf_dx != bf_dz) ++asym_checked;
        ++checked;
    }

    for (int gi = 0; gi < 5; ++gi) {
        int L = gs[gi].order;
        int found_g = 0;
        for (int it = 0; it < 2000 && found_g < 12; ++it) {
            int wa = (it & 1) ? 3 : 4;
            int wb = wa;
            if (wa >= L) continue;
            int sa[4], sb[4];
            pick_distinct(&st, L, wa, sa, 0, &gs[gi]);
            pick_distinct(&st, L, wb, sb, 0, &gs[gi]);
            CSSCode code;
            build_2bga_with_orbits(&code, &gs[gi], sa, wa, sb, wb);
            Bits256 lx[MAX_N], lz[MAX_N];
            int rx = 0, rz = 0;
            int k = build_logical_dual(code.hx, code.mx, code.hz, code.mz, code.n, lx, &rx, &rz);
            if (k <= 0) continue;
            int kdim_x = code.n - rx, kdim_z = code.n - rz;
            if (kdim_x > 16 || kdim_z > 16) continue;
            build_logical_dual(code.hz, code.mz, code.hx, code.mx, code.n, lz, &rz, &rx);
            int bf_dz = brute_force_dist(code.hx, code.mx, code.hz, code.mz, code.n);
            int bf_dx = brute_force_dist(code.hz, code.mz, code.hx, code.mx, code.n);
            DistResult r_dz = certify_dist_orbits(code.hx, code.mx, code.n, lx, k,
                code.num_orbits, code.orbit_rep, code.orbit_mask, 12, 1000000ULL, st ^ 1ULL);
            DistResult r_dx = certify_dist_orbits(code.hz, code.mz, code.n, lz, k,
                code.num_orbits, code.orbit_rep, code.orbit_mask, 12, 1000000ULL, st ^ 2ULL);
            if (!r_dx.exact || !r_dz.exact || r_dx.d_ub != bf_dx || r_dz.d_ub != bf_dz) {
                printf("MISMATCH %s n=%d k=%d BF=(%d,%d) ORB=(%d,%d)\n",
                       gs[gi].name, code.n, k, bf_dx, bf_dz, r_dx.d_ub, r_dz.d_ub);
                ++mismatches;
            }
            if (bf_dx != bf_dz) ++asym_checked;
            ++checked; ++found_g;
        }
    }

    /* Also check orbit ON vs orbit OFF (trivial 1-qubit orbits) on BB [[72,12,6]] and [[90,8,10]] */
    {
        FiniteGroup bb66; grp_bb(&bb66, 6, 6);
        int sa[3] = {18, 1, 2}, sb[3] = {3, 6, 12};
        CSSCode code; build_2bga_with_orbits(&code, &bb66, sa, 3, sb, 3);
        Bits256 lx[MAX_N]; int rx = 0, rz = 0;
        int k = build_logical_dual(code.hx, code.mx, code.hz, code.mz, code.n, lx, &rx, &rz);
        DistResult r_on = certify_dist_orbits(code.hx, code.mx, code.n, lx, k,
            code.num_orbits, code.orbit_rep, code.orbit_mask, 32, 10000000ULL, 99ULL);
        int triv_rep[MAX_N]; Bits256 triv_mask[MAX_N];
        for (int q = 0; q < code.n; ++q) { triv_rep[q] = q; b_zero(&triv_mask[q]); b_set(&triv_mask[q], q); }
        DistResult r_off = certify_dist_orbits(code.hx, code.mx, code.n, lx, k,
            code.n, triv_rep, triv_mask, 32, 10000000ULL, 99ULL);
        printf("BB [[72,12,6]] Orbits ON vs OFF: ON=(d=%d%s, nodes=%llu) vs OFF=(d=%d%s, nodes=%llu) speedup=%.1fx\n",
               r_on.d_ub, r_on.exact?"*":"?", (unsigned long long)r_on.nodes,
               r_off.d_ub, r_off.exact?"*":"?", (unsigned long long)r_off.nodes,
               (double)r_off.nodes / (double)(r_on.nodes ? r_on.nodes : 1));
        if (!r_on.exact || !r_off.exact || r_on.d_ub != r_off.d_ub) ++mismatches;
        ++checked;
    }
    {
        FiniteGroup bb153; grp_bb(&bb153, 15, 3);
        int sa[3] = {27, 1, 2}, sb[3] = {0, 6, 21};
        CSSCode code; build_2bga_with_orbits(&code, &bb153, sa, 3, sb, 3);
        Bits256 lx[MAX_N]; int rx = 0, rz = 0;
        int k = build_logical_dual(code.hx, code.mx, code.hz, code.mz, code.n, lx, &rx, &rz);
        DistResult r_on = certify_dist_orbits(code.hx, code.mx, code.n, lx, k,
            code.num_orbits, code.orbit_rep, code.orbit_mask, 32, 20000000ULL, 99ULL);
        int triv_rep[MAX_N]; Bits256 triv_mask[MAX_N];
        for (int q = 0; q < code.n; ++q) { triv_rep[q] = q; b_zero(&triv_mask[q]); b_set(&triv_mask[q], q); }
        DistResult r_off = certify_dist_orbits(code.hx, code.mx, code.n, lx, k,
            code.n, triv_rep, triv_mask, 32, 20000000ULL, 99ULL);
        printf("BB [[90,8,10]] Orbits ON vs OFF: ON=(d=%d%s, nodes=%llu) vs OFF=(d=%d%s, nodes=%llu) speedup=%.1fx\n",
               r_on.d_ub, r_on.exact?"*":"?", (unsigned long long)r_on.nodes,
               r_off.d_ub, r_off.exact?"*":"?", (unsigned long long)r_off.nodes,
               (double)r_off.nodes / (double)(r_on.nodes ? r_on.nodes : 1));
        if (!r_on.exact || !r_off.exact || r_on.d_ub != r_off.d_ub) ++mismatches;
        ++checked;
    }
    printf("SUMMARY: checked=%d, asym_dX_neq_dZ=%d, mismatches=%d\n\n", checked, asym_checked, mismatches);
}

typedef struct {
    const char *label;
    int kind; /* 0=bb, 1=cyclic, 2=semidirect, 3=triv */
    int p1, p2, p3;
    int w;
    int sa[4], sb[4];
} ClosureSpec;

static void run_high_budget_closure(void) {
    printf("=== 2. HIGH-BUDGET EXACT CLOSURE OF TOP CANDIDATES (limit=80M nodes) ===\n");
    ClosureSpec specs[] = {
        {"Z_12xZ_6 [[144,10,13..14]]", 0, 12, 6, 0, 4, {0,63,34,42}, {0,47,58,71}},
        {"Z_60 [[120,8,13..14]]",      1, 60, 0, 0, 4, {0,3,55,10},  {0,13,39,40}},
        {"Z_16xZ_6 [[192,18,13..14]]", 0, 16, 6, 0, 4, {0,38,66,35}, {0,21,31,13}},
        {"Z_15rt4Z_6 [[180,12,13..16]]", 2, 15, 6, 4, 4, {0,67,43,18}, {0,68,64,20}},
        {"Z_15rt4Z_6 [[180,12,13..14]]", 2, 15, 6, 4, 4, {0,65,29,40}, {0,8,24,68}},
        {"Z_15xZ_6 [[180,14,13..15]]", 0, 15, 6, 0, 4, {0,76,81,1},  {0,39,58,10}},
    };
    int ns = (int)(sizeof(specs) / sizeof(specs[0]));
    for (int i = 0; i < ns; ++i) {
        FiniteGroup g;
        if (specs[i].kind == 0) grp_bb(&g, specs[i].p1, specs[i].p2);
        else if (specs[i].kind == 1) grp_cyclic(&g, specs[i].p1);
        else grp_semidirect(&g, specs[i].p1, specs[i].p2, specs[i].p3);
        CSSCode code;
        build_2bga_with_orbits(&code, &g, specs[i].sa, specs[i].w, specs[i].sb, specs[i].w);
        Bits256 lx[MAX_N], lz[MAX_N];
        int rx = 0, rz = 0;
        int k = build_logical_dual(code.hx, code.mx, code.hz, code.mz, code.n, lx, &rx, &rz);
        build_logical_dual(code.hz, code.mz, code.hx, code.mx, code.n, lz, &rz, &rx);
        DistResult dz = certify_dist_orbits(code.hx, code.mx, code.n, lx, k,
            code.num_orbits, code.orbit_rep, code.orbit_mask, 128, 80000000ULL, 0xABCDULL + (uint64_t)i);
        DistResult dx = g.is_abelian ? dz : certify_dist_orbits(code.hz, code.mz, code.n, lz, k,
            code.num_orbits, code.orbit_rep, code.orbit_mask, 128, 80000000ULL, 0xDCBAULL + (uint64_t)i);
        int dlb = dz.d_lb < dx.d_lb ? dz.d_lb : dx.d_lb;
        int dub = dz.d_ub < dx.d_ub ? dz.d_ub : dx.d_ub;
        int ex = dz.exact && dx.exact;
        int gx = exact_tanner_girth(code.hx, code.mx, code.n);
        int gz = g.is_abelian ? gx : exact_tanner_girth(code.hz, code.mz, code.n);
        printf("%-30s | ab=%d n=%3d k=%2d g=%d orb=%d | d=[%2d,%2d]%s (dX=[%d,%d] dZ=[%d,%d]) | nodes=(%llu,%llu) | kd2/n=[%.2f,%.2f]\n",
               specs[i].label, g.is_abelian, code.n, k, gx < gz ? gx : gz, code.num_orbits,
               dlb, dub, ex ? "*" : "?", dx.d_lb, dx.d_ub, dz.d_lb, dz.d_ub,
               (unsigned long long)dx.nodes, (unsigned long long)dz.nodes,
               (double)(k * dlb * dlb) / (double)code.n,
               (double)(k * dub * dub) / (double)code.n);
        fflush(stdout);
    }
    printf("\n");
}

static void run_matched_random_null(void) {
    printf("=== 3. MATCHED RANDOM NULL CONTROL (Uniform Cyclic GB & Uniform Non-Abelian 2BGA) ===\n");
    /* Compare uniform random polynomial draws (no subgroup bias, no optimization) at identical (n, w) */
    struct { const char *name; int kind; int p1, p2, p3; int w; int trials; } nulls[] = {
        {"RandCyclic(n=72,w=6)",   1, 36, 0, 0, 3, 2000},
        {"RandCyclic(n=90,w=6)",   1, 45, 0, 0, 3, 2000},
        {"RandCyclic(n=108,w=6)",  1, 54, 0, 0, 3, 2000},
        {"RandCyclic(n=144,w=6)",  1, 72, 0, 0, 3, 2000},
        {"RandCyclic(n=120,w=8)",  1, 60, 0, 0, 4, 2000},
        {"RandCyclic(n=144,w=8)",  1, 72, 0, 0, 4, 2000},
        {"RandBB(n=144,w=6)",      0, 12, 6, 0, 3, 2000},
        {"RandSemidirect(n=144,w=6)", 2, 12, 6, 5, 3, 2000},
        {"RandSemidirect(n=144,w=8)", 2, 12, 6, 5, 4, 2000},
    };
    int nn = (int)(sizeof(nulls) / sizeof(nulls[0]));
    uint64_t st = 0x55AA55AA13572468ULL;
    for (int ni = 0; ni < nn; ++ni) {
        FiniteGroup g;
        if (nulls[ni].kind == 0) grp_bb(&g, nulls[ni].p1, nulls[ni].p2);
        else if (nulls[ni].kind == 1) grp_cyclic(&g, nulls[ni].p1);
        else grp_semidirect(&g, nulls[ni].p1, nulls[ni].p2, nulls[ni].p3);
        int L = g.order, n = 2 * L, w = nulls[ni].w;
        int n_g6 = 0, n_kpos = 0, n_g6_kpos = 0, max_k_all = 0, max_k_g6 = 0;
        int best_k_d2 = 0, best_k = 0, best_d = 0;
        long long sum_k_g6 = 0;
        CSSCode code;
        for (int t = 0; t < nulls[ni].trials; ++t) {
            int sa[4], sb[4];
            pick_distinct(&st, L, w, sa, 0, &g); /* PURE uniform random distinct elements */
            pick_distinct(&st, L, w, sb, 0, &g);
            for (int r = 0; r < L; ++r) { b_zero(&code.hx[r]); b_zero(&code.hz[r]); }
            for (int x = 0; x < L; ++x) {
                for (int i = 0; i < w; ++i) {
                    int y = g.mul[g.inv[sa[i]]][x];
                    b_flip(&code.hx[x], y); b_flip(&code.hz[y], L + x);
                }
                for (int j = 0; j < w; ++j) {
                    int y = g.mul[x][g.inv[sb[j]]];
                    b_flip(&code.hx[x], L + y); b_flip(&code.hz[y], x);
                }
            }
            int g6 = (!has_girth_4(code.hx, L)) && (g.is_abelian || !has_girth_4(code.hz, L));
            if (g6) ++n_g6;
            int rx = fast_f2_rank(code.hx, L, n);
            int rz = g.is_abelian ? rx : fast_f2_rank(code.hz, L, n);
            int k = n - rx - rz;
            if (k > 0) { ++n_kpos; if (k > max_k_all) max_k_all = k; }
            if (g6 && k > 0) {
                ++n_g6_kpos;
                sum_k_g6 += k;
                if (k > max_k_g6) max_k_g6 = k;
                if (k >= 6) {
                    Bits256 lx[MAX_N], lz[MAX_N], tmpw;
                    int rx2 = 0, rz2 = 0;
                    build_logical_dual(code.hx, L, code.hz, L, n, lx, &rx2, &rz2);
                    int duz = find_logical_ub(code.hx, L, n, lx, k, 16, st ^ (uint64_t)t, &tmpw);
                    int dux = duz;
                    if (!g.is_abelian) {
                        build_logical_dual(code.hz, L, code.hx, L, n, lz, &rz2, &rx2);
                        dux = find_logical_ub(code.hz, L, n, lz, k, 16, st ^ (uint64_t)(t + 999), &tmpw);
                    }
                    int du = duz < dux ? duz : dux;
                    if (k * du * du > best_k_d2) { best_k_d2 = k * du * du; best_k = k; best_d = du; }
                }
            }
        }
        printf("%-26s | trials=%4d | g>=6:%4d (%5.1f%%) | k>0:%4d (%5.1f%%) | g>=6&k>0:%4d (%5.1f%%) | meank=%.2f maxk=%2d | best_null_ub_merit=%.2f (k=%d,d<=%d)\n",
               nulls[ni].name, nulls[ni].trials,
               n_g6, 100.0 * n_g6 / nulls[ni].trials,
               n_kpos, 100.0 * n_kpos / nulls[ni].trials,
               n_g6_kpos, 100.0 * n_g6_kpos / nulls[ni].trials,
               n_g6_kpos ? (double)sum_k_g6 / (double)n_g6_kpos : 0.0,
               max_k_g6, (double)best_k_d2 / (double)n, best_k, best_d);
        fflush(stdout);
    }
}

int main(void) {
    run_bruteforce_adversarial_check();
    run_high_budget_closure();
    run_matched_random_null();
    return 0;
}
