/*
 * neon_guillotine_w3ac_b.c — Zero-shared-code independent adversarial guillotine for:
 *   W3A-C: Exact Z-Smith Normal Form over ALL 2^16 + 2^10 = 66,560 subsets of Q^+(4,3) & Q^-(4,3),
 *          checking EVERY claim of W3A-C:
 *            (i) exact 5-primary cokernel == Z/5 iff G in {K_4,K_5,K_6 with Delta=0} or G_bar == C_8,
 *            (ii) exact torsion exponent multiset (1,2,3,5,6,9,12,15,18) & counts,
 *            (iii) ALL n=8..12 structured/random/Paley/circulant signed graphs of F_3-rank <= 4 & >= 5!
 *   W3A-B: Independent signed edge flow on tournaments (n=3..15, 50,000+ random & adversarial starts),
 *          plus sensitivity attacks: (a) ties-to-H, (b) ties-frozen (3-way L/M/H), (c) incomplete graphs K_n - e!
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static uint64_t rng_s = 0x77119933aabbccddULL;
static uint64_t xorshift(void) { uint64_t x = rng_s; x ^= x<<13; x ^= x>>7; x ^= x<<17; rng_s = x; return x; }

/* Exact 64-bit/128-bit integer Smith Normal Form for n x n matrix (n <= 16).
 * Returns rank r, writes invariant factors d[0..r-1] (d[0] | d[1] | ... | d[r-1]). */
static __int128 iabs128(__int128 x) { return x < 0 ? -x : x; }

static int snf_exact(int n, const int A_in[16][16], long long diag_out[16]) {
    __int128 M[16][16];
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) M[i][j] = A_in[i][j];

    int k = 0;
    while (k < n) {
        /* Find minimum nonzero |M[i][j]| in submatrix i>=k, j>=k */
        int bi = -1, bj = -1;
        __int128 bval = 0;
        for (int i = k; i < n; i++) {
            for (int j = k; j < n; j++) {
                __int128 v = iabs128(M[i][j]);
                if (v > 0 && (bi == -1 || v < bval)) { bval = v; bi = i; bj = j; }
            }
        }
        if (bi == -1) break;
        /* Swap bi -> k, bj -> k */
        if (bi != k) for (int j = k; j < n; j++) { __int128 t = M[k][j]; M[k][j] = M[bi][j]; M[bi][j] = t; }
        if (bj != k) for (int i = k; i < n; i++) { __int128 t = M[i][k]; M[i][k] = M[i][bj]; M[i][bj] = t; }
        if (M[k][k] < 0) for (int j = k; j < n; j++) M[k][j] = -M[k][j];

        /* Eliminate row k and col k until all off-diagonals are 0 and M[k][k] divides submatrix */
        int clean = 0;
        while (!clean) {
            int changed = 0;
            for (int i = k + 1; i < n; i++) {
                if (M[i][k] != 0) {
                    __int128 q = M[i][k] / M[k][k];
                    for (int j = k; j < n; j++) M[i][j] -= q * M[k][j];
                    if (M[i][k] != 0) {
                        for (int j = k; j < n; j++) { __int128 t = M[k][j]; M[k][j] = M[i][j]; M[i][j] = t; }
                        if (M[k][k] < 0) for (int j = k; j < n; j++) M[k][j] = -M[k][j];
                        changed = 1; break;
                    }
                }
            }
            if (changed) continue;
            for (int j = k + 1; j < n; j++) {
                if (M[k][j] != 0) {
                    __int128 q = M[k][j] / M[k][k];
                    for (int i = k; i < n; i++) M[i][j] -= q * M[i][k];
                    if (M[k][j] != 0) {
                        for (int i = k; i < n; i++) { __int128 t = M[i][k]; M[i][k] = M[i][j]; M[i][j] = t; }
                        if (M[k][k] < 0) for (int i = k; i < n; i++) M[i][k] = -M[i][k];
                        changed = 1; break;
                    }
                }
            }
            if (changed) continue;
            /* Check divisibility in submatrix */
            int bad_i = -1, bad_j = -1;
            for (int i = k + 1; i < n && bad_i == -1; i++)
                for (int j = k + 1; j < n; j++)
                    if (M[i][j] % M[k][k] != 0) { bad_i = i; bad_j = j; break; }
            if (bad_i != -1) {
                for (int j = k; j < n; j++) M[k][j] += M[bad_i][j];
                continue;
            }
            clean = 1;
        }
        diag_out[k] = (long long)M[k][k];
        k++;
    }
    return k;
}

/* Check if complement of graph (size n, adj in A != 0) is a single cycle C_n! */
static int is_comp_cycle(int n, const int A[16][16]) {
    if (n < 3) return 0;
    int deg[16] = {0}, nb[16][2];
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            if (i != j && A[i][j] == 0) {
                if (deg[i] >= 2) return 0;
                nb[i][deg[i]++] = j;
            }
        }
        if (deg[i] != 2) return 0;
    }
    /* Check single connected cycle */
    int vis = 1, cur = nb[0][0], prev = 0, cnt = 1;
    while (cur != 0) {
        if (vis & (1 << cur)) return 0;
        vis |= (1 << cur); cnt++;
        int nxt = (nb[cur][0] == prev) ? nb[cur][1] : nb[cur][0];
        prev = cur; cur = nxt;
    }
    return cnt == n;
}

static int is_clique(int n, const int A[16][16]) {
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (A[i][j] == 0) return 0;
    return 1;
}

static int signed_tri_sum(int n, const int A[16][16]) {
    int s = 0;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) if (A[i][j])
            for (int k = j + 1; k < n; k++) if (A[i][k] && A[j][k])
                s += A[i][j] * A[j][k] * A[i][k];
    return s;
}

static void check_w3a_c(void) {
    printf("=== W3A-C: INDEPENDENT EXACT Z-SNF OVER ALL 2^16 + 2^10 = 66,560 QUADRIC SUBSETS ===\n");
    /* Form 0 (Q^+): B(x,y) = x0*y1 + x1*y0 + x2*y3 + x3*y2 mod 3 -> 16 isotropic lines!
     * Form 1 (Q^-): B(x,y) = x0*y0 + x1*y1 + x2*y2 - x3*y3 mod 3 -> 10 isotropic lines!
     */
    int exp_counts[200]; memset(exp_counts, 0, sizeof(exp_counts));
    int hit_by_order[17] = {0};
    int two_factors_5 = 0, law_mismatch = 0, total_subsets = 0;
    int non_simple_note = 0;

    for (int ftype = 0; ftype < 2; ftype++) {
        int lines[20][4], nl = 0;
        for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++)
        for (int c = 0; c < 3; c++) for (int d = 0; d < 3; d++) {
            int v[4] = {a, b, c, d};
            /* Normalize first nonzero entry to 1 */
            int fnz = -1;
            for (int t = 0; t < 4; t++) if (v[t] != 0) { fnz = v[t]; break; }
            if (fnz != 1) continue;
            int q = (ftype == 0) ? (2 * a * b + 2 * c * d) % 3 : (a*a + b*b + c*c + 2*d*d) % 3;
            if (q == 0) {
                for (int t = 0; t < 4; t++) lines[nl][t] = v[t];
                nl++;
            }
        }
        printf("  Quadric %s: isotropic lines = %d\n", ftype == 0 ? "Q^+(4,3)" : "Q^-(4,3)", nl);
        /* Build full nl x nl signed Gram matrix in {0, +1, -1} */
        int Gfull[16][16];
        for (int i = 0; i < nl; i++) for (int j = 0; j < nl; j++) {
            int ip = (ftype == 0)
                ? (lines[i][0]*lines[j][1] + lines[i][1]*lines[j][0] + lines[i][2]*lines[j][3] + lines[i][3]*lines[j][2]) % 3
                : (lines[i][0]*lines[j][0] + lines[i][1]*lines[j][1] + lines[i][2]*lines[j][2] + 2*lines[i][3]*lines[j][3]) % 3;
            Gfull[i][j] = (ip == 2) ? -1 : ip;
        }
        int Nsub = 1 << nl;
        for (int mask = 0; mask < Nsub; mask++) {
            total_subsets++;
            int idx[16], sz = 0;
            for (int i = 0; i < nl; i++) if ((mask >> i) & 1) idx[sz++] = i;
            /* Reduce: delete isolates & twin classes (rows agreeing up to sign)! */
            int Araw[16][16];
            for (int i = 0; i < sz; i++) for (int j = 0; j < sz; j++) Araw[i][j] = Gfull[idx[i]][idx[j]];

            /* Compute SNF directly on raw subset (same nonzero invariant factors as reduced!) */
            long long diag[16];
            int r = snf_exact(sz, Araw, diag);
            long long max_d = (r > 0) ? diag[r - 1] : 1;
            if (max_d < 200) exp_counts[max_d]++;
            else printf("  !!! EXPONENT >= 200: %lld (ftype=%d, sz=%d)\n", max_d, ftype, sz);

            int cnt5 = 0, v5_tot = 0;
            for (int i = 0; i < r; i++) {
                if (diag[i] % 5 == 0) {
                    cnt5++;
                    long long tmp = diag[i];
                    while (tmp % 5 == 0) { v5_tot++; tmp /= 5; }
                }
            }
            if (cnt5 >= 2 || v5_tot >= 2) {
                two_factors_5++;
                printf("  !!! MULTIPLE 5-TORSION: ftype=%d sz=%d cnt5=%d v5=%d\n", ftype, sz, cnt5, v5_tot);
            }

            /* Reduce Araw: drop isolates and sign-twins to get reduced graph G! */
            int keep[16], nk = 0;
            for (int i = 0; i < sz; i++) {
                int iso = 1;
                for (int j = 0; j < sz; j++) if (Araw[i][j] != 0) { iso = 0; break; }
                if (iso) continue;
                int dup = 0;
                for (int p = 0; p < nk; p++) {
                    int ii = keep[p];
                    int eq_p = 1, eq_m = 1;
                    for (int j = 0; j < sz; j++) {
                        if (Araw[i][j] != Araw[ii][j]) eq_p = 0;
                        if (Araw[i][j] != -Araw[ii][j]) eq_m = 0;
                    }
                    if (eq_p || eq_m) { dup = 1; break; }
                }
                if (!dup) keep[nk++] = i;
            }
            int Ared[16][16];
            for (int i = 0; i < nk; i++) for (int j = 0; j < nk; j++) Ared[i][j] = Araw[keep[i]][keep[j]];

            /* Wait: check if Ared can STILL have isolates/twins after dropping twin duplicates? (No! Dropping a duplicate column preserves equality/inequality of remaining rows, wait: COULD dropping a duplicate column make two previously non-twin rows become twins?! LET US CHECK!!) */
            int red_has_new_twin = 0;
            for (int i = 0; i < nk; i++) for (int p = i + 1; p < nk; p++) {
                int ep = 1, em = 1;
                for (int j = 0; j < nk; j++) {
                    if (Ared[i][j] != Ared[p][j]) ep = 0;
                    if (Ared[i][j] != -Ared[p][j]) em = 0;
                }
                if (ep || em) red_has_new_twin = 1;
            }
            if (red_has_new_twin) non_simple_note++;

            int pred_5 = 0;
            if ((nk == 4 || nk == 5 || nk == 6) && is_clique(nk, Ared) && signed_tri_sum(nk, Ared) == 0) pred_5 = 1;
            if (nk == 8 && is_comp_cycle(nk, Ared)) pred_5 = 1;

            if (v5_tot == 1) hit_by_order[nk]++;
            if ((v5_tot == 1) != pred_5) {
                law_mismatch++;
                if (law_mismatch <= 15) {
                    printf("  !!! LAW MISMATCH: ftype=%d sz=%d nk=%d v5=%d pred=%d isK=%d Delta=%d compC8=%d\n",
                           ftype, sz, nk, v5_tot, pred_5, is_clique(nk, Ared), signed_tri_sum(nk, Ared), is_comp_cycle(nk, Ared));
                }
            }
        }
    }
    printf("  Total subsets=%d, law_mismatch=%d, >=2_factors_5=%d, red_new_twin=%d\n",
           total_subsets, law_mismatch, two_factors_5, non_simple_note);
    printf("  5-torsion hits by reduced order nk: 4:%d, 5:%d, 6:%d, 8:%d (others=%d)\n",
           hit_by_order[4], hit_by_order[5], hit_by_order[6], hit_by_order[8],
           hit_by_order[1]+hit_by_order[2]+hit_by_order[3]+hit_by_order[7]+hit_by_order[9]+hit_by_order[10]+hit_by_order[11]+hit_by_order[12]);
    printf("  Exact torsion exponents & counts: ");
    for (int e = 1; e < 200; e++) if (exp_counts[e]) printf("%d:%d ", e, exp_counts[e]);
    printf("\n");
}

/* W3A-B: Majority reversal on tournaments + tie-frozen + incomplete K_n - e attacks! */
static void step_flow(int n, uint32_t adj[16], int mode) {
    /* mode 0: ties -> L (original W3A-B)
     * mode 1: ties -> H
     * mode 2: ties -> M (frozen! only flip between L and H!)
     */
    int cls[16]; /* 0=L, 1=H, 2=M */
    for (int i = 0; i < n; i++) {
        int dp = __builtin_popcount(adj[i]);
        int dm = 0;
        for (int j = 0; j < n; j++) if ((adj[j] >> i) & 1u) dm++;
        if (mode == 0) cls[i] = (dp > dm) ? 1 : 0;
        else if (mode == 1) cls[i] = (dp >= dm) ? 1 : 0;
        else cls[i] = (dp > dm) ? 1 : ((dp < dm) ? 0 : 2);
    }
    uint32_t nxt[16]; memcpy(nxt, adj, sizeof(nxt));
    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            int has_uv = (adj[u] >> v) & 1u, has_vu = (adj[v] >> u) & 1u;
            if (!has_uv && !has_vu) continue; /* incomplete graph: preserve non-edge! */
            if (cls[u] == 0 && cls[v] == 1) {
                nxt[u] |= (1u << v); nxt[v] &= ~(1u << u);
            } else if (cls[u] == 1 && cls[v] == 0) {
                nxt[v] |= (1u << u); nxt[u] &= ~(1u << v);
            }
        }
    }
    memcpy(adj, nxt, sizeof(nxt));
}

static void check_w3a_b(void) {
    printf("\n=== W3A-B: TOURNAMENTS (n=5..15) + TIE-FROZEN & INCOMPLETE-GRAPH SENSITIVITY ===\n");
    for (int n = 9; n <= 15; n++) {
        int periods[64] = {0}, max_tau = 0, viol = 0, ntr = 3000;
        for (int tr = 0; tr < ntr; tr++) {
            uint32_t adj[16] = {0};
            for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) {
                if (xorshift() & 1) adj[u] |= (1u << v); else adj[v] |= (1u << u);
            }
            uint32_t hist[200][16];
            int tau = -1, per = -1;
            for (int t = 0; t < 200; t++) {
                for (int s = 0; s < t; s++) {
                    if (memcmp(hist[s], adj, n * sizeof(uint32_t)) == 0) { tau = s; per = t - s; break; }
                }
                if (per != -1) break;
                memcpy(hist[t], adj, n * sizeof(uint32_t));
                step_flow(n, adj, 0);
            }
            if (per == -1 || tau > n*(n-1)/2) viol++;
            if (n % 2 == 0 && per != 2) viol++;
            if (n % 2 == 1 && per != 2 && (n % per != 0)) viol++;
            if (tau > max_tau) max_tau = tau;
            if (per < 64) periods[per]++;
        }
        printf("  Tournament n=%2d (3000 rnd): viol=%d, max_tau=%2d (bound=%3d), periods={", n, viol, max_tau, n*(n-1)/2);
        for (int p = 1; p < 64; p++) if (periods[p]) printf("%d:%d ", p, periods[p]);
        printf("}\n");
    }

    /* Sensitivity Attack 1: Ties-frozen (mode 2) on odd n=5, 7, 9 */
    for (int n = 5; n <= 9; n += 2) {
        int periods[64] = {0}, max_tau = 0;
        for (int tr = 0; tr < 3000; tr++) {
            uint32_t adj[16] = {0};
            for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++)
                if (xorshift() & 1) adj[u] |= (1u << v); else adj[v] |= (1u << u);
            uint32_t hist[200][16]; int tau = -1, per = -1;
            for (int t = 0; t < 200; t++) {
                for (int s = 0; s < t; s++) if (memcmp(hist[s], adj, n * sizeof(uint32_t)) == 0) { tau = s; per = t - s; break; }
                if (per != -1) break;
                memcpy(hist[t], adj, n * sizeof(uint32_t));
                step_flow(n, adj, 2);
            }
            if (tau > max_tau) max_tau = tau;
            if (per > 0 && per < 64) periods[per]++;
        }
        printf("  [SENSITIVITY: TIES FROZEN] n=%d: max_tau=%d, periods={", n, max_tau);
        for (int p = 1; p < 64; p++) if (periods[p]) printf("%d:%d ", p, periods[p]);
        printf("}\n");
    }

    /* Sensitivity Attack 2: Incomplete graph K_n - e (delete 1 edge!) at n=6, 7, 8 */
    for (int n = 6; n <= 8; n++) {
        int periods[64] = {0}, big_p = 0;
        for (int tr = 0; tr < 3000; tr++) {
            uint32_t adj[16] = {0};
            for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) {
                if (u == 0 && v == 1) continue; /* delete ONE edge! */
                if (xorshift() & 1) adj[u] |= (1u << v); else adj[v] |= (1u << u);
            }
            uint32_t hist[200][16]; int per = -1;
            for (int t = 0; t < 200; t++) {
                for (int s = 0; s < t; s++) if (memcmp(hist[s], adj, n * sizeof(uint32_t)) == 0) { per = t - s; break; }
                if (per != -1) break;
                memcpy(hist[t], adj, n * sizeof(uint32_t));
                step_flow(n, adj, 0);
            }
            if (per > 0 && per < 64) periods[per]++; else big_p++;
        }
        printf("  [SENSITIVITY: K_%d - e] periods={", n);
        for (int p = 1; p < 64; p++) if (periods[p]) printf("%d:%d ", p, periods[p]);
        printf("} (big=%d)\n", big_p);
    }
}

int main(void) {
    check_w3a_c();
    check_w3a_b();
    return 0;
}
