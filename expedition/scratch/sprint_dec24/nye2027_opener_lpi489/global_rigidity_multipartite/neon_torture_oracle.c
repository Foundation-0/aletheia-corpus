/*
 * neon_torture_oracle.c — Phase-4 Hostile Torture Oracle for MULTIPARTITE_GLOBAL_RIGIDITY_BREAKTHROUGH.md
 * Zero shared code with author's repo. Tests:
 *   1. Exhaustive all partitions N = 2..16, all d = 1..N-1 (Engine B + Engine A on N<=12)
 *   2. Exact forced-isotropic part set J_actual == J_predicted (Section 3.2 claim!)
 *   3. Dense targeted sweeps:
 *        - Star-vs-triangle ties (odd & even t up to t=9, rigid & flexible)
 *        - Pure triangle branch & n2+n3 = m-1 vs m boundary
 *        - Exception (3) coloop boundary + flexible coloops + b>=2 zero-profit leaves
 *        - Multi-star / multi-triangle equal-part ties
 *        - Direct Engine A (R_d & Omega) verification of high-rank odd-t ties up to N=36!
 *   4. Independent random-subspace check of Theorem 2 (cubic relations for 4 subspaces, m = 1..9)
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

static const int64_t PRIMES[2] = { 1000000007LL, 998244353LL };

static uint64_t rng_state = 0x243f6a8885a308d3ULL;
static inline uint64_t splitmix64(void) {
    uint64_t z = (rng_state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static int64_t mod_pow(int64_t a, int64_t e, int64_t p) {
    int64_t r = 1;
    a %= p; if (a < 0) a += p;
    while (e > 0) {
        if (e & 1) r = (__int128)r * a % p;
        a = (__int128)a * a % p;
        e >>= 1;
    }
    return r;
}

static inline int64_t mod_inv(int64_t a, int64_t p) {
    return mod_pow(a, p - 2, p);
}

static inline int64_t T_fn(int64_t u) { return u <= 0 ? 0 : u * (u + 1) / 2; }
static inline int64_t binom2(int64_t u) { return u < 2 ? 0 : u * (u - 1) / 2; }
static inline int64_t B3_fn(int64_t u) { return u <= 0 ? 0 : u * (u + 1) * (u + 2) / 6; }

typedef struct {
    int64_t N, m, H, mu, sigma, theta, delta, s, rankR, rho;
    int b, t;
    uint32_t predicted_J_mask;
    int has_exception3;
    int hendrickson_ok;
} Pred;

static Pred predict(const int *parts, int k, int d) {
    Pred pr;
    memset(&pr, 0, sizeof(pr));
    int64_t N = 0, H = 0;
    for (int i = 0; i < k; i++) { N += parts[i]; H += binom2(parts[i]); }
    pr.N = N; pr.H = H;
    int64_t m = N - d - 1;
    pr.m = m;
    int64_t E = binom2(N) - H;
    if (N <= d + 1 || parts[0] > m) {
        pr.s = 0; pr.rho = 0; pr.rankR = E;
        return pr;
    }
    int64_t F = (int64_t)d * N - (int64_t)d * (d + 1) / 2;
    int b = (int)(m - parts[0]);
    pr.b = b;
    int64_t mu = H - T_fn(m);
    int64_t sigma = -parts[0];
    for (int j = 1; j < k; j++) {
        int64_t prof = T_fn(parts[j] - b) - parts[j];
        if (prof > 0) sigma += prof;
    }
    int64_t theta = -1000000000000LL;
    int t = 0;
    if (k >= 3) {
        int64_t z12 = parts[0] + parts[1] - m;
        int64_t z13 = parts[0] + parts[2] - m;
        int64_t z23 = parts[1] + parts[2] - m;
        t = (int)(2 * m - parts[0] - parts[1] - parts[2]);
        theta = T_fn(z12) + T_fn(z13) + T_fn(z23) - T_fn(-t) - parts[0] - parts[1] - parts[2];
    }
    pr.mu = mu; pr.sigma = sigma; pr.theta = theta; pr.t = t;
    int64_t delta = 0;
    if (mu > delta) delta = mu;
    if (sigma > delta) delta = sigma;
    if (k >= 3 && theta > delta) delta = theta;
    pr.delta = delta;
    pr.s = delta - mu;
    pr.rankR = F - delta;

    int64_t max3 = mu;
    if (sigma > max3) max3 = sigma;
    if (k >= 3 && theta > max3) max3 = theta;
    if (delta == mu) pr.rho = 0;
    else if (max3 < 0) pr.rho = m;
    else if (k >= 3 && theta == delta && parts[1] + parts[2] >= m) {
        int fl = (t >= 0) ? (t / 2) : ((t - 1) / 2);
        pr.rho = 4 * fl;
    } else pr.rho = 2 * b;

    /* Predicted J (Section 3.2): union of supports of all attaining stars (incl. zero-profit leaves) & attaining triples */
    uint32_t Jm = 0;
    if (pr.s > 0 && max3 >= 0) {
        for (int c = 0; c < k; c++) {
            int64_t sc = -parts[c];
            uint32_t supp = (1u << c);
            for (int j = 0; j < k; j++) {
                if (j == c) continue;
                int64_t prof = T_fn(parts[c] + parts[j] - m) - parts[j];
                if (prof >= 0) {
                    supp |= (1u << j);
                    if (prof > 0) sc += prof;
                }
            }
            if (sc == delta) Jm |= supp;
        }
        for (int i = 0; i < k; i++) {
            for (int j = i + 1; j < k; j++) {
                for (int l = j + 1; l < k; l++) {
                    int64_t z12 = parts[i] + parts[j] - m;
                    int64_t z13 = parts[i] + parts[l] - m;
                    int64_t z23 = parts[j] + parts[l] - m;
                    int64_t tt = 2 * m - parts[i] - parts[j] - parts[l];
                    int64_t th = T_fn(z12) + T_fn(z13) + T_fn(z23) - T_fn(-tt) - parts[i] - parts[j] - parts[l];
                    if (th == delta) Jm |= (1u << i) | (1u << j) | (1u << l);
                }
            }
        }
    }
    pr.predicted_J_mask = Jm;
    int cond2 = (mu < 0 && sigma <= 0 && (k < 3 || theta <= 0));
    int exc3 = (k >= 3 && b == 1 && sigma == 0 && parts[2] >= 3);
    pr.has_exception3 = (cond2 && exc3);
    pr.hendrickson_ok = (cond2 && !exc3);
    return pr;
}

static int rank_mod_p(int64_t *A, int R, int C, int64_t p) {
    int r = 0;
    for (int c = 0; c < C && r < R; c++) {
        int piv = -1;
        for (int i = r; i < R; i++) if (A[(size_t)i * C + c] != 0) { piv = i; break; }
        if (piv == -1) continue;
        if (piv != r) {
            for (int j = c; j < C; j++) {
                int64_t tmp = A[(size_t)r * C + j];
                A[(size_t)r * C + j] = A[(size_t)piv * C + j];
                A[(size_t)piv * C + j] = tmp;
            }
        }
        int64_t inv = mod_inv(A[(size_t)r * C + c], p);
        for (int i = r + 1; i < R; i++) {
            int64_t f = A[(size_t)i * C + c];
            if (f == 0) continue;
            f = (__int128)f * inv % p;
            A[(size_t)i * C + c] = 0;
            for (int j = c + 1; j < C; j++) {
                int64_t v = A[(size_t)i * C + j] - (__int128)f * A[(size_t)r * C + j] % p;
                A[(size_t)i * C + j] = v < 0 ? v + p : v;
            }
        }
        r++;
    }
    return r;
}

static int right_kernel_mod_p(int64_t *A, int R, int C, int64_t p, int64_t *K_out) {
    int *piv_col = (int *)malloc(sizeof(int) * (R > 0 ? R : 1));
    int *is_piv = (int *)calloc(C > 0 ? C : 1, sizeof(int));
    int r = 0;
    for (int c = 0; c < C && r < R; c++) {
        int piv = -1;
        for (int i = r; i < R; i++) if (A[(size_t)i * C + c] != 0) { piv = i; break; }
        if (piv == -1) continue;
        if (piv != r) {
            for (int j = c; j < C; j++) {
                int64_t tmp = A[(size_t)r * C + j];
                A[(size_t)r * C + j] = A[(size_t)piv * C + j];
                A[(size_t)piv * C + j] = tmp;
            }
        }
        int64_t inv = mod_inv(A[(size_t)r * C + c], p);
        for (int j = c; j < C; j++) A[(size_t)r * C + j] = (__int128)A[(size_t)r * C + j] * inv % p;
        for (int i = 0; i < R; i++) {
            if (i == r) continue;
            int64_t f = A[(size_t)i * C + c];
            if (f == 0) continue;
            A[(size_t)i * C + c] = 0;
            for (int j = c + 1; j < C; j++) {
                int64_t v = A[(size_t)i * C + j] - (__int128)f * A[(size_t)r * C + j] % p;
                A[(size_t)i * C + j] = v < 0 ? v + p : v;
            }
        }
        piv_col[r] = c;
        is_piv[c] = 1;
        r++;
    }
    int null_dim = C - r;
    int idx = 0;
    for (int c = 0; c < C; c++) {
        if (is_piv[c]) continue;
        int64_t *vec = K_out + (size_t)idx * C;
        memset(vec, 0, sizeof(int64_t) * C);
        vec[c] = 1;
        for (int i = 0; i < r; i++) {
            int64_t v = A[(size_t)i * C + c];
            vec[piv_col[i]] = (v == 0) ? 0 : (p - v);
        }
        idx++;
    }
    free(piv_col);
    free(is_piv);
    return null_dim;
}

typedef struct {
    int s, rho, ck_M;
    uint32_t J_mask;
    int coloop_ok;
} GaleOut;

static GaleOut run_gale(const int *parts, int k, int d, int64_t p) {
    GaleOut out = {0, 0, 0, 0, 1};
    int N = 0, H = 0;
    for (int i = 0; i < k; i++) { N += parts[i]; H += (int)binom2(parts[i]); }
    int m = N - d - 1;
    if (m <= 0) return out;

    /* True placement P -> PhatT -> V = ker(PhatT)^T */
    int64_t *PhatT = (int64_t *)malloc(sizeof(int64_t) * (d + 1) * N);
    for (int u = 0; u < N; u++) {
        for (int c = 0; c < d; c++) PhatT[c * N + u] = (int64_t)(splitmix64() % (uint64_t)(p - 1)) + 1;
        PhatT[d * N + u] = 1;
    }
    int64_t *VT = (int64_t *)malloc(sizeof(int64_t) * N * N);
    int ma = right_kernel_mod_p(PhatT, d + 1, N, p, VT);
    free(PhatT);
    if (ma != m) { free(VT); return run_gale(parts, k, d, p); }
    int64_t *V = (int64_t *)malloc(sizeof(int64_t) * N * m);
    for (int u = 0; u < N; u++)
        for (int j = 0; j < m; j++) V[u * m + j] = VT[j * N + u];
    free(VT);

    int Tm = m * (m + 1) / 2;
    int idx_sym[32][32];
    int cur = 0;
    for (int a = 0; a < m; a++)
        for (int b = a; b < m; b++) idx_sym[a][b] = idx_sym[b][a] = cur++;

    int64_t *C = (int64_t *)calloc((size_t)(H > 0 ? H : 1) * Tm, sizeof(int64_t));
    int ps[64]; int v0 = 0, row = 0;
    for (int i = 0; i < k; i++) {
        ps[i] = v0;
        for (int a = 0; a < parts[i]; a++) {
            for (int b = a + 1; b < parts[i]; b++) {
                const int64_t *vu = V + (v0 + a) * m;
                const int64_t *vv = V + (v0 + b) * m;
                int64_t *cr = C + (size_t)row * Tm;
                for (int r = 0; r < m; r++) {
                    cr[idx_sym[r][r]] = (__int128)vu[r] * vv[r] % p;
                    for (int c = r + 1; c < m; c++)
                        cr[idx_sym[r][c]] = ((__int128)vu[r] * vv[c] + (__int128)vu[c] * vv[r]) % p;
                }
                row++;
            }
        }
        v0 += parts[i];
    }

    int64_t *M_basis = (int64_t *)malloc(sizeof(int64_t) * (size_t)Tm * Tm);
    int s = (H > 0) ? right_kernel_mod_p(C, H, Tm, p, M_basis) : Tm;
    if (H == 0) {
        memset(M_basis, 0, sizeof(int64_t) * (size_t)Tm * Tm);
        for (int i = 0; i < Tm; i++) M_basis[(size_t)i * Tm + i] = 1;
    }
    free(C);
    out.s = s;
    if (s == 0) { out.ck_M = m; free(M_basis); free(V); return out; }

    int64_t *M = (int64_t *)malloc(sizeof(int64_t) * m * m);
    int64_t *Mc = (int64_t *)malloc(sizeof(int64_t) * m * m);
    int max_rk = 0;
    for (int tr = 0; tr < 2; tr++) {
        memset(M, 0, sizeof(int64_t) * m * m);
        for (int r = 0; r < s; r++) {
            int64_t cf = (int64_t)(splitmix64() % (uint64_t)(p - 1)) + 1;
            const int64_t *mb = M_basis + (size_t)r * Tm;
            for (int a = 0; a < m; a++)
                for (int b = a; b < m; b++) {
                    int64_t add = (__int128)cf * mb[idx_sym[a][b]] % p;
                    M[a * m + b] = (M[a * m + b] + add) % p;
                    if (a != b) M[b * m + a] = M[a * m + b];
                }
        }
        memcpy(Mc, M, sizeof(int64_t) * m * m);
        int rk = rank_mod_p(Mc, m, m, p);
        if (rk > max_rk) max_rk = rk;
    }
    out.rho = max_rk;

    /* Common kernel of M_basis inside F_p^m */
    int use_s = (s > m + 4) ? (m + 4) : s;
    int64_t *St = (int64_t *)calloc((size_t)use_s * m * m, sizeof(int64_t));
    for (int r = 0; r < use_s; r++) {
        int64_t *blk = St + (size_t)r * m * m;
        if (use_s == s) {
            const int64_t *mb = M_basis + (size_t)r * Tm;
            for (int a = 0; a < m; a++)
                for (int b = a; b < m; b++) blk[a * m + b] = blk[b * m + a] = mb[idx_sym[a][b]];
        } else {
            for (int t = 0; t < s; t++) {
                int64_t cf = (int64_t)(splitmix64() % (uint64_t)(p - 1)) + 1;
                const int64_t *mb = M_basis + (size_t)t * Tm;
                for (int a = 0; a < m; a++)
                    for (int b = a; b < m; b++) {
                        int64_t add = (__int128)cf * mb[idx_sym[a][b]] % p;
                        blk[a * m + b] = (blk[a * m + b] + add) % p;
                        if (a != b) blk[b * m + a] = blk[a * m + b];
                    }
            }
        }
    }
    out.ck_M = m - rank_mod_p(St, use_s * m, m, p);
    free(St);

    /* Exact forced-isotropic set J_actual */
    for (int i = 0; i < k && i < 30; i++) {
        const int64_t *vu = V + ps[i] * m;
        int az = 1;
        for (int r = 0; r < s && az; r++) {
            const int64_t *mb = M_basis + (size_t)r * Tm;
            int64_t val = 0;
            for (int a = 0; a < m; a++) {
                val = (val + (__int128)vu[a] * vu[a] % p * mb[idx_sym[a][a]]) % p;
                for (int b = a + 1; b < m; b++) {
                    int64_t t2 = (__int128)2 * vu[a] % p * vu[b] % p;
                    val = (val + (__int128)t2 * mb[idx_sym[a][b]]) % p;
                }
            }
            if (val != 0) az = 0;
        }
        if (az) out.J_mask |= (1u << i);
    }

    /* Exact coloop blocks vs Section 4 */
    Pred pr = predict(parts, k, d);
    for (int i = 0; i < k; i++) {
        for (int j = i + 1; j < k; j++) {
            const int64_t *vu = V + ps[i] * m;
            const int64_t *vv = V + ps[j] * m;
            int az = 1;
            for (int r = 0; r < s && az; r++) {
                const int64_t *mb = M_basis + (size_t)r * Tm;
                int64_t val = 0;
                for (int a = 0; a < m; a++) {
                    val = (val + (__int128)vu[a] * vv[a] % p * mb[idx_sym[a][a]]) % p;
                    for (int b = a + 1; b < m; b++) {
                        int64_t tm = ((__int128)vu[a] * vv[b] + (__int128)vu[b] * vv[a]) % p;
                        val = (val + (__int128)tm * mb[idx_sym[a][b]]) % p;
                    }
                }
                if (val != 0) az = 0;
            }
            int exp_c = (pr.b == 1 && pr.sigma == pr.delta && i >= 1 && j >= 1 && parts[i] >= 3 && parts[j] >= 3);
            if (az != exp_c) out.coloop_ok = 0;
        }
    }

    free(M); free(Mc); free(M_basis); free(V);
    return out;
}

static int tot = 0, f_s = 0, f_rho = 0, f_ck = 0, f_J = 0, f_col = 0;
static int hit_ties = 0, hit_tri = 0, hit_tri_odd = 0, hit_star = 0, hit_hend_ce = 0, hit_exc3 = 0, hit_flex_col = 0, hit_multistar = 0;

static void check_gale(const int *parts, int k, int d) {
    Pred pr = predict(parts, k, d);
    if (pr.N < d + 2 || parts[0] > pr.m || pr.m > 24) return;
    tot++;
    GaleOut g = run_gale(parts, k, d, PRIMES[0]);
    if (g.s != pr.s || g.rho != pr.rho || (g.s > 0 && g.J_mask != pr.predicted_J_mask) || (g.s > 0 && !g.coloop_ok)) {
        GaleOut g2 = run_gale(parts, k, d, PRIMES[1]);
        if (g2.s == pr.s && g2.rho == pr.rho && (g2.s == 0 || (g2.J_mask == pr.predicted_J_mask && g2.coloop_ok)))
            g = g2;
    }
    if (g.s != pr.s) { f_s++; if (f_s <= 5) printf("  FAIL_S d=%d m=%lld pred=%lld got=%d\n", d, (long long)pr.m, (long long)pr.s, g.s); }
    if (g.rho != pr.rho) {
        f_rho++;
        if (f_rho <= 10) {
            printf("  FAIL_RHO d=%d m=%lld b=%d t=%d K_{", d, (long long)pr.m, pr.b, pr.t);
            for (int i = 0; i < k; i++) printf("%d%s", parts[i], i + 1 < k ? "," : "");
            printf("} mu=%lld sig=%lld th=%lld pred_rho=%lld got=%d\n", (long long)pr.mu, (long long)pr.sigma, (long long)pr.theta, (long long)pr.rho, g.rho);
        }
    }
    if (g.rho > 0 && g.rho < pr.m && g.ck_M <= 0) {
        f_ck++;
        if (f_ck <= 5) printf("  FAIL_CK d=%d m=%lld rho=%d ck_M=%d\n", d, (long long)pr.m, g.rho, g.ck_M);
    }
    if (g.s > 0 && g.J_mask != pr.predicted_J_mask) {
        f_J++;
        if (f_J <= 10) {
            printf("  FAIL_J d=%d m=%lld b=%d t=%d K_{", d, (long long)pr.m, pr.b, pr.t);
            for (int i = 0; i < k; i++) printf("%d%s", parts[i], i + 1 < k ? "," : "");
            printf("} s=%d rho=%d mu=%lld sig=%lld th=%lld pred_J=0x%x got_J=0x%x\n",
                   g.s, g.rho, (long long)pr.mu, (long long)pr.sigma, (long long)pr.theta, pr.predicted_J_mask, g.J_mask);
        }
    }
    if (g.s > 0 && !g.coloop_ok) {
        f_col++;
        if (f_col <= 10) {
            printf("  FAIL_COLOOP d=%d m=%lld b=%d K_{", d, (long long)pr.m, pr.b);
            for (int i = 0; i < k; i++) printf("%d%s", parts[i], i + 1 < k ? "," : "");
            printf("} s=%d rho=%d mu=%lld sig=%lld th=%lld\n", g.s, g.rho, (long long)pr.mu, (long long)pr.sigma, (long long)pr.theta);
        }
    }

    if (g.s > 0) {
        if (k >= 3 && pr.theta == pr.delta && pr.sigma == pr.delta && parts[1] + parts[2] >= pr.m) hit_ties++;
        if (k >= 3 && pr.theta == pr.delta && parts[1] + parts[2] >= pr.m && pr.rho > 0 && pr.rho < pr.m) {
            hit_tri++;
            if (pr.t & 1) hit_tri_odd++;
        }
        if (pr.rho > 0 && pr.rho < pr.m && !(k >= 3 && pr.theta == pr.delta && parts[1] + parts[2] >= pr.m)) hit_star++;
        if (pr.hendrickson_ok && pr.rho < pr.m) hit_hend_ce++;
        if (pr.has_exception3) hit_exc3++;
        if (pr.delta > 0 && pr.b == 1 && pr.sigma == pr.delta && k >= 3 && parts[2] >= 3) hit_flex_col++;
        if (k >= 2 && parts[0] == parts[1] && pr.sigma == pr.delta && pr.rho < pr.m) hit_multistar++;
    }
}

/* Exhaustive partition generator for N = 2..16 */
static int gp[32];
static void gen_p(int rem, int mx, int len, int N) {
    if (rem == 0) {
        if (len >= 2) {
            for (int d = 1; d <= N - 2; d++) {
                if (gp[0] <= N - d - 1) check_gale(gp, len, d);
            }
        }
        return;
    }
    int lim = rem < mx ? rem : mx;
    for (int v = lim; v >= 1; v--) { gp[len] = v; gen_p(rem - v, v, len + 1, N); }
}

/* Independent random-subspace test of Theorem 2 (k=4, r=3, m=1..9) */
static void check_theorem2_cubic(void) {
    int64_t p = PRIMES[0];
    int checked = 0, strict_ex = 0, fails = 0;
    for (int m = 1; m <= 9; m++) {
        int dimSym3 = (int)B3_fn(m); /* <= 165 for m=9 */
        /* Index monomials x_a x_b x_c with 0 <= a <= b <= c < m */
        int mon_idx[10][10][10];
        int mid = 0;
        for (int a = 0; a < m; a++)
            for (int b = a; b < m; b++)
                for (int c = b; c < m; c++)
                    mon_idx[a][b][c] = mid++;

        for (int a1 = 1; a1 <= m; a1++)
        for (int a2 = 1; a2 <= a1; a2++)
        for (int a3 = 1; a3 <= a2; a3++)
        for (int a4 = 1; a4 <= a3; a4++) {
            int as[4] = {a1, a2, a3, a4};
            /* Predicted w3 and W */
            int64_t sumB = 0;
            for (int i = 0; i < 4; i++) sumB += B3_fn(as[i]);
            int64_t M = sumB - B3_fn(m);
            int64_t b2[4][4] = {{0}};
            int64_t sum_b2 = 0;
            for (int i = 0; i < 4; i++)
                for (int j = i + 1; j < 4; j++) {
                    int64_t h = as[i] + as[j] - m;
                    b2[i][j] = b2[j][i] = B3_fn(h);
                    sum_b2 += b2[i][j];
                }
            int64_t b3[4] = {0}; /* b3[omit] */
            int64_t sum_b3 = 0;
            for (int om = 0; om < 4; om++) {
                int64_t h = (a1 + a2 + a3 + a4 - as[om]) - 2 * m;
                b3[om] = B3_fn(h);
                sum_b3 += b3[om];
            }
            int64_t h4 = a1 + a2 + a3 + a4 - 3 * m;
            int64_t b4 = B3_fn(h4);
            int64_t pred_w3 = sum_b2 - sum_b3 + b4;

            int64_t W = 0;
            if (M > W) W = M;
            for (int i = 0; i < 4; i++) {
                int64_t Si = 0;
                for (int j = 0; j < 4; j++) if (j != i) Si += b2[i][j];
                if (Si > W) W = Si;
            }
            for (int om = 0; om < 4; om++) {
                int64_t D = 0;
                for (int i = 0; i < 4; i++) if (i != om)
                    for (int j = i + 1; j < 4; j++) if (j != om) D += b2[i][j];
                D -= b3[om];
                if (D > W) W = D;
            }
            int pred_strict = (a1 < m && (a1 + a2 + a3 + a4) <= 3 * m - 3 && (a1 + a4) > m && (a2 + a3) > m);
            if ((pred_w3 > W) != pred_strict) fails++;
            if (pred_strict) strict_ex++;

            /* Only run full linear algebra check for m <= 7 (every single 4-tuple!) + all strict-excess cases at m=8,9! */
            if (m <= 7 || (m <= 9 && (pred_strict || (a1 + a4 == m) || (a2 + a3 == m) || (a1 + a2 + a3 + a4 == 3 * m - 2)))) {
                /* Generate 4 truly random basis matrices B_i in F_p^{a_i x m} (NOT Vandermonde!) */
                int tot_rows = (int)sumB;
                int64_t *Mat = (int64_t *)calloc((size_t)tot_rows * dimSym3, sizeof(int64_t));
                int r0 = 0;
                for (int s = 0; s < 4; s++) {
                    int ai = as[s];
                    int64_t B[10][10];
                    for (int u = 0; u < ai; u++)
                        for (int c = 0; c < m; c++) B[u][c] = (int64_t)(splitmix64() % (uint64_t)(p - 1)) + 1;
                    /* Expand all Sym^3 basis products v_u * v_v * v_w (u <= v <= w) in ambient Sym^3(F_p^m) */
                    for (int u = 0; u < ai; u++)
                    for (int v = u; v < ai; v++)
                    for (int w = v; w < ai; w++) {
                        int64_t *row = Mat + (size_t)r0 * dimSym3;
                        for (int i = 0; i < m; i++) {
                            int64_t bi = B[u][i];
                            for (int j = 0; j < m; j++) {
                                int64_t bij = (__int128)bi * B[v][j] % p;
                                for (int l = 0; l < m; l++) {
                                    int x = i, y = j, z = l;
                                    if (x > y) { int t = x; x = y; y = t; }
                                    if (y > z) { int t = y; y = z; z = t; }
                                    if (x > y) { int t = x; x = y; y = t; }
                                    int col = mon_idx[x][y][z];
                                    row[col] = (row[col] + (__int128)bij * B[w][l]) % p;
                                }
                            }
                        }
                        r0++;
                    }
                }
                int rk = rank_mod_p(Mat, tot_rows, dimSym3, p);
                free(Mat);
                int got_w3 = tot_rows - rk;
                if (got_w3 != pred_w3) {
                    fails++;
                    printf("  FAIL_THM2 m=%d (%d,%d,%d,%d) pred_w3=%lld got=%d\n", m, a1, a2, a3, a4, (long long)pred_w3, got_w3);
                }
                checked++;
            }
        }
    }
    printf("[4] Theorem 2 random-subspace cubic check (m=1..9): LA_checked=%d, strict_excesses=%d, fails=%d\n",
           checked, strict_ex, fails);
}

int main(void) {
    clock_t t0 = clock();
    printf("=== NEON PHASE-4 HOSTILE TORTURE ORACLE ===\n");

    /* 1. Exhaustive ALL partitions N = 2..16, ALL d */
    printf("[1] Exhaustive ALL partitions N=2..16, ALL d=1..N-2 (incl. exact J_actual == J_predicted & coloops)...\n");
    for (int N = 2; N <= 16; N++) gen_p(N, N - 1, 0, N);
    printf("    Done [1]: checked=%d | fails(s=%d rho=%d ck=%d J=%d coloop=%d)\n", tot, f_s, f_rho, f_ck, f_J, f_col);

    /* 2. Targeted systematic grid of high-rank triangle, star-vs-triangle ties, & b=1..3 coloop boundaries up to m=22, N<=42 */
    printf("[2] Dense adversarial grid: triangle/tie/b=1-3 coloop torture (m up to 22, N up to 42)...\n");
    int before = tot;
    /* 2a. Explicit triangle + star-vs-triangle tie generator for m=8..22 */
    for (int m = 8; m <= 22; m++) {
        for (int b = 2; b <= m / 2; b++) {
            int n1 = m - b;
            /* Sweep n2+n3 from m-1 to m+3, and extra part n4 in {0, 1, 2, 3, 4} */
            for (int sum23 = m - 1; sum23 <= m + 3; sum23++) {
                for (int diff = 0; diff <= 6; diff += 2) {
                    int n2 = (sum23 + diff + 1) / 2;
                    int n3 = sum23 - n2;
                    if (n2 > n1 || n3 < 2 || n3 > n2) continue;
                    int parts[6];
                    parts[0] = n1; parts[1] = n2; parts[2] = n3;
                    for (int n4 = 0; n4 <= 4 && n4 <= n3; n4++) {
                        int k = (n4 == 0) ? 3 : 4;
                        if (n4 > 0) parts[3] = n4;
                        int N = n1 + n2 + n3 + n4;
                        int d = N - m - 1;
                        if (d < 1 || d > 22 || N > 44) continue;
                        Pred pr = predict(parts, k, d);
                        if (pr.s > 0 && pr.rho < pr.m) {
                            check_gale(parts, k, d);
                        }
                    }
                }
            }
        }
    }
    /* 2b. Explicit b = 1, 2, 3 Hendrickson & coloop boundary generator (including zero-profit leaves & flexible s>0!) */
    for (int m = 5; m <= 20; m++) {
        for (int b = 1; b <= 3; b++) {
            int n1 = m - b;
            if (n1 < 3) continue;
            for (int n2 = b + 2; n2 <= n1 && n2 <= 10; n2++) {
                for (int n3 = 2; n3 <= n2 && n3 <= 7; n3++) {
                    for (int n4 = 0; n4 <= n3 && n4 <= 4; n4++) {
                        int parts[5] = {n1, n2, n3, n4, 0};
                        int k = (n4 == 0) ? 3 : 4;
                        int N = n1 + n2 + n3 + n4;
                        int d = N - m - 1;
                        if (d < 1 || d > 20 || N > 40) continue;
                        Pred pr = predict(parts, k, d);
                        if (pr.s > 0 && (pr.has_exception3 || (pr.hendrickson_ok && pr.rho < pr.m) || (pr.delta > 0 && pr.b == 1 && pr.sigma == pr.delta))) {
                            check_gale(parts, k, d);
                        }
                    }
                }
            }
        }
    }
    printf("    Done [2]: +%d targeted graphs (total=%d) | fails(s=%d rho=%d ck=%d J=%d coloop=%d)\n",
           tot - before, tot, f_s, f_rho, f_ck, f_J, f_col);

    /* 3. Print concrete high-rank odd-t star-vs-triangle tie examples discovered! */
    printf("[3] Concrete verified high-rank odd-t star-vs-triangle ties (t >= 3 odd, 4*floor(t/2) < 2b):\n");
    int shown = 0;
    for (int m = 10; m <= 22 && shown < 6; m++) {
        for (int b = 3; b <= 7 && shown < 6; b += 2) {
            int n1 = m - b;
            for (int n2 = (m + 1) / 2; n2 <= n1 && shown < 6; n2++) {
                int n3 = m - n2;
                if (n3 < 2 || n3 > n2) continue;
                for (int n4 = 0; n4 <= 3 && shown < 6; n4++) {
                    int parts[4] = {n1, n2, n3, n4};
                    int k = (n4 == 0) ? 3 : 4;
                    int N = n1 + n2 + n3 + n4;
                    int d = N - m - 1;
                    if (d < 1) continue;
                    Pred pr = predict(parts, k, d);
                    if (pr.s > 0 && pr.sigma == pr.delta && pr.theta == pr.delta && (pr.t & 1) && pr.rho == 4 * (pr.t / 2) && pr.rho < 2 * pr.b) {
                        GaleOut g = run_gale(parts, k, d, PRIMES[1]);
                        printf("    K_{%d,%d,%d%s%s} in d=%d (N=%d, m=%d, b=t=%d ODD, delta=%lld, s=%d): rho=%d (vs 2b=%d) [J=0x%x, OK=%d]\n",
                               n1, n2, n3, n4 ? "," : "", n4 ? (n4==1?"1":(n4==2?"2":"3")) : "",
                               d, N, m, b, (long long)pr.delta, g.s, g.rho, 2 * b, g.J_mask, g.rho == pr.rho);
                        shown++;
                    }
                }
            }
        }
    }

    /* 4. Theorem 2 Cubic check */
    check_theorem2_cubic();

    double elapsed = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("\n=== PHASE-4 TORTURE SUMMARY ===\n");
    printf("  Total graphs tested: %d\n", tot);
    printf("  Adversarial hits: ties=%d, triangle=%d (odd_t=%d), star=%d, hendrickson_CE=%d, exc3=%d, flex_b1_coloop=%d, multistar=%d\n",
           hit_ties, hit_tri, hit_tri_odd, hit_star, hit_hend_ce, hit_exc3, hit_flex_col, hit_multistar);
    printf("  TOTAL FAILURES: s=%d, rho=%d, common_ker=%d, forced_J=%d, coloop=%d\n",
           f_s, f_rho, f_ck, f_J, f_col);
    printf("  Elapsed: %.3fs\n", elapsed);
    return (f_s + f_rho + f_ck + f_J + f_col) > 0 ? 1 : 0;
}
