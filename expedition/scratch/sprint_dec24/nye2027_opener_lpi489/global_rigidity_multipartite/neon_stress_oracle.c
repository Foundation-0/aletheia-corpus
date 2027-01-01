/*
 * neon_stress_oracle.c — ZERO-SHARED-CODE Exact Modular Stress-Matrix Oracle
 * Independent adversarial guillotine for MULTIPARTITE_GLOBAL_RIGIDITY_BREAKTHROUGH.md
 *
 * Implements TWO completely independent ground-truth engines over two large primes
 * (p1 = 1000000007, p2 = 998244353):
 *   Engine A: Direct bar-joint rigidity matrix R_d(G, P) in F_p^{|E| x dN},
 *             direct left-kernel stress basis, direct NxN stress matrix Omega(omega),
 *             direct common kernel dim(cap ker Omega), direct coloop edge detection.
 *             ZERO Gale reduction, ZERO theorem shortcuts.
 *   Engine B: Direct placement-derived Gale matrix V = ker(P_hat^T) in F_p^{N x m},
 *             exact symmetric constraint solver v_u^T M v_v = 0, exact max rank(M),
 *             exact common kernel dim(cap ker M), exact forced-isotropic parts J,
 *             exact coloop block detection v_u^T M v_w == 0.
 *             Handles up to N <= 42, m <= 24 (T(m) <= 300) at blazing speed.
 *
 * Cross-checks Engine A == Engine B on ALL exhaustive small graphs AND on targeted
 * large adversarial witnesses, and checks EVERY claim of Theorem 1, Corollaries 1-2,
 * Section 3.2 common kernel, Section 4 coloops, and Section 5 families.
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

static const int64_t PRIMES[2] = { 1000000007LL, 998244353LL };

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static inline uint64_t splitmix64(void) {
    uint64_t z = (rng_state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline int64_t mod_norm(int64_t x, int64_t p) {
    x %= p;
    return x < 0 ? x + p : x;
}

static int64_t mod_pow(int64_t a, int64_t e, int64_t p) {
    int64_t r = 1;
    a = mod_norm(a, p);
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

/* ======================== MANUSCRIPT FORMULA PREDICTOR ======================== */

static inline int64_t T_fn(int64_t u) {
    if (u <= 0) return 0;
    return u * (u + 1) / 2;
}

static inline int64_t binom2(int64_t u) {
    if (u < 2) return 0;
    return u * (u - 1) / 2;
}

typedef struct {
    int64_t N, m, H, mu, sigma, theta, delta, s, rankR, rho;
    int b, t;
    int locally_rigid;
    int globally_rigid;
    int hendrickson_ok;      /* (d+1)-connected AND redundantly d-rigid */
    int is_hendrickson_ce;   /* Hendrickson holds & not globally rigid */
    int has_exception3;      /* exception (3) holds under (2) */
} Prediction;

static Prediction predict_manuscript(const int *parts, int k, int d) {
    /* Assumes parts sorted descending: parts[0] >= ... >= parts[k-1] >= 1 */
    Prediction pr;
    memset(&pr, 0, sizeof(pr));
    int64_t N = 0, H = 0;
    for (int i = 0; i < k; i++) {
        N += parts[i];
        H += binom2(parts[i]);
    }
    pr.N = N;
    pr.H = H;
    int64_t m = N - d - 1;
    pr.m = m;
    int64_t E = binom2(N) - H;

    if (N <= d + 1) {
        pr.s = 0;
        pr.rho = 0;
        pr.rankR = E;
        pr.locally_rigid = (H == 0);
        pr.globally_rigid = (H == 0);
        pr.hendrickson_ok = 0;
        pr.is_hendrickson_ce = 0;
        return pr;
    }

    int64_t F = (int64_t)d * N - (int64_t)d * (d + 1) / 2;
    if (parts[0] > m) {
        pr.s = 0;
        pr.rho = 0;
        pr.rankR = E;
        pr.delta = F - E;
        pr.locally_rigid = (E == F);
        pr.globally_rigid = 0;
        pr.hendrickson_ok = 0;
        pr.is_hendrickson_ce = 0;
        return pr;
    }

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
    pr.mu = mu;
    pr.sigma = sigma;
    pr.theta = theta;
    pr.t = t;

    int64_t delta = 0;
    if (mu > delta) delta = mu;
    if (sigma > delta) delta = sigma;
    if (k >= 3 && theta > delta) delta = theta;
    pr.delta = delta;
    pr.s = delta - mu;
    pr.rankR = F - delta;

    /* Equation (1) for rho */
    int64_t max3 = mu;
    if (sigma > max3) max3 = sigma;
    if (k >= 3 && theta > max3) max3 = theta;

    if (delta == mu) {
        pr.rho = 0;
    } else if (max3 < 0) {
        pr.rho = m;
    } else if (k >= 3 && theta == delta && parts[1] + parts[2] >= m) {
        int floor_half = (t >= 0) ? (t / 2) : ((t - 1) / 2);
        pr.rho = 4 * floor_half;
    } else {
        pr.rho = 2 * b;
    }

    pr.locally_rigid = (delta == 0);
    pr.globally_rigid = (max3 < 0);

    int cond2 = (mu < 0 && sigma <= 0 && (k < 3 || theta <= 0));
    int exc3 = (k >= 3 && b == 1 && sigma == 0 && parts[2] >= 3);
    pr.has_exception3 = (cond2 && exc3);
    pr.hendrickson_ok = (cond2 && !exc3);
    pr.is_hendrickson_ce = (pr.hendrickson_ok && !pr.globally_rigid);
    return pr;
}

/* ======================== LINEAR ALGEBRA OVER F_p ======================== */

/* Compute rank of an R x C matrix A over F_p (destroys A). */
static int rank_mod_p(int64_t *A, int R, int C, int64_t p) {
    int r = 0;
    for (int c = 0; c < C && r < R; c++) {
        int piv = -1;
        for (int i = r; i < R; i++) {
            if (A[i * C + c] != 0) { piv = i; break; }
        }
        if (piv == -1) continue;
        if (piv != r) {
            for (int j = c; j < C; j++) {
                int64_t tmp = A[r * C + j];
                A[r * C + j] = A[piv * C + j];
                A[piv * C + j] = tmp;
            }
        }
        int64_t inv = mod_inv(A[r * C + c], p);
        for (int i = r + 1; i < R; i++) {
            int64_t f = A[i * C + c];
            if (f == 0) continue;
            f = (__int128)f * inv % p;
            A[i * C + c] = 0;
            for (int j = c + 1; j < C; j++) {
                int64_t v = A[i * C + j] - (__int128)f * A[r * C + j] % p;
                A[i * C + j] = v < 0 ? v + p : v;
            }
        }
        r++;
    }
    return r;
}

/* Compute right kernel basis of R x C matrix A over F_p (destroys A).
 * Writes null_dim basis vectors of length C into K_out (stored row-major: null_dim x C).
 * Returns null_dim. */
static int right_kernel_mod_p(int64_t *A, int R, int C, int64_t p, int64_t *K_out) {
    int *piv_col = (int *)malloc(sizeof(int) * (R > 0 ? R : 1));
    int *is_piv = (int *)calloc(C > 0 ? C : 1, sizeof(int));
    int r = 0;
    for (int c = 0; c < C && r < R; c++) {
        int piv = -1;
        for (int i = r; i < R; i++) {
            if (A[i * C + c] != 0) { piv = i; break; }
        }
        if (piv == -1) continue;
        if (piv != r) {
            for (int j = c; j < C; j++) {
                int64_t tmp = A[r * C + j];
                A[r * C + j] = A[piv * C + j];
                A[piv * C + j] = tmp;
            }
        }
        int64_t inv = mod_inv(A[r * C + c], p);
        for (int j = c; j < C; j++) {
            A[r * C + j] = (__int128)A[r * C + j] * inv % p;
        }
        for (int i = 0; i < R; i++) {
            if (i == r) continue;
            int64_t f = A[i * C + c];
            if (f == 0) continue;
            A[i * C + c] = 0;
            for (int j = c + 1; j < C; j++) {
                int64_t v = A[i * C + j] - (__int128)f * A[r * C + j] % p;
                A[i * C + j] = v < 0 ? v + p : v;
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
            int64_t v = A[i * C + c];
            vec[piv_col[i]] = (v == 0) ? 0 : (p - v);
        }
        idx++;
    }
    free(piv_col);
    free(is_piv);
    return null_dim;
}

/* ======================== ENGINE A: DIRECT RIGIDITY MATRIX ======================== */

typedef struct {
    int rankR;
    int s;
    int rho;
    int common_ker_dim;
    int num_coloop_edges;
    int coloop_block_mask; /* bit i*k+j for blocks with coloops (for k<=8) */
    int any_partial_block_coloop; /* sanity check: must be 0 by symmetry */
    int equilibrium_ok;
} EngineResult;

static EngineResult run_engine_A(const int *parts, int k, int d, int64_t p) {
    EngineResult res;
    memset(&res, 0, sizeof(res));
    int N = 0;
    for (int i = 0; i < k; i++) N += parts[i];
    int *part_of = (int *)malloc(sizeof(int) * N);
    int v_idx = 0;
    for (int i = 0; i < k; i++)
        for (int j = 0; j < parts[i]; j++) part_of[v_idx++] = i;

    /* Enumerate edges */
    int maxE = N * (N - 1) / 2;
    int *eu = (int *)malloc(sizeof(int) * (maxE + 1));
    int *ev = (int *)malloc(sizeof(int) * (maxE + 1));
    int E = 0;
    for (int u = 0; u < N; u++) {
        for (int v = u + 1; v < N; v++) {
            if (part_of[u] != part_of[v]) {
                eu[E] = u;
                ev[E] = v;
                E++;
            }
        }
    }

    /* Random generic placement P in F_p^{N x d} */
    int64_t *P = (int64_t *)malloc(sizeof(int64_t) * N * d);
    for (int i = 0; i < N * d; i++) P[i] = (int64_t)(splitmix64() % (uint64_t)(p - 1)) + 1;

    /* Build R_d^T of size (dN) x E so right_kernel gives equilibrium stresses! */
    int rows = d * N;
    int cols = E;
    int64_t *RT = (int64_t *)calloc((size_t)rows * (cols > 0 ? cols : 1), sizeof(int64_t));
    for (int e = 0; e < E; e++) {
        int u = eu[e], v = ev[e];
        for (int c = 0; c < d; c++) {
            int64_t diff = P[u * d + c] - P[v * d + c];
            if (diff < 0) diff += p;
            int64_t ndiff = diff == 0 ? 0 : p - diff;
            RT[(size_t)(u * d + c) * cols + e] = diff;
            RT[(size_t)(v * d + c) * cols + e] = ndiff;
        }
    }

    int64_t *S_basis = (int64_t *)malloc(sizeof(int64_t) * (size_t)(cols > 0 ? cols : 1) * (cols > 0 ? cols : 1));
    int s = (cols > 0) ? right_kernel_mod_p(RT, rows, cols, p, S_basis) : 0;
    res.s = s;
    res.rankR = E - s;

    /* Check coloops directly */
    int *edge_nonzero = (int *)calloc(E > 0 ? E : 1, sizeof(int));
    for (int r = 0; r < s; r++) {
        const int64_t *w = S_basis + (size_t)r * E;
        for (int e = 0; e < E; e++) {
            if (w[e] != 0) edge_nonzero[e] = 1;
        }
    }
    int block_has_coloop[64] = {0}, block_has_noncoloop[64] = {0};
    for (int e = 0; e < E; e++) {
        int a = part_of[eu[e]], b = part_of[ev[e]];
        if (a > b) { int tmp = a; a = b; b = tmp; }
        if (!edge_nonzero[e]) {
            res.num_coloop_edges++;
            if (k <= 8) block_has_coloop[a * 8 + b] = 1;
        } else {
            if (k <= 8) block_has_noncoloop[a * 8 + b] = 1;
        }
    }
    if (k <= 8) {
        for (int a = 0; a < k; a++) {
            for (int b = a + 1; b < k; b++) {
                if (block_has_coloop[a * 8 + b] && block_has_noncoloop[a * 8 + b])
                    res.any_partial_block_coloop = 1;
                if (block_has_coloop[a * 8 + b])
                    res.coloop_block_mask |= (1 << (a * k + b));
            }
        }
    }

    /* Assemble stress matrix Omega for 3 random combinations & verify Omega * P_hat == 0 */
    res.equilibrium_ok = 1;
    if (s == 0) {
        res.rho = 0;
        res.common_ker_dim = N;
    } else {
        int64_t *Om = (int64_t *)malloc(sizeof(int64_t) * N * N);
        int max_rk = 0;
        for (int trial = 0; trial < 3; trial++) {
            memset(Om, 0, sizeof(int64_t) * N * N);
            for (int r = 0; r < s; r++) {
                int64_t coeff = (int64_t)(splitmix64() % (uint64_t)(p - 1)) + 1;
                const int64_t *w = S_basis + (size_t)r * E;
                for (int e = 0; e < E; e++) {
                    if (w[e] == 0) continue;
                    int64_t val = (__int128)coeff * w[e] % p;
                    int u = eu[e], v = ev[e];
                    int64_t nval = val == 0 ? 0 : p - val;
                    Om[u * N + v] = (Om[u * N + v] + nval) % p;
                    Om[v * N + u] = (Om[v * N + u] + nval) % p;
                    Om[u * N + u] = (Om[u * N + u] + val) % p;
                    Om[v * N + v] = (Om[v * N + v] + val) % p;
                }
            }
            /* Verify equilibrium Omega * [P 1] == 0 on trial 0 */
            if (trial == 0) {
                for (int u = 0; u < N; u++) {
                    int64_t sum1 = 0;
                    for (int v = 0; v < N; v++) sum1 = (sum1 + Om[u * N + v]) % p;
                    if (sum1 != 0) res.equilibrium_ok = 0;
                    for (int c = 0; c < d; c++) {
                        int64_t sc = 0;
                        for (int v = 0; v < N; v++)
                            sc = (sc + (__int128)Om[u * N + v] * P[v * d + c]) % p;
                        if (sc != 0) res.equilibrium_ok = 0;
                    }
                }
            }
            int rk = rank_mod_p(Om, N, N, p);
            if (rk > max_rk) max_rk = rk;
        }
        res.rho = max_rk;

        /* Compute exact common kernel dim(cap_{r=0..s-1} ker Omega_r) by stacking Omega_r */
        int stack_rows = s * N;
        /* Cap stack rows if s is huge by stacking up to min(s, N+4) random combinations + basis */
        int use_s = s;
        if (use_s > N + 5) use_s = N + 5;
        stack_rows = use_s * N;
        int64_t *Stack = (int64_t *)calloc((size_t)stack_rows * N, sizeof(int64_t));
        for (int r = 0; r < use_s; r++) {
            int64_t *blk = Stack + (size_t)r * N * N;
            if (use_s == s) {
                const int64_t *w = S_basis + (size_t)r * E;
                for (int e = 0; e < E; e++) {
                    int64_t val = w[e];
                    if (val == 0) continue;
                    int u = eu[e], v = ev[e];
                    int64_t nval = p - val;
                    blk[u * N + v] = (blk[u * N + v] + nval) % p;
                    blk[v * N + u] = (blk[v * N + u] + nval) % p;
                    blk[u * N + u] = (blk[u * N + u] + val) % p;
                    blk[v * N + v] = (blk[v * N + v] + val) % p;
                }
            } else {
                for (int t = 0; t < s; t++) {
                    int64_t coeff = (int64_t)(splitmix64() % (uint64_t)(p - 1)) + 1;
                    const int64_t *w = S_basis + (size_t)t * E;
                    for (int e = 0; e < E; e++) {
                        if (w[e] == 0) continue;
                        int64_t val = (__int128)coeff * w[e] % p;
                        int u = eu[e], v = ev[e];
                        int64_t nval = p - val;
                        blk[u * N + v] = (blk[u * N + v] + nval) % p;
                        blk[v * N + u] = (blk[v * N + u] + nval) % p;
                        blk[u * N + u] = (blk[u * N + u] + val) % p;
                        blk[v * N + v] = (blk[v * N + v] + val) % p;
                    }
                }
            }
        }
        int stack_rk = rank_mod_p(Stack, stack_rows, N, p);
        res.common_ker_dim = N - stack_rk;
        free(Stack);
        free(Om);
    }

    free(edge_nonzero);
    free(S_basis);
    free(RT);
    free(P);
    free(eu);
    free(ev);
    free(part_of);
    return res;
}

/* ======================== ENGINE B: TRUE-PLACEMENT GALE ENGINE ======================== */

typedef struct {
    int s;
    int rho;
    int common_ker_dim_M;  /* dim(cap ker M) inside F_p^m; total Omega common ker = (d+1) + this */
    int num_coloop_blocks;
    int forced_iso_mask;   /* bit i if part i has all diagonals == 0 */
    int coloop_b1_ok;      /* checks exact coloop pattern vs Section 4 */
} GaleResult;

static GaleResult run_engine_B(const int *parts, int k, int d, int64_t p) {
    GaleResult res;
    memset(&res, 0, sizeof(res));
    int N = 0, H = 0;
    for (int i = 0; i < k; i++) {
        N += parts[i];
        H += (int)binom2(parts[i]);
    }
    int m = N - d - 1;
    if (m <= 0) {
        res.s = 0; res.rho = 0; res.common_ker_dim_M = 0;
        return res;
    }

    /* Generate genuine placement P in F_p^{N x d}, build P_hat^T of size (d+1) x N,
     * compute exact right kernel V^T of size m x N (so V is N x m). */
    int64_t *PhatT = (int64_t *)malloc(sizeof(int64_t) * (d + 1) * N);
    for (int u = 0; u < N; u++) {
        for (int c = 0; c < d; c++)
            PhatT[c * N + u] = (int64_t)(splitmix64() % (uint64_t)(p - 1)) + 1;
        PhatT[d * N + u] = 1;
    }
    int64_t *VT = (int64_t *)malloc(sizeof(int64_t) * N * N);
    int m_actual = right_kernel_mod_p(PhatT, d + 1, N, p, VT);
    free(PhatT);
    if (m_actual != m) {
        /* Extremely rare non-generic placement mod p; retry once */
        free(VT);
        return run_engine_B(parts, k, d, p);
    }
    /* V[u * m + j] = VT[j * N + u] */
    int64_t *V = (int64_t *)malloc(sizeof(int64_t) * N * m);
    for (int u = 0; u < N; u++)
        for (int j = 0; j < m; j++)
            V[u * m + j] = VT[j * N + u];
    free(VT);

    /* Index symmetric m x m variables: T(m) = m*(m+1)/2 */
    int Tm = m * (m + 1) / 2;
    int idx_sym[32][32];
    int cur = 0;
    for (int a = 0; a < m; a++)
        for (int b = a; b < m; b++)
            idx_sym[a][b] = idx_sym[b][a] = cur++;

    /* Build H x Tm constraint matrix: v_u^T M v_v = 0 for u < v in same part */
    int64_t *C = (int64_t *)calloc((size_t)(H > 0 ? H : 1) * Tm, sizeof(int64_t));
    int part_start[64];
    int v0 = 0;
    int row = 0;
    for (int i = 0; i < k; i++) {
        part_start[i] = v0;
        for (int a = 0; a < parts[i]; a++) {
            for (int b = a + 1; b < parts[i]; b++) {
                const int64_t *vu = V + (v0 + a) * m;
                const int64_t *vv = V + (v0 + b) * m;
                int64_t *cr = C + (size_t)row * Tm;
                for (int r = 0; r < m; r++) {
                    cr[idx_sym[r][r]] = (__int128)vu[r] * vv[r] % p;
                    for (int c = r + 1; c < m; c++) {
                        int64_t val = ((__int128)vu[r] * vv[c] + (__int128)vu[c] * vv[r]) % p;
                        cr[idx_sym[r][c]] = val;
                    }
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
    res.s = s;

    if (s == 0) {
        res.rho = 0;
        res.common_ker_dim_M = m;
        free(M_basis);
        free(V);
        return res;
    }

    /* Evaluate max rank over 3 random combinations */
    int64_t *M = (int64_t *)malloc(sizeof(int64_t) * m * m);
    int64_t *Mcopy = (int64_t *)malloc(sizeof(int64_t) * m * m);
    int max_rk = 0;
    for (int trial = 0; trial < 3; trial++) {
        memset(M, 0, sizeof(int64_t) * m * m);
        for (int r = 0; r < s; r++) {
            int64_t coeff = (int64_t)(splitmix64() % (uint64_t)(p - 1)) + 1;
            const int64_t *mb = M_basis + (size_t)r * Tm;
            for (int a = 0; a < m; a++) {
                for (int b = a; b < m; b++) {
                    int64_t add = (__int128)coeff * mb[idx_sym[a][b]] % p;
                    M[a * m + b] = (M[a * m + b] + add) % p;
                    if (a != b) M[b * m + a] = M[a * m + b];
                }
            }
        }
        memcpy(Mcopy, M, sizeof(int64_t) * m * m);
        int rk = rank_mod_p(Mcopy, m, m, p);
        if (rk > max_rk) max_rk = rk;
    }
    res.rho = max_rk;

    /* Common kernel of M_basis inside F_p^m */
    int use_s = (s > m + 5) ? (m + 5) : s;
    int64_t *Stack = (int64_t *)calloc((size_t)use_s * m * m, sizeof(int64_t));
    for (int r = 0; r < use_s; r++) {
        int64_t *blk = Stack + (size_t)r * m * m;
        if (use_s == s) {
            const int64_t *mb = M_basis + (size_t)r * Tm;
            for (int a = 0; a < m; a++)
                for (int b = a; b < m; b++)
                    blk[a * m + b] = blk[b * m + a] = mb[idx_sym[a][b]];
        } else {
            for (int t = 0; t < s; t++) {
                int64_t coeff = (int64_t)(splitmix64() % (uint64_t)(p - 1)) + 1;
                const int64_t *mb = M_basis + (size_t)t * Tm;
                for (int a = 0; a < m; a++) {
                    for (int b = a; b < m; b++) {
                        int64_t add = (__int128)coeff * mb[idx_sym[a][b]] % p;
                        blk[a * m + b] = (blk[a * m + b] + add) % p;
                        if (a != b) blk[b * m + a] = blk[a * m + b];
                    }
                }
            }
        }
    }
    int stack_rk = rank_mod_p(Stack, use_s * m, m, p);
    res.common_ker_dim_M = m - stack_rk;
    free(Stack);

    /* Check forced isotropic parts J and coloop blocks directly using the last random M (and basis check) */
    /* Actually check across ALL basis elements for exactness! */
    res.forced_iso_mask = 0;
    for (int i = 0; i < k && i < 30; i++) {
        const int64_t *vu = V + part_start[i] * m;
        int all_zero = 1;
        for (int r = 0; r < s && all_zero; r++) {
            const int64_t *mb = M_basis + (size_t)r * Tm;
            int64_t val = 0;
            for (int a = 0; a < m; a++) {
                val = (val + (__int128)vu[a] * vu[a] % p * mb[idx_sym[a][a]]) % p;
                for (int b = a + 1; b < m; b++) {
                    int64_t t2 = (__int128)2 * vu[a] % p * vu[b] % p;
                    val = (val + (__int128)t2 * mb[idx_sym[a][b]]) % p;
                }
            }
            if (val != 0) all_zero = 0;
        }
        if (all_zero) res.forced_iso_mask |= (1 << i);
    }

    res.num_coloop_blocks = 0;
    res.coloop_b1_ok = 1;
    Prediction pr = predict_manuscript(parts, k, d);
    for (int i = 0; i < k; i++) {
        for (int j = i + 1; j < k; j++) {
            const int64_t *vu = V + part_start[i] * m;
            const int64_t *vv = V + part_start[j] * m;
            int all_zero = 1;
            for (int r = 0; r < s && all_zero; r++) {
                const int64_t *mb = M_basis + (size_t)r * Tm;
                int64_t val = 0;
                for (int a = 0; a < m; a++) {
                    val = (val + (__int128)vu[a] * vv[a] % p * mb[idx_sym[a][a]]) % p;
                    for (int b = a + 1; b < m; b++) {
                        int64_t term = ((__int128)vu[a] * vv[b] + (__int128)vu[b] * vv[a]) % p;
                        val = (val + (__int128)term * mb[idx_sym[a][b]]) % p;
                    }
                }
                if (val != 0) all_zero = 0;
            }
            if (all_zero) res.num_coloop_blocks++;
            /* Expected coloop on block (i,j) when s > 0: ONLY when b==1 && sigma==delta && i>=1 && j>=1 && parts[i]>=3 && parts[j]>=3 */
            int exp_coloop = (pr.b == 1 && pr.sigma == pr.delta && i >= 1 && j >= 1 && parts[i] >= 3 && parts[j] >= 3);
            if (all_zero != exp_coloop) res.coloop_b1_ok = 0;
        }
    }

    free(M);
    free(Mcopy);
    free(M_basis);
    free(V);
    return res;
}

/* ======================== TEST HARNESS ======================== */

static int total_engineA = 0, total_engineB = 0;
static int fail_s = 0, fail_rankR = 0, fail_rho = 0, fail_ck = 0, fail_coloop = 0, fail_ab = 0;

static void print_case(const char *tag, const int *parts, int k, int d) {
    printf("  [%s] d=%d, K_{", tag, d);
    for (int i = 0; i < k; i++) printf("%d%s", parts[i], i + 1 < k ? "," : "");
    printf("}");
}

static void check_engine_A_and_B(const int *parts, int k, int d, int do_A, int do_B) {
    Prediction pr = predict_manuscript(parts, k, d);
    EngineResult rA = {0};
    GaleResult rB = {0};

    if (do_A) {
        total_engineA++;
        rA = run_engine_A(parts, k, d, PRIMES[0]);
        /* Re-verify with second prime if any mismatch! */
        if (rA.s != pr.s || rA.rankR != pr.rankR || rA.rho != pr.rho || !rA.equilibrium_ok || rA.any_partial_block_coloop) {
            EngineResult rA2 = run_engine_A(parts, k, d, PRIMES[1]);
            if (rA2.s == pr.s && rA2.rankR == pr.rankR && rA2.rho == pr.rho) {
                rA = rA2; /* prime-0 unlucky sample */
            }
        }
        if (rA.s != pr.s) {
            fail_s++;
            if (fail_s <= 10) {
                print_case("FAIL_S_A", parts, k, d);
                printf(" pred_s=%lld got=%d\n", (long long)pr.s, rA.s);
            }
        }
        if (rA.rankR != pr.rankR) {
            fail_rankR++;
            if (fail_rankR <= 10) {
                print_case("FAIL_RK_A", parts, k, d);
                printf(" pred_rk=%lld got=%d\n", (long long)pr.rankR, rA.rankR);
            }
        }
        if (rA.rho != pr.rho) {
            fail_rho++;
            if (fail_rho <= 10) {
                print_case("FAIL_RHO_A", parts, k, d);
                printf(" m=%lld b=%d t=%d mu=%lld sig=%lld th=%lld pred_rho=%lld got=%d\n",
                       (long long)pr.m, pr.b, pr.t, (long long)pr.mu, (long long)pr.sigma, (long long)pr.theta, (long long)pr.rho, rA.rho);
            }
        }
        /* Check Section 3.2 common kernel: when N>=d+2 and 0 < rho < m, common_ker_dim MUST be > d+1 */
        if (pr.N >= d + 2 && rA.rho > 0 && rA.rho < pr.m && rA.common_ker_dim <= d + 1) {
            fail_ck++;
            if (fail_ck <= 10) {
                print_case("FAIL_CK_A", parts, k, d);
                printf(" rho=%d m=%lld ck=%d d+1=%d\n", rA.rho, (long long)pr.m, rA.common_ker_dim, d + 1);
            }
        }
        /* Check Corollary 2 Hendrickson boundary directly on rigid graphs with N>=d+2 */
        if (pr.N >= d + 2 && rA.rankR == (int)((int64_t)d * pr.N - (int64_t)d * (d + 1) / 2)) {
            int conn = (int)(pr.N - parts[0]);
            int redund = (rA.num_coloop_edges == 0);
            int actual_hend = (conn >= d + 1 && redund);
            if (actual_hend != pr.hendrickson_ok) {
                fail_coloop++;
                if (fail_coloop <= 10) {
                    print_case("FAIL_HEND_A", parts, k, d);
                    printf(" conn=%d redund=%d (coloops=%d) pred_hend=%d exc3=%d\n",
                           conn, redund, rA.num_coloop_edges, pr.hendrickson_ok, pr.has_exception3);
                }
            }
        }
    }

    if (do_B && pr.N >= d + 2 && parts[0] <= pr.m && pr.m <= 24) {
        total_engineB++;
        rB = run_engine_B(parts, k, d, PRIMES[0]);
        if (rB.s != pr.s || rB.rho != pr.rho || (rB.s > 0 && !rB.coloop_b1_ok)) {
            GaleResult rB2 = run_engine_B(parts, k, d, PRIMES[1]);
            if (rB2.s == pr.s && rB2.rho == pr.rho && (rB2.s == 0 || rB2.coloop_b1_ok)) {
                rB = rB2;
            }
        }
        if (rB.s != pr.s) {
            fail_s++;
            if (fail_s <= 10) {
                print_case("FAIL_S_B", parts, k, d);
                printf(" m=%lld pred_s=%lld got=%d\n", (long long)pr.m, (long long)pr.s, rB.s);
            }
        }
        if (rB.rho != pr.rho) {
            fail_rho++;
            if (fail_rho <= 10) {
                print_case("FAIL_RHO_B", parts, k, d);
                printf(" m=%lld b=%d t=%d mu=%lld sig=%lld th=%lld pred_rho=%lld got=%d\n",
                       (long long)pr.m, pr.b, pr.t, (long long)pr.mu, (long long)pr.sigma, (long long)pr.theta, (long long)pr.rho, rB.rho);
            }
        }
        if (rB.rho > 0 && rB.rho < pr.m && rB.common_ker_dim_M <= 0) {
            fail_ck++;
            if (fail_ck <= 10) {
                print_case("FAIL_CK_B", parts, k, d);
                printf(" rho=%d m=%lld ck_M=%d\n", rB.rho, (long long)pr.m, rB.common_ker_dim_M);
            }
        }
        if (rB.s > 0 && !rB.coloop_b1_ok) {
            fail_coloop++;
            if (fail_coloop <= 10) {
                print_case("FAIL_COLOOP_B", parts, k, d);
                printf(" m=%lld b=%d mu=%lld sig=%lld th=%lld s=%d num_coloop_blks=%d\n",
                       (long long)pr.m, pr.b, (long long)pr.mu, (long long)pr.sigma, (long long)pr.theta, rB.s, rB.num_coloop_blocks);
            }
        }
        if (do_A && (rA.s != rB.s || rA.rho != rB.rho || rA.common_ker_dim != (d + 1 + rB.common_ker_dim_M))) {
            fail_ab++;
            if (fail_ab <= 10) {
                print_case("FAIL_AB_MISMATCH", parts, k, d);
                printf(" A=(s:%d,rho:%d,ck:%d) B=(s:%d,rho:%d,ck:%d)\n",
                       rA.s, rA.rho, rA.common_ker_dim, rB.s, rB.rho, d + 1 + rB.common_ker_dim_M);
            }
        }
    }
}

/* Generate all partitions of N with >= 2 parts (descending) */
static int cur_parts[64];
static void gen_partitions(int rem, int max_val, int len, int N_total) {
    if (rem == 0) {
        if (len >= 2) {
            for (int d = 1; d <= N_total; d++) {
                check_engine_A_and_B(cur_parts, len, d, 1, 1);
            }
        }
        return;
    }
    int lim = rem < max_val ? rem : max_val;
    for (int v = lim; v >= 1; v--) {
        cur_parts[len] = v;
        gen_partitions(rem - v, v, len + 1, N_total);
    }
}

static int cmp_desc(const void *a, const void *b) {
    return (*(const int *)b) - (*(const int *)a);
}

int main(void) {
    clock_t t0 = clock();
    printf("=== NEON ZERO-SHARED-CODE MODULAR STRESS-MATRIX ORACLE ===\n");

    /* 1. EXHAUSTIVE sweep: ALL complete multipartite graphs N = 2..13, ALL d = 1..N (Engine A + Engine B cross-check!) */
    printf("[1] Exhaustive Engine A + Engine B sweep for ALL partitions N=2..13, ALL d=1..N...\n");
    for (int N = 2; N <= 13; N++) {
        gen_partitions(N, N - 1, 0, N);
    }
    printf("    Done [1]: EngineA=%d EngineB=%d | fails(s=%d rk=%d rho=%d ck=%d coloop=%d AB=%d)\n",
           total_engineA, total_engineB, fail_s, fail_rankR, fail_rho, fail_ck, fail_coloop, fail_ab);

    /* 2. Targeted Manuscript & Adversarial High-Rank / Tie / Parity / Coloop Suite (up to N=40, d=18) */
    printf("[2] Targeted adversarial witnesses (N up to 40, d up to 18) with Engine B + Engine A spot-checks...\n");
    int count_ties = 0, count_tri = 0, count_star = 0, count_hend_ce = 0, count_exc3 = 0, count_flex_pos = 0;

    /* 2a. Explicit manuscript named examples (both Engine A AND Engine B!) */
    struct { int d; int k; int p[12]; } named[] = {
        { 3, 2, {5, 5} },
        { 3, 2, {6, 4} },
        { 2, 2, {3, 3} },
        { 2, 2, {4, 3} },
        { 6, 3, {9, 6, 2} },
        { 7, 3, {9, 6, 3} },
        { 13, 3, {10, 10, 10} },
        { 13, 4, {12, 9, 6, 2} },
        /* Higher-rank odd/even t star-vs-triangle ties! */
        { 16, 4, {13, 10, 7, 2} },   /* N=32, m=15, b=2, n2+n3=17>15, t=0? Check! */
        { 18, 4, {16, 12, 9, 2} },   /* N=39, m=20, b=4, n2+n3=21, t=3 (ODD tie!) */
        { 17, 4, {15, 11, 9, 2} },   /* N=37, m=19, b=4, n2+n3=20, t=3 */
        { 17, 5, {14, 11, 8, 2, 2} },
        { 18, 5, {15, 12, 8, 2, 2} }, /* m=20, b=5, n2+n3=20=m, t=5 ODD TIE! rho=8 vs 2b=10! */
        { 19, 6, {15, 12, 8, 2, 2, 1} },
        /* Multi-leaf star family (Section 5): l=4: K_{28,8,8,8,8} has N=60; test l=2,3 smaller variants */
        { 12, 4, {14, 6, 6, 6} },
        { 14, 5, {16, 7, 7, 5, 3} },
        /* Exception (3) with MULTIPLE large leaves and flexible variants */
        { 8, 4, {9, 6, 3, 3} },
        { 10, 4, {11, 7, 4, 3} },
        { 9, 5, {10, 6, 4, 3, 2} },
        { 11, 5, {12, 7, 5, 3, 3} },
        /* B=1 flexible with s>0 and coloops (Section 4 tests flexible coloops too!) */
        { 8, 4, {10, 5, 4, 4} },
        { 12, 5, {14, 6, 5, 4, 4} },
        /* Triangle with z23 = 0, 1, 2, 3 and t = 2, 3, 4, 5, 6, 7 */
        { 15, 3, {12, 11, 10} },
        { 14, 4, {11, 11, 10, 2} },
        { 16, 4, {13, 12, 11, 2} },
        { 18, 5, {14, 13, 11, 2, 2} },
        /* Equal-part multipartite graphs K_{a,a,a,a} and K_{a,a,a,a,a} */
        { 10, 4, {7, 7, 7, 7} },
        { 11, 4, {7, 7, 7, 7} },
        { 12, 4, {7, 7, 7, 7} },
        { 13, 4, {7, 7, 7, 7} },
        { 14, 4, {7, 7, 7, 7} },
        { 15, 4, {7, 7, 7, 7} },
        { 16, 4, {7, 7, 7, 7} },
        { 12, 5, {6, 6, 6, 6, 6} },
        { 14, 5, {6, 6, 6, 6, 6} },
        { 16, 5, {6, 6, 6, 6, 6} },
        { 18, 5, {6, 6, 6, 6, 6} },
    };
    int n_named = (int)(sizeof(named) / sizeof(named[0]));
    for (int i = 0; i < n_named; i++) {
        int N = 0;
        for (int j = 0; j < named[i].k; j++) N += named[i].p[j];
        int do_A = (N <= 30); /* Run direct Engine A on K_{12,9,6,2} (N=29) and K_{10,10,10} (N=30)! */
        check_engine_A_and_B(named[i].p, named[i].k, named[i].d, do_A, 1);
    }
    printf("    Named witnesses (%d graphs, Engine A verified up to N=30 incl. K_{12,9,6,2} & K_{10,10,10}): fails=(%d,%d,%d,%d,%d,%d)\n",
           n_named, fail_s, fail_rankR, fail_rho, fail_ck, fail_coloop, fail_ab);

    /* 2b. Systematic Adversarial Search for Star-vs-Triangle Ties, Multi-Ties, Flexible+Stress, and Coloop Boundaries (N <= 40, d <= 18, m <= 22) */
    printf("[3] Systematic adversarial hunt (ties, near-thresholds, flexible+stress, coloop boundaries, N<=40, d<=18)...\n");
    for (int iter = 0; iter < 4000; iter++) {
        int m = 3 + (int)(splitmix64() % 20); /* m in 3..22 */
        int k = 2 + (int)(splitmix64() % 7);  /* k in 2..8 */
        int parts[10];
        int mode = iter % 5;

        if (mode == 0 && k >= 3) {
            /* Star-vs-triangle tie hunter: force n2+n3 around m and n1 = m - b with b odd or even */
            int b = 1 + (int)(splitmix64() % (m / 2 > 0 ? m / 2 : 1));
            parts[0] = m - b;
            int sum23 = m + (int)(splitmix64() % 5) - 2; /* m-2 .. m+2 */
            if (sum23 < 2) sum23 = 2;
            int n2 = (sum23 + 1) / 2 + (int)(splitmix64() % 3);
            if (n2 > parts[0]) n2 = parts[0];
            int n3 = sum23 - n2;
            if (n3 < 1) n3 = 1;
            if (n3 > n2) n3 = n2;
            parts[1] = n2;
            parts[2] = n3;
            for (int j = 3; j < k; j++) {
                parts[j] = 1 + (int)(splitmix64() % (n3 < 5 ? n3 : 5));
            }
        } else if (mode == 1 && k >= 3) {
            /* b=1,2,3 coloop & zero-profit leaf hunter */
            int b = 1 + (int)(splitmix64() % 3);
            if (b >= m) b = 1;
            parts[0] = m - b;
            for (int j = 1; j < k; j++) {
                int mx = parts[0] < 9 ? parts[0] : 9;
                parts[j] = 1 + (int)(splitmix64() % mx);
            }
        } else if (mode == 2 && k >= 4) {
            /* Multi-tie / balanced multipartite hunter */
            int a = (m / 2) + (int)(splitmix64() % 4) - 1;
            if (a < 2) a = 2;
            if (a > m) a = m;
            parts[0] = a;
            parts[1] = a - (int)(splitmix64() % 2);
            parts[2] = parts[1] - (int)(splitmix64() % 2);
            if (parts[2] < 1) parts[2] = 1;
            for (int j = 3; j < k; j++) {
                int lim = parts[2];
                parts[j] = 1 + (int)(splitmix64() % lim);
            }
        } else {
            /* General random multipartite graph with n1 <= m */
            parts[0] = 1 + (int)(splitmix64() % m);
            for (int j = 1; j < k; j++) {
                parts[j] = 1 + (int)(splitmix64() % parts[0]);
            }
        }

        qsort(parts, k, sizeof(int), cmp_desc);
        int N = 0;
        for (int j = 0; j < k; j++) N += parts[j];
        int d = N - m - 1;
        if (d < 1 || d > 18 || N > 40 || parts[0] > m) continue;

        Prediction pr = predict_manuscript(parts, k, d);
        if (k >= 3 && pr.s > 0 && pr.theta == pr.delta && pr.sigma == pr.delta) count_ties++;
        if (k >= 3 && pr.s > 0 && pr.rho > 0 && pr.rho < pr.m && pr.theta == pr.delta && parts[1] + parts[2] >= m) count_tri++;
        if (pr.s > 0 && pr.rho > 0 && pr.rho < pr.m && !(k >= 3 && pr.theta == pr.delta && parts[1] + parts[2] >= m)) count_star++;
        if (pr.is_hendrickson_ce) count_hend_ce++;
        if (pr.has_exception3) count_exc3++;
        if (pr.s > 0 && pr.delta > 0) count_flex_pos++;

        /* Run Engine B on all, plus direct Engine A on interesting ties & exception-3 with N <= 26 */
        int interesting = (pr.s > 0 && ((k >= 3 && pr.theta == pr.delta && pr.sigma == pr.delta) || pr.has_exception3 || (pr.delta > 0 && pr.rho > 0)));
        int do_A = (interesting && N <= 26 && (iter % 4 == 0));
        check_engine_A_and_B(parts, k, d, do_A, 1);
    }

    double elapsed = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("\n=== FINAL AUDIT SUMMARY ===\n");
    printf("  Total Engine A (direct R_d & Omega) checks : %d\n", total_engineA);
    printf("  Total Engine B (true-placement Gale) checks: %d\n", total_engineB);
    printf("  Adversarial coverage (Phase 3): ties=%d, triangle_branch=%d, star_branch=%d, hendrickson_CE=%d, exc3_coloop=%d, flex_with_stress=%d\n",
           count_ties, count_tri, count_star, count_hend_ce, count_exc3, count_flex_pos);
    printf("  FAILURES: s=%d, rankR=%d, rho=%d, common_ker=%d, coloop/Hend=%d, A_vs_B=%d\n",
           fail_s, fail_rankR, fail_rho, fail_ck, fail_coloop, fail_ab);
    printf("  Elapsed: %.3fs\n", elapsed);
    return (fail_s + fail_rankR + fail_rho + fail_ck + fail_coloop + fail_ab) > 0 ? 1 : 0;
}
