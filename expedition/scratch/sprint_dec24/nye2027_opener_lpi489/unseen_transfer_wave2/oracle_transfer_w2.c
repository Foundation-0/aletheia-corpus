#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/*
 * Zero-Shared-Code Independent Dual-Engine Exact Modular Oracle
 * for Kalai's Hyperconnectivity Matroid H_d(K_{n_1,...,n_k}) and
 * Exterior Subspace-Annihilator S_{Lambda^2}(U_1,...,U_k).
 *
 * Engine 1: Direct Kalai Hyperconnectivity Matrix H_d(G, P)^T (ZERO Gale shortcuts).
 * Engine 2: Direct Gale Exterior-Annihilator on Lambda^2(F_p^m).
 * Dual primes: p1 = 1000000007, p2 = 998244353.
 */

#define MAXN 20
#define MAXE 190
#define MAXR 260
#define MAXM 22
#define MAXV 231
#define MAXEQ 420

static uint64_t MODP = 1000000007ULL;
static uint64_t rng_state = 0x20270101feedfaceULL;

static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return x;
}
static inline uint64_t rand_mod(void) { return 1 + (xorshift64() % (MODP - 1)); }
static inline uint64_t modpow(uint64_t a, uint64_t e) {
    uint64_t r = 1;
    while (e) {
        if (e & 1) r = (r * a) % MODP;
        a = (a * a) % MODP;
        e >>= 1;
    }
    return r;
}

/* ---------- Engine 1 buffers (Direct H_d(G, P)) ---------- */
static uint64_t Hmat[MAXR][MAXE];
static uint64_t Hbasis[MAXE][MAXE];
static int Hpivs[MAXE];
static uint64_t Hstack[MAXE * MAXN][MAXN];

static int rref_null_E1(int nrows, int ncols) {
    int r = 0;
    for (int c = 0; c < ncols; c++) {
        int piv = -1;
        for (int i = r; i < nrows; i++)
            if (Hmat[i][c] != 0) { piv = i; break; }
        if (piv == -1) continue;
        if (piv != r) {
            for (int j = c; j < ncols; j++) {
                uint64_t t = Hmat[r][j]; Hmat[r][j] = Hmat[piv][j]; Hmat[piv][j] = t;
            }
        }
        uint64_t inv = modpow(Hmat[r][c], MODP - 2);
        for (int j = c; j < ncols; j++) Hmat[r][j] = (Hmat[r][j] * inv) % MODP;
        for (int i = 0; i < nrows; i++) {
            if (i != r && Hmat[i][c] != 0) {
                uint64_t f = Hmat[i][c];
                for (int j = c; j < ncols; j++) {
                    uint64_t v = (f * Hmat[r][j]) % MODP;
                    Hmat[i][j] = (Hmat[i][j] >= v) ? (Hmat[i][j] - v) : (Hmat[i][j] + MODP - v);
                }
            }
        }
        Hpivs[r++] = c;
    }
    int is_piv[MAXE] = {0};
    for (int i = 0; i < r; i++) is_piv[Hpivs[i]] = 1;
    int nb = 0;
    for (int c = 0; c < ncols; c++) {
        if (!is_piv[c]) {
            memset(Hbasis[nb], 0, sizeof(uint64_t) * ncols);
            Hbasis[nb][c] = 1;
            for (int i = 0; i < r; i++)
                Hbasis[nb][Hpivs[i]] = (MODP - Hmat[i][c]) % MODP;
            nb++;
        }
    }
    return nb;
}

static int mat_rank_N(uint64_t A[][MAXN], int nrows, int ncols) {
    int r = 0;
    for (int c = 0; c < ncols && r < nrows; c++) {
        int piv = -1;
        for (int i = r; i < nrows; i++)
            if (A[i][c] != 0) { piv = i; break; }
        if (piv == -1) continue;
        if (piv != r) {
            for (int j = c; j < ncols; j++) {
                uint64_t t = A[r][j]; A[r][j] = A[piv][j]; A[piv][j] = t;
            }
        }
        uint64_t inv = modpow(A[r][c], MODP - 2);
        for (int j = c; j < ncols; j++) A[r][j] = (A[r][j] * inv) % MODP;
        for (int i = r + 1; i < nrows; i++) {
            if (A[i][c] != 0) {
                uint64_t f = A[i][c];
                for (int j = c; j < ncols; j++) {
                    uint64_t v = (f * A[r][j]) % MODP;
                    A[i][j] = (A[i][j] >= v) ? (A[i][j] - v) : (A[i][j] + MODP - v);
                }
            }
        }
        r++;
    }
    return r;
}

/* ---------- Engine 2 buffers (Gale Lambda^2(F_p^m)) ---------- */
static uint64_t Gmat[MAXEQ][MAXV];
static uint64_t Gbasis[MAXV][MAXV];
static int Gpivs[MAXV];
static uint64_t Gstack[MAXV * MAXM][MAXM];

static int rref_null_E2(int nrows, int ncols) {
    int r = 0;
    for (int c = 0; c < ncols; c++) {
        int piv = -1;
        for (int i = r; i < nrows; i++)
            if (Gmat[i][c] != 0) { piv = i; break; }
        if (piv == -1) continue;
        if (piv != r) {
            for (int j = c; j < ncols; j++) {
                uint64_t t = Gmat[r][j]; Gmat[r][j] = Gmat[piv][j]; Gmat[piv][j] = t;
            }
        }
        uint64_t inv = modpow(Gmat[r][c], MODP - 2);
        for (int j = c; j < ncols; j++) Gmat[r][j] = (Gmat[r][j] * inv) % MODP;
        for (int i = 0; i < nrows; i++) {
            if (i != r && Gmat[i][c] != 0) {
                uint64_t f = Gmat[i][c];
                for (int j = c; j < ncols; j++) {
                    uint64_t v = (f * Gmat[r][j]) % MODP;
                    Gmat[i][j] = (Gmat[i][j] >= v) ? (Gmat[i][j] - v) : (Gmat[i][j] + MODP - v);
                }
            }
        }
        Gpivs[r++] = c;
    }
    int is_piv[MAXV] = {0};
    for (int i = 0; i < r; i++) is_piv[Gpivs[i]] = 1;
    int nb = 0;
    for (int c = 0; c < ncols; c++) {
        if (!is_piv[c]) {
            memset(Gbasis[nb], 0, sizeof(uint64_t) * ncols);
            Gbasis[nb][c] = 1;
            for (int i = 0; i < r; i++)
                Gbasis[nb][Gpivs[i]] = (MODP - Gmat[i][c]) % MODP;
            nb++;
        }
    }
    return nb;
}

static int mat_rank_M(uint64_t A[][MAXM], int nrows, int ncols) {
    int r = 0;
    for (int c = 0; c < ncols && r < nrows; c++) {
        int piv = -1;
        for (int i = r; i < nrows; i++)
            if (A[i][c] != 0) { piv = i; break; }
        if (piv == -1) continue;
        if (piv != r) {
            for (int j = c; j < ncols; j++) {
                uint64_t t = A[r][j]; A[r][j] = A[piv][j]; A[piv][j] = t;
            }
        }
        uint64_t inv = modpow(A[r][c], MODP - 2);
        for (int j = c; j < ncols; j++) A[r][j] = (A[r][j] * inv) % MODP;
        for (int i = r + 1; i < nrows; i++) {
            if (A[i][c] != 0) {
                uint64_t f = A[i][c];
                for (int j = c; j < ncols; j++) {
                    uint64_t v = (f * A[r][j]) % MODP;
                    A[i][j] = (A[i][j] >= v) ? (A[i][j] - v) : (A[i][j] + MODP - v);
                }
            }
        }
        r++;
    }
    return r;
}

static void probe_E2(int m, int k, int *dims, int *out_s, int *out_rk, int *out_ck) {
    int idx[MAXM][MAXM];
    int ncols = 0;
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++)
            idx[i][j] = ncols++;

    int nrows = 0;
    for (int t = 0; t < k; t++) {
        int a = dims[t];
        if (a < 2) continue;
        if (a >= m) { *out_s = 0; *out_rk = 0; *out_ck = m; return; }
        uint64_t U[MAXM][MAXM];
        for (int p = 0; p < a; p++)
            for (int j = 0; j < m; j++)
                U[p][j] = rand_mod();
        for (int p = 0; p < a; p++) {
            for (int q = p + 1; q < a; q++) {
                if (nrows >= MAXEQ) { fprintf(stderr, "MAXEQ exceeded\n"); exit(2); }
                for (int i = 0; i < m; i++) {
                    for (int j = i + 1; j < m; j++) {
                        uint64_t x = (U[p][i] * U[q][j]) % MODP;
                        uint64_t y = (U[p][j] * U[q][i]) % MODP;
                        Gmat[nrows][idx[i][j]] = (x >= y) ? (x - y) : (x + MODP - y);
                    }
                }
                nrows++;
            }
        }
    }
    int s = rref_null_E2(nrows, ncols);
    *out_s = s;
    if (s == 0) { *out_rk = 0; *out_ck = m; return; }
    int best_rk = 0;
    for (int tr = 0; tr < 3; tr++) {
        uint64_t comb[MAXV] = {0};
        for (int b = 0; b < s; b++) {
            uint64_t c = rand_mod();
            for (int j = 0; j < ncols; j++)
                comb[j] = (comb[j] + c * Gbasis[b][j]) % MODP;
        }
        uint64_t M[MAXM][MAXM];
        memset(M, 0, sizeof(M));
        for (int i = 0; i < m; i++)
            for (int j = i + 1; j < m; j++) {
                M[i][j] = comb[idx[i][j]];
                M[j][i] = (MODP - comb[idx[i][j]]) % MODP;
            }
        int rk = mat_rank_M(M, m, m);
        if (rk > best_rk) best_rk = rk;
    }
    *out_rk = best_rk;
    int sr = 0;
    for (int b = 0; b < s; b++) {
        for (int i = 0; i < m; i++) {
            for (int j = 0; j < m; j++) {
                if (i < j) Gstack[sr][j] = Gbasis[b][idx[i][j]];
                else if (j < i) Gstack[sr][j] = (MODP - Gbasis[b][idx[j][i]]) % MODP;
                else Gstack[sr][j] = 0;
            }
            sr++;
        }
    }
    *out_ck = m - mat_rank_M(Gstack, sr, m);
}

/* ---------- Closed-Form 4-Branch Theorem Prediction ---------- */
static void predict_theorem(int m, int k, int *dims,
                            int *ps, int *prk, int *pck_m, int *pbranch) {
    if (m <= 1) { *ps = 0; *prk = 0; *pck_m = m; *pbranch = 0; return; }
    int a[64], na = 0;
    for (int i = 0; i < k; i++) if (dims[i] >= 2) a[na++] = dims[i];
    for (int i = 0; i < na; i++)
        for (int j = i + 1; j < na; j++)
            if (a[j] > a[i]) { int t = a[i]; a[i] = a[j]; a[j] = t; }

    int om = m, ok = na, od[64], br = 1;
    int killed = 0;
    if (na > 0 && a[0] >= m) killed = 1;
    else if (na >= 3 && a[0] + a[1] + a[2] >= 2 * m) killed = 1;
    else if (na >= 4 && a[0] + a[1] + a[2] + a[3] > 2 * m) killed = 1;

    if (killed) {
        om = 0; ok = 0; br = 0;
    } else if (na < 2 || a[0] + a[1] <= m) {
        om = m; ok = na; memcpy(od, a, na * sizeof(int)); br = 1;
    } else if (na >= 3 && a[1] + a[2] > m) {
        int t = 2 * m - (a[0] + a[1] + a[2]);
        om = 2 * t; ok = 0; br = 3;
        if (t >= 2) { od[ok++] = t; od[ok++] = t; od[ok++] = t; }
        for (int i = 3; i < na; i++) od[ok++] = a[i];
    } else {
        int b1 = m - a[0];
        int D = 0;
        for (int i = 1; i < na; i++) if (a[i] > b1) D += (a[i] - b1);
        if (D <= a[0] - b1) {
            om = m - D; ok = 0; br = 2;
            if (a[0] - D >= 2) od[ok++] = a[0] - D;
            for (int i = 1; i < na; i++) {
                int v = (a[i] < b1) ? a[i] : b1;
                if (v >= 2) od[ok++] = v;
            }
        } else {
            om = 0; ok = 0; br = 0;
        }
    }
    for (int i = 0; i < ok; i++)
        for (int j = i + 1; j < ok; j++)
            if (od[j] > od[i]) { int t = od[i]; od[i] = od[j]; od[j] = t; }

    /* Verify exact inclusion-exclusion identity whenever br != 0! */
    int red_naive = om * (om - 1) / 2;
    for (int i = 0; i < ok; i++) red_naive -= od[i] * (od[i] - 1) / 2;
    if (br != 0) {
        int ie_val = m * (m - 1) / 2;
        for (int i = 0; i < na; i++) ie_val -= a[i] * (a[i] - 1) / 2;
        for (int i = 0; i < na; i++)
            for (int j = i + 1; j < na; j++) {
                int ov = a[i] + a[j] - m;
                if (ov > 0) ie_val += ov * (ov - 1) / 2;
            }
        if (ie_val != red_naive) {
            fprintf(stderr, "IE IDENTITY FAILURE! m=%d ie=%d red=%d\n", m, ie_val, red_naive);
            exit(3);
        }
    }

    int s = (red_naive > 0) ? red_naive : 0;
    int b0 = (ok > 0) ? (om - od[0]) : om;
    int witt = 2 * b0;
    int even_m = om - (om % 2);
    int rk = (s > 0) ? (witt < even_m ? witt : even_m) : 0;
    int extra_ck = 0;
    if (s > 0) {
        if (ok > 0 && od[0] > s * b0) extra_ck = od[0] - s * b0;
        if (s == 1 && (om % 2 == 1) && witt >= even_m) extra_ck = 1;
    }
    int ck_m = (s == 0) ? m : ((m - om) + extra_ck);
    *ps = s; *prk = rk; *pck_m = ck_m; *pbranch = br;
}

/* ---------- Suite 1: Direct Engine 1 Exhaustive N=3..13 ---------- */
static int e1_checks = 0, e1_fails = 0, e1_xcheck = 0, e1_xcheck_fails = 0;
static int e1_pos_s = 0, e1_coloop_fails = 0, e1_span_fails = 0, e1_redspan_fails = 0;
static int cur_p[MAXN];

static void run_e1_graph(int k, int *parts, int d, int do_xcheck) {
    int N = 0, part_of[MAXN];
    for (int i = 0; i < k; i++)
        for (int t = 0; t < parts[i]; t++) part_of[N++] = i;
    int eu[MAXE], ev[MAXE], E = 0;
    for (int u = 0; u < N; u++)
        for (int v = u + 1; v < N; v++)
            if (part_of[u] != part_of[v]) { eu[E] = u; ev[E] = v; E++; }

    uint64_t Pos[MAXN][MAXN];
    for (int u = 0; u < N; u++)
        for (int c = 0; c < d; c++) Pos[u][c] = rand_mod();

    int nrows = d * N;
    for (int i = 0; i < nrows; i++) memset(Hmat[i], 0, sizeof(uint64_t) * E);
    for (int e = 0; e < E; e++) {
        for (int c = 0; c < d; c++) {
            Hmat[eu[e] * d + c][e] = Pos[ev[e]][c];
            Hmat[ev[e] * d + c][e] = (MODP - Pos[eu[e]][c]) % MODP;
        }
    }
    int s = rref_null_E1(nrows, E);
    int rank_H = E - s;
    int full_rank = d * N - d * (d + 1) / 2;
    int is_span = (rank_H == full_rank);

    int coloop_cnt = 0;
    for (int e = 0; e < E; e++) {
        int nz = 0;
        for (int b = 0; b < s; b++) if (Hbasis[b][e] != 0) { nz = 1; break; }
        if (!nz) coloop_cnt++;
    }
    int is_redspan = is_span && (coloop_cnt == 0);

    int best_rk = 0, ck = N;
    if (s > 0) {
        e1_pos_s++;
        for (int tr = 0; tr < 2; tr++) {
            uint64_t Om[MAXN][MAXN];
            memset(Om, 0, sizeof(Om));
            for (int b = 0; b < s; b++) {
                uint64_t coeff = rand_mod();
                for (int e = 0; e < E; e++) {
                    if (Hbasis[b][e]) {
                        uint64_t val = (coeff * Hbasis[b][e]) % MODP;
                        Om[eu[e]][ev[e]] = (Om[eu[e]][ev[e]] + val) % MODP;
                        Om[ev[e]][eu[e]] = (Om[ev[e]][eu[e]] + MODP - val) % MODP;
                    }
                }
            }
            int rk = mat_rank_N(Om, N, N);
            if (rk > best_rk) best_rk = rk;
        }
        int sr = 0;
        for (int b = 0; b < s; b++) {
            uint64_t Om[MAXN][MAXN];
            memset(Om, 0, sizeof(Om));
            for (int e = 0; e < E; e++) {
                if (Hbasis[b][e]) {
                    Om[eu[e]][ev[e]] = Hbasis[b][e];
                    Om[ev[e]][eu[e]] = (MODP - Hbasis[b][e]) % MODP;
                }
            }
            for (int u = 0; u < N; u++) memcpy(Hstack[sr++], Om[u], sizeof(uint64_t) * N);
        }
        ck = N - mat_rank_N(Hstack, sr, N);
    }

    int m = N - d;
    int ps, prk, pck_m, pbr;
    predict_theorem(m, k, parts, &ps, &prk, &pck_m, &pbr);
    int pck = (ps == 0) ? N : (d + pck_m);

    int sum_c2 = 0;
    for (int i = 0; i < k; i++) sum_c2 += parts[i] * (parts[i] - 1) / 2;
    int pspan = (sum_c2 <= m * (m - 1) / 2) && (parts[0] == m || parts[0] + parts[1] <= m + 1);
    int predspan = (sum_c2 < m * (m - 1) / 2) && (parts[0] + parts[1] <= m + 1);
    int pcoloop = (ps == 0) ? E : 0;

    e1_checks++;
    if (s != ps || best_rk != prk || ck != pck) e1_fails++;
    if (coloop_cnt != pcoloop) e1_coloop_fails++;
    if (is_span != pspan) e1_span_fails++;
    if (is_redspan != predspan) e1_redspan_fails++;

    if (do_xcheck && m >= 2 && m < MAXM) {
        int s2, rk2, ck2;
        probe_E2(m, k, parts, &s2, &rk2, &ck2);
        e1_xcheck++;
        if (s2 != s || rk2 != best_rk || (s > 0 && d + ck2 != ck)) e1_xcheck_fails++;
    }
}

static void gen_parts_e1(int rem, int maxv, int idx, int do_xcheck) {
    if (rem == 0) {
        if (idx >= 2) {
            int N = 0; for (int i = 0; i < idx; i++) N += cur_p[i];
            for (int d = 1; d <= N - 1; d++) run_e1_graph(idx, cur_p, d, do_xcheck);
        }
        return;
    }
    for (int v = (rem < maxv ? rem : maxv); v >= 1; v--) {
        cur_p[idx] = v;
        gen_parts_e1(rem - v, v, idx + 1, do_xcheck);
    }
}

int main(void) {
    /* Suite 1: Direct Engine 1 Exhaustive N=3..13 (with Engine 1 <-> Engine 2 cross-check on N<=10) */
    MODP = 1000000007ULL;
    for (int N = 3; N <= 13; N++) gen_parts_e1(N, N - 1, 0, (N <= 10));
    printf("[Suite 1: Direct H_d N=3..13 ALL d] checks=%d (pos_s=%d) s/rk/ck_fails=%d span_fails=%d redspan_fails=%d coloop_fails=%d E1<->E2=%d (fails=%d)\n",
           e1_checks, e1_pos_s, e1_fails, e1_span_fails, e1_redspan_fails, e1_coloop_fails, e1_xcheck, e1_xcheck_fails);

    /* Suite 2: Hostile Adversarial Gale Sweep up to m=20 over DUAL primes p1 & p2 */
    uint64_t primes[2] = {1000000007ULL, 998244353ULL};
    int e2_tot = 0, e2_fails = 0;
    int branch_cnt[4] = {0, 0, 0, 0};
    for (int pi = 0; pi < 2; pi++) {
        MODP = primes[pi];
        /* Targeted extreme witnesses including Frobenius cores, odd-m constant-rank pencils, high-k star cascades */
        struct { int m; int k; int d[24]; } hostile[] = {
            {6, 5, {3,3,3,3,3}}, {7, 7, {3,3,3,3,3,3,3}}, {8, 9, {3,3,3,3,3,3,3,3,3}},
            {8, 5, {4,4,4,4,3}}, {9, 6, {4,4,4,4,4,4}}, {9, 7, {4,4,4,4,4,3,2}},
            {9, 8, {4,4,4,4,4,3,2,2}}, {9, 14, {7,2,2,2,2,2,2,2,2,2,2,2,2,2}},
            {9, 13, {7,2,2,2,2,2,2,2,2,2,2,2,2}}, {9, 12, {7,2,2,2,2,2,2,2,2,2,2,2}},
            {9, 15, {7,2,2,2,2,2,2,2,2,2,2,2,2,2,2}}, {9, 8, {6,3,3,3,3,3,3,2}},
            {10, 5, {5,5,5,5,3}}, {10, 6, {5,5,5,5,3,2}}, {10, 7, {5,5,5,5,3,2,2}},
            {11, 7, {5,5,5,5,5,3,2}}, {12, 5, {6,6,6,6,4}}, {12, 7, {6,6,6,6,3,2,2}},
            {12, 11, {4,4,4,4,4,4,4,4,4,4,4}}, {14, 4, {9,8,6,5}}, {14, 5, {9,8,6,5,3}},
            {14, 6, {7,7,7,7,4,2}}, {15, 4, {12,9,6,2}}, {15, 3, {12,9,6}},
            {15, 4, {10,9,6,5}}, {15, 5, {10,9,6,5,3}}, {16, 4, {11,9,7,5}},
            {16, 5, {10,10,6,6,3}}, {18, 4, {12,11,7,6}}, {18, 5, {11,11,7,7,3}},
            {20, 4, {14,12,8,6}}, {20, 5, {14,12,8,6,3}}, {21, 3, {16,12,9}},
            {21, 4, {16,12,9,4}}, {21, 4, {16,12,9,5}},
        };
        int nh = sizeof(hostile) / sizeof(hostile[0]);
        for (int i = 0; i < nh; i++) {
            int s, rk, ck, ps, prk, pck, pbr;
            probe_E2(hostile[i].m, hostile[i].k, hostile[i].d, &s, &rk, &ck);
            predict_theorem(hostile[i].m, hostile[i].k, hostile[i].d, &ps, &prk, &pck, &pbr);
            e2_tot++; branch_cnt[pbr]++;
            if (s != ps || rk != prk || ck != pck) {
                e2_fails++;
                printf("HOSTILE FAIL p=%llu idx=%d pred=(%d,%d,%d) ACT=(%d,%d,%d)\n",
                       (unsigned long long)MODP, i, ps, prk, pck, s, rk, ck);
            }
        }
        /* Random adversarial sweep m=4..18 */
        for (int tr = 0; tr < 2000; tr++) {
            int m = 4 + (xorshift64() % 15);
            int dims[32], k = 0;
            int rem = m * (m - 1) / 2;
            int mode = tr % 4;
            while (k < 24) {
                int max_a = (mode == 0 && k > 0) ? (m - dims[0] < dims[0] ? m - dims[0] : dims[0]) : (m - 1);
                if (max_a < 2) break;
                int a = 2 + (xorshift64() % (max_a - 1));
                int cost = a * (a - 1) / 2;
                if (mode != 3 && rem - cost < -8) {
                    int okf = 0;
                    for (int aa = a; aa >= 2; aa--)
                        if (rem - aa*(aa-1)/2 >= -8) { a = aa; cost = aa*(aa-1)/2; okf = 1; break; }
                    if (!okf) break;
                }
                dims[k++] = a;
                rem -= cost;
                if (rem <= 3 && (xorshift64() % 3 == 0)) break;
                if (k >= 5 && mode == 3) break;
            }
            if (k < 2) continue;
            int tot_eq = 0;
            for (int i = 0; i < k; i++) tot_eq += dims[i] * (dims[i] - 1) / 2;
            if (tot_eq >= MAXEQ) continue;
            int s, rk, ck, ps, prk, pck, pbr;
            probe_E2(m, k, dims, &s, &rk, &ck);
            predict_theorem(m, k, dims, &ps, &prk, &pck, &pbr);
            e2_tot++; branch_cnt[pbr]++;
            if (s != ps || rk != prk || ck != pck) {
                e2_fails++;
                if (e2_fails <= 10)
                    printf("RAND FAIL p=%llu m=%d k=%d pred=(%d,%d,%d) ACT=(%d,%d,%d)\n",
                           (unsigned long long)MODP, m, k, ps, prk, pck, s, rk, ck);
            }
        }
    }
    printf("[Suite 2: Dual-Prime Hostile Gale m=4..21] checks=%d fails=%d branches=(kill:%d,free:%d,star:%d,tri:%d)\n",
           e2_tot, e2_fails, branch_cnt[0], branch_cnt[1], branch_cnt[2], branch_cnt[3]);

    int total_fails = e1_fails + e1_coloop_fails + e1_span_fails + e1_redspan_fails + e1_xcheck_fails + e2_fails;
    printf("OVERALL_C_ORACLE: total_checks=%d total_fails=%d\n", e1_checks + e1_xcheck + e2_tot, total_fails);
    return (total_fails == 0) ? 0 : 1;
}
