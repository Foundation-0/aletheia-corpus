#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/*
 * Zero-Float Dual-Prime Exact Modular Oracle for the Three-Tier Rigidity Sandwich:
 *   C_{d-1}^{d-2}|_{conic} == H_d  <=  R_d  <=  C_{d-1}^{d-2}|_{generic} <= min(|E|, dN - d(d+1)/2)
 * on complete multipartite graphs K_{n_1,...,n_k} and K_{n_1,...,n_k} - e.
 *
 * Dual primes: p1 = 1000000007, p2 = 998244353.
 */

#define MAXN 46
#define MAXE 720
#define MAXR 540

static uint64_t MODP = 1000000007ULL;
static uint64_t rng_state = 0x20270101c0fac709ULL;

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

static uint64_t M[MAXR][MAXE];

static int mat_rank(int nrows, int ncols) {
    int r = 0;
    for (int c = 0; c < ncols && r < nrows; c++) {
        int piv = -1;
        for (int i = r; i < nrows; i++)
            if (M[i][c] != 0) { piv = i; break; }
        if (piv == -1) continue;
        if (piv != r) {
            for (int j = c; j < ncols; j++) {
                uint64_t t = M[r][j]; M[r][j] = M[piv][j]; M[piv][j] = t;
            }
        }
        uint64_t inv = modpow(M[r][c], MODP - 2);
        for (int j = c; j < ncols; j++) M[r][j] = (M[r][j] * inv) % MODP;
        for (int i = r + 1; i < nrows; i++) {
            if (M[i][c] != 0) {
                uint64_t f = M[i][c];
                for (int j = c; j < ncols; j++) {
                    uint64_t v = (f * M[r][j]) % MODP;
                    M[i][j] = (M[i][j] >= v) ? (M[i][j] - v) : (M[i][j] + MODP - v);
                }
            }
        }
        r++;
    }
    return r;
}

static int rank_H(int N, int E, int *eu, int *ev, int d) {
    int nrows = d * N;
    uint64_t Pos[MAXN][20];
    for (int u = 0; u < N; u++)
        for (int c = 0; c < d; c++) Pos[u][c] = rand_mod();
    for (int i = 0; i < nrows; i++) memset(M[i], 0, sizeof(uint64_t) * E);
    for (int e = 0; e < E; e++) {
        int u = eu[e], v = ev[e];
        for (int c = 0; c < d; c++) {
            M[u * d + c][e] = Pos[v][c];
            M[v * d + c][e] = (MODP - Pos[u][c]) % MODP;
        }
    }
    return mat_rank(nrows, E);
}

static int rank_R(int N, int E, int *eu, int *ev, int d) {
    int nrows = d * N;
    uint64_t Pos[MAXN][20];
    for (int u = 0; u < N; u++)
        for (int c = 0; c < d; c++) Pos[u][c] = rand_mod();
    for (int i = 0; i < nrows; i++) memset(M[i], 0, sizeof(uint64_t) * E);
    for (int e = 0; e < E; e++) {
        int u = eu[e], v = ev[e];
        for (int c = 0; c < d; c++) {
            uint64_t diff = (Pos[u][c] >= Pos[v][c]) ? (Pos[u][c] - Pos[v][c]) : (Pos[u][c] + MODP - Pos[v][c]);
            M[u * d + c][e] = diff;
            M[v * d + c][e] = (MODP - diff) % MODP;
        }
    }
    return mat_rank(nrows, E);
}

static int rank_C(int N, int E, int *eu, int *ev, int d, int on_conic) {
    int nrows = d * N;
    uint64_t X[MAXN], Y[MAXN];
    for (int u = 0; u < N; u++) {
        X[u] = rand_mod();
        Y[u] = on_conic ? ((X[u] * X[u]) % MODP) : rand_mod();
    }
    for (int i = 0; i < nrows; i++) memset(M[i], 0, sizeof(uint64_t) * E);
    for (int e = 0; e < E; e++) {
        int u = eu[e], v = ev[e];
        uint64_t dx = (X[u] >= X[v]) ? (X[u] - X[v]) : (X[u] + MODP - X[v]);
        uint64_t dy = (Y[u] >= Y[v]) ? (Y[u] - Y[v]) : (Y[u] + MODP - Y[v]);
        uint64_t px[20], py[20];
        px[0] = 1; py[0] = 1;
        for (int j = 1; j < d; j++) {
            px[j] = (px[j - 1] * dx) % MODP;
            py[j] = (py[j - 1] * dy) % MODP;
        }
        for (int j = 0; j < d; j++) {
            uint64_t val = (px[d - 1 - j] * py[j]) % MODP;
            M[u * d + j][e] = val;
            M[v * d + j][e] = (MODP - val) % MODP;
        }
    }
    return mat_rank(nrows, E);
}

static int c2(int x) { return (x >= 2) ? (x * (x - 1) / 2) : 0; }
static int T(int x) { return (x >= 0) ? (x * (x + 1) / 2) : 0; }

/* Exact math0#632 predicted rank of K_{n_1,...,n_k} in R_d */
static int predict_R_math0_632(int k, int *p, int d) {
    int N = 0, sum_c2 = 0;
    for (int i = 0; i < k; i++) { N += p[i]; sum_c2 += c2(p[i]); }
    int E = c2(N) - sum_c2;
    int m = N - d - 1;
    if (m <= 0) return E;
    int mu = sum_c2 - T(m);
    int b = m - p[0];
    int sigma = -1000000;
    if (b >= 1) {
        int best_s = -1000000;
        for (int cnt = 1; cnt <= k - 1; cnt++) {
            if (p[cnt] < b) break;
            int sumA = 0, sumRest = 0;
            for (int i = 1; i <= cnt; i++) sumA += p[i];
            for (int i = cnt + 1; i < k; i++) sumRest += c2(p[i]);
            int s_st = b * (m - sumA) + (b * (b - 1) / 2) * (cnt - 1) - sumRest;
            if (s_st > best_s) best_s = s_st;
        }
        sigma = mu + best_s;
    }
    int theta = -1000000;
    if (k >= 3 && p[1] + p[2] >= m) {
        int t = 2 * m - (p[0] + p[1] + p[2]);
        int s_tri = (t >= 2 ? c2(t) : 0);
        for (int i = 3; i < k; i++) s_tri -= c2(p[i]);
        theta = mu + s_tri;
    }
    int delta = mu;
    if (0 > delta) delta = 0;
    if (sigma > delta) delta = sigma;
    if (theta > delta) delta = theta;
    int sR = delta - mu;
    return E - sR;
}

static int build_mp(int k, int *parts, int *eu, int *ev) {
    int N = 0, part_of[MAXN];
    for (int i = 0; i < k; i++)
        for (int t = 0; t < parts[i]; t++) part_of[N++] = i;
    int E = 0;
    for (int u = 0; u < N; u++)
        for (int v = u + 1; v < N; v++)
            if (part_of[u] != part_of[v]) { eu[E] = u; ev[E] = v; E++; }
    return E;
}

/* Suite 1: Exhaustive Three-Tier Sandwich on K_{n_1,...,n_k} */
static int s1_tot = 0, s1_conic_fails = 0, s1_viol_HR = 0, s1_viol_RC = 0;
static int s1_maxwell_fails = 0, s1_gap_fails = 0, s1_strict_CR = 0, s1_strict_HR = 0;
static int cur_p[MAXN];

static void run_s1(int k, int *parts, int d, int check_conic) {
    int N = 0; for (int i = 0; i < k; i++) N += parts[i];
    int eu[MAXE], ev[MAXE];
    int E = build_mp(k, parts, eu, ev);
    int full = d * N - d * (d + 1) / 2;
    int maxwell = (E < full) ? E : full;
    int rH = rank_H(N, E, eu, ev, d);
    int rR = rank_R(N, E, eu, ev, d);
    int rC = rank_C(N, E, eu, ev, d, 0);
    if (check_conic) {
        int rCc = rank_C(N, E, eu, ev, d, 1);
        if (rCc != rH) s1_conic_fails++;
    }
    int predR = predict_R_math0_632(k, parts, d);
    s1_tot++;
    if (rH > rR) s1_viol_HR++;
    if (rR > rC) s1_viol_RC++;
    if (rH < rR) s1_strict_HR++;
    if (rR < rC) s1_strict_CR++;
    if (rC != maxwell) s1_maxwell_fails++;
    if ((rC - rR) != (maxwell - predR)) s1_gap_fails++;
}

static void gen_s1(int rem, int maxv, int idx, int d, int check_conic) {
    if (rem == 0) {
        if (idx >= 2) run_s1(idx, cur_p, d, check_conic);
        return;
    }
    for (int v = (rem < maxv ? rem : maxv); v >= 1; v--) {
        cur_p[idx] = v;
        gen_s1(rem - v, v, idx + 1, d, check_conic);
    }
}

int main(void) {
    /* Suite 1: Exhaustive d=3 (N=4..14), d=4 (N=5..15), d=5 (N=6..16), d=6 (N=7..16) */
    MODP = 1000000007ULL;
    for (int N = 4; N <= 14; N++) gen_s1(N, N - 1, 0, 3, N <= 12);
    int d3_tot = s1_tot, d3_cr = s1_strict_CR;
    for (int N = 5; N <= 15; N++) gen_s1(N, N - 1, 0, 4, N <= 12);
    int d4_tot = s1_tot - d3_tot, d4_cr = s1_strict_CR - d3_cr;
    for (int N = 6; N <= 16; N++) gen_s1(N, N - 1, 0, 5, N <= 12);
    int d5_tot = s1_tot - d3_tot - d4_tot, d5_cr = s1_strict_CR - d3_cr - d4_cr;
    for (int N = 7; N <= 16; N++) gen_s1(N, N - 1, 0, 6, N <= 12);
    int d6_tot = s1_tot - d3_tot - d4_tot - d5_tot, d6_cr = s1_strict_CR - d3_cr - d4_cr - d5_cr;
    printf("[Suite 1: Exhaustive H_d <= R_d <= C_{d-1}^{d-2}] tot=%d (d3:%d[C>R:%d], d4:%d[C>R:%d], d5:%d[C>R:%d], d6:%d[C>R:%d]) "
           "conic_fails=%d viol_HR=%d viol_RC=%d maxwell_fails=%d gap_fails=%d\n",
           s1_tot, d3_tot, d3_cr, d4_tot, d4_cr, d5_tot, d5_cr, d6_tot, d6_cr,
           s1_conic_fails, s1_viol_HR, s1_viol_RC, s1_maxwell_fails, s1_gap_fails);

    /* Suite 2: Dual-Prime Named & High-d Witnesses (incl. math0#632 triangle/star & K-e co-isotropic cliffs!) */
    uint64_t primes[2] = {1000000007ULL, 998244353ULL};
    int s2_tot = 0, s2_fails = 0;
    struct { const char *name; int d; int k; int p[6]; int del_pa; int del_pb; } named[] = {
        {"K_{6,6} d=4",           4, 2, {6,6},       -1,-1},
        {"K_{7,6} d=4",           4, 2, {7,6},       -1,-1},
        {"K_{8,8} d=5",           5, 2, {8,8},       -1,-1},
        {"K_{7,6,2} d=6",         6, 3, {7,6,2},     -1,-1},
        {"K_{8,6,2} d=6",         6, 3, {8,6,2},     -1,-1},
        {"K_{10,10} d=6",         6, 2, {10,10},     -1,-1},
        {"K_{12,12} d=7",         7, 2, {12,12},     -1,-1},
        {"K_{14,14} d=8",         8, 2, {14,14},     -1,-1},
        {"K_{16,16} d=9",         9, 2, {16,16},     -1,-1},
        {"K_{18,18} d=10",       10, 2, {18,18},     -1,-1},
        {"K_{22,22} d=12",       12, 2, {22,22},     -1,-1},
        {"K_{13,8,8,2} d=14",    14, 4, {13,8,8,2},  -1,-1},
        {"K_{12,9,6,2} d=13",    13, 4, {12,9,6,2},  -1,-1},
        {"K_{10,6,3}-e(6,3) d=8", 8, 3, {10,6,3},     1, 2},
        {"K_{12,7,6}-e(7,6) d=10",10,3, {12,7,6},     1, 2},
        {"K_{6,6}-e d=4",         4, 2, {6,6},        0, 1},
        {"K_{7,6}-e d=4",         4, 2, {7,6},        0, 1},
        {"K_{8,8}-e d=5",         5, 2, {8,8},        0, 1},
        {"K_{7,6,2}-e(6,2) d=6",  6, 3, {7,6,2},      1, 2},
    };
    int nn = sizeof(named) / sizeof(named[0]);
    for (int pi = 0; pi < 2; pi++) {
        MODP = primes[pi];
        for (int i = 0; i < nn; i++) {
            int N = 0, part_of[MAXN];
            for (int r = 0; r < named[i].k; r++)
                for (int t = 0; t < named[i].p[r]; t++) part_of[N++] = r;
            int eu[MAXE], ev[MAXE], E = 0, deleted = 0;
            for (int u = 0; u < N; u++)
                for (int v = u + 1; v < N; v++)
                    if (part_of[u] != part_of[v]) {
                        if (!deleted && named[i].del_pa >= 0 &&
                            part_of[u] == named[i].del_pa && part_of[v] == named[i].del_pb) {
                            deleted = 1; continue;
                        }
                        eu[E] = u; ev[E] = v; E++;
                    }
            int d = named[i].d;
            int full = d * N - d * (d + 1) / 2;
            int maxwell = (E < full) ? E : full;
            int rH = rank_H(N, E, eu, ev, d);
            int rR = rank_R(N, E, eu, ev, d);
            int rC = rank_C(N, E, eu, ev, d, 0);
            int rCc = rank_C(N, E, eu, ev, d, 1);
            s2_tot++;
            int ok = (rCc == rH) && (rH <= rR) && (rR <= rC) && (rC == maxwell);
            if (!ok) s2_fails++;
            if (pi == 0) {
                printf("  %-23s d=%2d E=%3d full=%3d | H=C_con=%3d | R=%3d | C_gen=%3d | C-R=+%2d %s\n",
                       named[i].name, d, E, full, rH, rR, rC, rC - rR, ok ? "PASS" : "FAIL");
            }
        }
    }
    printf("[Suite 2: Dual-Prime Named & K-e Cliffs] checks=%d fails=%d\n", s2_tot, s2_fails);

    /* Suite 3: Targeted K_{a,b} exhaustive d=2..9 up to N=36 & random K_{n_1,...,n_k}-e d=3..7 */
    MODP = 998244353ULL;
    int s3_bip = 0, s3_bip_fails = 0, s3_ke = 0, s3_ke_fails = 0, s3_ke_cgt = 0;
    for (int d = 2; d <= 9; d++) {
        for (int b = 1; b <= 14; b++) {
            for (int a = b; a <= 34 - b; a++) {
                int N = a + b, E = a * b;
                if (N > MAXN || E > MAXE || d * N > MAXR) continue;
                int p[2] = {a, b}, eu[MAXE], ev[MAXE];
                build_mp(2, p, eu, ev);
                int full = (N >= d) ? (d * N - d * (d + 1) / 2) : c2(N);
                int maxwell = (E < full) ? E : full;
                int rC = rank_C(N, E, eu, ev, d, 0);
                s3_bip++;
                if (rC != maxwell) s3_bip_fails++;
            }
        }
    }
    for (int d = 3; d <= 7; d++) {
        for (int tr = 0; tr < 200; tr++) {
            int k = 2 + (xorshift64() % 4);
            int maxN = (d <= 5) ? 18 : 22;
            int N = d + 3 + (xorshift64() % (maxN - d - 2));
            int p[8];
            for (int i = 0; i < k; i++) p[i] = 1;
            for (int t = 0; t < N - k; t++) p[xorshift64() % k]++;
            for (int i = 0; i < k; i++)
                for (int j = i + 1; j < k; j++)
                    if (p[j] > p[i]) { int t = p[i]; p[i] = p[j]; p[j] = t; }
            int eu[MAXE], ev[MAXE], E = build_mp(k, p, eu, ev);
            if (E > MAXE || E < 2) continue;
            int del = xorshift64() % E;
            eu[del] = eu[E - 1]; ev[del] = ev[E - 1]; E--;
            int full = d * N - d * (d + 1) / 2;
            int maxwell = (E < full) ? E : full;
            int rR = rank_R(N, E, eu, ev, d);
            int rC = rank_C(N, E, eu, ev, d, 0);
            s3_ke++;
            if (rC < rR || rC != maxwell) s3_ke_fails++;
            if (rC > rR) s3_ke_cgt++;
        }
    }
    printf("[Suite 3: p2 Bipartite & K-e Stress] bip=%d (fails=%d) | K-e=%d (C>R:%d, fails=%d)\n",
           s3_bip, s3_bip_fails, s3_ke, s3_ke_cgt, s3_ke_fails);

    int tot_fails = s1_conic_fails + s1_viol_HR + s1_viol_RC + s1_maxwell_fails + s1_gap_fails
                  + s2_fails + s3_bip_fails + s3_ke_fails;
    printf("OVERALL_COFACTOR_C: total_checks=%d total_fails=%d\n", s1_tot + s2_tot + s3_bip + s3_ke, tot_fails);
    return (tot_fails == 0) ? 0 : 1;
}
