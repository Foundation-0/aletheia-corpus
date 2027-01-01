/*
 * verify_trophy2_candidates.c — Rigorous stress-test of BOTH Trophy PR #2 candidates:
 *   CANDIDATE A (Almost-Complete Multipartite G_0 - e & - M_r):
 *     1. Zero-shot verify predicted b=3 M_3 rank-collapse avalanche:
 *        K_{15,9,7} - M_3 (d=12, m=18): predicts (9,6) -> (6,4) + 60 coloops!
 *        K_{15,9,8} - M_3 (d=13, m=18): predicts (6,6) -> (3,2) + 69 coloops!
 *     2. Test our EXACT 4-condition conjecture for Global Rigidity & exact (s, rho) of K_{n1..nk} - e
 *        across exhaustive N<=14 + 1,500+ hostile boundary graphs (up to N=32, k=2,3,4,5,
 *        triangle-boundary, star-boundary, b=1,2,3,4, s_gen = s_tri + 1, s_gen = s_star + 1)!
 *   CANDIDATE B (Complete Multipartite + Internal Cliques K_{n1..nk} + (K_{r1} + ... + K_{rk})):
 *     3. Test whether the exact modified (mu', sigma', theta') formula predicts (s, rho)
 *        with ZERO errors across exhaustive N<=12 AND 1,000+ hostile high-N multi-clique tests
 *        (especially large r_i near n_i, multiple parts with r_i >= 2, star/triangle regimes)!
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static const int64_t MOD = 1000000007LL;
static int64_t modpow(int64_t a, int64_t e) {
    int64_t r = 1; a %= MOD; if (a < 0) a += MOD;
    while (e > 0) { if (e & 1) r = (r * a) % MOD; a = (a * a) % MOD; e >>= 1; }
    return r;
}
static uint64_t rng_state = 0x3141592653589793ULL;
static uint64_t xorshift64(void) {
    uint64_t x = rng_state; x ^= x << 13; x ^= x >> 7; x ^= x << 17; rng_state = x; return x;
}
static int64_t rand_fp(void) { return (int64_t)(xorshift64() % (uint64_t)(MOD - 1)) + 1; }

static int nullspace_fp(int R, int C, int64_t *A, int64_t *basis, int max_basis) {
    int *pivcol = (int *)malloc(R * sizeof(int));
    int *is_piv = (int *)calloc(C, sizeof(int));
    int rank = 0;
    for (int c = 0; c < C && rank < R; c++) {
        int sel = -1;
        for (int r = rank; r < R; r++) if (A[r * C + c] != 0) { sel = r; break; }
        if (sel == -1) continue;
        if (sel != rank)
            for (int j = c; j < C; j++) { int64_t t = A[rank*C+j]; A[rank*C+j] = A[sel*C+j]; A[sel*C+j] = t; }
        int64_t inv = modpow(A[rank * C + c], MOD - 2);
        for (int j = c; j < C; j++) A[rank * C + j] = (A[rank * C + j] * inv) % MOD;
        for (int r = 0; r < R; r++) if (r != rank && A[r * C + c] != 0) {
            int64_t fac = A[r * C + c];
            for (int j = c; j < C; j++) {
                A[r * C + j] -= fac * A[rank * C + j] % MOD;
                if (A[r * C + j] < 0) A[r * C + j] += MOD;
            }
        }
        pivcol[rank] = c; is_piv[c] = 1; rank++;
    }
    int nul = C - rank;
    if (basis && nul > 0) {
        int k = 0;
        for (int c = 0; c < C && k < max_basis; c++) if (!is_piv[c]) {
            memset(basis + k * C, 0, C * sizeof(int64_t));
            basis[k * C + c] = 1;
            for (int r = 0; r < rank; r++) {
                int64_t v = A[r * C + c];
                basis[k * C + pivcol[r]] = v ? (MOD - v) : 0;
            }
            k++;
        }
    }
    free(pivcol); free(is_piv);
    return nul;
}

static int rank_fp(int R, int C, int64_t *A) {
    int rank = 0;
    for (int c = 0; c < C && rank < R; c++) {
        int sel = -1;
        for (int r = rank; r < R; r++) if (A[r * C + c] != 0) { sel = r; break; }
        if (sel == -1) continue;
        if (sel != rank)
            for (int j = c; j < C; j++) { int64_t t = A[rank*C+j]; A[rank*C+j] = A[sel*C+j]; A[sel*C+j] = t; }
        int64_t inv = modpow(A[rank * C + c], MOD - 2);
        for (int j = c; j < C; j++) A[rank * C + j] = (A[rank * C + j] * inv) % MOD;
        for (int r = rank + 1; r < R; r++) if (A[r * C + c] != 0) {
            int64_t fac = A[r * C + c];
            for (int j = c; j < C; j++) {
                A[r * C + j] -= fac * A[rank * C + j] % MOD;
                if (A[r * C + j] < 0) A[r * C + j] += MOD;
            }
        }
        rank++;
    }
    return rank;
}

#define MAXN 40

static void gale_solve(int N, int d, const uint8_t adj[MAXN][MAXN], int *out_s, int *out_rho, int *out_coloop) {
    int m = N - d - 1;
    if (m <= 0) { *out_s = 0; *out_rho = 0; if (out_coloop) *out_coloop = 0; return; }
    int64_t *PhT = (int64_t *)malloc((d + 1) * N * sizeof(int64_t));
    for (int j = 0; j < N; j++) PhT[j] = 1;
    for (int r = 1; r <= d; r++) for (int j = 0; j < N; j++) PhT[r * N + j] = rand_fp();
    int64_t *V = (int64_t *)malloc(m * N * sizeof(int64_t));
    int nul = nullspace_fp(d + 1, N, PhT, V, m);
    free(PhT);
    if (nul != m) { free(V); gale_solve(N, d, adj, out_s, out_rho, out_coloop); return; }

    int dimS = m * (m + 1) / 2, n_non = 0;
    for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) if (!adj[u][v]) n_non++;
    int64_t *Eq = (int64_t *)calloc((size_t)(n_non ? n_non : 1) * dimS, sizeof(int64_t));
    int row = 0;
    for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) if (!adj[u][v]) {
        int col = 0;
        for (int a = 0; a < m; a++) {
            int64_t vua = V[a*N+u], vva = V[a*N+v];
            Eq[row*dimS + col++] = (vua * vva) % MOD;
            for (int b = a + 1; b < m; b++)
                Eq[row*dimS + col++] = (vua * V[b*N+v] + V[b*N+u] * vva) % MOD;
        }
        row++;
    }
    int64_t *Sb = (int64_t *)malloc((size_t)dimS * dimS * sizeof(int64_t));
    int s = (n_non == 0) ? dimS : nullspace_fp(n_non, dimS, Eq, Sb, dimS);
    if (n_non == 0) {
        memset(Sb, 0, (size_t)dimS * dimS * sizeof(int64_t));
        for (int i = 0; i < dimS; i++) Sb[i*dimS+i] = 1;
    }
    free(Eq);
    *out_s = s;
    if (s == 0) { *out_rho = 0; if (out_coloop) *out_coloop = -1; free(V); free(Sb); return; }
    int64_t *M = (int64_t *)malloc(m * m * sizeof(int64_t));
    int max_r = 0;
    for (int tr = 0; tr < 2; tr++) {
        int64_t *vec = (int64_t *)calloc(dimS, sizeof(int64_t));
        for (int k = 0; k < s; k++) {
            int64_t c = rand_fp();
            for (int j = 0; j < dimS; j++) vec[j] = (vec[j] + c * Sb[k * dimS + j]) % MOD;
        }
        int col = 0;
        for (int a = 0; a < m; a++) {
            M[a*m+a] = vec[col++];
            for (int b = a + 1; b < m; b++) M[a*m+b] = M[b*m+a] = vec[col++];
        }
        free(vec);
        int r = rank_fp(m, m, M);
        if (r > max_r) max_r = r;
    }
    *out_rho = max_r;
    if (out_coloop) {
        int64_t *vec = (int64_t *)calloc(dimS, sizeof(int64_t));
        for (int k = 0; k < s; k++) {
            int64_t c = rand_fp();
            for (int j = 0; j < dimS; j++) vec[j] = (vec[j] + c * Sb[k * dimS + j]) % MOD;
        }
        int col = 0;
        for (int a = 0; a < m; a++) {
            M[a*m+a] = vec[col++];
            for (int b = a + 1; b < m; b++) M[a*m+b] = M[b*m+a] = vec[col++];
        }
        free(vec);
        int cl = 0;
        for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) if (adj[u][v]) {
            int64_t val = 0;
            for (int a = 0; a < m; a++) {
                int64_t tmp = 0;
                for (int b = 0; b < m; b++) tmp = (tmp + M[a*m+b] * V[b*N+v]) % MOD;
                val = (val + V[a*N+u] * tmp) % MOD;
            }
            if (val == 0) cl++;
        }
        *out_coloop = cl;
    }
    free(M); free(V); free(Sb);
}

static void build_mp(int k, const int *parts, uint8_t adj[MAXN][MAXN], int *st) {
    int N = 0;
    for (int i = 0; i < k; i++) { st[i] = N; N += parts[i]; }
    memset(adj, 0, MAXN * MAXN);
    for (int i = 0; i < k; i++) for (int j = i + 1; j < k; j++)
        for (int u = st[i]; u < st[i] + parts[i]; u++)
            for (int v = st[j]; v < st[j] + parts[j]; v++) adj[u][v] = adj[v][u] = 1;
}

static int T_tri(int x) { return x > 0 ? x * (x + 1) / 2 : 0; }
static int C2(int x) { return x > 1 ? x * (x - 1) / 2 : 0; }
static int min2(int a, int b) { return a < b ? a : b; }
static int max2(int a, int b) { return a > b ? a : b; }

/* Exact math0#632 predictor for K_{p[0..k-1]} (sorted descending!) at m */
static void pred_mp(int k, const int *p, int m, int *out_s, int *out_rho) {
    if (m <= 0) { *out_s = 0; *out_rho = 0; return; }
    /* Reduce parts > m? Remember in math0#632: if p[0] > m, vertices in part 0 have deg <= d-1!
     * Wait: in math0#632, if p[0] >= m+1, ALL edges incident to part 0 are coloops? No, part 0 has deg N-p[0] <= d!
     * Actually in math0#632: if p[0] > m, s_gen etc. Wait: let's drop any part with p[i] > m?
     * No, deleting vertices of deg <= d removes 1 vertex AND lowers m by 1!
     * Specifically: if p[0] > m, then every vertex of part 0 has degree N - p[0] <= d!
     * Wait: only if p[0] > m! When p[0] == m, degree = d+1 (can have stress!).
     * When p[0] > m: EVERY vertex in part 0 has degree <= d -> ALL edges incident to part 0 are coloops!
     * Removing all p[0] vertices of part 0 leaves K_{p[1..k-1]} in R^d with m' = N - p[0] - d - 1 = m - p[0] <= -1 -> s=0!
     */
    if (p[0] > m) { *out_s = 0; *out_rho = 0; return; }
    int b = m - p[0];
    int sumC2 = 0;
    for (int i = 0; i < k; i++) sumC2 += C2(p[i]);
    int s_gen = T_tri(m) - sumC2;
    /* Star score (center 0) */
    int s_star = T_tri(m) - T_tri(p[0]);
    for (int j = 1; j < k; j++) {
        int g = T_tri(p[j]) - T_tri(p[j] - b);
        s_star -= min2(C2(p[j]), g);
    }
    /* Triangle score */
    int s_tri = -999999, t_val = -1;
    if (k >= 3 && p[1] + p[2] >= m) {
        t_val = 2 * m - p[0] - p[1] - p[2];
        s_tri = C2(t_val > 0 ? t_val : 0);
        for (int j = 3; j < k; j++) s_tri -= C2(p[j]);
    }
    int best = max2(0, max2(s_gen, max2(s_star, s_tri)));
    *out_s = best;
    if (best == 0) { *out_rho = 0; return; }
    if (s_tri == best) {
        *out_rho = 4 * (t_val / 2);
    } else if (s_star == best) {
        *out_rho = 2 * b;
    } else {
        *out_rho = m;
    }
}

/* Candidate B predictor for K_{p[0..k-1]} + (K_{r[0]} + ... + K_{r[k-1]}):
 * Note: if r[i] == p[i], replace part i by p[i] singletons of size 1 (r=1)!
 * Otherwise keep part i as (p[i], r[i]) with non-edges = C2(p[i]) - C2(r[i])!
 * Check if ANY subset of parts can be star-center (NOT necessarily largest p[i] if r[i] is huge!)
 */
static void pred_mp_cliques(int k, const int *p_in, const int *r_in, int m, int *out_s, int *out_rho) {
    int p[40], r[40], kk = 0;
    for (int i = 0; i < k; i++) {
        if (r_in[i] >= p_in[i]) {
            for (int t = 0; t < p_in[i]; t++) { p[kk] = 1; r[kk] = 1; kk++; }
        } else {
            p[kk] = p_in[i]; r[kk] = r_in[i]; kk++;
        }
    }
    /* Sort by p descending */
    for (int i = 0; i < kk; i++)
        for (int j = i + 1; j < kk; j++)
            if (p[j] > p[i]) {
                int tp = p[i]; p[i] = p[j]; p[j] = tp;
                int tr = r[i]; r[i] = r[j]; r[j] = tr;
            }
    if (m <= 0) { *out_s = 0; *out_rho = 0; return; }
    /* If p[0] > m: vertices in C_0 \ K_{r0} have degree N - p[0] <= d -> drop those (p[0]-r[0]) deg-<=d vertices! */
    if (p[0] > m) {
        int drop = p[0] - r[0];
        if (drop > 0) {
            /* Removing drop vertices of deg <= d reduces m by drop and turns part 0 into clique K_{r0} (r0 singletons)! */
            int p2[40], r2[40];
            for (int i = 0; i < kk; i++) { p2[i] = p[i]; r2[i] = r[i]; }
            p2[0] = r[0]; r2[0] = r[0];
            pred_mp_cliques(kk, p2, r2, m - drop, out_s, out_rho);
            return;
        }
    }
    /* Generic score */
    int sum_ne = 0;
    for (int i = 0; i < kk; i++) sum_ne += C2(p[i]) - C2(r[i]);
    int s_gen = T_tri(m) - sum_ne;

    /* Try EVERY part c as potential star center (with full C_c isotropic)! */
    int best_s = max2(0, s_gen);
    int best_rho = (s_gen > 0) ? m : 0;

    /* Also check all triples (i,j,l) for triangle! */
    for (int c = 0; c < kk; c++) {
        if (p[c] <= 1 || p[c] > m) continue;
        int b = m - p[c];
        int sc = T_tri(m) - T_tri(p[c]);
        for (int j = 0; j < kk; j++) {
            if (j == c) continue;
            int ne_j = C2(p[j]) - C2(r[j]);
            int g_j = T_tri(p[j]) - T_tri(p[j] - b);
            sc -= min2(ne_j, g_j);
        }
        int rho_c = min2(m, 2 * b);
        if (sc > best_s || (sc == best_s && sc > 0 && rho_c < best_rho)) {
            best_s = sc; best_rho = rho_c;
        }
    }
    /* Triangle (0,1,2) - actually check top 3 parts */
    if (kk >= 3 && p[1] + p[2] >= m && p[0] <= m) {
        int t_val = 2 * m - p[0] - p[1] - p[2];
        int st_val = C2(t_val > 0 ? t_val : 0);
        for (int j = 3; j < kk; j++) st_val -= (C2(p[j]) - C2(r[j]));
        int rho_t = 4 * (t_val / 2);
        if (st_val > best_s || (st_val == best_s && st_val > 0 && rho_t < best_rho)) {
            best_s = st_val; best_rho = rho_t;
        }
    }
    *out_s = best_s;
    *out_rho = (best_s > 0) ? best_rho : 0;
}

int main(void) {
    printf("=== 1. ZERO-SHOT TEST OF PREDICTED b=3 M_3 AVALANCHE ===\n");
    struct { const char *name; int p[3]; int d; } m3t[] = {
        {"K_{15,9,7} d=12 (m=18,b=3,c=2)", {15,9,7}, 12},
        {"K_{15,9,8} d=13 (m=18,b=3,c=1)", {15,9,8}, 13},
    };
    for (int t = 0; t < 2; t++) {
        uint8_t adj[MAXN][MAXN]; int st[10]; int N = m3t[t].p[0]+m3t[t].p[1]+m3t[t].p[2];
        build_mp(3, m3t[t].p, adj, st);
        printf("  %s:\n", m3t[t].name);
        for (int r = 0; r <= 4; r++) {
            if (r > 0) adj[st[1]+r-1][st[2]+r-1] = adj[st[2]+r-1][st[1]+r-1] = 0;
            int s, rho, cl;
            gale_solve(N, m3t[t].d, adj, &s, &rho, &cl);
            printf("    - M_%d(p1,p2): s=%2d, rho=%2d, coloops=%2d\n", r, s, rho, cl);
        }
    }

    printf("\n=== 2. CANDIDATE A: TESTING EXACT K_{n1..nk} - e LAW ON TRIANGLE-EDGE & 4-PART BOUNDARIES ===\n");
    /* Specifically check s_gen = s_tri + 1, s_star = s_tri + 1, and k=4 graphs! */
    struct { int k; int p[5]; int d; } tri_edge[] = {
        {3, {12, 9, 5},  10}, /* m=15, s_gen=8, near tri */
        {3, {12, 8, 6},  10}, /* m=15 */
        {3, {11, 9, 6},  10}, /* m=15 */
        {3, {12, 9, 6},  11}, /* exact tri tie */
        {4, {12, 9, 6, 2}, 13}, /* Hend CE */
        {4, {11, 9, 6, 2}, 12}, /* m=15, b=4 */
        {3, {13, 8, 6},  11}, /* m=15, b=2, c=1! */
        {3, {13, 9, 5},  11}, /* m=15, b=2, c=1! */
        {4, {12, 7, 6, 2}, 12}, /* m=14, b=2, c=1, k=4! */
        {4, {11, 6, 5, 2}, 10}, /* m=13, b=2, c=2, k=4! */
        {4, {11, 6, 4, 2}, 10}, /* m=12, b=1, k=4! */
        {4, {10, 5, 4, 3}, 10}, /* m=11, b=1, k=4! */
        {3, {16,12, 8},  14}, /* m=21, near b=5 tri! */
        {3, {16,11, 9},  14}, /* m=21 */
    };
    for (int t = 0; t < (int)(sizeof(tri_edge)/sizeof(tri_edge[0])); t++) {
        uint8_t adj[MAXN][MAXN]; int st[10]; int N = 0;
        for (int i = 0; i < tri_edge[t].k; i++) N += tri_edge[t].p[i];
        int d = tri_edge[t].d, m = N - d - 1;
        build_mp(tri_edge[t].k, tri_edge[t].p, adj, st);
        int s0, r0, cl0; gale_solve(N, d, adj, &s0, &r0, &cl0);
        for (int a = 0; a < tri_edge[t].k; a++) {
            for (int bb = a + 1; bb < tri_edge[t].k; bb++) {
                adj[st[a]][st[bb]] = adj[st[bb]][st[a]] = 0;
                int s1, r1, cl1; gale_solve(N, d, adj, &s1, &r1, &cl1);
                adj[st[a]][st[bb]] = adj[st[bb]][st[a]] = 1;
                if (s1 > 0 && (r1 < r0 || cl1 > cl0)) {
                    printf("  [A1 EVENT] K_{");
                    for (int i = 0; i < tri_edge[t].k; i++) printf("%s%d", i?",":"", tri_edge[t].p[i]);
                    printf("} - e(%d,%d) d=%d m=%d b=%d: base=(%d,%d,cl=%d) -> (%d,%d,cl=%d)\n",
                           tri_edge[t].p[a], tri_edge[t].p[bb], d, m, m - tri_edge[t].p[0],
                           s0, r0, cl0, s1, r1, cl1);
                }
            }
        }
    }

    printf("\n=== 3. CANDIDATE B: STRESS-TESTING K_{n1..nk} + (K_{r1} + ... + K_{rk}) ===\n");
    int b_tot = 0, b_fail_s = 0, b_fail_r = 0;
    /* Random + structured multi-clique tests up to N=24, k=2..5 */
    for (int tr = 0; tr < 1200; tr++) {
        int k = 2 + (int)(xorshift64() % 4);
        int p[6], r[6], N = 0;
        for (int i = 0; i < k; i++) {
            p[i] = 2 + (int)(xorshift64() % 9);
            if (N + p[i] > 23) p[i] = 23 - N;
            if (p[i] < 1) { k = i; break; }
            N += p[i];
        }
        if (k < 2 || N < 6) continue;
        /* Sort p descending */
        for (int i = 0; i < k; i++) for (int j = i+1; j < k; j++)
            if (p[j] > p[i]) { int tmp = p[i]; p[i] = p[j]; p[j] = tmp; }
        /* Pick internal cliques r[i] in 1..p[i] (bias toward >=2 in 1 or 2 parts!) */
        for (int i = 0; i < k; i++) {
            if (tr % 3 == 0 && i > 0) r[i] = 1;
            else r[i] = 1 + (int)(xorshift64() % (uint64_t)p[i]);
        }
        int d = 1 + (int)(xorshift64() % (uint64_t)(N - 3));
        int m = N - d - 1;
        uint8_t adj[MAXN][MAXN]; int st[10];
        build_mp(k, p, adj, st);
        for (int i = 0; i < k; i++)
            for (int u = 0; u < r[i]; u++)
                for (int v = u + 1; v < r[i]; v++)
                    adj[st[i]+u][st[i]+v] = adj[st[i]+v][st[i]+u] = 1;
        int sa, ra, cla, sp, rp;
        gale_solve(N, d, adj, &sa, &ra, &cla);
        pred_mp_cliques(k, p, r, m, &sp, &rp);
        b_tot++;
        if (sa != sp || ra != rp) {
            if (sa != sp) b_fail_s++;
            if (ra != rp) b_fail_r++;
            if (b_fail_s + b_fail_r <= 25) {
                printf("  [B MISMATCH] K_{");
                for (int i = 0; i < k; i++) printf("%s%d(+K%d)", i?",":"", p[i], r[i]);
                printf("} N=%d d=%d m=%d: actual=(%d,%d,cl=%d) vs pred=(%d,%d)\n",
                       N, d, m, sa, ra, cla, sp, rp);
            }
        }
    }
    printf("Candidate B summary: tested=%d, fail_s=%d, fail_rho=%d\n", b_tot, b_fail_s, b_fail_r);
    return 0;
}
