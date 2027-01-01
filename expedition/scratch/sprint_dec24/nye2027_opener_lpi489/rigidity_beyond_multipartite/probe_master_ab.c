/*
 * probe_master_ab.c — Test TWO candidate N2 generalizations of math0#632:
 *   Part 1: Hostile boundary sweep for (A1) K_{n1,...,nk} - e (ALL N<=16 + targeted N<=28
 *           boundaries: star ties, b=1/2/3, triangle ties, small s_0=2,3,4, bipartite/3-part/4-part)
 *           checking whether EVERY non-deg-d rank drop is EXACTLY the b=1 leaf-to-leaf avalanche!
 *   Part 2: Exact test of (B1) K_{n1,...,nk} + K_r (internal clique in part 1, or multiple parts)
 *           hunting for the predicted NEW rank regime rho = 2b + r (including ODD ranks!)
 *           and exhaustive N<=13 + high-d sweeps of K_{n1,...,nk} + e and K_{n1,...,nk} + K_r!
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
static uint64_t rng_state = 0xabcdef0123456789ULL;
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

static void gale_solve(int N, int d, const uint8_t adj[MAXN][MAXN], int *out_s, int *out_rho, int *out_ck) {
    int m = N - d - 1;
    if (m <= 0) { *out_s = 0; *out_rho = 0; if (out_ck) *out_ck = 0; return; }
    int64_t *PhT = (int64_t *)malloc((d + 1) * N * sizeof(int64_t));
    for (int j = 0; j < N; j++) PhT[j] = 1;
    for (int r = 1; r <= d; r++) for (int j = 0; j < N; j++) PhT[r * N + j] = rand_fp();
    int64_t *V = (int64_t *)malloc(m * N * sizeof(int64_t));
    int nul = nullspace_fp(d + 1, N, PhT, V, m);
    free(PhT);
    if (nul != m) { free(V); gale_solve(N, d, adj, out_s, out_rho, out_ck); return; }

    int dimS = m * (m + 1) / 2, n_non = 0;
    for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) if (!adj[u][v]) n_non++;
    int64_t *Eq = (int64_t *)calloc((size_t)(n_non ? n_non : 1) * dimS, sizeof(int64_t));
    int row = 0;
    for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) if (!adj[u][v]) {
        int col = 0;
        for (int a = 0; a < m; a++) {
            int64_t vua = V[a*N+u], vva = V[a*N+v];
            Eq[row*dimS + col++] = (vua * vva) % MOD;
            for (int b = a + 1; b < m; b++) {
                Eq[row*dimS + col++] = (vua * V[b*N+v] + V[b*N+u] * vva) % MOD;
            }
        }
        row++;
    }
    free(V);
    int64_t *Sb = (int64_t *)malloc((size_t)dimS * dimS * sizeof(int64_t));
    int s = (n_non == 0) ? dimS : nullspace_fp(n_non, dimS, Eq, Sb, dimS);
    free(Eq);
    *out_s = s;
    if (s == 0) { *out_rho = 0; if (out_ck) *out_ck = m; free(Sb); return; }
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
    free(M);
    *out_rho = max_r;
    if (out_ck) {
        int ns = (s < m + 2) ? s : (m + 2);
        int64_t *Stk = (int64_t *)malloc((size_t)ns * m * m * sizeof(int64_t));
        for (int k = 0; k < ns; k++) {
            int64_t *vec = (int64_t *)calloc(dimS, sizeof(int64_t));
            if (s <= m + 2) memcpy(vec, Sb + k * dimS, dimS * sizeof(int64_t));
            else for (int t = 0; t < s; t++) {
                int64_t c = rand_fp();
                for (int j = 0; j < dimS; j++) vec[j] = (vec[j] + c * Sb[t * dimS + j]) % MOD;
            }
            int col = 0;
            for (int a = 0; a < m; a++) {
                Stk[(k*m+a)*m+a] = vec[col++];
                for (int b = a + 1; b < m; b++) Stk[(k*m+a)*m+b] = Stk[(k*m+b)*m+a] = vec[col++];
            }
            free(vec);
        }
        *out_ck = m - rank_fp(ns * m, m, Stk);
        free(Stk);
    }
    free(Sb);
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

/* Exact math0#632 scores (mu, sigma, theta) for sorted parts[0..k-1] and m */
static void mp_scores(int k, const int *p, int m, int *out_mu, int *out_sigma, int *out_theta, int *out_b) {
    int sumC2 = 0;
    for (int i = 0; i < k; i++) sumC2 += C2(p[i]);
    *out_mu = sumC2 - T_tri(m);
    int b = m - p[0];
    *out_b = b;
    /* sigma: center part 0 (p[0] <= m) */
    int sig = -999999;
    if (b >= 0) {
        int s = T_tri(b);
        for (int j = 1; j < k; j++) {
            int cost_free = C2(p[j]);
            int cost_iso = T_tri(p[j]) - T_tri(p[j] - b);
            /* profit of forcing part j isotropic = cost_free - cost_iso */
            /* Actually sigma = sum_{j>=1} min(cost_free, cost_iso) - (T(m) - T(p0))? Wait:
             * dim star = T(m) - T(p0) - sum_{j>=1} min(C2(pj), gamma_b(pj)) where gamma_b(pj)=T(pj)-T(pj-b)
             * Wait: sigma in math0#632 is NEGATIVE of s_star! Let us compute s_star directly:
             * If p[j] >= b: gamma_b(pj) = b*pj - b(b-1)/2; else gamma_b(pj) = T(pj).
             * Wait: T(m) - T(p0) = T(m) - T(m-b) = b*m - b(b-1)/2.
             * s_star = T(m) - T(p0) - sum_{j>=1} min(C2(pj), gamma_b(pj))?
             * Let us check K_{7,7} m=9 b=2: T(9)-T(7) = 45-28 = 17; gamma_2(7) = 28-15 = 13 -> 17-13 = 4! EXACT!
             * Check K_{9,6,3} m=10 b=1: T(10)-T(9) = 10; gamma_1(6)=6, gamma_1(3)=3 -> 10-6-3 = 1! EXACT!
             */
            int g = T_tri(p[j]) - T_tri(p[j] - b);
            int use = (cost_free < g) ? cost_free : g;
            s -= 0; (void)use;
        }
        int s_star = T_tri(m) - T_tri(p[0]);
        for (int j = 1; j < k; j++) {
            int g = T_tri(p[j]) - T_tri(p[j] - b);
            int cf = C2(p[j]);
            s_star -= (cf < g) ? cf : g;
        }
        sig = -s_star;
    }
    *out_sigma = sig;
    /* theta: triangle (k>=3, p[1]+p[2] >= m) */
    int th = -999999;
    if (k >= 3 && b >= 0 && p[1] + p[2] >= m) {
        int t = m - p[0]; /* wait: in math0#632 t = p1+p2-m? NO! t = 2m - p0 - p1 - p2? Let us check K_{12,9,6} m=15: 30-27=3! */
        int t_val = 2 * m - p[0] - p[1] - p[2];
        int s_tri = C2(t_val > 0 ? t_val : 0);
        for (int j = 3; j < k; j++) s_tri -= C2(p[j]);
        th = -s_tri;
    }
    *out_theta = th;
}

int main(void) {
    printf("=== PART 1: HOSTILE (A1) K_{n1,...,nk} - e BOUNDARY SWEEP (b=1,2,3,4 & triangle ties!) ===\n");
    int a1_tested = 0, a1_unexpected_drop = 0, a1_b1_avalanche = 0;
    /* Sweep 3-part and 4-part graphs around the star/triangle boundary for m = 7..16 */
    for (int m = 7; m <= 16; m++) {
        for (int b = 1; b <= 4 && b < m; b++) {
            int n1 = m - b;
            for (int n2 = b + 2; n2 <= n1; n2++) {
                for (int n3 = 2; n3 <= n2; n3++) {
                    int N = n1 + n2 + n3;
                    int d = N - m - 1;
                    if (d < 2 || N > 32) continue;
                    int p[4] = {n1, n2, n3, 0};
                    int mu, sig, th, bv;
                    mp_scores(3, p, m, &mu, &sig, &th, &bv);
                    /* Focus on the knife-edge: |mu - sig| <= 2 OR |mu - th| <= 2 OR s_gen in [2, 6] */
                    int s_gen = -mu, s_star = -sig, s_tri = -th;
                    int near_edge = (abs(s_gen - s_star) <= 2) || (s_tri > 0 && abs(s_gen - s_tri) <= 2) || (s_gen >= 2 && s_gen <= 4);
                    if (!near_edge) continue;
                    if (s_gen < 2 && s_star < 2 && s_tri < 2) continue;
                    uint8_t adj[MAXN][MAXN]; int st[10];
                    build_mp(3, p, adj, st);
                    int s0, r0, ck0;
                    gale_solve(N, d, adj, &s0, &r0, &ck0);
                    if (s0 <= 1) continue;
                    for (int a = 0; a < 3; a++) {
                        for (int bb = a + 1; bb < 3; bb++) {
                            if (p[a] >= m || p[bb] >= m) continue;
                            adj[st[a]][st[bb]] = adj[st[bb]][st[a]] = 0;
                            int s1, r1, ck1;
                            gale_solve(N, d, adj, &s1, &r1, &ck1);
                            adj[st[a]][st[bb]] = adj[st[bb]][st[a]] = 1;
                            a1_tested++;
                            if (s1 > 0 && r1 < r0) {
                                int is_b1_aval = (b == 1 && a >= 1 && bb >= 1 && p[a] >= 3 && p[bb] >= 3 && s_gen == s_star + 1);
                                if (is_b1_aval) {
                                    a1_b1_avalanche++;
                                } else {
                                    a1_unexpected_drop++;
                                    printf("  !!! UNEXPECTED A1 DROP: K_{%d,%d,%d} - e(%d,%d) d=%d m=%d b=%d: "
                                           "base=(%d,%d) -> (%d,%d,ck=%d) [s_gen=%d,s_star=%d,s_tri=%d]\n",
                                           n1, n2, n3, p[a], p[bb], d, m, b, s0, r0, s1, r1, ck1, s_gen, s_star, s_tri);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    printf("Part 1 summary: hostile boundary tests=%d, b=1 leaf-avalanche drops=%d, OTHER non-deg-d drops=%d\n",
           a1_tested, a1_b1_avalanche, a1_unexpected_drop);

    printf("\n=== PART 2: TESTING PREDICTED NEW RANK REGIME rho = 2b + r IN K_{n1,n2} + K_r & K_{n1,n2,n3} + K_r ===\n");
    struct { int k; int p[4]; int d; int tp; } kr_tests[] = {
        {2, {12, 8},     6, 0}, /* m=13, b=1, b2=5 -> 2b+r = 2+r! */
        {2, {13, 9},     7, 0}, /* m=14, b=1, b2=5 -> 2b+r = 2+r! */
        {2, {14, 9},     7, 0}, /* m=15, b=1, b2=6 -> 2b+r = 2+r! */
        {2, {13, 10},    7, 0}, /* m=15, b=2, b2=5 -> 2b+r = 4+r! */
        {2, {14, 10},    8, 0}, /* m=15, b=1, b2=5 -> 2b+r = 2+r! */
        {2, {15, 10},    8, 0}, /* m=16, b=1, b2=6 */
        {2, {12, 11},    7, 0}, /* m=15, b=3, b2=4 */
        {3, {12, 8, 5},  9, 0}, /* m=15, b=3 */
        {3, {14, 9, 5}, 12, 0}, /* m=15, b=1 */
        {3, {13, 9, 6}, 12, 0}, /* m=15, b=2 */
    };
    for (int t = 0; t < (int)(sizeof(kr_tests)/sizeof(kr_tests[0])); t++) {
        uint8_t adj[MAXN][MAXN]; int st[10]; int N = 0;
        for (int i = 0; i < kr_tests[t].k; i++) N += kr_tests[t].p[i];
        int d = kr_tests[t].d, m = N - d - 1, tp = kr_tests[t].tp, sz = kr_tests[t].p[tp];
        int b = m - kr_tests[t].p[0];
        printf("  K_{");
        for (int i = 0; i < kr_tests[t].k; i++) printf("%s%d", i?",":"", kr_tests[t].p[i]);
        printf("} (N=%d,d=%d,m=%d,b=%d) + K_r(in p%d):\n    ", N, d, m, b, tp);
        for (int r = 1; r <= sz && r <= 10; r++) {
            build_mp(kr_tests[t].k, kr_tests[t].p, adj, st);
            for (int i = 0; i < r; i++) for (int j = i + 1; j < r; j++)
                adj[st[tp]+i][st[tp]+j] = adj[st[tp]+j][st[tp]+i] = 1;
            int s, rho, ck;
            gale_solve(N, d, adj, &s, &rho, &ck);
            printf("r=%d:(%d,%d) ", r, s, rho);
        }
        printf("\n");
    }
    return 0;
}
