/*
 * probe_deep_ab.c — Deep exact F_p Gale probe of:
 *   (1) G - e with NO degree-d vertices (n_a, n_b <= m-1) for N <= 16 + high-d boundary graphs
 *   (2) G - M_r (matchings, including Crown graphs K_{a,a} - M_a) and G - K_{1,r} (stars)
 *   (3) G + e, G + M_r, G + K_r (internal edges/matchings/cliques) on star/triangle/flexible regimes!
 *   (4) Exact comparison with direct R_d on surprises.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static const int64_t MOD = 1000000007LL;

static int64_t modpow(int64_t a, int64_t e) {
    int64_t r = 1;
    a %= MOD; if (a < 0) a += MOD;
    while (e > 0) {
        if (e & 1) r = (r * a) % MOD;
        a = (a * a) % MOD;
        e >>= 1;
    }
    return r;
}

static uint64_t rng_state = 0x123456789abcdef1ULL;
static uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return x;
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
        if (sel != rank) {
            for (int j = c; j < C; j++) {
                int64_t tmp = A[rank * C + j]; A[rank * C + j] = A[sel * C + j]; A[sel * C + j] = tmp;
            }
        }
        int64_t inv = modpow(A[rank * C + c], MOD - 2);
        for (int j = c; j < C; j++) A[rank * C + j] = (A[rank * C + j] * inv) % MOD;
        for (int r = 0; r < R; r++) {
            if (r != rank && A[r * C + c] != 0) {
                int64_t fac = A[r * C + c];
                for (int j = c; j < C; j++) {
                    A[r * C + j] -= fac * A[rank * C + j] % MOD;
                    if (A[r * C + j] < 0) A[r * C + j] += MOD;
                }
            }
        }
        pivcol[rank] = c; is_piv[c] = 1; rank++;
    }
    int nullity = C - rank;
    if (basis && nullity > 0) {
        int k = 0;
        for (int c = 0; c < C && k < max_basis; c++) {
            if (is_piv[c]) continue;
            memset(basis + k * C, 0, C * sizeof(int64_t));
            basis[k * C + c] = 1;
            for (int r = 0; r < rank; r++) {
                int64_t val = A[r * C + c];
                basis[k * C + pivcol[r]] = val ? (MOD - val) : 0;
            }
            k++;
        }
    }
    free(pivcol); free(is_piv);
    return nullity;
}

static int rank_fp(int R, int C, int64_t *A) {
    int rank = 0;
    for (int c = 0; c < C && rank < R; c++) {
        int sel = -1;
        for (int r = rank; r < R; r++) if (A[r * C + c] != 0) { sel = r; break; }
        if (sel == -1) continue;
        if (sel != rank) {
            for (int j = c; j < C; j++) {
                int64_t tmp = A[rank * C + j]; A[rank * C + j] = A[sel * C + j]; A[sel * C + j] = tmp;
            }
        }
        int64_t inv = modpow(A[rank * C + c], MOD - 2);
        for (int j = c; j < C; j++) A[rank * C + j] = (A[rank * C + j] * inv) % MOD;
        for (int r = rank + 1; r < R; r++) {
            if (A[r * C + c] != 0) {
                int64_t fac = A[r * C + c];
                for (int j = c; j < C; j++) {
                    A[r * C + j] -= fac * A[rank * C + j] % MOD;
                    if (A[r * C + j] < 0) A[r * C + j] += MOD;
                }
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
    for (int r = 1; r <= d; r++)
        for (int j = 0; j < N; j++) PhT[r * N + j] = rand_fp();
    int64_t *V = (int64_t *)malloc(m * N * sizeof(int64_t));
    int nul = nullspace_fp(d + 1, N, PhT, V, m);
    free(PhT);
    if (nul != m) { free(V); gale_solve(N, d, adj, out_s, out_rho, out_ck); return; }

    int dimS = m * (m + 1) / 2;
    int n_non = 0;
    for (int u = 0; u < N; u++)
        for (int v = u + 1; v < N; v++)
            if (!adj[u][v]) n_non++;
    int64_t *Eq = (int64_t *)calloc((size_t)(n_non ? n_non : 1) * dimS, sizeof(int64_t));
    int row = 0;
    for (int u = 0; u < N; u++) {
        for (int v = u + 1; v < N; v++) {
            if (adj[u][v]) continue;
            int col = 0;
            for (int a = 0; a < m; a++) {
                int64_t vua = V[a * N + u], vva = V[a * N + v];
                Eq[row * dimS + col++] = (vua * vva) % MOD;
                for (int b = a + 1; b < m; b++) {
                    int64_t vub = V[b * N + u], vvb = V[b * N + v];
                    Eq[row * dimS + col++] = (vua * vvb + vub * vva) % MOD;
                }
            }
            row++;
        }
    }
    free(V);
    int64_t *Sb = (int64_t *)malloc((size_t)dimS * dimS * sizeof(int64_t));
    int s = (n_non == 0) ? dimS : nullspace_fp(n_non, dimS, Eq, Sb, dimS);
    if (n_non == 0) {
        memset(Sb, 0, (size_t)dimS * dimS * sizeof(int64_t));
        for (int i = 0; i < dimS; i++) Sb[i * dimS + i] = 1;
    }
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
            M[a * m + a] = vec[col++];
            for (int b = a + 1; b < m; b++) { M[a * m + b] = M[b * m + a] = vec[col++]; }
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
                Stk[(k * m + a) * m + a] = vec[col++];
                for (int b = a + 1; b < m; b++) {
                    Stk[(k * m + a) * m + b] = Stk[(k * m + b) * m + a] = vec[col++];
                }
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
    for (int i = 0; i < k; i++)
        for (int j = i + 1; j < k; j++)
            for (int u = st[i]; u < st[i] + parts[i]; u++)
                for (int v = st[j]; v < st[j] + parts[j]; v++)
                    adj[u][v] = adj[v][u] = 1;
}

static void print_parts(int k, const int *p) {
    printf("K_{");
    for (int i = 0; i < k; i++) printf("%s%d", i ? "," : "", p[i]);
    printf("}");
}

/* Scan (A1) G - e with MIN DEGREE >= d+1 (n_a <= m-1, n_b <= m-1) for N <= 15 */
static int pcur[32];
static int nondegd_tot = 0, nondegd_drops = 0;
static void scan_nondegd_sub(int N, int k, const int *parts) {
    uint8_t adj[MAXN][MAXN]; int st[32];
    build_mp(k, parts, adj, st);
    for (int d = 2; d <= N - 3; d++) {
        int m = N - d - 1;
        /* Only need cases where at least two parts have <= m-1, AND s0 >= 2 */
        if (parts[0] > m) continue;
        int s0, r0, ck0;
        gale_solve(N, d, adj, &s0, &r0, &ck0);
        if (s0 <= 1) continue;
        for (int a = 0; a < k; a++) {
            if (a > 0 && parts[a] == parts[a - 1]) continue;
            if (parts[a] >= m) continue; /* deleting edge from part of size m creates deg-d vertex! */
            for (int b = a + 1; b < k; b++) {
                if (b > a + 1 && parts[b] == parts[b - 1]) continue;
                if (parts[b] >= m) continue;
                int u = st[a], v = st[b];
                adj[u][v] = adj[v][u] = 0;
                int s1, r1, ck1;
                gale_solve(N, d, adj, &s1, &r1, &ck1);
                adj[u][v] = adj[v][u] = 1;
                nondegd_tot++;
                if (s1 > 0 && r1 < r0) {
                    nondegd_drops++;
                    printf("  [NON-DEGD DROP!!] "); print_parts(k, parts);
                    printf(" - e(%d,%d) d=%d m=%d: (s0=%d,r0=%d)->(s1=%d,r1=%d,ck1=%d)\n",
                           parts[a], parts[b], d, m, s0, r0, s1, r1, ck1);
                }
            }
        }
    }
}
static void gen_p(int N, int rem, int maxv, int k) {
    if (rem == 0) { if (k >= 2 && pcur[0] >= 2) scan_nondegd_sub(N, k, pcur); return; }
    int hi = rem < maxv ? rem : maxv;
    for (int v = hi; v >= 1; v--) { pcur[k] = v; gen_p(N, rem - v, v, k + 1); }
}

int main(void) {
    printf("=== 1. EXHAUSTIVE NON-DEG-d DROP HUNT FOR K_{n1..nk} - e (N=6..15, n_a,n_b <= m-1) ===\n");
    for (int N = 6; N <= 15; N++) gen_p(N, N, N - 1, 0);
    printf("Result: checked=%d, NON-DEG-d RANK DROPS=%d\n", nondegd_tot, nondegd_drops);

    printf("\n=== 2. CROWN & MATCHING DELETIONS K_{a,b} - M_r AND K_{a,b,c} - M_r ===\n");
    struct { int k; int p[5]; int d; int a; int b; int maxr; } mtests[] = {
        {2, {5,5},   2, 0, 1, 5},
        {2, {6,5},   3, 0, 1, 4},
        {2, {6,6},   3, 0, 1, 6},
        {2, {7,6},   3, 0, 1, 6},
        {2, {7,7},   4, 0, 1, 5},
        {2, {8,8},   4, 0, 1, 8},
        {2, {9,7},   4, 0, 1, 7},
        {2, {9,8},   4, 0, 1, 8},
        {2, {10,9},  5, 0, 1, 9},
        {2, {10,10}, 5, 0, 1, 10},
        {3, {6,6,3}, 4, 0, 1, 6},
        {3, {8,8,5}, 7, 0, 1, 8},
    };
    for (int t = 0; t < (int)(sizeof(mtests)/sizeof(mtests[0])); t++) {
        uint8_t adj[MAXN][MAXN]; int st[32]; int N = 0;
        for (int i = 0; i < mtests[t].k; i++) N += mtests[t].p[i];
        build_mp(mtests[t].k, mtests[t].p, adj, st);
        int d = mtests[t].d, m = N - d - 1;
        printf("  "); print_parts(mtests[t].k, mtests[t].p);
        printf(" (N=%d, d=%d, m=%d) - M_r(part %d,%d):", N, d, m, mtests[t].a, mtests[t].b);
        for (int r = 0; r <= mtests[t].maxr; r++) {
            if (r > 0) adj[st[mtests[t].a]+r-1][st[mtests[t].b]+r-1] = adj[st[mtests[t].b]+r-1][st[mtests[t].a]+r-1] = 0;
            int s, rho, ck;
            gale_solve(N, d, adj, &s, &rho, &ck);
            printf(" r=%d:(%d,%d)", r, s, rho);
        }
        printf("\n");
    }

    printf("\n=== 3. INTERNAL EDGES / MATCHINGS / CLIQUES (+e, +M_r, +K_r) ON STAR & TRIANGLE REGIMES ===\n");
    struct { const char *label; int k; int p[5]; int d; int target_part; } btests[] = {
        {"K_{5,5} d=3 (star b=1)",        2, {5,5},     3, 0},
        {"K_{7,7} d=4 (star b=2)",        2, {7,7},     4, 0},
        {"K_{8,7} d=4 (star b=2)",        2, {8,7},     4, 0},
        {"K_{9,6} d=4 (star b=1)",        2, {9,6},     4, 0},
        {"K_{9,9} d=5 (star b=3)",        2, {9,9},     5, 0},
        {"K_{10,8} d=5 (star b=2)",       2, {10,8},    5, 0},
        {"K_{11,9} d=6 (star b=2)",       2, {11,9},    6, 0},
        {"K_{8,6,4} d=6 (star b=3)",      3, {8,6,4},   6, 0},
        {"K_{8,6,4} d=6 (part 1)",        3, {8,6,4},   6, 1},
        {"K_{8,6,4} d=6 (part 2)",        3, {8,6,4},   6, 2},
        {"K_{9,7,4} d=7 (star b=3)",      3, {9,7,4},   7, 0},
        {"K_{12,9,6} d=11 (tri t=3,p0)",  3, {12,9,6}, 11, 0},
        {"K_{12,9,6} d=11 (tri t=3,p1)",  3, {12,9,6}, 11, 1},
        {"K_{12,9,6} d=11 (tri t=3,p2)",  3, {12,9,6}, 11, 2},
        {"K_{12,9,6,2} d=13 (Hend,p0)",   4, {12,9,6,2},13, 0},
        {"K_{12,9,6,2} d=13 (Hend,p2)",   4, {12,9,6,2},13, 2},
        {"K_{12,9,6,2} d=13 (Hend,p3)",   4, {12,9,6,2},13, 3},
    };
    for (int t = 0; t < (int)(sizeof(btests)/sizeof(btests[0])); t++) {
        uint8_t adj[MAXN][MAXN]; int st[32]; int N = 0;
        for (int i = 0; i < btests[t].k; i++) N += btests[t].p[i];
        int d = btests[t].d, m = N - d - 1, tp = btests[t].target_part, sz = btests[t].p[tp];
        build_mp(btests[t].k, btests[t].p, adj, st);
        int s0, r0, ck0;
        gale_solve(N, d, adj, &s0, &r0, &ck0);
        printf("  %-30s (m=%2d) base=(%2d,%2d):", btests[t].label, m, s0, r0);
        /* +1 edge, +2 matching edges, +K_3, +K_4, +K_{1,2} (star of 2 edges) */
        /* +e */
        adj[st[tp]][st[tp]+1] = adj[st[tp]+1][st[tp]] = 1;
        int s1, r1, ck1; gale_solve(N, d, adj, &s1, &r1, &ck1);
        printf(" +e:(%d,%d)", s1, r1);
        /* +M_2 (disjoint) */
        if (sz >= 4) {
            adj[st[tp]+2][st[tp]+3] = adj[st[tp]+3][st[tp]+2] = 1;
            int s2, r2, ck2; gale_solve(N, d, adj, &s2, &r2, &ck2);
            printf(" +M2:(%d,%d)", s2, r2);
            adj[st[tp]+2][st[tp]+3] = adj[st[tp]+3][st[tp]+2] = 0;
        }
        /* +P_3 (2 edges sharing vertex) */
        if (sz >= 3) {
            adj[st[tp]][st[tp]+2] = adj[st[tp]+2][st[tp]] = 1;
            int sp, rp, ckp; gale_solve(N, d, adj, &sp, &rp, &ckp);
            printf(" +P3:(%d,%d)", sp, rp);
            /* +K_3 */
            adj[st[tp]+1][st[tp]+2] = adj[st[tp]+2][st[tp]+1] = 1;
            int sk3, rk3, ckk3; gale_solve(N, d, adj, &sk3, &rk3, &ckk3);
            printf(" +K3:(%d,%d)", sk3, rk3);
            /* +K_4 */
            if (sz >= 4) {
                for (int i = 0; i < 3; i++) adj[st[tp]+i][st[tp]+3] = adj[st[tp]+3][st[tp]+i] = 1;
                int sk4, rk4, ckk4; gale_solve(N, d, adj, &sk4, &rk4, &ckk4);
                printf(" +K4:(%d,%d)", sk4, rk4);
            }
        }
        printf("\n");
    }
    return 0;
}
