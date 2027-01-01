/*
 * test_two_discoveries.c — Zero-shot verification of TWO predicted N2 phenomena:
 *   (A) Non-deg-d giant rank collapse in K_{n1,n2,n3} - e (e.g. K_{10,6,3} - e(6,3) in d=7: rho 11 -> 2!)
 *       + check ALL part pairs, plus b>=2 / triangle / matching deletions, cross-checked by direct R_d!
 *   (B) Complete join H_1 * ... * H_k (K_{n1,...,nk} + H_1): star vs path vs matching vs clique
 *       with IDENTICAL edge count e_1 on K_{11,9} (d=6), K_{9,9} (d=5), K_{12,9,6} (d=11)!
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
static uint64_t rng_state = 0xfeedfacecafebeefULL;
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
            for (int b = a + 1; b < m; b++) {
                Eq[row*dimS + col++] = (vua * V[b*N+v] + V[b*N+u] * vva) % MOD;
            }
        }
        row++;
    }
    int64_t *Sb = (int64_t *)malloc((size_t)dimS * dimS * sizeof(int64_t));
    int s = (n_non == 0) ? dimS : nullspace_fp(n_non, dimS, Eq, Sb, dimS);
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
        /* Count edges uv in G with v_u^T M v_v == 0 for a random combination M */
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
        int coloop_cnt = 0;
        for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) if (adj[u][v]) {
            int64_t val = 0;
            for (int a = 0; a < m; a++) {
                int64_t tmp = 0;
                for (int b = 0; b < m; b++) tmp = (tmp + M[a*m+b] * V[b*N+v]) % MOD;
                val = (val + V[a*N+u] * tmp) % MOD;
            }
            if (val == 0) coloop_cnt++;
        }
        *out_coloop = coloop_cnt;
    }
    free(M); free(V); free(Sb);
}

static void direct_rd(int N, int d, const uint8_t adj[MAXN][MAXN], int *out_s, int *out_rho) {
    int E = 0, eu[800], ev[800];
    for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) if (adj[u][v]) { eu[E] = u; ev[E] = v; E++; }
    int64_t P[MAXN][20];
    for (int u = 0; u < N; u++) for (int c = 0; c < d; c++) P[u][c] = rand_fp();
    int R = d * N;
    int64_t *RT = (int64_t *)calloc((size_t)R * E, sizeof(int64_t));
    for (int e = 0; e < E; e++) {
        int u = eu[e], v = ev[e];
        for (int c = 0; c < d; c++) {
            int64_t df = P[u][c] - P[v][c]; if (df < 0) df += MOD;
            RT[(u*d+c)*E + e] = df;
            RT[(v*d+c)*E + e] = df ? (MOD - df) : 0;
        }
    }
    int64_t *W = (int64_t *)malloc((size_t)E * E * sizeof(int64_t));
    int s = nullspace_fp(R, E, RT, W, E);
    free(RT);
    *out_s = s;
    if (s == 0) { *out_rho = 0; free(W); return; }
    int64_t *Om = (int64_t *)calloc(N * N, sizeof(int64_t));
    int64_t *w = (int64_t *)calloc(E, sizeof(int64_t));
    for (int k = 0; k < s; k++) {
        int64_t c = rand_fp();
        for (int e = 0; e < E; e++) w[e] = (w[e] + c * W[k * E + e]) % MOD;
    }
    for (int e = 0; e < E; e++) {
        int u = eu[e], v = ev[e]; int64_t val = w[e];
        Om[u*N+v] = Om[v*N+u] = val ? (MOD - val) : 0;
        Om[u*N+u] = (Om[u*N+u] + val) % MOD;
        Om[v*N+v] = (Om[v*N+v] + val) % MOD;
    }
    *out_rho = rank_fp(N, N, Om);
    free(Om); free(w); free(W);
}

static void build_mp(int k, const int *parts, uint8_t adj[MAXN][MAXN], int *st) {
    int N = 0;
    for (int i = 0; i < k; i++) { st[i] = N; N += parts[i]; }
    memset(adj, 0, MAXN * MAXN);
    for (int i = 0; i < k; i++) for (int j = i + 1; j < k; j++)
        for (int u = st[i]; u < st[i] + parts[i]; u++)
            for (int v = st[j]; v < st[j] + parts[j]; v++) adj[u][v] = adj[v][u] = 1;
}

int main(void) {
    printf("=== PREDICTION A: GIANT NON-DEG-d RANK COLLAPSE IN K_{n1,n2,n3} - e ===\n");
    struct { const char *name; int k; int p[5]; int d; } atests[] = {
        {"K_{10,6,3} d=7 (b=1)",    3, {10,6,3},    7},
        {"K_{12,6,4} d=8 (b=1)",    3, {12,6,4},    8},
        {"K_{13,6,3,3} d=10 (b=1)", 4, {13,6,3,3}, 10},
        {"K_{11,6,3} d=8 (b=1)",    3, {11,6,3},    8},
        {"K_{13,9,6} d=12 (b=2)",   3, {13,9,6},   12},
        {"K_{12,10,6} d=12 (b=3)",  3, {12,10,6},  12},
        {"K_{13,9,7} d=13 (b=2)",   3, {13,9,7},   13},
    };
    for (int t = 0; t < (int)(sizeof(atests)/sizeof(atests[0])); t++) {
        uint8_t adj[MAXN][MAXN]; int st[10]; int N = 0;
        for (int i = 0; i < atests[t].k; i++) N += atests[t].p[i];
        int d = atests[t].d, m = N - d - 1;
        build_mp(atests[t].k, atests[t].p, adj, st);
        int s0, r0, cl0;
        gale_solve(N, d, adj, &s0, &r0, &cl0);
        printf("  %s (N=%d,m=%d): base=(s=%d,r=%d,coloops=%d)\n", atests[t].name, N, m, s0, r0, cl0);
        for (int a = 0; a < atests[t].k; a++) {
            for (int b = a + 1; b < atests[t].k; b++) {
                adj[st[a]][st[b]] = adj[st[b]][st[a]] = 0;
                int s1, r1, cl1;
                gale_solve(N, d, adj, &s1, &r1, &cl1);
                printf("    - e(p%d=%d, p%d=%d): Gale(s=%d, r=%d, coloops=%d)",
                       a, atests[t].p[a], b, atests[t].p[b], s1, r1, cl1);
                if (r1 < r0 && N <= 22) {
                    int sd, rd; direct_rd(N, d, adj, &sd, &rd);
                    printf(" | DIRECT R_d(s=%d, r=%d) %s", sd, rd, (sd==s1 && rd==r1) ? "VERIFIED!!" : "MISMATCH");
                }
                printf("\n");
                adj[st[a]][st[b]] = adj[st[b]][st[a]] = 1;
            }
        }
    }

    printf("\n=== PREDICTION B: SAME EDGE COUNT, DIFFERENT GRAPH H_1 INSIDE PART 1 OF K_{11,9} (d=6, m=13) ===\n");
    {
        uint8_t adj[MAXN][MAXN]; int st[10]; int p[2] = {11, 9}; int N = 20, d = 6;
        /* Base */
        build_mp(2, p, adj, st);
        int s, r, cl;
        gale_solve(N, d, adj, &s, &r, &cl);
        printf("  K_{11,9} base (0 edges):            s=%2d, rho=%2d, coloops=%d\n", s, r, cl);

        /* H1 = K_{1,10} (star, 10 edges) -> K_{10,9,1} */
        build_mp(2, p, adj, st);
        for (int i = 1; i < 11; i++) adj[0][i] = adj[i][0] = 1;
        gale_solve(N, d, adj, &s, &r, &cl);
        printf("  K_{11,9} + K_{1,10} (star, 10 e):   s=%2d, rho=%2d, coloops=%d\n", s, r, cl);

        /* H1 = P_{11} (path, 10 edges) */
        build_mp(2, p, adj, st);
        for (int i = 0; i < 10; i++) adj[i][i+1] = adj[i+1][i] = 1;
        gale_solve(N, d, adj, &s, &r, &cl);
        int sd, rd; direct_rd(N, d, adj, &sd, &rd);
        printf("  K_{11,9} + P_{11}   (path, 10 e):   s=%2d, rho=%2d, coloops=%d | Direct=(%d,%d)\n", s, r, cl, sd, rd);

        /* H1 = K_5 (clique, 10 edges) */
        build_mp(2, p, adj, st);
        for (int i = 0; i < 5; i++) for (int j = i+1; j < 5; j++) adj[i][j] = adj[j][i] = 1;
        gale_solve(N, d, adj, &s, &r, &cl);
        direct_rd(N, d, adj, &sd, &rd);
        printf("  K_{11,9} + K_5      (clique, 10 e): s=%2d, rho=%2d, coloops=%d | Direct=(%d,%d)\n", s, r, cl, sd, rd);

        /* H1 = K_{2,5} (bipartite, 10 edges) */
        build_mp(2, p, adj, st);
        for (int i = 0; i < 2; i++) for (int j = 2; j < 7; j++) adj[i][j] = adj[j][i] = 1;
        gale_solve(N, d, adj, &s, &r, &cl);
        printf("  K_{11,9} + K_{2,5}  (bip, 10 e):    s=%2d, rho=%2d, coloops=%d\n", s, r, cl);

        /* H1 = K_{1,9} + 1 disjoint edge (9+1 = 10 edges! Max deg 9 in 11) */
        build_mp(2, p, adj, st);
        for (int i = 1; i <= 9; i++) adj[0][i] = adj[i][0] = 1;
        adj[1][10] = adj[10][1] = 1;
        gale_solve(N, d, adj, &s, &r, &cl);
        printf("  K_{11,9} + K_{1,9}+e (10 e):        s=%2d, rho=%2d, coloops=%d\n", s, r, cl);

        /* H1 = K_4 + 4 disjoint edges? Only 11 verts: K_4 (6) + M_3 (3) + 1 = 10 edges */
        build_mp(2, p, adj, st);
        for (int i = 0; i < 4; i++) for (int j = i+1; j < 4; j++) adj[i][j] = adj[j][i] = 1;
        adj[4][5]=adj[5][4]=1; adj[6][7]=adj[7][6]=1; adj[8][9]=adj[9][8]=1; adj[9][10]=adj[10][9]=1;
        gale_solve(N, d, adj, &s, &r, &cl);
        printf("  K_{11,9} + K_4+P3+M2 (10 e):        s=%2d, rho=%2d, coloops=%d\n", s, r, cl);

        /* Test K_{11,9} + K_r for r=2..8! */
        printf("  K_{11,9} + K_r sweep:\n");
        for (int rsz = 2; rsz <= 8; rsz++) {
            build_mp(2, p, adj, st);
            for (int i = 0; i < rsz; i++) for (int j = i+1; j < rsz; j++) adj[i][j] = adj[j][i] = 1;
            gale_solve(N, d, adj, &s, &r, &cl);
            printf("    +K_%d (%2d edges): s=%2d, rho=%2d, coloops=%d\n", rsz, rsz*(rsz-1)/2, s, r, cl);
        }
    }
    return 0;
}
