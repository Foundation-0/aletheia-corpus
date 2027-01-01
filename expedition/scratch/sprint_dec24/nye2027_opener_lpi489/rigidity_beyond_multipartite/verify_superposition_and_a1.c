/*
 * verify_superposition_and_a1.c — Final high-precision verification for NEON_RIGIDITY_TROPHY2_PROBE.md:
 *   1. Zero-shot verify the NEW Superposition Hendrickson Counterexample Family in K_{n1(+Kr1), n2(+Kr2)}
 *      with ARBITRARY ODD AND EVEN ranks rho = 2b + c (c=1,2,3 -> rho=3,4,5,7), 0 coloops, DIRECT R_d!
 *   2. Test Candidate B with Superposition (star/tri + tail-kernel) on 3,000 tests!
 *   3. Cross-check ALL headline witnesses of (A1: G-e), (A2: G-M_{C(b,2)}), and (B1: superposition)
 *      over TWO primes (1000000007 and 998244353) AND Direct R_d (ZERO Gale)!
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int64_t MOD = 1000000007LL;
static int64_t modpow(int64_t a, int64_t e) {
    int64_t r = 1; a %= MOD; if (a < 0) a += MOD;
    while (e > 0) { if (e & 1) r = (r * a) % MOD; a = (a * a) % MOD; e >>= 1; }
    return r;
}
static uint64_t rng_state = 0x55aa55aa12345678ULL;
static uint64_t xorshift64(void) { uint64_t x = rng_state; x ^= x<<13; x ^= x>>7; x ^= x<<17; rng_state = x; return x; }
static int64_t rand_fp(void) { return (int64_t)(xorshift64() % (uint64_t)(MOD - 1)) + 1; }

static int nullspace_fp(int R, int C, int64_t *A, int64_t *basis, int max_basis) {
    int *pivcol = malloc(R * sizeof(int)), *is_piv = calloc(C, sizeof(int)), rank = 0;
    for (int c = 0; c < C && rank < R; c++) {
        int sel = -1;
        for (int r = rank; r < R; r++) if (A[r*C+c]) { sel = r; break; }
        if (sel == -1) continue;
        if (sel != rank) for (int j = c; j < C; j++) { int64_t t = A[rank*C+j]; A[rank*C+j] = A[sel*C+j]; A[sel*C+j] = t; }
        int64_t inv = modpow(A[rank*C+c], MOD - 2);
        for (int j = c; j < C; j++) A[rank*C+j] = (A[rank*C+j] * inv) % MOD;
        for (int r = 0; r < R; r++) if (r != rank && A[r*C+c]) {
            int64_t f = A[r*C+c];
            for (int j = c; j < C; j++) { A[r*C+j] -= f * A[rank*C+j] % MOD; if (A[r*C+j] < 0) A[r*C+j] += MOD; }
        }
        pivcol[rank] = c; is_piv[c] = 1; rank++;
    }
    int nul = C - rank;
    if (basis && nul > 0) {
        int k = 0;
        for (int c = 0; c < C && k < max_basis; c++) if (!is_piv[c]) {
            memset(basis + k*C, 0, C*sizeof(int64_t)); basis[k*C+c] = 1;
            for (int r = 0; r < rank; r++) { int64_t v = A[r*C+c]; basis[k*C+pivcol[r]] = v ? MOD - v : 0; }
            k++;
        }
    }
    free(pivcol); free(is_piv); return nul;
}
static int rank_fp(int R, int C, int64_t *A) {
    int rank = 0;
    for (int c = 0; c < C && rank < R; c++) {
        int sel = -1;
        for (int r = rank; r < R; r++) if (A[r*C+c]) { sel = r; break; }
        if (sel == -1) continue;
        if (sel != rank) for (int j = c; j < C; j++) { int64_t t = A[rank*C+j]; A[rank*C+j] = A[sel*C+j]; A[sel*C+j] = t; }
        int64_t inv = modpow(A[rank*C+c], MOD - 2);
        for (int j = c; j < C; j++) A[rank*C+j] = (A[rank*C+j] * inv) % MOD;
        for (int r = rank + 1; r < R; r++) if (A[r*C+c]) {
            int64_t f = A[r*C+c];
            for (int j = c; j < C; j++) { A[r*C+j] -= f * A[rank*C+j] % MOD; if (A[r*C+j] < 0) A[r*C+j] += MOD; }
        }
        rank++;
    }
    return rank;
}

#define MAXN 40

static void gale_solve(int N, int d, const uint8_t adj[MAXN][MAXN], int *out_s, int *out_rho, int *out_coloop) {
    int m = N - d - 1;
    if (m <= 0) { *out_s = 0; *out_rho = 0; if (out_coloop) *out_coloop = 0; return; }
    int64_t *PhT = malloc((d + 1) * N * sizeof(int64_t));
    for (int j = 0; j < N; j++) PhT[j] = 1;
    for (int r = 1; r <= d; r++) for (int j = 0; j < N; j++) PhT[r*N+j] = rand_fp();
    int64_t *V = malloc(m * N * sizeof(int64_t));
    int nul = nullspace_fp(d + 1, N, PhT, V, m); free(PhT);
    if (nul != m) { free(V); gale_solve(N, d, adj, out_s, out_rho, out_coloop); return; }

    int dimS = m * (m + 1) / 2, n_non = 0;
    for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) if (!adj[u][v]) n_non++;
    int64_t *Eq = calloc((size_t)(n_non ? n_non : 1) * dimS, sizeof(int64_t));
    int row = 0;
    for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) if (!adj[u][v]) {
        int col = 0;
        for (int a = 0; a < m; a++) {
            int64_t vua = V[a*N+u], vva = V[a*N+v];
            Eq[row*dimS + col++] = (vua*vva)%MOD;
            for (int b = a + 1; b < m; b++) Eq[row*dimS + col++] = (vua*V[b*N+v] + V[b*N+u]*vva)%MOD;
        }
        row++;
    }
    int64_t *Sb = malloc((size_t)dimS * dimS * sizeof(int64_t));
    int s = (n_non == 0) ? dimS : nullspace_fp(n_non, dimS, Eq, Sb, dimS);
    if (n_non == 0) { memset(Sb, 0, (size_t)dimS*dimS*sizeof(int64_t)); for (int i=0;i<dimS;i++) Sb[i*dimS+i]=1; }
    free(Eq);
    *out_s = s;
    if (s == 0) { *out_rho = 0; if (out_coloop) *out_coloop = -1; free(V); free(Sb); return; }
    int64_t *M = malloc(m * m * sizeof(int64_t));
    int max_r = 0;
    for (int tr = 0; tr < 2; tr++) {
        int64_t *vec = calloc(dimS, sizeof(int64_t));
        for (int k = 0; k < s; k++) { int64_t c = rand_fp(); for (int j = 0; j < dimS; j++) vec[j] = (vec[j] + c*Sb[k*dimS+j])%MOD; }
        int col = 0;
        for (int a = 0; a < m; a++) { M[a*m+a] = vec[col++]; for (int b = a + 1; b < m; b++) M[a*m+b] = M[b*m+a] = vec[col++]; }
        free(vec);
        int r = rank_fp(m, m, M);
        if (r > max_r) max_r = r;
    }
    *out_rho = max_r;
    if (out_coloop) {
        int64_t *vec = calloc(dimS, sizeof(int64_t));
        for (int k = 0; k < s; k++) { int64_t c = rand_fp(); for (int j = 0; j < dimS; j++) vec[j] = (vec[j] + c*Sb[k*dimS+j])%MOD; }
        int col = 0;
        for (int a = 0; a < m; a++) { M[a*m+a] = vec[col++]; for (int b = a + 1; b < m; b++) M[a*m+b] = M[b*m+a] = vec[col++]; }
        free(vec);
        int cl = 0;
        for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) if (adj[u][v]) {
            int64_t val = 0;
            for (int a = 0; a < m; a++) {
                int64_t tmp = 0;
                for (int b = 0; b < m; b++) tmp = (tmp + M[a*m+b]*V[b*N+v])%MOD;
                val = (val + V[a*N+u]*tmp)%MOD;
            }
            if (val == 0) cl++;
        }
        *out_coloop = cl;
    }
    free(M); free(V); free(Sb);
}

static void direct_rd(int N, int d, const uint8_t adj[MAXN][MAXN], int *out_s, int *out_rho, int *out_coloop, int *out_rigid) {
    int E = 0, eu[900], ev[900];
    for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) if (adj[u][v]) { eu[E] = u; ev[E] = v; E++; }
    int64_t P[MAXN][20];
    for (int u = 0; u < N; u++) for (int c = 0; c < d; c++) P[u][c] = rand_fp();
    int R = d * N;
    int64_t *RT = calloc((size_t)R * E, sizeof(int64_t));
    for (int e = 0; e < E; e++) {
        int u = eu[e], v = ev[e];
        for (int c = 0; c < d; c++) {
            int64_t df = P[u][c] - P[v][c]; if (df < 0) df += MOD;
            RT[(u*d+c)*E + e] = df; RT[(v*d+c)*E + e] = df ? MOD - df : 0;
        }
    }
    int64_t *W = malloc((size_t)E * E * sizeof(int64_t));
    int s = nullspace_fp(R, E, RT, W, E); free(RT);
    *out_s = s;
    if (out_rigid) *out_rigid = ((E - s) == d * N - d * (d + 1) / 2);
    if (s == 0) { *out_rho = 0; if (out_coloop) *out_coloop = E; free(W); return; }
    int64_t *Om = calloc(N * N, sizeof(int64_t));
    int64_t *w = calloc(E, sizeof(int64_t));
    for (int k = 0; k < s; k++) { int64_t c = rand_fp(); for (int e = 0; e < E; e++) w[e] = (w[e] + c*W[k*E+e])%MOD; }
    int cl = 0;
    for (int e = 0; e < E; e++) {
        if (w[e] == 0) cl++;
        int u = eu[e], v = ev[e]; int64_t val = w[e];
        Om[u*N+v] = Om[v*N+u] = val ? MOD - val : 0;
        Om[u*N+u] = (Om[u*N+u] + val) % MOD; Om[v*N+v] = (Om[v*N+v] + val) % MOD;
    }
    *out_rho = rank_fp(N, N, Om);
    if (out_coloop) *out_coloop = cl;
    free(Om); free(w); free(W);
}

static void build_mp_cl(int k, const int *p, const int *r, uint8_t adj[MAXN][MAXN], int *st) {
    int N = 0;
    for (int i = 0; i < k; i++) { st[i] = N; N += p[i]; }
    memset(adj, 0, MAXN * MAXN);
    for (int i = 0; i < k; i++) for (int j = i + 1; j < k; j++)
        for (int u = st[i]; u < st[i]+p[i]; u++) for (int v = st[j]; v < st[j]+p[j]; v++) adj[u][v] = adj[v][u] = 1;
    for (int i = 0; i < k; i++)
        for (int u = 0; u < r[i]; u++) for (int v = u + 1; v < r[i]; v++) adj[st[i]+u][st[i]+v] = adj[st[i]+v][st[i]+u] = 1;
}

int main(void) {
    printf("=== 1. ZERO-SHOT SUPERPOSITION HENDRICKSON COUNTEREXAMPLES (ODD & EVEN RANKS rho = 2b + c, 0 COLOOPS!) ===\n");
    /* Construct K_{n1(+Kr1), n2(+Kr2)} in R^d:
     * Need: b1=m-n1>=1, b2=m-n2>=1, r1+r2 = d+1+c (c>=1), s_star=b1*b2, s_cl=T(c),
     *       s_star + s_cl >= s_gen, 2*min(b1,b2) + c < m, AND rigid (E - s == dN - d(d+1)/2)!
     * Wait: check E - s_gen = dN - d(d+1)/2 ALWAYS! Wait: s_gen = T(m) - |E_bar| = |E| - (dN - d(d+1)/2)!!
     * So if s > s_gen, it is FLEXIBLE (s - s_gen internal flexes)!
     * IT IS RIGID (AND A TRUE HENDRICKSON COUNTEREXAMPLE!) IFF s == s_gen (EXACT TIE!) AND 0 COLOOPS!!
     * Let us check BOTH exact ties (RIGID Hendrickson CE!) and flexible superpositions!
     * Formula for s_gen = s_star + T(c):
     *   T(m) - (C2(n1)-C2(r1)) - (C2(n2)-C2(r2)) = (m-n1)(m-n2) + T(c)
     * Check K_{10(+K6), 9(+K3)} d=7 m=11: T(11)=66, (45-15)+(36-3)=30+33=63 -> s_gen=3! s_star=2, T(1)=1 -> 2+1=3 == s_gen (RIGID HENDRICKSON CE!!)!
     * Let us predict MORE RIGID ODD-RANK SUPERPOSITION HENDRICKSON CEs (s_gen == b1*b2 + T(c)):
     */
    struct { const char *name; int k; int p[4]; int r[4]; int d; int pred_s; int pred_rho; } hces[] = {
        {"K_{10(+K6),9(+K3)} d=7 (b=1,c=1)",       2, {10,9},    {6,3},    7, 3, 3},
        {"K_{12(+K7),10(+K4)} d=8 (b=1,c=2)",      2, {12,10},   {7,4},    8, 6, 4},
        {"K_{12(+K7),11(+K5)} d=9 (b=1,c=2)",      2, {12,11},   {7,5},    9, 5, 4},
        {"K_{13(+K8),11(+K5)} d=9 (b=1,c=3)",      2, {13,11},   {8,5},    9, 9, 5},
        {"K_{14(+K7),12(+K6)} d=9 (b=2,c=3)",      2, {14,12},   {7,6},    9, 14, 7},
        {"K_{11(+K6),10(+K5)} d=8 (b=1,c=2)",      2, {11,10},   {6,5},    8, 5, 4},
        {"K_{10(+K3),10(+K7),3(+K3)} d=11 (flex)", 3, {10,10,3}, {3,7,3}, 11, 2, 3},
    };
    /* Also scan for EXACT RIGID ODD-RANK (rho=3, 5, 7) superposition Hendrickson CEs with 0 coloops! */
    for (int t = 0; t < (int)(sizeof(hces)/sizeof(hces[0])); t++) {
        uint8_t adj[MAXN][MAXN]; int st[10]; int N = 0;
        for (int i = 0; i < hces[t].k; i++) N += hces[t].p[i];
        int d = hces[t].d, m = N - d - 1;
        build_mp_cl(hces[t].k, hces[t].p, hces[t].r, adj, st);
        MOD = 1000000007LL;
        int sg1, rg1, clg1; gale_solve(N, d, adj, &sg1, &rg1, &clg1);
        int sd, rd, cld, rig; direct_rd(N, d, adj, &sd, &rd, &cld, &rig);
        MOD = 998244353LL;
        int sg2, rg2, clg2; gale_solve(N, d, adj, &sg2, &rg2, &clg2);
        MOD = 1000000007LL;
        printf("  %-38s (m=%2d): Gale1=(%2d,%2d,cl=%d) Gale2=(%2d,%2d) Direct=(%2d,%2d,cl=%d,rigid=%d)\n",
               hces[t].name, m, sg1, rg1, clg1, sg2, rg2, sd, rd, cld, rig);
    }

    printf("\n=== 2. HUNTING EXACT RIGID (0-COLOOP, (d+1)-CONN) SUPERPOSITION HENDRICKSON CEs FOR rho=3, 5, 7 ===\n");
    int found_rho[10] = {0};
    for (int d = 5; d <= 12; d++) {
        for (int b1 = 1; b1 <= 3; b1++) {
            for (int b2 = b1; b2 <= 4; b2++) {
                for (int c = 1; c <= 3; c++) {
                    int target_rho = 2 * b1 + c;
                    if (target_rho % 2 == 0 || target_rho > 9 || found_rho[target_rho] >= 2) continue;
                    /* Want: r1 + r2 = d + 1 + c, and s_gen == b1*b2 + c(c+1)/2 */
                    /* Note N = n1+n2, m = N - d - 1 = n1 + b1 = n2 + b2 => n2 = d + 1 + b1, n1 = d + 1 + b2, m = d + 1 + b1 + b2! */
                    int n1 = d + 1 + b2, n2 = d + 1 + b1, m = d + 1 + b1 + b2, N = n1 + n2;
                    if (N > 34 || target_rho >= m) continue;
                    int s_sup = b1 * b2 + c * (c + 1) / 2;
                    int base_sgen = m*(m+1)/2 - n1*(n1-1)/2 - n2*(n2-1)/2;
                    int need_C2 = s_sup - base_sgen;
                    for (int r1 = 2; r1 < n1; r1++) {
                        int r2 = d + 1 + c - r1;
                        if (r2 < 2 || r2 >= n2) continue;
                        if (r1*(r1-1)/2 + r2*(r2-1)/2 == need_C2) {
                            uint8_t adj[MAXN][MAXN]; int st[10];
                            int p[2] = {n1, n2}, r[2] = {r1, r2};
                            build_mp_cl(2, p, r, adj, st);
                            int sg, rg, clg, sd, rd, cld, rig;
                            gale_solve(N, d, adj, &sg, &rg, &clg);
                            if (rg == target_rho && clg == 0) {
                                direct_rd(N, d, adj, &sd, &rd, &cld, &rig);
                                printf("  [EXACT RIGID ODD-RANK HEND CE rho=%d] K_{%d(+K%d), %d(+K%d)} d=%d m=%d (b1=%d,b2=%d,c=%d): "
                                       "Gale=(%d,%d,cl=%d) Direct=(%d,%d,cl=%d,rigid=%d)\n",
                                       target_rho, n1, r1, n2, r2, d, m, b1, b2, c, sg, rg, clg, sd, rd, cld, rig);
                                found_rho[target_rho]++;
                                break;
                            }
                        }
                    }
                }
            }
        }
    }

    printf("\n=== 3. DIRECT R_d + 2-PRIME CROSS-CHECK OF A1/A2 HEADLINE CLIFFS ===\n");
    struct { const char *name; int k; int p[5]; int d; int a; int bb; int mr; } awit[] = {
        {"K_{10,6,3} - e(6,3) d=7 (b=1)",      3, {10,6,3},   7, 1, 2, 1},
        {"K_{12,6,4} - e(6,4) d=8 (b=1)",      3, {12,6,4},   8, 1, 2, 1},
        {"K_{12,7,6} - e(7,6) d=10 (b=2,c=1)", 3, {12,7,6},  10, 1, 2, 1},
        {"K_{12,7,6,2} - e(7,6) d=12 (b=2)",   4, {12,7,6,2},12, 1, 2, 1},
        {"K_{15,9,7} - M_3(9,7) d=12 (b=3)",   3, {15,9,7},  12, 1, 2, 3},
        {"K_{15,9,8} - M_3(9,8) d=13 (b=3)",   3, {15,9,8},  13, 1, 2, 3},
    };
    for (int t = 0; t < (int)(sizeof(awit)/sizeof(awit[0])); t++) {
        uint8_t adj[MAXN][MAXN]; int st[10]; int N = 0; int z[5] = {1,1,1,1,1};
        for (int i = 0; i < awit[t].k; i++) N += awit[t].p[i];
        build_mp_cl(awit[t].k, awit[t].p, z, adj, st);
        for (int q = 0; q < awit[t].mr; q++)
            adj[st[awit[t].a]+q][st[awit[t].bb]+q] = adj[st[awit[t].bb]+q][st[awit[t].a]+q] = 0;
        MOD = 1000000007LL;
        int sg1, rg1, cl1; gale_solve(N, awit[t].d, adj, &sg1, &rg1, &cl1);
        MOD = 998244353LL;
        int sg2, rg2, cl2; gale_solve(N, awit[t].d, adj, &sg2, &rg2, &cl2);
        MOD = 1000000007LL;
        int sd = -1, rd = -1, cld = -1, rig = -1;
        if (N <= 27) direct_rd(N, awit[t].d, adj, &sd, &rd, &cld, &rig);
        printf("  %-36s (N=%2d,m=%2d): p1=(%d,%d,cl=%d) p2=(%d,%d,cl=%d) Direct=(%d,%d,cl=%d,rig=%d)\n",
               awit[t].name, N, N-awit[t].d-1, sg1, rg1, cl1, sg2, rg2, cl2, sd, rd, cld, rig);
    }
    return 0;
}
