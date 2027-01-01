/*
 * probe_beyond_mp.c — Fast exact F_p Gale stress-rank explorer for generalizations
 * of Complete Multipartite Global Rigidity (math0#632):
 *   (A1) K_{n1,...,nk} - e (all partitions N<=13, all d, all part pairs a<=b)
 *   (A2) K_{n1,...,nk} - M_r (matchings) and - K_{1,r} (stars)
 *   (B1) K_{n1,...,nk} + e and + K_r (internal cliques inside one or more parts)
 * Cross-checks selected anomalies with direct bar-joint rigidity matrix R_d & Omega.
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

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return x;
}
static int64_t rand_fp(void) { return (int64_t)(xorshift64() % (uint64_t)(MOD - 1)) + 1; }

/* Compute basis of ker(A) for R x C matrix A over F_p. Returns nullity.
 * basis[k][0..C-1] filled for k=0..nullity-1. */
static int nullspace_fp(int R, int C, int64_t *A, int64_t *basis, int max_basis) {
    int *pivcol = (int *)malloc(R * sizeof(int));
    int *is_piv = (int *)calloc(C, sizeof(int));
    int rank = 0;
    for (int c = 0; c < C && rank < R; c++) {
        int sel = -1;
        for (int r = rank; r < R; r++) {
            if (A[r * C + c] != 0) { sel = r; break; }
        }
        if (sel == -1) continue;
        if (sel != rank) {
            for (int j = c; j < C; j++) {
                int64_t tmp = A[rank * C + j];
                A[rank * C + j] = A[sel * C + j];
                A[sel * C + j] = tmp;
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
        pivcol[rank] = c;
        is_piv[c] = 1;
        rank++;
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
        for (int r = rank; r < R; r++) {
            if (A[r * C + c] != 0) { sel = r; break; }
        }
        if (sel == -1) continue;
        if (sel != rank) {
            for (int j = c; j < C; j++) {
                int64_t tmp = A[rank * C + j];
                A[rank * C + j] = A[sel * C + j];
                A[sel * C + j] = tmp;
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

/* True-placement Gale stress solver for arbitrary graph G on N vertices in R^d.
 * adj[u][v] = 1 iff edge uv is PRESENT (u != v).
 * Outputs: *out_s = dim stress space, *out_rho = max rank of M, *out_ck = dim common ker M.
 * Note: uses generic P in F_p^{N x d}, V = ker(P_hat^T) in F_p^{N x m} where m = N-d-1.
 */
static void gale_solve_graph(int N, int d, const uint8_t adj[32][32],
                             int *out_s, int *out_rho, int *out_ck) {
    int m = N - d - 1;
    if (m <= 0) { *out_s = 0; *out_rho = 0; *out_ck = 0; return; }
    /* Build P_hat^T of size (d+1) x N */
    int64_t *PhT = (int64_t *)malloc((d + 1) * N * sizeof(int64_t));
    for (int j = 0; j < N; j++) PhT[0 * N + j] = 1;
    for (int r = 1; r <= d; r++)
        for (int j = 0; j < N; j++) PhT[r * N + j] = rand_fp();
    int64_t *Vbasis = (int64_t *)malloc(m * N * sizeof(int64_t));
    int nul = nullspace_fp(d + 1, N, PhT, Vbasis, m);
    free(PhT);
    if (nul != m) { free(Vbasis); gale_solve_graph(N, d, adj, out_s, out_rho, out_ck); return; }
    /* V[u][a] = Vbasis[a * N + u] */
    int dimS = m * (m + 1) / 2;
    /* Count non-edges */
    int n_non = 0;
    for (int u = 0; u < N; u++)
        for (int v = u + 1; v < N; v++)
            if (!adj[u][v]) n_non++;
    int64_t *Eq = (int64_t *)calloc((size_t)(n_non > 0 ? n_non : 1) * dimS, sizeof(int64_t));
    int row = 0;
    for (int u = 0; u < N; u++) {
        for (int v = u + 1; v < N; v++) {
            if (adj[u][v]) continue;
            int col = 0;
            for (int a = 0; a < m; a++) {
                int64_t vua = Vbasis[a * N + u], vva = Vbasis[a * N + v];
                Eq[row * dimS + col++] = (vua * vva) % MOD;
                for (int b = a + 1; b < m; b++) {
                    int64_t vub = Vbasis[b * N + u], vvb = Vbasis[b * N + v];
                    int64_t coeff = (vua * vvb + vub * vva) % MOD;
                    Eq[row * dimS + col++] = coeff;
                }
            }
            row++;
        }
    }
    free(Vbasis);
    int64_t *Sbasis = (int64_t *)malloc(dimS * dimS * sizeof(int64_t));
    int s = (n_non == 0) ? dimS : nullspace_fp(n_non, dimS, Eq, Sbasis, dimS);
    if (n_non == 0) {
        memset(Sbasis, 0, dimS * dimS * sizeof(int64_t));
        for (int i = 0; i < dimS; i++) Sbasis[i * dimS + i] = 1;
    }
    free(Eq);
    *out_s = s;
    if (s == 0) {
        *out_rho = 0; *out_ck = m;
        free(Sbasis); return;
    }
    /* Compute max rank over 2 random linear combinations of Sbasis */
    int64_t *M = (int64_t *)malloc(m * m * sizeof(int64_t));
    int max_r = 0;
    for (int tr = 0; tr < 2; tr++) {
        int64_t *vec = (int64_t *)calloc(dimS, sizeof(int64_t));
        for (int k = 0; k < s; k++) {
            int64_t c = rand_fp();
            for (int j = 0; j < dimS; j++)
                vec[j] = (vec[j] + c * Sbasis[k * dimS + j]) % MOD;
        }
        int col = 0;
        for (int a = 0; a < m; a++) {
            M[a * m + a] = vec[col++];
            for (int b = a + 1; b < m; b++) {
                M[a * m + b] = vec[col];
                M[b * m + a] = vec[col];
                col++;
            }
        }
        free(vec);
        int r = rank_fp(m, m, M);
        if (r > max_r) max_r = r;
    }
    free(M);
    *out_rho = max_r;
    if (out_ck) {
        /* Common kernel: stack up to min(s, m+2) random combinations */
        int nstack = (s < m + 2) ? s : (m + 2);
        int64_t *Stk = (int64_t *)malloc(nstack * m * m * sizeof(int64_t));
        for (int k = 0; k < nstack; k++) {
            int64_t *vec = (int64_t *)calloc(dimS, sizeof(int64_t));
            if (s <= m + 2) {
                memcpy(vec, Sbasis + k * dimS, dimS * sizeof(int64_t));
            } else {
                for (int t = 0; t < s; t++) {
                    int64_t c = rand_fp();
                    for (int j = 0; j < dimS; j++)
                        vec[j] = (vec[j] + c * Sbasis[t * dimS + j]) % MOD;
                }
            }
            int col = 0;
            for (int a = 0; a < m; a++) {
                Stk[(k * m + a) * m + a] = vec[col++];
                for (int b = a + 1; b < m; b++) {
                    Stk[(k * m + a) * m + b] = vec[col];
                    Stk[(k * m + b) * m + a] = vec[col];
                    col++;
                }
            }
            free(vec);
        }
        int rk = rank_fp(nstack * m, m, Stk);
        free(Stk);
        *out_ck = m - rk;
    }
    free(Sbasis);
}

/* Direct R_d verification (ZERO Gale!) for spot-checking surprises */
static void direct_rd_check(int N, int d, const uint8_t adj[32][32],
                            int *out_s, int *out_rho) {
    int E = 0;
    int eu[512], ev[512];
    for (int u = 0; u < N; u++)
        for (int v = u + 1; v < N; v++)
            if (adj[u][v]) { eu[E] = u; ev[E] = v; E++; }
    int64_t P[32][16];
    for (int u = 0; u < N; u++)
        for (int c = 0; c < d; c++) P[u][c] = rand_fp();
    int R = d * N;
    int64_t *RT = (int64_t *)calloc((size_t)R * (E > 0 ? E : 1), sizeof(int64_t));
    for (int e = 0; e < E; e++) {
        int u = eu[e], v = ev[e];
        for (int c = 0; c < d; c++) {
            int64_t diff = P[u][c] - P[v][c];
            if (diff < 0) diff += MOD;
            RT[(u * d + c) * E + e] = diff;
            RT[(v * d + c) * E + e] = diff ? (MOD - diff) : 0;
        }
    }
    int64_t *W = (int64_t *)malloc((size_t)E * (E > 0 ? E : 1) * sizeof(int64_t));
    int s = (E == 0) ? 0 : nullspace_fp(R, E, RT, W, E);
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
        int u = eu[e], v = ev[e];
        int64_t val = w[e];
        Om[u * N + v] = val ? (MOD - val) : 0;
        Om[v * N + u] = val ? (MOD - val) : 0;
        Om[u * N + u] = (Om[u * N + u] + val) % MOD;
        Om[v * N + v] = (Om[v * N + v] + val) % MOD;
    }
    *out_rho = rank_fp(N, N, Om);
    free(Om); free(w); free(W);
}

static void build_mp(int k, const int *parts, uint8_t adj[32][32], int *start_idx) {
    int N = 0;
    for (int i = 0; i < k; i++) { start_idx[i] = N; N += parts[i]; }
    memset(adj, 0, 32 * 32);
    for (int i = 0; i < k; i++)
        for (int j = i + 1; j < k; j++)
            for (int u = start_idx[i]; u < start_idx[i] + parts[i]; u++)
                for (int v = start_idx[j]; v < start_idx[j] + parts[j]; v++)
                    adj[u][v] = adj[v][u] = 1;
}

static void print_parts(int k, const int *parts) {
    printf("K_{");
    for (int i = 0; i < k; i++) printf("%s%d", i ? "," : "", parts[i]);
    printf("}");
}

/* Enumerate partitions of N into k >= 2 parts (non-increasing) */
static int parts_cur[32];
static int a1_total = 0, a1_drop_pos = 0, a1_drop_from_full = 0, a1_drop_rigid = 0;
static int b1_total = 0, b1_gain_nonfull = 0, b1_kr_total = 0, b1_kr_deficient = 0;

static void explore_partition(int N, int k, const int *parts) {
    uint8_t adj[32][32];
    int st[32];
    build_mp(k, parts, adj, st);
    for (int d = 1; d <= N - 2; d++) {
        int m = N - d - 1;
        int s0, r0, ck0;
        gale_solve_graph(N, d, adj, &s0, &r0, &ck0);

        /* (A1) Test G - e for each distinct unordered pair of part sizes (a < b) */
        for (int a = 0; a < k; a++) {
            if (a > 0 && parts[a] == parts[a - 1]) continue;
            for (int b = a + 1; b < k; b++) {
                if (b > a + 1 && parts[b] == parts[b - 1]) continue;
                int u = st[a], v = st[b];
                adj[u][v] = adj[v][u] = 0;
                int s1, r1, ck1;
                gale_solve_graph(N, d, adj, &s1, &r1, &ck1);
                adj[u][v] = adj[v][u] = 1;
                a1_total++;
                if (s1 > 0 && r1 < r0) {
                    a1_drop_pos++;
                    if (r0 == m) a1_drop_from_full++;
                    /* Check if G-e is rigid: |E|-s1 == d*N - d(d+1)/2 */
                    int E0 = N * (N - 1) / 2;
                    for (int i = 0; i < k; i++) E0 -= parts[i] * (parts[i] - 1) / 2;
                    int rigid1 = ((E0 - 1 - s1) == d * N - d * (d + 1) / 2);
                    if (rigid1) a1_drop_rigid++;
                    if (a1_drop_pos <= 45) {
                        printf("  [A1 DROP] "); print_parts(k, parts);
                        printf(" - e(%d,%d) d=%d m=%d: (s0=%d,r0=%d)->(s1=%d,r1=%d,ck1=%d) rigid1=%d\n",
                               parts[a], parts[b], d, m, s0, r0, s1, r1, ck1, rigid1);
                    }
                }
            }
        }

        /* (B1) Test G + e inside part a (parts[a] >= 2) and G + K_r (r=2..parts[a]-1) */
        for (int a = 0; a < k; a++) {
            if (parts[a] < 2) continue;
            if (a > 0 && parts[a] == parts[a - 1]) continue;
            /* G + e */
            int u = st[a], v = st[a] + 1;
            adj[u][v] = adj[v][u] = 1;
            int s1, r1, ck1;
            gale_solve_graph(N, d, adj, &s1, &r1, &ck1);
            adj[u][v] = adj[v][u] = 0;
            b1_total++;
            /* Check interesting case: G was NOT globally rigid (r0 < m), s1 > 0, and r1 is STRICTLY between r0 and m or unexpected! */
            if (s1 > 0 && r1 < m && r1 != r0) {
                b1_gain_nonfull++;
                if (b1_gain_nonfull <= 30) {
                    printf("  [B1 +e JUMP] "); print_parts(k, parts);
                    printf(" + e(in %d) d=%d m=%d: (s0=%d,r0=%d)->(s1=%d,r1=%d,ck1=%d)\n",
                           parts[a], d, m, s0, r0, s1, r1, ck1);
                }
            }
            /* G + K_r for r = 3 .. parts[a]-1 */
            for (int r = 3; r < parts[a]; r++) {
                for (int i = 0; i < r; i++)
                    for (int j = i + 1; j < r; j++)
                        adj[st[a] + i][st[a] + j] = adj[st[a] + j][st[a] + i] = 1;
                int sk, rk, ckk;
                gale_solve_graph(N, d, adj, &sk, &rk, &ckk);
                for (int i = 0; i < r; i++)
                    for (int j = i + 1; j < r; j++)
                        adj[st[a] + i][st[a] + j] = adj[st[a] + j][st[a] + i] = 0;
                b1_kr_total++;
                if (sk > 0 && rk < m) {
                    b1_kr_deficient++;
                    if (b1_kr_deficient <= 25 && rk != r0) {
                        printf("  [B1 +Kr DEF] "); print_parts(k, parts);
                        printf(" + K_%d(in %d) d=%d m=%d: (s0=%d,r0=%d)->(sk=%d,rk=%d,ck=%d)\n",
                               r, parts[a], d, m, s0, r0, sk, rk, ckk);
                    }
                }
            }
        }
    }
}

static void gen_parts(int N, int rem, int maxv, int k) {
    if (rem == 0) {
        if (k >= 2 && parts_cur[0] >= 2) explore_partition(N, k, parts_cur);
        return;
    }
    int hi = (rem < maxv) ? rem : maxv;
    for (int v = hi; v >= 1; v--) {
        parts_cur[k] = v;
        gen_parts(N, rem - v, v, k + 1);
    }
}

int main(void) {
    printf("=== EXHAUSTIVE PROBE (A1: G-e) & (B1: G+e, G+K_r) FOR N=5..12 ===\n");
    for (int N = 5; N <= 12; N++) {
        gen_parts(N, N, N - 1, 0);
    }
    printf("\nSUMMARY N=5..12:\n");
    printf("  (A1) G-e: total=%d, drops(s1>0, r1<r0)=%d, drops_from_full(r0=m)=%d, rigid_drops=%d\n",
           a1_total, a1_drop_pos, a1_drop_from_full, a1_drop_rigid);
    printf("  (B1) G+e: total=%d, partial_jumps(0<r1<m, r1!=r0)=%d | G+Kr: total=%d, deficient(s>0,r<m)=%d\n",
           b1_total, b1_gain_nonfull, b1_kr_total, b1_kr_deficient);

    /* Direct R_d sanity cross-check on K_{6,5}-e (d=3), K_{5,5}+e (d=3), K_{5,5}+K_3 (d=3) */
    printf("\n=== TARGETED HIGH-D & DIRECT R_d SPOT CHECKS ===\n");
    struct { const char *name; int k; int p[6]; int d; int mode; int a; int b; } tests[] = {
        {"K_{6,5} - e",        2, {6,5},     3, 1, 0, 1},
        {"K_{6,5} - M_2",      2, {6,5},     3, 2, 0, 1},
        {"K_{6,5} - K_{1,2}",  2, {6,5},     3, 3, 0, 1},
        {"K_{5,5} + e",        2, {5,5},     3, 4, 0, 0},
        {"K_{5,5} + K_3",      2, {5,5},     3, 5, 0, 3},
        {"K_{7,7} - e (d=4)",  2, {7,7},     4, 1, 0, 1},
        {"K_{8,7} - e (d=4)",  2, {8,7},     4, 1, 0, 1},
        {"K_{6,6,3} - e(6,6)", 3, {6,6,3},   4, 1, 0, 1},
        {"K_{6,6,3} - e(6,3)", 3, {6,6,3},   4, 1, 0, 2},
        {"K_{6,6,2} + e(6)",   3, {6,6,2},   4, 4, 0, 0},
        {"K_{7,6,3} - e(7,6)", 3, {7,6,3},   5, 1, 0, 1},
        {"K_{7,6,3} - e(7,3)", 3, {7,6,3},   5, 1, 0, 2},
        {"K_{7,6,3} - e(6,3)", 3, {7,6,3},   5, 1, 1, 2},
    };
    int nt = (int)(sizeof(tests) / sizeof(tests[0]));
    for (int t = 0; t < nt; t++) {
        uint8_t adj[32][32]; int st[32]; int N = 0;
        for (int i = 0; i < tests[t].k; i++) N += tests[t].p[i];
        build_mp(tests[t].k, tests[t].p, adj, st);
        int s0, r0, ck0;
        gale_solve_graph(N, tests[t].d, adj, &s0, &r0, &ck0);
        if (tests[t].mode == 1) {
            adj[st[tests[t].a]][st[tests[t].b]] = adj[st[tests[t].b]][st[tests[t].a]] = 0;
        } else if (tests[t].mode == 2) {
            for (int i = 0; i < 2; i++)
                adj[st[tests[t].a] + i][st[tests[t].b] + i] = adj[st[tests[t].b] + i][st[tests[t].a] + i] = 0;
        } else if (tests[t].mode == 3) {
            for (int i = 0; i < 2; i++)
                adj[st[tests[t].a]][st[tests[t].b] + i] = adj[st[tests[t].b] + i][st[tests[t].a]] = 0;
        } else if (tests[t].mode == 4) {
            adj[st[tests[t].a]][st[tests[t].a] + 1] = adj[st[tests[t].a] + 1][st[tests[t].a]] = 1;
        } else if (tests[t].mode == 5) {
            int r = tests[t].b;
            for (int i = 0; i < r; i++)
                for (int j = i + 1; j < r; j++)
                    adj[st[tests[t].a] + i][st[tests[t].a] + j] = adj[st[tests[t].a] + j][st[tests[t].a] + i] = 1;
        }
        int s1, r1, ck1, sd, rd;
        gale_solve_graph(N, tests[t].d, adj, &s1, &r1, &ck1);
        direct_rd_check(N, tests[t].d, adj, &sd, &rd);
        printf("  %-20s (N=%2d,d=%d,m=%2d): base(s=%2d,r=%2d) -> mod Gale(s=%2d,r=%2d,ck=%d) Direct(s=%2d,r=%2d) %s\n",
               tests[t].name, N, tests[t].d, N - tests[t].d - 1, s0, r0, s1, r1, ck1, sd, rd,
               (s1 == sd && r1 == rd) ? "OK" : "MISMATCH!!");
    }
    return 0;
}
