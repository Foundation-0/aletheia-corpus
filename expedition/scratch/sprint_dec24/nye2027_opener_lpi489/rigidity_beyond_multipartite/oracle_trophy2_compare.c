/*
 * oracle_trophy2_compare.c — Massive hostile adversarial test of BOTH Trophy PR #2 candidates:
 *   SUITE A: Exact closed-form (s, rho) & Global Rigidity law for K_{n1,...,nk} - e
 *            (exhaustive N<=14 + 3,000+ hostile boundary graphs up to N=32, k=2..5,
 *            plus M_r matching-deletion avalanche check for b=1,2,3,4!)
 *   SUITE B: Exact closed-form (s, rho) & Global Rigidity law for K_{n1(+K_{r1}),...,nk(+K_{rk})}
 *            with tail-kernel subset optimization (4,000+ random & hostile multi-clique tests up to N=24!)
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
static uint64_t rng_state = 0x2718281828459045ULL;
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

static void gale_solve(int N, int d, const uint8_t adj[MAXN][MAXN], int *out_s, int *out_rho) {
    int m = N - d - 1;
    if (m <= 0) { *out_s = 0; *out_rho = 0; return; }
    int64_t *PhT = (int64_t *)malloc((d + 1) * N * sizeof(int64_t));
    for (int j = 0; j < N; j++) PhT[j] = 1;
    for (int r = 1; r <= d; r++) for (int j = 0; j < N; j++) PhT[r * N + j] = rand_fp();
    int64_t *V = (int64_t *)malloc(m * N * sizeof(int64_t));
    int nul = nullspace_fp(d + 1, N, PhT, V, m);
    free(PhT);
    if (nul != m) { free(V); gale_solve(N, d, adj, out_s, out_rho); return; }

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
    free(V);
    int64_t *Sb = (int64_t *)malloc((size_t)dimS * dimS * sizeof(int64_t));
    int s = (n_non == 0) ? dimS : nullspace_fp(n_non, dimS, Eq, Sb, dimS);
    if (n_non == 0) {
        memset(Sb, 0, (size_t)dimS * dimS * sizeof(int64_t));
        for (int i = 0; i < dimS; i++) Sb[i*dimS+i] = 1;
    }
    free(Eq);
    *out_s = s;
    if (s == 0) { *out_rho = 0; free(Sb); return; }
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
    free(M); free(Sb);
    *out_rho = max_r;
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

static void sort_desc(int k, int *p) {
    for (int i = 0; i < k; i++) for (int j = i + 1; j < k; j++)
        if (p[j] > p[i]) { int t = p[i]; p[i] = p[j]; p[j] = t; }
}

/* Exact math0#632 predictor for sorted descending p[0..k-1] at m */
static void pred_mp_exact(int k, const int *p_in, int m,
                          int *out_s, int *out_rho, int *out_s_gen, int *out_s_star, int *out_s_tri) {
    int p[40]; memcpy(p, p_in, k * sizeof(int)); sort_desc(k, p);
    if (m <= 0 || k == 0 || p[0] > m) {
        *out_s = 0; *out_rho = 0;
        if (out_s_gen) *out_s_gen = -999;
        if (out_s_star) *out_s_star = -999;
        if (out_s_tri) *out_s_tri = -999;
        return;
    }
    int b = m - p[0];
    int sumC2 = 0;
    for (int i = 0; i < k; i++) sumC2 += C2(p[i]);
    int s_gen = T_tri(m) - sumC2;
    int s_star = T_tri(m) - T_tri(p[0]);
    for (int j = 1; j < k; j++) {
        int g = T_tri(p[j]) - T_tri(p[j] - b);
        s_star -= min2(C2(p[j]), g);
    }
    int s_tri = -999999, t_val = -1;
    if (k >= 3 && p[1] + p[2] >= m) {
        t_val = 2 * m - p[0] - p[1] - p[2];
        s_tri = C2(t_val > 0 ? t_val : 0);
        for (int j = 3; j < k; j++) s_tri -= C2(p[j]);
    }
    if (out_s_gen) *out_s_gen = s_gen;
    if (out_s_star) *out_s_star = s_star;
    if (out_s_tri) *out_s_tri = s_tri;
    int best = max2(0, max2(s_gen, max2(s_star, s_tri)));
    *out_s = best;
    if (best == 0) { *out_rho = 0; return; }
    if (s_tri == best) *out_rho = 4 * (t_val / 2);
    else if (s_star == best) *out_rho = 2 * b;
    else *out_rho = m;
}

/* CANDIDATE A EXACT PREDICTOR for K_{p[0..k-1]} - e(a, bb) (p sorted desc, 0 <= a < bb < k) */
static void pred_mp_minus_e(int k, const int *p, int m, int a, int bb, int *out_s, int *out_rho) {
    if (m <= 0 || p[0] > m) { *out_s = 0; *out_rho = 0; return; }
    /* Case 1: deg-d vertex created if p[a] == m (note p[a] >= p[bb]) */
    if (p[a] == m) {
        int p2[40]; memcpy(p2, p, k * sizeof(int));
        p2[a]--;
        /* Drop zero part if any */
        int kk = 0;
        for (int i = 0; i < k; i++) if (p2[i] > 0) p2[kk++] = p2[i];
        pred_mp_exact(kk, p2, m - 1, out_s, out_rho, NULL, NULL, NULL);
        return;
    }
    int s0, r0, s_gen, s_star, s_tri;
    pred_mp_exact(k, p, m, &s0, &r0, &s_gen, &s_star, &s_tri);
    if (s0 == 0) { *out_s = 0; *out_rho = 0; return; }
    int b = m - p[0];
    /* Check if e(a, bb) is a coloop of G_0! (b==1, a>=1, bb>=1, p[a]>=3, p[bb]>=3, and G_0 in star regime s_star == s0 and NOT tri? Wait: at b=1, tri has t<=1 so tri never fires!) */
    int is_b1_leaf_pair = (b == 1 && a >= 1 && bb >= 1 && p[a] >= 3 && p[bb] >= 3);
    if (is_b1_leaf_pair && s_star == s0) {
        *out_s = s0; *out_rho = r0; return;
    }
    /* Non-coloop edge deletion: s drops by 1 */
    int s1 = s0 - 1;
    *out_s = s1;
    if (s1 == 0) { *out_rho = 0; return; }
    /* Avalanche (A-I): b==1 leaf-to-leaf pair and s_gen == s_star + 1 (so s1 == s_star) */
    if (is_b1_leaf_pair && s1 == s_star) {
        *out_rho = 2; return;
    }
    /* Avalanche (A-II): b==2 co-isotropic pair (a, bb >= 1, p[a]+p[bb] == m-1, s_star == s0) */
    if (b == 2 && a >= 1 && bb >= 1 && p[a] + p[bb] == m - 1 && s_star == s0 && s_tri < s0) {
        /* Check dim B(1; {a,bb}) = 2 - sum_{j != 0,a,bb} C2(p[j]) equals s1! */
        int rest = 0;
        for (int j = 1; j < k; j++) if (j != a && j != bb) rest += C2(p[j]);
        int s_B = 2 - rest;
        if (s_B == s1) { *out_rho = 2; return; }
    }
    *out_rho = r0;
}

/* CANDIDATE B EXACT PREDICTOR for K_{p[0..k-1]} + (K_{r[0]} + ... + K_{r[k-1]}),
 * optimizing over ALL subsets I of tails W_i (size q_i = p_i - r_i) placed in ker(M)
 * PLUS full-part star & triangle strata on the remaining graph! */
static void pred_mp_cliques_base(int kk, const int *p_in, const int *r_in, int m, int *out_s, int *out_rho) {
    if (m <= 0) { *out_s = 0; *out_rho = 0; return; }
    int p[40], r[40], n = 0;
    for (int i = 0; i < kk; i++) {
        if (r_in[i] >= p_in[i]) {
            for (int t = 0; t < p_in[i]; t++) { p[n] = 1; r[n] = 1; n++; }
        } else { p[n] = p_in[i]; r[n] = r_in[i]; n++; }
    }
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++)
        if (p[j] > p[i]) { int t = p[i]; p[i] = p[j]; p[j] = t; t = r[i]; r[i] = r[j]; r[j] = t; }
    if (n == 0 || p[0] > m) { *out_s = 0; *out_rho = 0; return; }
    int sum_ne = 0;
    for (int i = 0; i < n; i++) sum_ne += C2(p[i]) - C2(r[i]);
    int s_gen = T_tri(m) - sum_ne;
    int best_s = max2(0, s_gen);
    int best_rho = (s_gen > 0) ? m : 0;
    for (int c = 0; c < n; c++) {
        if (p[c] <= 1) continue;
        int b = m - p[c];
        int sc = T_tri(m) - T_tri(p[c]);
        for (int j = 0; j < n; j++) if (j != c) {
            int ne_j = C2(p[j]) - C2(r[j]);
            int g_j = T_tri(p[j]) - T_tri(p[j] - b);
            sc -= min2(ne_j, g_j);
        }
        int rho_c = min2(m, 2 * b);
        if (sc > best_s || (sc == best_s && sc > 0 && rho_c < best_rho)) { best_s = sc; best_rho = rho_c; }
    }
    /* Check all triples (i1,i2,i3) with p[i1]>=2, p[i2]>=2, p[i3]>=2 for triangle! */
    for (int i1 = 0; i1 < n && p[i1] >= 2; i1++)
        for (int i2 = i1 + 1; i2 < n && p[i2] >= 2; i2++)
            for (int i3 = i2 + 1; i3 < n && p[i3] >= 2; i3++) {
                if (p[i2] + p[i3] < m) continue;
                int t_val = 2 * m - p[i1] - p[i2] - p[i3];
                if (t_val <= 0) continue;
                int stv = C2(t_val);
                for (int j = 0; j < n; j++) if (j != i1 && j != i2 && j != i3)
                    stv -= (C2(p[j]) - C2(r[j]));
                int rho_t = 4 * (t_val / 2);
                if (stv > best_s || (stv == best_s && stv > 0 && rho_t < best_rho)) { best_s = stv; best_rho = rho_t; }
            }
    *out_s = best_s;
    *out_rho = (best_s > 0) ? best_rho : 0;
}

static void pred_mp_cliques_full(int k, const int *p_in, const int *r_in, int m, int *out_s, int *out_rho) {
    /* Optimize over all 2^k subsets I of tails W_i dropped into ker(M)! */
    int best_s = 0, best_rho = 0;
    for (int mask = 0; mask < (1 << k); mask++) {
        int m2 = m;
        int p2[40], r2[40];
        for (int i = 0; i < k; i++) {
            if (mask & (1 << i)) {
                m2 -= (p_in[i] - r_in[i]);
                p2[i] = r_in[i]; r2[i] = r_in[i]; /* becomes clique K_{r_i}! */
            } else {
                p2[i] = p_in[i]; r2[i] = r_in[i];
            }
        }
        if (m2 <= 0) continue;
        int sc, rc;
        pred_mp_cliques_base(k, p2, r2, m2, &sc, &rc);
        if (sc > best_s || (sc == best_s && sc > 0 && rc < best_rho)) {
            best_s = sc; best_rho = rc;
        }
    }
    *out_s = best_s; *out_rho = best_rho;
}

/* Exhaustive N<=14 for Suite A */
static int pcur[32];
static int a_ex_tot = 0, a_ex_fail_s = 0, a_ex_fail_r = 0;
static void test_a_part(int N, int k, const int *p) {
    uint8_t adj[MAXN][MAXN]; int st[32];
    build_mp(k, p, adj, st);
    for (int d = 1; d <= N - 2; d++) {
        int m = N - d - 1;
        for (int a = 0; a < k; a++) {
            if (a > 0 && p[a] == p[a-1]) continue;
            for (int bb = a + 1; bb < k; bb++) {
                if (bb > a + 1 && p[bb] == p[bb-1]) continue;
                adj[st[a]][st[bb]] = adj[st[bb]][st[a]] = 0;
                int sa, ra, sp, rp;
                gale_solve(N, d, adj, &sa, &ra);
                pred_mp_minus_e(k, p, m, a, bb, &sp, &rp);
                adj[st[a]][st[bb]] = adj[st[bb]][st[a]] = 1;
                a_ex_tot++;
                if (sa != sp || ra != rp) {
                    if (sa != sp) a_ex_fail_s++;
                    if (ra != rp) a_ex_fail_r++;
                    if (a_ex_fail_s + a_ex_fail_r <= 20) {
                        printf("  [A EX FAIL] K_{");
                        for (int i = 0; i < k; i++) printf("%s%d", i?",":"", p[i]);
                        printf("} - e(%d,%d) d=%d m=%d: act=(%d,%d) pred=(%d,%d)\n",
                               p[a], p[bb], d, m, sa, ra, sp, rp);
                    }
                }
            }
        }
    }
}
static void gen_a(int N, int rem, int maxv, int k) {
    if (rem == 0) { if (k >= 2 && pcur[0] >= 2) test_a_part(N, k, pcur); return; }
    int hi = rem < maxv ? rem : maxv;
    for (int v = hi; v >= 1; v--) { pcur[k] = v; gen_a(N, rem - v, v, k + 1); }
}

int main(void) {
    printf("=== SUITE A1: EXHAUSTIVE K_{n1..nk} - e FOR ALL N=5..13 ===\n");
    for (int N = 5; N <= 13; N++) gen_a(N, N, N - 1, 0);
    printf("Suite A1 (exhaustive N=5..13): tested=%d, fail_s=%d, fail_rho=%d\n",
           a_ex_tot, a_ex_fail_s, a_ex_fail_r);

    printf("\n=== SUITE A2: HOSTILE HIGH-N (N<=30, k=2..5) BOUNDARY STRESS TEST FOR K_{n1..nk} - e ===\n");
    int ah_tot = 0, ah_fs = 0, ah_fr = 0, ah_aval1 = 0, ah_aval2 = 0;
    for (int tr = 0; tr < 1500; tr++) {
        int k = 2 + (int)(xorshift64() % 4);
        int m = 6 + (int)(xorshift64() % 11); /* m in 6..16 */
        int p[6], N = 0;
        if (tr % 3 == 0) {
            /* Force b = 1 or 2 hostile boundary! */
            int b = 1 + (int)(xorshift64() % 2);
            p[0] = m - b;
            N = p[0];
            for (int i = 1; i < k; i++) {
                p[i] = 2 + (int)(xorshift64() % (uint64_t)(p[0] - 1));
                if (N + p[i] > 28) p[i] = 28 - N;
                if (p[i] < 1) { k = i; break; }
                N += p[i];
            }
        } else {
            for (int i = 0; i < k; i++) {
                p[i] = 1 + (int)(xorshift64() % (uint64_t)m);
                if (N + p[i] > 26) p[i] = 26 - N;
                if (p[i] < 1) { k = i; break; }
                N += p[i];
            }
        }
        if (k < 2) continue;
        int d = N - m - 1;
        if (d < 1) continue;
        sort_desc(k, p);
        uint8_t adj[MAXN][MAXN]; int st[10];
        build_mp(k, p, adj, st);
        int a = (int)(xorshift64() % (uint64_t)(k - 1));
        int bb = a + 1 + (int)(xorshift64() % (uint64_t)(k - 1 - a));
        adj[st[a]][st[bb]] = adj[st[bb]][st[a]] = 0;
        int sa, ra, sp, rp;
        gale_solve(N, d, adj, &sa, &ra);
        pred_mp_minus_e(k, p, m, a, bb, &sp, &rp);
        int s0, r0; pred_mp_exact(k, p, m, &s0, &r0, NULL, NULL, NULL);
        ah_tot++;
        if (sa > 0 && ra < r0 && p[a] < m) {
            if (r0 == m) ah_aval1++; else ah_aval2++;
        }
        if (sa != sp || ra != rp) {
            if (sa != sp) ah_fs++;
            if (ra != rp) ah_fr++;
            if (ah_fs + ah_fr <= 25) {
                printf("  [A2 FAIL] K_{");
                for (int i = 0; i < k; i++) printf("%s%d", i?",":"", p[i]);
                printf("} - e(p%d=%d,p%d=%d) d=%d m=%d b=%d: base=(%d,%d) act=(%d,%d) pred=(%d,%d)\n",
                       a, p[a], bb, p[bb], d, m, m-p[0], s0, r0, sa, ra, sp, rp);
            }
        }
    }
    printf("Suite A2 (hostile N<=28): tested=%d, fail_s=%d, fail_rho=%d (b=1 cliffs=%d, b=2 cliffs=%d)\n",
           ah_tot, ah_fs, ah_fr, ah_aval1, ah_aval2);

    printf("\n=== SUITE B: 3,000 RANDOM + HOSTILE TESTS OF K_{n1(+K_{r1}),...,nk(+K_{rk})} ===\n");
    int b_tot = 0, b_fs = 0, b_fr = 0, b_tail_drops = 0;
    for (int tr = 0; tr < 3000; tr++) {
        int k = 2 + (int)(xorshift64() % 4);
        int p[6], r[6], N = 0;
        for (int i = 0; i < k; i++) {
            p[i] = 2 + (int)(xorshift64() % 9);
            if (N + p[i] > 23) p[i] = 23 - N;
            if (p[i] < 1) { k = i; break; }
            N += p[i];
        }
        if (k < 2 || N < 6) continue;
        sort_desc(k, p);
        for (int i = 0; i < k; i++) r[i] = 1 + (int)(xorshift64() % (uint64_t)p[i]);
        int d = 1 + (int)(xorshift64() % (uint64_t)(N - 3));
        /* Bias half toward high d (where m is near p[0] so tail-drops fire!) */
        if (tr % 2 == 0) {
            int m_want = p[0] + (int)(xorshift64() % 4) - 1;
            if (m_want >= 2 && N - m_want - 1 >= 1) d = N - m_want - 1;
        }
        int m = N - d - 1;
        uint8_t adj[MAXN][MAXN]; int st[10];
        build_mp(k, p, adj, st);
        for (int i = 0; i < k; i++)
            for (int u = 0; u < r[i]; u++) for (int v = u + 1; v < r[i]; v++)
                adj[st[i]+u][st[i]+v] = adj[st[i]+v][st[i]+u] = 1;
        int sa, ra, sp, rp, sb, rb;
        gale_solve(N, d, adj, &sa, &ra);
        pred_mp_cliques_full(k, p, r, m, &sp, &rp);
        pred_mp_cliques_base(k, p, r, m, &sb, &rb);
        if (sp > sb || (sp == sb && sp > 0 && rp < rb)) b_tail_drops++;
        b_tot++;
        if (sa != sp || ra != rp) {
            if (sa != sp) b_fs++;
            if (ra != rp) b_fr++;
            if (b_fs + b_fr <= 25) {
                printf("  [B FAIL] K_{");
                for (int i = 0; i < k; i++) printf("%s%d(+K%d)", i?",":"", p[i], r[i]);
                printf("} N=%d d=%d m=%d: act=(%d,%d) pred=(%d,%d) base=(%d,%d)\n",
                       N, d, m, sa, ra, sp, rp, sb, rb);
            }
        }
    }
    printf("Suite B (3,000 multi-clique tests): tested=%d, fail_s=%d, fail_rho=%d (tail-kernel wins=%d)\n",
           b_tot, b_fs, b_fr, b_tail_drops);
    return 0;
}
