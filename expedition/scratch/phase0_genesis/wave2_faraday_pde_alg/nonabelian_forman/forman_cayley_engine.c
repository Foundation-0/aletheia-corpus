/*
 * forman_cayley_engine.c — High-speed exact F_p (Q) and F_2 clique-complex Betti-1
 * & augmented Forman curvature (F >= -1 and F >= 0) exhaustive Cayley-graph engine.
 * Reads group multiplication tables (n <= 64) from stdin:
 *   name n max_d_or_0_for_all
 *   n x n multiplication table (0 = identity)
 * Uses 64-bit bitmasks + __builtin_popcountll for instant F >= -1 filtering,
 * then exact F_2 and F_{1000000007} Gaussian elimination on the triangle boundary matrix,
 * AND classifies every beta_1 > 0 graph (min_F, deg, beta_1(Q), beta_1(F2), #tris,
 * twin-quotient size -> C_l[K_t] detector, L(H) 4-reg triangle-partition detector, etc.)!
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

typedef struct {
    int k;
    int col[2048];
    int64_t val[2048];
} SparseRow;

/* Compute exact beta_1 over F_2 and F_p for connected graph with n vertices, E edges, T triangles. */
static void compute_betti1(int n, int E, const int *eu, const int *ev,
                           int T, const int *t0, const int *t1, const int *t2,
                           int *out_bq, int *out_b2) {
    (void)eu; (void)ev;
    if (T == 0) { *out_bq = E - (n - 1); *out_b2 = E - (n - 1); return; }
    /* F_2 rank using multi-word bitsets */
    int words = (E + 63) / 64;
    uint64_t **piv2 = (uint64_t **)calloc(E, sizeof(uint64_t *));
    uint64_t *cur2 = (uint64_t *)malloc(words * sizeof(uint64_t));
    int rk2 = 0;
    for (int i = 0; i < T; i++) {
        memset(cur2, 0, words * sizeof(uint64_t));
        int e0 = t0[i], e1 = t1[i], e2 = t2[i];
        cur2[e0 >> 6] ^= 1ULL << (e0 & 63);
        cur2[e1 >> 6] ^= 1ULL << (e1 & 63);
        cur2[e2 >> 6] ^= 1ULL << (e2 & 63);
        for (int w = words - 1; w >= 0; w--) {
            while (cur2[w]) {
                int bit = (w << 6) + (63 - __builtin_clzll(cur2[w]));
                if (piv2[bit]) {
                    uint64_t *p = piv2[bit];
                    for (int j = 0; j <= w; j++) cur2[j] ^= p[j];
                } else {
                    piv2[bit] = (uint64_t *)malloc(words * sizeof(uint64_t));
                    memcpy(piv2[bit], cur2, words * sizeof(uint64_t));
                    rk2++;
                    goto next_t2;
                }
            }
        }
        next_t2:;
    }
    free(cur2);
    for (int i = 0; i < E; i++) if (piv2[i]) free(piv2[i]);
    free(piv2);
    *out_b2 = E - (n - 1) - rk2;

    /* F_p rank using dense rows only for pivot rows (E <= 1900) */
    int64_t **pivp = (int64_t **)calloc(E, sizeof(int64_t *));
    int64_t *row = (int64_t *)malloc(E * sizeof(int64_t));
    int rkp = 0;
    for (int i = 0; i < T; i++) {
        memset(row, 0, E * sizeof(int64_t));
        /* Orientation: t0=(u,v) +1, t1=(v,w) +1, t2=(u,w) -1 */
        row[t0[i]] = 1;
        row[t1[i]] = 1;
        row[t2[i]] = MOD - 1;
        int top = t0[i]; if (t1[i] > top) top = t1[i]; if (t2[i] > top) top = t2[i];
        for (int c = top; c >= 0; c--) {
            int64_t v = row[c];
            if (!v) continue;
            if (pivp[c]) {
                int64_t *p = pivp[c];
                for (int j = 0; j <= c; j++) {
                    if (p[j]) {
                        row[j] -= v * p[j] % MOD;
                        if (row[j] < 0) row[j] += MOD;
                    }
                }
            } else {
                int64_t inv = modpow(v, MOD - 2);
                pivp[c] = (int64_t *)calloc(c + 1, sizeof(int64_t));
                for (int j = 0; j <= c; j++) if (row[j]) pivp[c][j] = (row[j] * inv) % MOD;
                rkp++;
                break;
            }
        }
    }
    free(row);
    for (int i = 0; i < E; i++) if (pivp[i]) free(pivp[i]);
    free(pivp);
    *out_bq = E - (n - 1) - rkp;
}

static int mul[64][64], inv_el[64];
static uint64_t shift_map[64][64]; /* not needed if we compute S_shifted directly */

typedef struct {
    int d;
    int minF;
    int bq;
    int b2;
    int n_twins; /* size of closed-neighborhood twin class of 0! */
    int n_tris;
    int is_blowup;
    int is_c2;
    int is_line3; /* 4-regular, every edge in exactly 1 triangle, edges partition into triangles */
    int count;
    uint64_t sample_S;
} Sig;

static Sig sigs[512];
static int n_sigs = 0;

static void record_hit(int n, uint64_t Smask, int d, int minF, int bq, int b2, int n_tris) {
    /* Compute closed-neighborhood twin class of 0: u has N[u] == N[0] */
    uint64_t N0 = Smask | 1ULL;
    int twins = 0;
    for (int u = 0; u < n; u++) {
        uint64_t Nu = 1ULL << u;
        uint64_t tmp = Smask;
        while (tmp) {
            int s = __builtin_ctzll(tmp); tmp &= tmp - 1;
            Nu |= 1ULL << mul[u][s];
        }
        if (Nu == N0) twins++;
    }
    int is_blowup = (twins > 0 && n % twins == 0 && (d + 1) == 3 * twins && n / twins >= 4 && bq == 1);
    int is_c2 = (d == 4 && minF == -1 && bq == 1 && twins == 1 && n >= 7 && n_tris == n);
    /* Check if d==4 and every edge in exactly 1 triangle -> n_tris == 4*n/6 = 2*n/3! */
    int is_line3 = (d == 4 && minF == -1 && 3 * n_tris == 2 * n);

    for (int i = 0; i < n_sigs; i++) {
        if (sigs[i].d == d && sigs[i].minF == minF && sigs[i].bq == bq && sigs[i].b2 == b2 &&
            sigs[i].n_twins == twins && sigs[i].n_tris == n_tris) {
            sigs[i].count++;
            return;
        }
    }
    if (n_sigs < 512) {
        sigs[n_sigs++] = (Sig){d, minF, bq, b2, twins, n_tris, is_blowup, is_c2, is_line3, 1, Smask};
    }
}

static int pair_a[64], pair_b[64], n_pairs;
static int g_n, g_maxd;
static long long g_checked, g_fgem1, g_fge0, g_torsion, g_pos_m1, g_pos_0;
static int edge_id[64][64], eu_arr[2048], ev_arr[2048];
static int t0_arr[16384], t1_arr[16384], t2_arr[16384];

static void test_mask(uint64_t Smask, int d) {
    g_checked++;
    /* Compute F(0, x) = 4 - 2d + 3*|S cap x*S| for all x in S */
    int minF = 1000000;
    uint64_t tmp = Smask;
    while (tmp) {
        int x = __builtin_ctzll(tmp); tmp &= tmp - 1;
        /* Count y in S such that inv[x]*y in S */
        int ix = inv_el[x];
        int comm = 0;
        uint64_t t2 = Smask;
        while (t2) {
            int y = __builtin_ctzll(t2); t2 &= t2 - 1;
            if ((Smask >> mul[ix][y]) & 1ULL) comm++;
        }
        int F = 4 - 2 * d + 3 * comm;
        if (F < minF) minF = F;
        if (minF < -1) return;
    }
    /* Check connectivity via bitmask BFS */
    uint64_t vis = 1ULL, frontier = 1ULL;
    while (frontier) {
        uint64_t nxt = 0;
        uint64_t f = frontier;
        while (f) {
            int u = __builtin_ctzll(f); f &= f - 1;
            uint64_t t2 = Smask;
            while (t2) {
                int s = __builtin_ctzll(t2); t2 &= t2 - 1;
                nxt |= 1ULL << mul[u][s];
            }
        }
        frontier = nxt & ~vis;
        vis |= frontier;
    }
    if (__builtin_popcountll(vis) != g_n) return;

    g_fgem1++;
    if (minF >= 0) g_fge0++;
    /* If minF > 0, by Forman Bochner (2003), beta_1(Q) == 0 ALWAYS; still compute beta_1(F2) for n<=30! */
    if (minF > 0 && g_n > 30) return;

    /* Build edges and triangles */
    int E = 0;
    uint64_t adj[64];
    for (int u = 0; u < g_n; u++) {
        uint64_t au = 0;
        uint64_t t2 = Smask;
        while (t2) {
            int s = __builtin_ctzll(t2); t2 &= t2 - 1;
            int v = mul[u][s];
            au |= 1ULL << v;
            if (u < v) {
                edge_id[u][v] = edge_id[v][u] = E;
                eu_arr[E] = u; ev_arr[E] = v;
                E++;
            }
        }
        adj[u] = au;
    }
    int T = 0;
    for (int i = 0; i < E; i++) {
        int u = eu_arr[i], v = ev_arr[i];
        uint64_t common = adj[u] & adj[v];
        /* Keep w > v */
        common &= ~((v == 63) ? ~0ULL : ((1ULL << (v + 1)) - 1ULL));
        while (common) {
            int w = __builtin_ctzll(common); common &= common - 1;
            t0_arr[T] = edge_id[u][v];
            t1_arr[T] = edge_id[v][w];
            t2_arr[T] = edge_id[u][w];
            T++;
        }
    }
    int bq, b2;
    compute_betti1(g_n, E, eu_arr, ev_arr, T, t0_arr, t1_arr, t2_arr, &bq, &b2);
    if (bq != b2) {
        g_torsion++;
        printf("    !!! TORSION HIT n=%d d=%d minF=%d bq=%d b2=%d S=0x%llx\n",
               g_n, d, minF, bq, b2, (unsigned long long)Smask);
    }
    if (bq > 0 || b2 > 0) {
        g_pos_m1++;
        if (minF >= 0) g_pos_0++;
        record_hit(g_n, Smask, d, minF, bq, b2, T);
    }
}

static void dfs_bounded(int idx, uint64_t Smask, int d) {
    if (d >= 2) test_mask(Smask, d);
    if (d >= g_maxd || idx >= n_pairs) return;
    for (int i = idx; i < n_pairs; i++) {
        int add = (pair_b[i] == -1) ? 1 : 2;
        if (d + add <= g_maxd) {
            uint64_t nm = Smask | (1ULL << pair_a[i]);
            if (pair_b[i] != -1) nm |= (1ULL << pair_b[i]);
            dfs_bounded(i + 1, nm, d + add);
        }
    }
}

int main(void) {
    char name[64];
    int n, maxd;
    while (scanf("%63s %d %d", name, &n, &maxd) == 3) {
        g_n = n; g_maxd = maxd;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                if (scanf("%d", &mul[i][j]) != 1) return 1;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                if (mul[i][j] == 0) { inv_el[i] = j; break; }
        n_pairs = 0;
        uint64_t seen = 1ULL;
        for (int i = 1; i < n; i++) {
            if ((seen >> i) & 1ULL) continue;
            pair_a[n_pairs] = i;
            if (inv_el[i] == i) { pair_b[n_pairs] = -1; seen |= 1ULL << i; }
            else { pair_b[n_pairs] = inv_el[i]; seen |= (1ULL << i) | (1ULL << inv_el[i]); }
            n_pairs++;
        }
        g_checked = g_fgem1 = g_fge0 = g_torsion = g_pos_m1 = g_pos_0 = 0;
        n_sigs = 0;
        if (maxd == 0) {
            uint64_t total = 1ULL << n_pairs;
            for (uint64_t m = 1; m < total; m++) {
                uint64_t S = 0; int d = 0;
                uint64_t tm = m;
                while (tm) {
                    int b = __builtin_ctzll(tm); tm &= tm - 1;
                    S |= 1ULL << pair_a[b]; d++;
                    if (pair_b[b] != -1) { S |= 1ULL << pair_b[b]; d++; }
                }
                if (d >= 2) test_mask(S, d);
            }
        } else {
            dfs_bounded(0, 0, 0);
        }
        printf("GROUP %-14s (n=%2d, pairs=%2d, mode=%s): conn(F>=-1)=%5lld, conn(F>=0)=%5lld, pos(-1)=%4lld, pos(0)=%4lld, Q!=F2=%lld\n",
               name, n, n_pairs, (maxd == 0 ? "ALL" : "BND"), g_fgem1, g_fge0, g_pos_m1, g_pos_0, g_torsion);
        for (int i = 0; i < n_sigs; i++) {
            Sig *s = &sigs[i];
            const char *tag = s->is_blowup ? "C_l[K_t]" :
                              (s->is_c2 ? "C_l^2" :
                              (s->is_line3 ? "L(3-reg)!!" : "NEW_SHAPE!!!"));
            printf("    [%-12s] cnt=%4d d=%2d minF=%2d b1(Q)=%2d b1(F2)=%2d twins=%2d tris=%4d S=0x%llx\n",
                   tag, s->count, s->d, s->minF, s->bq, s->b2, s->n_twins, s->n_tris, (unsigned long long)s->sample_S);
        }
        fflush(stdout);
    }
    return 0;
}
