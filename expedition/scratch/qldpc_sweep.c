/*
 * High-speed exact zero-float ISO C11 discovery engine for finite-length
 * qLDPC codes (n in [36, 192], w in {6, 8}) across Abelian (BB, GB, Trivariate)
 * and Non-Abelian (Dihedral, Semidirect, A4xZc, S4xZc, A5, SL(2,3)xZc, Q8xZc,
 * Heisenberg, D_p x D_q) 2BGA group algebras with exact orbit-representative
 * automorphism symmetry breaking (C_G(a) x C_G(b)) and support-minimal exact
 * branch-and-bound distance certification.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_N 256
#define MAX_M 256
#define WORDS 4
#define MAX_G 100
#define HASH_SIZE 4096
#define HASH_MASK (HASH_SIZE - 1)

typedef struct {
    uint64_t w[WORDS];
} Bits256;

static inline void b_zero(Bits256 *a) {
    a->w[0] = 0; a->w[1] = 0; a->w[2] = 0; a->w[3] = 0;
}
static inline int b_is_zero(const Bits256 *a) {
    return (a->w[0] | a->w[1] | a->w[2] | a->w[3]) == 0ULL;
}
static inline int b_eq(const Bits256 *a, const Bits256 *b) {
    return ((a->w[0] ^ b->w[0]) | (a->w[1] ^ b->w[1]) |
            (a->w[2] ^ b->w[2]) | (a->w[3] ^ b->w[3])) == 0ULL;
}
static inline void b_set(Bits256 *a, int i) {
    a->w[(unsigned)i >> 6] |= (1ULL << ((unsigned)i & 63U));
}
static inline void b_flip(Bits256 *a, int i) {
    a->w[(unsigned)i >> 6] ^= (1ULL << ((unsigned)i & 63U));
}
static inline int b_get(const Bits256 *a, int i) {
    return (int)((a->w[(unsigned)i >> 6] >> ((unsigned)i & 63U)) & 1ULL);
}
static inline void b_xor_inplace(Bits256 *a, const Bits256 *b) {
    a->w[0] ^= b->w[0]; a->w[1] ^= b->w[1]; a->w[2] ^= b->w[2]; a->w[3] ^= b->w[3];
}
static inline int b_popcount(const Bits256 *a) {
    return __builtin_popcountll(a->w[0]) + __builtin_popcountll(a->w[1]) +
           __builtin_popcountll(a->w[2]) + __builtin_popcountll(a->w[3]);
}
static inline int b_dot(const Bits256 *a, const Bits256 *b) {
    uint64_t x = (a->w[0] & b->w[0]) ^ (a->w[1] & b->w[1]) ^
                 (a->w[2] & b->w[2]) ^ (a->w[3] & b->w[3]);
    return __builtin_popcountll(x) & 1;
}
static inline uint32_t b_hash(const Bits256 *a) {
    uint64_t h = a->w[0] * 0x9E3779B97F4A7C15ULL;
    h ^= a->w[1] * 0xBF58476D1CE4E5B9ULL;
    h ^= a->w[2] * 0x94D049BB133111EBULL;
    h ^= a->w[3] * 0xD6E8FEB86659FD93ULL;
    h ^= h >> 30; h *= 0xBF58476D1CE4E5B9ULL; h ^= h >> 27;
    return (uint32_t)(h & HASH_MASK);
}
static inline uint64_t xs64(uint64_t *st) {
    uint64_t x = *st;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    *st = x;
    return x * 2685821657736338717ULL;
}

typedef struct {
    int order;
    int is_abelian;
    uint8_t mul[MAX_G][MAX_G];
    uint8_t inv[MAX_G];
    char name[48];
} FiniteGroup;

static int group_verify(FiniteGroup *g) {
    int L = g->order;
    if (L <= 0 || L > MAX_G) return 0;
    for (int x = 0; x < L; ++x) {
        if (g->mul[0][x] != x || g->mul[x][0] != x) return 0;
    }
    for (int x = 0; x < L; ++x) {
        int found = -1;
        for (int y = 0; y < L; ++y) {
            if (g->mul[x][y] == 0 && g->mul[y][x] == 0) { found = y; break; }
        }
        if (found < 0) return 0;
        g->inv[x] = (uint8_t)found;
    }
    int ab = 1;
    for (int a = 0; a < L; ++a) {
        for (int b = 0; b < L; ++b) {
            int abp = g->mul[a][b];
            if (abp != g->mul[b][a]) ab = 0;
            for (int c = 0; c < L; ++c) {
                if (g->mul[abp][c] != g->mul[a][g->mul[b][c]]) return 0;
            }
        }
    }
    g->is_abelian = ab;
    return 1;
}

/* Group constructors */
static int grp_cyclic(FiniteGroup *g, int L) {
    g->order = L;
    snprintf(g->name, sizeof(g->name), "Z_%d", L);
    for (int a = 0; a < L; ++a)
        for (int b = 0; b < L; ++b)
            g->mul[a][b] = (uint8_t)((a + b) % L);
    return group_verify(g);
}

static int grp_bb(FiniteGroup *g, int ell, int m) {
    g->order = ell * m;
    snprintf(g->name, sizeof(g->name), "Z_%dxZ_%d", ell, m);
    for (int x1 = 0; x1 < ell; ++x1)
      for (int y1 = 0; y1 < m; ++y1)
        for (int x2 = 0; x2 < ell; ++x2)
          for (int y2 = 0; y2 < m; ++y2)
            g->mul[x1*m+y1][x2*m+y2] = (uint8_t)(((x1+x2)%ell)*m + ((y1+y2)%m));
    return group_verify(g);
}

static int grp_triv(FiniteGroup *g, int a, int b, int c) {
    g->order = a * b * c;
    snprintf(g->name, sizeof(g->name), "Z_%dxZ_%dxZ_%d", a, b, c);
    for (int i1=0; i1<a; ++i1) for (int j1=0; j1<b; ++j1) for (int k1=0; k1<c; ++k1) {
        int u = (i1*b + j1)*c + k1;
        for (int i2=0; i2<a; ++i2) for (int j2=0; j2<b; ++j2) for (int k2=0; k2<c; ++k2) {
            int v = (i2*b + j2)*c + k2;
            g->mul[u][v] = (uint8_t)((((i1+i2)%a)*b + ((j1+j2)%b))*c + ((k1+k2)%c));
        }
    }
    return group_verify(g);
}

/* Semidirect product Z_m \rtimes_c Z_ell: (x1, y1)*(x2, y2) = (x1 + c^y1 * x2 mod m, y1 + y2 mod ell) */
static int grp_semidirect(FiniteGroup *g, int m, int ell, int c) {
    int pw[100];
    pw[0] = 1 % m;
    for (int i = 1; i <= ell; ++i) pw[i] = (pw[i-1] * c) % m;
    if (pw[ell] != 1 % m) return 0;
    g->order = m * ell;
    snprintf(g->name, sizeof(g->name), "Z_%drt%dZ_%d", m, c, ell);
    for (int x1 = 0; x1 < m; ++x1)
      for (int y1 = 0; y1 < ell; ++y1)
        for (int x2 = 0; x2 < m; ++x2)
          for (int y2 = 0; y2 < ell; ++y2) {
              int x3 = (x1 + pw[y1] * x2) % m;
              int y3 = (y1 + y2) % ell;
              g->mul[x1*ell+y1][x2*ell+y2] = (uint8_t)(x3*ell + y3);
          }
    return group_verify(g);
}

static int grp_dihedral(FiniteGroup *g, int m) {
    int ok = grp_semidirect(g, m, 2, m - 1);
    if (ok) snprintf(g->name, sizeof(g->name), "D_%d", m);
    return ok;
}

static int grp_direct(FiniteGroup *out, const FiniteGroup *g1, const FiniteGroup *g2, const char *label) {
    int L1 = g1->order, L2 = g2->order;
    if (L1 * L2 > MAX_G) return 0;
    out->order = L1 * L2;
    snprintf(out->name, sizeof(out->name), "%s", label);
    for (int a1 = 0; a1 < L1; ++a1)
      for (int a2 = 0; a2 < L2; ++a2)
        for (int b1 = 0; b1 < L1; ++b1)
          for (int b2 = 0; b2 < L2; ++b2)
            out->mul[a1*L2+a2][b1*L2+b2] = (uint8_t)(g1->mul[a1][b1]*L2 + g2->mul[a2][b2]);
    return group_verify(out);
}

/* Permutation group builder for S_4 (24), A_4 (12), A_5 (60) */
static int perm_parity(const int *p, int n) {
    int inv = 0;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (p[i] > p[j]) ++inv;
    return inv & 1;
}

static int grp_perm(FiniteGroup *g, int n, int even_only, const char *label) {
    int perms[120][5];
    int cnt = 0;
    int p[5];
    for (int i = 0; i < n; ++i) p[i] = i;
    while (1) {
        if (!even_only || perm_parity(p, n) == 0) {
            for (int i = 0; i < n; ++i) perms[cnt][i] = p[i];
            ++cnt;
        }
        /* next_permutation */
        int i = n - 2;
        while (i >= 0 && p[i] >= p[i + 1]) --i;
        if (i < 0) break;
        int j = n - 1;
        while (p[j] <= p[i]) --j;
        int t = p[i]; p[i] = p[j]; p[j] = t;
        for (int l = i + 1, r = n - 1; l < r; ++l, --r) { t = p[l]; p[l] = p[r]; p[r] = t; }
    }
    if (cnt > MAX_G) return 0;
    g->order = cnt;
    snprintf(g->name, sizeof(g->name), "%s", label);
    for (int a = 0; a < cnt; ++a) {
        for (int b = 0; b < cnt; ++b) {
            int prod[5];
            for (int i = 0; i < n; ++i) prod[i] = perms[a][perms[b][i]];
            int idx = -1;
            for (int c = 0; c < cnt; ++c) {
                int same = 1;
                for (int i = 0; i < n; ++i) if (perms[c][i] != prod[i]) { same = 0; break; }
                if (same) { idx = c; break; }
            }
            g->mul[a][b] = (uint8_t)idx;
        }
    }
    return group_verify(g);
}

/* SL(2, 3) of order 24 */
static int grp_sl2_3(FiniteGroup *g) {
    int mats[24][4];
    int cnt = 0;
    /* Put identity first! */
    mats[cnt][0]=1; mats[cnt][1]=0; mats[cnt][2]=0; mats[cnt][3]=1; ++cnt;
    for (int a=0;a<3;++a) for (int b=0;b<3;++b) for (int c=0;c<3;++c) for (int d=0;d<3;++d) {
        if (a==1 && b==0 && c==0 && d==1) continue;
        if ((a*d - b*c + 9) % 3 == 1) {
            mats[cnt][0]=a; mats[cnt][1]=b; mats[cnt][2]=c; mats[cnt][3]=d; ++cnt;
        }
    }
    g->order = cnt;
    snprintf(g->name, sizeof(g->name), "SL2_3");
    for (int i=0;i<cnt;++i) for (int j=0;j<cnt;++j) {
        int r0 = (mats[i][0]*mats[j][0] + mats[i][1]*mats[j][2]) % 3;
        int r1 = (mats[i][0]*mats[j][1] + mats[i][1]*mats[j][3]) % 3;
        int r2 = (mats[i][2]*mats[j][0] + mats[i][3]*mats[j][2]) % 3;
        int r3 = (mats[i][2]*mats[j][1] + mats[i][3]*mats[j][3]) % 3;
        int idx = -1;
        for (int k=0;k<cnt;++k)
            if (mats[k][0]==r0 && mats[k][1]==r1 && mats[k][2]==r2 && mats[k][3]==r3) { idx=k; break; }
        g->mul[i][j] = (uint8_t)idx;
    }
    return group_verify(g);
}

/* Heisenberg group over Z_3 (order 27) */
static int grp_heis3(FiniteGroup *g) {
    g->order = 27;
    snprintf(g->name, sizeof(g->name), "Heis3");
    for (int a1=0;a1<3;++a1) for (int b1=0;b1<3;++b1) for (int c1=0;c1<3;++c1) {
        int u = (a1*3+b1)*3+c1;
        for (int a2=0;a2<3;++a2) for (int b2=0;b2<3;++b2) for (int c2=0;c2<3;++c2) {
            int v = (a2*3+b2)*3+c2;
            int a3 = (a1+a2)%3;
            int b3 = (b1+b2)%3;
            int c3 = (c1+c2+a1*b2)%3;
            g->mul[u][v] = (uint8_t)((a3*3+b3)*3+c3);
        }
    }
    return group_verify(g);
}

/* Quaternion group Q_8 (order 8): 0:1, 1:-1, 2:i, 3:-i, 4:j, 5:-j, 6:k, 7:-k */
static int grp_q8(FiniteGroup *g) {
    static const uint8_t T[8][8] = {
        {0,1,2,3,4,5,6,7},
        {1,0,3,2,5,4,7,6},
        {2,3,1,0,6,7,5,4},
        {3,2,0,1,7,6,4,5},
        {4,5,7,6,1,0,2,3},
        {5,4,6,7,0,1,3,2},
        {6,7,4,5,3,2,1,0},
        {7,6,5,4,2,3,0,1}
    };
    g->order = 8;
    snprintf(g->name, sizeof(g->name), "Q8");
    memcpy(g->mul, T, sizeof(T));
    return group_verify(g);
}

typedef struct {
    int n, mx, mz;
    Bits256 hx[MAX_M], hz[MAX_M];
    /* Orbit decomposition of 0..n-1 under exact automorphism group */
    int num_orbits;
    int orbit_rep[MAX_N];
    Bits256 orbit_mask[MAX_N];
} CSSCode;

static void build_2bga_with_orbits(CSSCode *code, const FiniteGroup *g,
                                   const int *sa, int wa, const int *sb, int wb) {
    int L = g->order;
    code->n = 2 * L;
    code->mx = L;
    code->mz = L;
    for (int r = 0; r < L; ++r) { b_zero(&code->hx[r]); b_zero(&code->hz[r]); }
    for (int x = 0; x < L; ++x) {
        for (int i = 0; i < wa; ++i) {
            int y = g->mul[g->inv[sa[i]]][x];
            b_flip(&code->hx[x], y);
            b_flip(&code->hz[y], L + x);
        }
        for (int j = 0; j < wb; ++j) {
            int y = g->mul[x][g->inv[sb[j]]];
            b_flip(&code->hx[x], L + y);
            b_flip(&code->hz[y], x);
        }
    }

    /* Compute EXACT automorphism subgroup C_G(a) x C_G(b):
     * u in C_G(a) iff {u * a_i} == {a_i * u} (as mod-2 set).
     * v in C_G(b) iff {b_j * v} == {v * b_j} (as mod-2 set).
     * Action on G: x -> u * x * v (simultaneously on Block 1 and Block 2). */
    int ca[MAX_G], nca = 0, cb[MAX_G], ncb = 0;
    for (int u = 0; u < L; ++u) {
        Bits256 lhs, rhs;
        b_zero(&lhs); b_zero(&rhs);
        for (int i = 0; i < wa; ++i) {
            b_flip(&lhs, g->mul[u][sa[i]]);
            b_flip(&rhs, g->mul[sa[i]][u]);
        }
        if (b_eq(&lhs, &rhs)) ca[nca++] = u;
    }
    for (int v = 0; v < L; ++v) {
        Bits256 lhs, rhs;
        b_zero(&lhs); b_zero(&rhs);
        for (int j = 0; j < wb; ++j) {
            b_flip(&lhs, g->mul[sb[j]][v]);
            b_flip(&rhs, g->mul[v][sb[j]]);
        }
        if (b_eq(&lhs, &rhs)) cb[ncb++] = v;
    }

    /* Partition 0..L-1 into orbits under x -> u * x * v (same orbits on Block 1 and Block 2). */
    int seen[MAX_G];
    memset(seen, 0, sizeof(seen));
    code->num_orbits = 0;
    for (int blk = 0; blk < 2; ++blk) {
        memset(seen, 0, sizeof(seen));
        for (int x = 0; x < L; ++x) {
            if (seen[x]) continue;
            int oi = code->num_orbits++;
            code->orbit_rep[oi] = blk * L + x;
            b_zero(&code->orbit_mask[oi]);
            int q[MAX_G], qh = 0, qt = 0;
            seen[x] = 1;
            q[qt++] = x;
            b_set(&code->orbit_mask[oi], blk * L + x);
            while (qh < qt) {
                int cur = q[qh++];
                for (int i = 0; i < nca; ++i) {
                    int nx = g->mul[ca[i]][cur];
                    if (!seen[nx]) {
                        seen[nx] = 1; q[qt++] = nx;
                        b_set(&code->orbit_mask[oi], blk * L + nx);
                    }
                }
                for (int j = 0; j < ncb; ++j) {
                    int nx = g->mul[cur][cb[j]];
                    if (!seen[nx]) {
                        seen[nx] = 1; q[qt++] = nx;
                        b_set(&code->orbit_mask[oi], blk * L + nx);
                    }
                }
            }
        }
    }
}

/* Fast rank only (no back-substitution needed!) for screening */
static int fast_f2_rank(const Bits256 *rows_in, int nrows, int ncols) {
    Bits256 m[MAX_M];
    for (int i = 0; i < nrows; ++i) m[i] = rows_in[i];
    int r = 0;
    for (int col = 0; col < ncols && r < nrows; ++col) {
        int piv = -1;
        for (int i = r; i < nrows; ++i) {
            if (b_get(&m[i], col)) { piv = i; break; }
        }
        if (piv < 0) continue;
        if (piv != r) { Bits256 t = m[r]; m[r] = m[piv]; m[piv] = t; }
        for (int i = r + 1; i < nrows; ++i) {
            if (b_get(&m[i], col)) b_xor_inplace(&m[i], &m[r]);
        }
        ++r;
    }
    return r;
}

/* Fast check: does H have any 4-cycle? (i.e. two rows sharing >= 2 columns) -> O(m^2) bit-AND! */
static inline int has_girth_4(const Bits256 *h, int m) {
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            int ov = __builtin_popcountll(h[i].w[0] & h[j].w[0]) +
                     __builtin_popcountll(h[i].w[1] & h[j].w[1]) +
                     __builtin_popcountll(h[i].w[2] & h[j].w[2]) +
                     __builtin_popcountll(h[i].w[3] & h[j].w[3]);
            if (ov >= 2) return 1;
        }
    }
    return 0;
}

static int exact_tanner_girth(const Bits256 *h, int m, int n) {
    if (has_girth_4(h, m)) return 4;
    int adj[MAX_M + MAX_N][16];
    int deg[MAX_M + MAX_N];
    int V = m + n;
    for (int i = 0; i < V; ++i) deg[i] = 0;
    for (int r = 0; r < m; ++r) {
        for (int c = 0; c < n; ++c) {
            if (b_get(&h[r], c)) {
                if (deg[r] < 16) adj[r][deg[r]++] = m + c;
                if (deg[m + c] < 16) adj[m + c][deg[m + c]++] = r;
            }
        }
    }
    int best = 1000;
    int dist[MAX_M + MAX_N], par[MAX_M + MAX_N], q[MAX_M + MAX_N];
    for (int s = 0; s < m; ++s) {
        for (int i = 0; i < V; ++i) { dist[i] = -1; par[i] = -1; }
        int qh = 0, qt = 0;
        dist[s] = 0; q[qt++] = s;
        while (qh < qt) {
            int u = q[qh++];
            if (dist[u] * 2 >= best) break;
            for (int e = 0; e < deg[u]; ++e) {
                int v = adj[u][e];
                if (dist[v] == -1) { dist[v] = dist[u] + 1; par[v] = u; q[qt++] = v; }
                else if (par[u] != v) {
                    int cyc = dist[u] + dist[v] + 1;
                    if (cyc < best) best = cyc;
                }
            }
        }
        if (best == 6) return 6;
    }
    return best == 1000 ? 0 : best;
}

static int f2_rref(const Bits256 *rows_in, int nrows, int ncols,
                   Bits256 *rref_out, int *piv_col_out) {
    for (int i = 0; i < nrows; ++i) rref_out[i] = rows_in[i];
    int r = 0;
    for (int col = 0; col < ncols && r < nrows; ++col) {
        int piv = -1;
        for (int i = r; i < nrows; ++i) {
            if (b_get(&rref_out[i], col)) { piv = i; break; }
        }
        if (piv < 0) continue;
        if (piv != r) { Bits256 t = rref_out[r]; rref_out[r] = rref_out[piv]; rref_out[piv] = t; }
        for (int i = 0; i < nrows; ++i) {
            if (i != r && b_get(&rref_out[i], col)) b_xor_inplace(&rref_out[i], &rref_out[r]);
        }
        piv_col_out[r] = col;
        ++r;
    }
    return r;
}

static int f2_kernel_basis(const Bits256 *h, int nrows, int ncols, Bits256 *ker_out) {
    Bits256 rref[MAX_M];
    int piv_col[MAX_M];
    int is_piv[MAX_N];
    memset(is_piv, 0, sizeof(is_piv));
    int rk = f2_rref(h, nrows, ncols, rref, piv_col);
    for (int i = 0; i < rk; ++i) is_piv[piv_col[i]] = 1;
    int kdim = 0;
    for (int f = 0; f < ncols; ++f) {
        if (is_piv[f]) continue;
        Bits256 v; b_zero(&v); b_set(&v, f);
        for (int i = 0; i < rk; ++i) if (b_get(&rref[i], f)) b_set(&v, piv_col[i]);
        ker_out[kdim++] = v;
    }
    return kdim;
}

static int build_logical_dual(const Bits256 *hx, int mx, const Bits256 *hz, int mz, int n,
                              Bits256 *lx_out, int *rx_out, int *rz_out) {
    Bits256 rref_x[MAX_M], rref_z[MAX_M];
    int piv_x[MAX_M], piv_z[MAX_M];
    int rx = f2_rref(hx, mx, n, rref_x, piv_x);
    int rz = f2_rref(hz, mz, n, rref_z, piv_z);
    *rx_out = rx; *rz_out = rz;
    int k = n - rx - rz;
    if (k <= 0) return k;
    Bits256 ker_z[MAX_N];
    int kz_dim = f2_kernel_basis(hz, mz, n, ker_z);
    Bits256 aug[MAX_M]; int aug_piv[MAX_M]; int aug_rk = rx;
    for (int i = 0; i < rx; ++i) { aug[i] = rref_x[i]; aug_piv[i] = piv_x[i]; }
    int found = 0;
    for (int idx = 0; idx < kz_dim && found < k; ++idx) {
        Bits256 v = ker_z[idx], red = v;
        for (int i = 0; i < aug_rk; ++i) if (b_get(&red, aug_piv[i])) b_xor_inplace(&red, &aug[i]);
        if (!b_is_zero(&red)) {
            lx_out[found++] = v;
            int p = -1;
            for (int c = 0; c < n; ++c) if (b_get(&red, c)) { p = c; break; }
            for (int i = 0; i < aug_rk; ++i) if (b_get(&aug[i], p)) b_xor_inplace(&aug[i], &red);
            aug[aug_rk] = red; aug_piv[aug_rk] = p; ++aug_rk;
        }
    }
    return found;
}

static inline int is_nontrivial_logical(const Bits256 *v, const Bits256 *lx, int k) {
    for (int i = 0; i < k; ++i) if (b_dot(v, &lx[i])) return 1;
    return 0;
}

static int find_logical_ub(const Bits256 *hx, int mx, int n,
                           const Bits256 *lx, int k, int trials,
                           uint64_t seed, Bits256 *best_vec) {
    int best_w = n + 1;
    b_zero(best_vec);
    uint64_t st = seed ? seed : 0xCAFEBABE12345678ULL;
    int perm[MAX_N];
    Bits256 rref[MAX_M];
    int piv_col[MAX_M];
    int is_piv[MAX_N];
    Bits256 ker[MAX_N];

    for (int tr = 0; tr < trials; ++tr) {
        for (int i = 0; i < n; ++i) perm[i] = i;
        if (tr > 0) {
            for (int i = n - 1; i > 0; --i) {
                int j = (int)(xs64(&st) % (uint64_t)(i + 1));
                int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
            }
        }
        for (int i = 0; i < mx; ++i) rref[i] = hx[i];
        int rk = 0;
        memset(is_piv, 0, sizeof(is_piv));
        for (int pi = 0; pi < n && rk < mx; ++pi) {
            int col = perm[pi];
            int piv = -1;
            for (int i = rk; i < mx; ++i) if (b_get(&rref[i], col)) { piv = i; break; }
            if (piv < 0) continue;
            if (piv != rk) { Bits256 t = rref[rk]; rref[rk] = rref[piv]; rref[piv] = t; }
            for (int i = 0; i < mx; ++i) if (i != rk && b_get(&rref[i], col)) b_xor_inplace(&rref[i], &rref[rk]);
            piv_col[rk] = col; is_piv[col] = 1; ++rk;
        }
        int kdim = 0;
        for (int pi = 0; pi < n; ++pi) {
            int f = perm[pi];
            if (is_piv[f]) continue;
            Bits256 v; b_zero(&v); b_set(&v, f);
            for (int i = 0; i < rk; ++i) if (b_get(&rref[i], f)) b_set(&v, piv_col[i]);
            ker[kdim++] = v;
            int w = b_popcount(&v);
            if (w < best_w && is_nontrivial_logical(&v, lx, k)) { best_w = w; *best_vec = v; }
        }
        for (int a = 0; a < kdim; ++a) {
            if (b_popcount(&ker[a]) >= best_w + 4) continue;
            for (int b = a + 1; b < kdim; ++b) {
                if (b_popcount(&ker[b]) >= best_w + 4) continue;
                Bits256 v = ker[a]; b_xor_inplace(&v, &ker[b]);
                int w = b_popcount(&v);
                if (w < best_w && is_nontrivial_logical(&v, lx, k)) { best_w = w; *best_vec = v; }
            }
        }
    }
    return best_w;
}

typedef struct {
    int n, m, k, max_col_w;
    Bits256 cols[MAX_N], rows[MAX_M], lx[MAX_N];
    int row_cols[MAX_M][16], row_len[MAX_M];
    int h_head[HASH_SIZE], h_next[MAX_N];
    int target_wt;
    uint64_t node_limit, nodes;
    int found, truncated;
    Bits256 witness;
} ExactDistCtx;

static void edc_init(ExactDistCtx *ctx, const Bits256 *hx, int m, int n,
                     const Bits256 *lx, int k) {
    ctx->n = n; ctx->m = m; ctx->k = k; ctx->max_col_w = 0;
    for (int i = 0; i < k; ++i) ctx->lx[i] = lx[i];
    for (int c = 0; c < n; ++c) b_zero(&ctx->cols[c]);
    for (int r = 0; r < m; ++r) {
        ctx->rows[r] = hx[r]; ctx->row_len[r] = 0;
        for (int c = 0; c < n; ++c) {
            if (b_get(&hx[r], c)) {
                b_set(&ctx->cols[c], r);
                if (ctx->row_len[r] < 16) ctx->row_cols[r][ctx->row_len[r]++] = c;
            }
        }
    }
    for (int i = 0; i < HASH_SIZE; ++i) ctx->h_head[i] = -1;
    for (int c = 0; c < n; ++c) {
        int cw = b_popcount(&ctx->cols[c]);
        if (cw > ctx->max_col_w) ctx->max_col_w = cw;
        uint32_t h = b_hash(&ctx->cols[c]);
        ctx->h_next[c] = ctx->h_head[h];
        ctx->h_head[h] = c;
    }
}

static void edc_dfs(ExactDistCtx *ctx, int wt, const Bits256 *cur,
                    const Bits256 *syn, const Bits256 *forbid) {
    if (ctx->found || ctx->truncated) return;
    if (++ctx->nodes > ctx->node_limit) { ctx->truncated = 1; return; }
    int u = b_popcount(syn);
    if (u == 0) {
        if (is_nontrivial_logical(cur, ctx->lx, ctx->k)) { ctx->found = 1; ctx->witness = *cur; }
        return;
    }
    int rem = ctx->target_wt - wt;
    if (rem <= 0 || u > rem * ctx->max_col_w) return;
    if (rem == 1) {
        uint32_t h = b_hash(syn);
        for (int c = ctx->h_head[h]; c != -1; c = ctx->h_next[c]) {
            if (!b_get(forbid, c) && b_eq(&ctx->cols[c], syn)) {
                Bits256 cand = *cur; b_set(&cand, c);
                if (is_nontrivial_logical(&cand, ctx->lx, ctx->k)) { ctx->found = 1; ctx->witness = cand; return; }
            }
        }
        return;
    }
    int best_r = -1, best_cnt = 1000, best_cands[16];
    for (int wd = 0; wd < WORDS; ++wd) {
        uint64_t mask = syn->w[wd];
        while (mask) {
            int bit = __builtin_ctzll(mask);
            mask &= mask - 1ULL;
            int r = (wd << 6) + bit;
            int cnt = 0, tmp[16], rl = ctx->row_len[r];
            for (int i = 0; i < rl; ++i) {
                int c = ctx->row_cols[r][i];
                if (!b_get(forbid, c)) tmp[cnt++] = c;
            }
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt; best_r = r;
                for (int i = 0; i < cnt; ++i) best_cands[i] = tmp[i];
                if (best_cnt == 1) goto chosen;
            }
        }
    }
chosen:
    if (best_r < 0) return;
    if (rem == 2) {
        Bits256 lf = *forbid;
        for (int i = 0; i < best_cnt; ++i) {
            int c1 = best_cands[i]; b_set(&lf, c1);
            Bits256 syn2 = *syn; b_xor_inplace(&syn2, &ctx->cols[c1]);
            if (b_is_zero(&syn2)) {
                Bits256 cand = *cur; b_set(&cand, c1);
                if (is_nontrivial_logical(&cand, ctx->lx, ctx->k)) { ctx->found = 1; ctx->witness = cand; return; }
                continue;
            }
            if (b_popcount(&syn2) <= ctx->max_col_w) {
                uint32_t h = b_hash(&syn2);
                for (int c2 = ctx->h_head[h]; c2 != -1; c2 = ctx->h_next[c2]) {
                    if (!b_get(&lf, c2) && b_eq(&ctx->cols[c2], &syn2)) {
                        Bits256 cand = *cur; b_set(&cand, c1); b_set(&cand, c2);
                        if (is_nontrivial_logical(&cand, ctx->lx, ctx->k)) { ctx->found = 1; ctx->witness = cand; return; }
                    }
                }
            }
        }
        return;
    }
    Bits256 lf = *forbid;
    for (int i = 0; i < best_cnt; ++i) {
        int c = best_cands[i]; b_set(&lf, c);
        Bits256 nc = *cur; b_set(&nc, c);
        Bits256 ns = *syn; b_xor_inplace(&ns, &ctx->cols[c]);
        edc_dfs(ctx, wt + 1, &nc, &ns, &lf);
        if (ctx->found || ctx->truncated) return;
    }
}

typedef struct {
    int d_lb, d_ub, exact;
    uint64_t nodes;
    Bits256 witness;
} DistResult;

static DistResult certify_dist_orbits(const Bits256 *hx, int m, int n,
                                      const Bits256 *lx, int k,
                                      int num_orbits, const int *orbit_rep,
                                      const Bits256 *orbit_mask,
                                      int ub_trials, uint64_t node_limit, uint64_t seed) {
    DistResult res; memset(&res, 0, sizeof(res));
    if (k <= 0) return res;
    res.d_ub = find_logical_ub(hx, m, n, lx, k, ub_trials, seed, &res.witness);
    res.d_lb = 1;
    ExactDistCtx ctx;
    edc_init(&ctx, hx, m, n, lx, k);
    ctx.node_limit = node_limit; ctx.nodes = 0;

    for (int t = 1; t < res.d_ub; ++t) {
        ctx.target_wt = t; ctx.found = 0; ctx.truncated = 0;
        Bits256 prior_orbits; b_zero(&prior_orbits);
        for (int oi = 0; oi < num_orbits; ++oi) {
            int q0 = orbit_rep[oi];
            Bits256 cur; b_zero(&cur); b_set(&cur, q0);
            Bits256 forb = prior_orbits; b_set(&forb, q0);
            edc_dfs(&ctx, 1, &cur, &ctx.cols[q0], &forb);
            if (ctx.found || ctx.truncated) break;
            for (int w = 0; w < WORDS; ++w) prior_orbits.w[w] |= orbit_mask[oi].w[w];
        }
        if (ctx.found) {
            res.d_lb = res.d_ub = t; res.witness = ctx.witness; res.exact = 1; res.nodes = ctx.nodes;
            return res;
        }
        if (ctx.truncated) {
            res.d_lb = t; res.exact = 0; res.nodes = ctx.nodes;
            return res;
        }
        res.d_lb = t + 1;
    }
    res.d_lb = res.d_ub; res.exact = 1; res.nodes = ctx.nodes;
    return res;
}

static void pick_distinct(uint64_t *st, int L, int w, int *out, int structured_mode, const FiniteGroup *g) {
    out[0] = 0; /* WLOG 1 in S_A, 1 in S_B */
    if (structured_mode) {
        /* Subgroup-biased: pick an element a and include powers a, a^2 or pair with another element */
        int x = 1 + (int)(xs64(st) % (uint64_t)(L - 1));
        int x2 = g->mul[x][x];
        out[1] = x;
        int cur = 2;
        if (w >= 3 && x2 != 0 && x2 != x && (xs64(st) & 1ULL)) {
            out[cur++] = x2;
        }
        while (cur < w) {
            int y = 1 + (int)(xs64(st) % (uint64_t)(L - 1));
            int dup = 0;
            for (int i = 0; i < cur; ++i) if (out[i] == y) { dup = 1; break; }
            if (!dup) out[cur++] = y;
        }
    } else {
        int cur = 1;
        while (cur < w) {
            int y = 1 + (int)(xs64(st) % (uint64_t)(L - 1));
            int dup = 0;
            for (int i = 0; i < cur; ++i) if (out[i] == y) { dup = 1; break; }
            if (!dup) out[cur++] = y;
        }
    }
}

static void sweep_group(const FiniteGroup *g, int wa, int wb, int samples, uint64_t seed) {
    int L = g->order;
    int n = 2 * L;
    int w = wa + wb;
    uint64_t st = seed;
    int sa[8], sb[8];
    CSSCode code;

    int best_score = 0; /* k * d_lb^2 */
    int best_k = 0, best_dub = 0;
    int best_k_g6 = 0;
    int count_kpos = 0, count_g6 = 0, count_screened = 0;

    /* Also track top-3 distinct (k, d) Pareto winners per group! */
    typedef struct {
        int k, dlb, dub, exact, girth, orbits, dx_lb, dx_ub, dz_lb, dz_ub;
        int sa[8], sb[8];
    } Cand;
    Cand top[4];
    int ntop = 0;

    for (int it = 0; it < samples; ++it) {
        int mode_a = (it & 1);
        int mode_b = ((it >> 1) & 1);
        pick_distinct(&st, L, wa, sa, mode_a, g);
        pick_distinct(&st, L, wb, sb, mode_b, g);

        /* Fast matrix build without orbits first */
        for (int r = 0; r < L; ++r) { b_zero(&code.hx[r]); }
        for (int x = 0; x < L; ++x) {
            for (int i = 0; i < wa; ++i) b_flip(&code.hx[x], g->mul[g->inv[sa[i]]][x]);
            for (int j = 0; j < wb; ++j) b_flip(&code.hx[x], L + g->mul[x][g->inv[sb[j]]]);
        }
        if (has_girth_4(code.hx, L)) continue;

        /* Build H_Z too */
        for (int r = 0; r < L; ++r) { b_zero(&code.hz[r]); }
        for (int x = 0; x < L; ++x) {
            for (int i = 0; i < wa; ++i) b_flip(&code.hz[g->mul[g->inv[sa[i]]][x]], L + x);
            for (int j = 0; j < wb; ++j) b_flip(&code.hz[g->mul[x][g->inv[sb[j]]]], x);
        }
        if (!g->is_abelian && has_girth_4(code.hz, L)) continue;

        ++count_g6;
        int rx = fast_f2_rank(code.hx, L, n);
        int rz = g->is_abelian ? rx : fast_f2_rank(code.hz, L, n);
        int k = n - rx - rz;
        if (k <= 0) continue;
        ++count_kpos;
        if (k > best_k_g6) best_k_g6 = k;

        /* Filter out tiny k unless small n */
        int min_k = (n >= 120) ? 8 : (n >= 72 ? 6 : 4);
        if (k < min_k) continue;
        ++count_screened;

        /* Build full orbits + logical duals */
        build_2bga_with_orbits(&code, g, sa, wa, sb, wb);
        Bits256 lx[MAX_N], lz[MAX_N];
        int rx2 = 0, rz2 = 0;
        int kx = build_logical_dual(code.hx, L, code.hz, L, n, lx, &rx2, &rz2);
        int kz = g->is_abelian ? kx : build_logical_dual(code.hz, L, code.hx, L, n, lz, &rz2, &rx2);
        if (kx != k || kz != k) continue;

        /* Fast 16-trial RREF UB screen first! */
        Bits256 tmpw;
        int dub_z = find_logical_ub(code.hx, L, n, lx, k, 20, st ^ 0x1111ULL, &tmpw);
        int dub_x = g->is_abelian ? dub_z : find_logical_ub(code.hz, L, n, lz, k, 20, st ^ 0x2222ULL, &tmpw);
        int dub_fast = dub_z < dub_x ? dub_z : dub_x;

        /* Require promising figure of merit k * d^2 / n >= threshold before exact B&B */
        int f_num = k * dub_fast * dub_fast;
        int f_min = (w == 6) ? (5 * n) : (8 * n);
        if (f_num < f_min && f_num <= best_score) continue;

        /* Exact distance certification (with bounded node budget 8,000,000 for sweep) */
        DistResult dz = certify_dist_orbits(code.hx, L, n, lx, k,
                                            code.num_orbits, code.orbit_rep, code.orbit_mask,
                                            64, 8000000ULL, st ^ 0x3333ULL);
        DistResult dx = g->is_abelian ? dz :
                        certify_dist_orbits(code.hz, L, n, lz, k,
                                            code.num_orbits, code.orbit_rep, code.orbit_mask,
                                            64, 8000000ULL, st ^ 0x4444ULL);
        int dlb = dz.d_lb < dx.d_lb ? dz.d_lb : dx.d_lb;
        int dub = dz.d_ub < dx.d_ub ? dz.d_ub : dx.d_ub;
        int ex = dz.exact && dx.exact;
        int sc = k * dlb * dlb;

        if (sc > best_score || (sc == best_score && k * dub * dub > best_k * best_dub * best_dub)) {
            best_score = sc;
            best_k = k; best_dub = dub;
        }
        /* Keep Pareto candidates with distinct k or higher d */
        if (sc >= f_min || ntop == 0) {
            int replace = -1, dup = 0;
            for (int i = 0; i < ntop; ++i) {
                if (top[i].k == k && top[i].dlb == dlb && top[i].dub == dub) { dup = 1; break; }
                if (top[i].k == k && (dlb > top[i].dlb || (dlb == top[i].dlb && dub > top[i].dub))) { replace = i; break; }
            }
            if (!dup) {
                int slot = replace;
                if (slot < 0 && ntop < 4) slot = ntop++;
                else if (slot < 0) {
                    int min_i = 0;
                    for (int i = 1; i < ntop; ++i)
                        if (top[i].k * top[i].dlb * top[i].dlb < top[min_i].k * top[min_i].dlb * top[min_i].dlb) min_i = i;
                    if (sc > top[min_i].k * top[min_i].dlb * top[min_i].dlb) slot = min_i;
                }
                if (slot >= 0) {
                    int gx = exact_tanner_girth(code.hx, L, n);
                    int gz = g->is_abelian ? gx : exact_tanner_girth(code.hz, L, n);
                    top[slot].k = k; top[slot].dlb = dlb; top[slot].dub = dub; top[slot].exact = ex;
                    top[slot].girth = gx < gz ? gx : gz; top[slot].orbits = code.num_orbits;
                    top[slot].dx_lb = dx.d_lb; top[slot].dx_ub = dx.d_ub;
                    top[slot].dz_lb = dz.d_lb; top[slot].dz_ub = dz.d_ub;
                    for (int i = 0; i < wa; ++i) top[slot].sa[i] = sa[i];
                    for (int i = 0; i < wb; ++i) top[slot].sb[i] = sb[i];
                }
            }
        }
    }

    if (best_score > 0) {
        for (int ti = 0; ti < ntop; ++ti) {
            Cand *c = &top[ti];
            int f_lb_x100 = (c->k * c->dlb * c->dlb * 100) / n;
            int f_ub_x100 = (c->k * c->dub * c->dub * 100) / n;
            printf("HIT | %-14s | ab=%d | n=%3d w=%d | k=%2d | d=[%2d,%2d]%s (dX=[%d,%d] dZ=[%d,%d]) | "
                   "g=%d | orb=%2d | kd2/n=[%2d.%02d,%2d.%02d] | sa=[",
                   g->name, g->is_abelian, n, w, c->k, c->dlb, c->dub, c->exact ? "*" : "?",
                   c->dx_lb, c->dx_ub, c->dz_lb, c->dz_ub, c->girth, c->orbits,
                   f_lb_x100/100, f_lb_x100%100, f_ub_x100/100, f_ub_x100%100);
            for (int i = 0; i < wa; ++i) printf("%s%d", i?",":"", c->sa[i]);
            printf("] sb=[");
            for (int i = 0; i < wb; ++i) printf("%s%d", i?",":"", c->sb[i]);
            printf("]\n");
        }
        fflush(stdout);
    } else {
        printf("NONE| %-14s | ab=%d | n=%3d w=%d | g6=%d kpos=%d maxk=%d scr=%d\n",
               g->name, g->is_abelian, n, w, count_g6, count_kpos, best_k_g6, count_screened);
        fflush(stdout);
    }
}

int main(int argc, char **argv) {
    int shard = 0, nshards = 1, samples_w6 = 4000, samples_w8 = 2500;
    if (argc >= 3) { shard = atoi(argv[1]); nshards = atoi(argv[2]); }
    if (argc >= 4) samples_w6 = atoi(argv[3]);
    if (argc >= 5) samples_w8 = atoi(argv[4]);

    FiniteGroup groups[64];
    int ng = 0;
    FiniteGroup a4, s4, sl23, q8, z2, z3, z4, z5, z6, z7, z8, z9, d3, d4, d6, d9, d12, d18, heis3;
    grp_perm(&a4, 4, 1, "A4");
    grp_perm(&s4, 4, 0, "S4");
    grp_sl2_3(&sl23);
    grp_q8(&q8);
    grp_heis3(&heis3);
    grp_cyclic(&z2, 2); grp_cyclic(&z3, 3); grp_cyclic(&z4, 4); grp_cyclic(&z5, 5);
    grp_cyclic(&z6, 6); grp_cyclic(&z7, 7); grp_cyclic(&z8, 8); grp_cyclic(&z9, 9);
    grp_dihedral(&d3, 3); grp_dihedral(&d4, 4); grp_dihedral(&d6, 6);
    grp_dihedral(&d9, 9); grp_dihedral(&d12, 12); grp_dihedral(&d18, 18);

    /* Abelian BB, GB, Trivariate */
    if (grp_bb(&groups[ng], 6, 6)) ++ng;        /* n=72 */
    if (grp_bb(&groups[ng], 15, 3)) ++ng;       /* n=90 */
    if (grp_bb(&groups[ng], 8, 6)) ++ng;        /* n=96 */
    if (grp_bb(&groups[ng], 9, 6)) ++ng;        /* n=108 */
    if (grp_bb(&groups[ng], 10, 6)) ++ng;       /* n=120 */
    if (grp_bb(&groups[ng], 12, 6)) ++ng;       /* n=144 */
    if (grp_bb(&groups[ng], 15, 6)) ++ng;       /* n=180 */
    if (grp_bb(&groups[ng], 16, 6)) ++ng;       /* n=192 */
    if (grp_cyclic(&groups[ng], 36)) ++ng;      /* n=72 */
    if (grp_cyclic(&groups[ng], 48)) ++ng;      /* n=96 */
    if (grp_cyclic(&groups[ng], 54)) ++ng;      /* n=108 */
    if (grp_cyclic(&groups[ng], 60)) ++ng;      /* n=120 */
    if (grp_cyclic(&groups[ng], 63)) ++ng;      /* n=126 */
    if (grp_cyclic(&groups[ng], 72)) ++ng;      /* n=144 */
    if (grp_cyclic(&groups[ng], 84)) ++ng;      /* n=168 */
    if (grp_cyclic(&groups[ng], 90)) ++ng;      /* n=180 */
    if (grp_triv(&groups[ng], 2, 3, 6)) ++ng;   /* n=72 */
    if (grp_triv(&groups[ng], 2, 4, 6)) ++ng;   /* n=96 */
    if (grp_triv(&groups[ng], 3, 3, 6)) ++ng;   /* n=108 */
    if (grp_triv(&groups[ng], 2, 6, 6)) ++ng;   /* n=144 */
    if (grp_triv(&groups[ng], 3, 4, 6)) ++ng;   /* n=144 */

    /* NON-ABELIAN Dihedral & Direct Products */
    if (grp_dihedral(&groups[ng], 12)) ++ng;    /* n=48 */
    if (grp_dihedral(&groups[ng], 18)) ++ng;    /* n=72 */
    if (grp_dihedral(&groups[ng], 24)) ++ng;    /* n=96 */
    if (grp_dihedral(&groups[ng], 27)) ++ng;    /* n=108 */
    if (grp_dihedral(&groups[ng], 30)) ++ng;    /* n=120 */
    if (grp_dihedral(&groups[ng], 36)) ++ng;    /* n=144 */
    if (grp_dihedral(&groups[ng], 45)) ++ng;    /* n=180 */
    if (grp_direct(&groups[ng], &d3, &d3, "D3xD3")) ++ng;       /* n=72 */
    if (grp_direct(&groups[ng], &d3, &d4, "D3xD4")) ++ng;       /* n=96 */
    if (grp_direct(&groups[ng], &d3, &d6, "D3xD6")) ++ng;       /* n=144 */
    if (grp_direct(&groups[ng], &d9, &z2, "D9xZ2")) ++ng;       /* n=72 */
    if (grp_direct(&groups[ng], &d9, &z3, "D9xZ3")) ++ng;       /* n=108 */
    if (grp_direct(&groups[ng], &d12, &z3, "D12xZ3")) ++ng;     /* n=144 */
    if (grp_direct(&groups[ng], &d18, &z2, "D18xZ2")) ++ng;     /* n=144 */

    /* NON-ABELIAN Semidirect Products */
    if (grp_semidirect(&groups[ng], 7, 3, 2)) ++ng;    /* n=42 */
    if (grp_semidirect(&groups[ng], 9, 3, 4)) ++ng;    /* n=54 */
    if (grp_semidirect(&groups[ng], 13, 3, 3)) ++ng;   /* n=78 */
    if (grp_semidirect(&groups[ng], 7, 6, 3)) ++ng;    /* n=84 */
    if (grp_semidirect(&groups[ng], 12, 4, 5)) ++ng;   /* n=96 */
    if (grp_semidirect(&groups[ng], 12, 4, 7)) ++ng;   /* n=96 */
    if (grp_semidirect(&groups[ng], 13, 4, 5)) ++ng;   /* n=104 */
    if (grp_semidirect(&groups[ng], 9, 6, 2)) ++ng;    /* n=108 */
    if (grp_semidirect(&groups[ng], 18, 3, 7)) ++ng;   /* n=108 */
    if (grp_semidirect(&groups[ng], 15, 4, 2)) ++ng;   /* n=120 */
    if (grp_semidirect(&groups[ng], 21, 3, 4)) ++ng;   /* n=126 */
    if (grp_semidirect(&groups[ng], 16, 4, 5)) ++ng;   /* n=128 */
    if (grp_semidirect(&groups[ng], 12, 6, 5)) ++ng;   /* n=144 */
    if (grp_semidirect(&groups[ng], 12, 6, 7)) ++ng;   /* n=144 */
    if (grp_semidirect(&groups[ng], 13, 6, 4)) ++ng;   /* n=156 */
    if (grp_semidirect(&groups[ng], 27, 3, 10)) ++ng;  /* n=162 */
    if (grp_semidirect(&groups[ng], 14, 6, 3)) ++ng;   /* n=168 */
    if (grp_semidirect(&groups[ng], 15, 6, 4)) ++ng;   /* n=180 */

    /* NON-ABELIAN Permutation / Linear / Heisenberg / Quaternion */
    if (grp_perm(&groups[ng], 4, 0, "S4")) ++ng;                 /* n=48 */
    if (grp_direct(&groups[ng], &s4, &z2, "S4xZ2")) ++ng;        /* n=96 */
    if (grp_direct(&groups[ng], &s4, &z3, "S4xZ3")) ++ng;        /* n=144 */
    if (grp_direct(&groups[ng], &a4, &z3, "A4xZ3")) ++ng;        /* n=72 */
    if (grp_direct(&groups[ng], &a4, &z4, "A4xZ4")) ++ng;        /* n=96 */
    if (grp_direct(&groups[ng], &a4, &z5, "A4xZ5")) ++ng;        /* n=120 */
    if (grp_direct(&groups[ng], &a4, &z6, "A4xZ6")) ++ng;        /* n=144 */
    if (grp_perm(&groups[ng], 5, 1, "A5")) ++ng;                 /* n=120 */
    if (grp_direct(&groups[ng], &sl23, &z2, "SL2_3xZ2")) ++ng;   /* n=96 */
    if (grp_direct(&groups[ng], &sl23, &z3, "SL2_3xZ3")) ++ng;   /* n=144 */
    if (grp_direct(&groups[ng], &heis3, &z2, "Heis3xZ2")) ++ng;  /* n=108 */

    for (int gi = shard; gi < ng; gi += nshards) {
        uint64_t base_seed = 0x9E3779B97F4A7C15ULL ^ ((uint64_t)(gi + 1) * 0xBF58476D1CE4E5B9ULL);
        sweep_group(&groups[gi], 3, 3, samples_w6, base_seed ^ 0xA5A5A5A5ULL);
        sweep_group(&groups[gi], 4, 4, samples_w8, base_seed ^ 0x5A5A5A5AULL);
    }
    return 0;
}
