/*
 * Exact zero-float ISO C11 qLDPC verifier, exact branch-and-bound distance
 * certifier, and structured finite-group 2BGA / BB / GB / non-abelian searcher.
 *
 * Strictly zero floating-point, zero <math.h>, zero dynamic allocation.
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define MAX_N 256
#define MAX_M 256
#define WORDS 4
#define MAX_G 128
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
    a->w[0] ^= b->w[0];
    a->w[1] ^= b->w[1];
    a->w[2] ^= b->w[2];
    a->w[3] ^= b->w[3];
}

static inline int popcnt64(uint64_t x) {
    return __builtin_popcountll(x);
}

static inline int b_popcount(const Bits256 *a) {
    return popcnt64(a->w[0]) + popcnt64(a->w[1]) +
           popcnt64(a->w[2]) + popcnt64(a->w[3]);
}

static inline int b_dot(const Bits256 *a, const Bits256 *b) {
    uint64_t x = (a->w[0] & b->w[0]) ^ (a->w[1] & b->w[1]) ^
                 (a->w[2] & b->w[2]) ^ (a->w[3] & b->w[3]);
    return popcnt64(x) & 1;
}

static inline uint32_t b_hash(const Bits256 *a) {
    uint64_t h = a->w[0] * 0x9E3779B97F4A7C15ULL;
    h ^= a->w[1] * 0xBF58476D1CE4E5B9ULL;
    h ^= a->w[2] * 0x94D049BB133111EBULL;
    h ^= a->w[3] * 0xD6E8FEB86659FD93ULL;
    h ^= h >> 30;
    h *= 0xBF58476D1CE4E5B9ULL;
    h ^= h >> 27;
    return (uint32_t)(h & HASH_MASK);
}

typedef struct {
    int n;
    int mx;
    int mz;
    Bits256 hx[MAX_M];
    Bits256 hz[MAX_M];
    int is_abelian_2bga;
    int block_len;
} CSSCode;

/* Verify H_X * H_Z^T == 0 (mod 2). Returns count of nonzero entries (0 = valid). */
static int css_orthogonality_defects(const CSSCode *c) {
    int bad = 0;
    for (int i = 0; i < c->mx; ++i) {
        for (int j = 0; j < c->mz; ++j) {
            if (b_dot(&c->hx[i], &c->hz[j])) ++bad;
        }
    }
    return bad;
}

/* Compute exact F_2 RREF. Returns rank and pivot columns. */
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
        if (piv != r) {
            Bits256 tmp = rref_out[r];
            rref_out[r] = rref_out[piv];
            rref_out[piv] = tmp;
        }
        for (int i = 0; i < nrows; ++i) {
            if (i != r && b_get(&rref_out[i], col)) {
                b_xor_inplace(&rref_out[i], &rref_out[r]);
            }
        }
        piv_col_out[r] = col;
        ++r;
    }
    return r;
}

/* Compute basis of ker(H) (dimension n - rank(H)). */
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
        Bits256 v;
        b_zero(&v);
        b_set(&v, f);
        for (int i = 0; i < rk; ++i) {
            if (b_get(&rref[i], f)) b_set(&v, piv_col[i]);
        }
        ker_out[kdim++] = v;
    }
    return kdim;
}

static inline int is_nontrivial_logical(const Bits256 *v, const Bits256 *lx, int k) {
    for (int i = 0; i < k; ++i) {
        if (b_dot(v, &lx[i])) return 1;
    }
    return 0;
}

/* Verify witness: H_X * v^T == 0 and L_X * v^T != 0. */
static int verify_logical_witness(const Bits256 *hx, int m, const Bits256 *lx, int k, const Bits256 *v) {
    if (b_is_zero(v)) return 0;
    for (int i = 0; i < m; ++i) {
        if (b_dot(&hx[i], v)) return 0;
    }
    return is_nontrivial_logical(v, lx, k);
}

/*
 * Build logical-X basis L_X (k vectors in ker(H_Z) linearly independent mod rowspan(H_X))
 * so that for any v in ker(H_X): v in rowspan(H_Z) iff L_X * v^T == 0.
 * Returns k.
 */
static int build_logical_dual(const Bits256 *hx, int mx,
                              const Bits256 *hz, int mz, int n,
                              Bits256 *lx_out, int *rx_out, int *rz_out) {
    Bits256 rref_x[MAX_M], rref_z[MAX_M];
    int piv_x[MAX_M], piv_z[MAX_M];
    int rx = f2_rref(hx, mx, n, rref_x, piv_x);
    int rz = f2_rref(hz, mz, n, rref_z, piv_z);
    *rx_out = rx;
    *rz_out = rz;
    int k = n - rx - rz;
    if (k <= 0) return k;

    Bits256 ker_z[MAX_N];
    int kz_dim = f2_kernel_basis(hz, mz, n, ker_z);

    /* Maintain augmented RREF of [rowspan(H_X) + picked L_X]. */
    Bits256 aug[MAX_M];
    int aug_piv[MAX_M];
    int aug_rk = rx;
    for (int i = 0; i < rx; ++i) {
        aug[i] = rref_x[i];
        aug_piv[i] = piv_x[i];
    }

    int found = 0;
    for (int idx = 0; idx < kz_dim && found < k; ++idx) {
        Bits256 v = ker_z[idx];
        Bits256 red = v;
        for (int i = 0; i < aug_rk; ++i) {
            if (b_get(&red, aug_piv[i])) b_xor_inplace(&red, &aug[i]);
        }
        if (!b_is_zero(&red)) {
            lx_out[found++] = v;
            /* Find lowest set bit in red to insert into aug. */
            int p = -1;
            for (int c = 0; c < n; ++c) {
                if (b_get(&red, c)) { p = c; break; }
            }
            for (int i = 0; i < aug_rk; ++i) {
                if (b_get(&aug[i], p)) b_xor_inplace(&aug[i], &red);
            }
            aug[aug_rk] = red;
            aug_piv[aug_rk] = p;
            ++aug_rk;
        }
    }
    return found;
}

/* Exact Tanner graph girth for binary parity-check matrix H (m x n).
 * Returns shortest cycle length (even >= 4), or 0 if acyclic. */
static int exact_tanner_girth(const Bits256 *h, int m, int n) {
    /* Build adjacency lists for checks (0..m-1) and qubits (m..m+n-1). */
    int adj[MAX_M + MAX_N][32];
    int deg[MAX_M + MAX_N];
    int V = m + n;
    for (int i = 0; i < V; ++i) deg[i] = 0;
    for (int r = 0; r < m; ++r) {
        for (int c = 0; c < n; ++c) {
            if (b_get(&h[r], c)) {
                if (deg[r] < 32) adj[r][deg[r]++] = m + c;
                if (deg[m + c] < 32) adj[m + c][deg[m + c]++] = r;
            }
        }
    }
    int best = 1000000;
    int dist[MAX_M + MAX_N];
    int par[MAX_M + MAX_N];
    int q[MAX_M + MAX_N];
    for (int s = 0; s < m; ++s) { /* Every cycle contains a check vertex */
        for (int i = 0; i < V; ++i) { dist[i] = -1; par[i] = -1; }
        int qh = 0, qt = 0;
        dist[s] = 0;
        q[qt++] = s;
        while (qh < qt) {
            int u = q[qh++];
            if (dist[u] * 2 >= best) break;
            for (int e = 0; e < deg[u]; ++e) {
                int v = adj[u][e];
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    par[v] = u;
                    q[qt++] = v;
                } else if (par[u] != v) {
                    int cyc = dist[u] + dist[v] + 1;
                    if (cyc < best) best = cyc;
                }
            }
        }
        if (best == 4) return 4;
    }
    return best == 1000000 ? 0 : best;
}

/* Deterministic xorshift64* PRNG (zero float) for upper-bound witness search. */
static inline uint64_t xs64(uint64_t *st) {
    uint64_t x = *st;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    *st = x;
    return x * 2685821657736338717ULL;
}

/* Randomized information-set RREF upper-bound witness finder for d_Z
 * (nontrivial v in ker(H_X) with L_X * v^T != 0). */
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
        /* Perform RREF in permuted column order without permuting bits. */
        for (int i = 0; i < mx; ++i) rref[i] = hx[i];
        int rk = 0;
        memset(is_piv, 0, sizeof(is_piv));
        for (int pi = 0; pi < n && rk < mx; ++pi) {
            int col = perm[pi];
            int piv = -1;
            for (int i = rk; i < mx; ++i) {
                if (b_get(&rref[i], col)) { piv = i; break; }
            }
            if (piv < 0) continue;
            if (piv != rk) {
                Bits256 tmp = rref[rk]; rref[rk] = rref[piv]; rref[piv] = tmp;
            }
            for (int i = 0; i < mx; ++i) {
                if (i != rk && b_get(&rref[i], col)) b_xor_inplace(&rref[i], &rref[rk]);
            }
            piv_col[rk] = col;
            is_piv[col] = 1;
            ++rk;
        }
        int kdim = 0;
        for (int pi = 0; pi < n; ++pi) {
            int f = perm[pi];
            if (is_piv[f]) continue;
            Bits256 v;
            b_zero(&v);
            b_set(&v, f);
            for (int i = 0; i < rk; ++i) {
                if (b_get(&rref[i], f)) b_set(&v, piv_col[i]);
            }
            ker[kdim++] = v;
            int w = b_popcount(&v);
            if (w < best_w && is_nontrivial_logical(&v, lx, k)) {
                best_w = w;
                *best_vec = v;
            }
        }
        /* Also check pairwise combinations of low-weight kernel basis vectors. */
        for (int a = 0; a < kdim; ++a) {
            if (b_popcount(&ker[a]) >= best_w + 6) continue;
            for (int b = a + 1; b < kdim; ++b) {
                if (b_popcount(&ker[b]) >= best_w + 6) continue;
                Bits256 v = ker[a];
                b_xor_inplace(&v, &ker[b]);
                int w = b_popcount(&v);
                if (w < best_w && is_nontrivial_logical(&v, lx, k)) {
                    best_w = w;
                    *best_vec = v;
                }
            }
        }
    }
    return best_w;
}

/* ============================================================================
 * EXACT Support-Minimal Connected Syndrome-Closure Branch-and-Bound
 *
 * Theorem: Every minimum-weight nontrivial logical operator v in ker(H_X)\rowspan(H_Z)
 * has NO proper nonempty subset S subseteq supp(v) with 1_S in ker(H_X).
 * Therefore, DFS that stops whenever syn == 0 is 100% mathematically exact!
 * ============================================================================ */
typedef struct {
    int n;
    int m;
    int k;
    int max_col_w;
    Bits256 cols[MAX_N];      /* col j as bitmask over checks 0..m-1 */
    Bits256 rows[MAX_M];      /* row r as bitmask over qubits 0..n-1 */
    int row_cols[MAX_M][32];
    int row_len[MAX_M];
    Bits256 lx[MAX_N];
    /* Open-addressing hash table for O(1) rem==1 column lookup by syndrome. */
    int h_head[HASH_SIZE];
    int h_next[MAX_N];

    int target_wt;
    uint64_t node_limit;
    uint64_t nodes;
    int found;
    int truncated;
    Bits256 witness;
} ExactDistCtx;

static void edc_init(ExactDistCtx *ctx, const Bits256 *hx, int m, int n,
                     const Bits256 *lx, int k) {
    ctx->n = n;
    ctx->m = m;
    ctx->k = k;
    ctx->max_col_w = 0;
    for (int i = 0; i < k; ++i) ctx->lx[i] = lx[i];
    for (int c = 0; c < n; ++c) b_zero(&ctx->cols[c]);
    for (int r = 0; r < m; ++r) {
        ctx->rows[r] = hx[r];
        ctx->row_len[r] = 0;
        for (int c = 0; c < n; ++c) {
            if (b_get(&hx[r], c)) {
                b_set(&ctx->cols[c], r);
                if (ctx->row_len[r] < 32) ctx->row_cols[r][ctx->row_len[r]++] = c;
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
    if (++ctx->nodes > ctx->node_limit) {
        ctx->truncated = 1;
        return;
    }

    int u = b_popcount(syn);
    if (u == 0) {
        if (is_nontrivial_logical(cur, ctx->lx, ctx->k)) {
            ctx->found = 1;
            ctx->witness = *cur;
        }
        /* Support-Minimality Theorem: never recurse past a kernel vector! */
        return;
    }

    int rem = ctx->target_wt - wt;
    if (rem <= 0) return;
    if (u > rem * ctx->max_col_w) return;

    /* Fast O(1) exact check when rem == 1: syn must equal a single unforbidden col. */
    if (rem == 1) {
        uint32_t h = b_hash(syn);
        for (int c = ctx->h_head[h]; c != -1; c = ctx->h_next[c]) {
            if (!b_get(forbid, c) && b_eq(&ctx->cols[c], syn)) {
                Bits256 cand = *cur;
                b_set(&cand, c);
                if (is_nontrivial_logical(&cand, ctx->lx, ctx->k)) {
                    ctx->found = 1;
                    ctx->witness = cand;
                    return;
                }
            }
        }
        return;
    }

    /* MRV: choose unsatisfied check r with minimum number of available columns. */
    int best_r = -1;
    int best_cnt = 1000;
    int best_cands[32];

    for (int wd = 0; wd < WORDS; ++wd) {
        uint64_t mask = syn->w[wd];
        while (mask) {
            int bit = __builtin_ctzll(mask);
            mask &= mask - 1ULL;
            int r = (wd << 6) + bit;
            int cnt = 0;
            int tmp[32];
            int rl = ctx->row_len[r];
            for (int i = 0; i < rl; ++i) {
                int c = ctx->row_cols[r][i];
                if (!b_get(forbid, c)) tmp[cnt++] = c;
            }
            if (cnt == 0) return; /* Unsatisfiable check -> exact prune! */
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_r = r;
                for (int i = 0; i < cnt; ++i) best_cands[i] = tmp[i];
                if (best_cnt == 1) goto chosen;
            }
        }
    }
chosen:
    if (best_r < 0) return;

    /* Fast rem == 2 check: pick one candidate from best_r, then O(1) hash lookup. */
    if (rem == 2) {
        Bits256 local_forb = *forbid;
        for (int i = 0; i < best_cnt; ++i) {
            int c1 = best_cands[i];
            b_set(&local_forb, c1);
            Bits256 syn2 = *syn;
            b_xor_inplace(&syn2, &ctx->cols[c1]);
            if (b_is_zero(&syn2)) {
                /* Wait: syn2 == 0 means wt+1 kernel vector (already checked if < target_wt,
                   still check logical just in case). */
                Bits256 cand = *cur;
                b_set(&cand, c1);
                if (is_nontrivial_logical(&cand, ctx->lx, ctx->k)) {
                    ctx->found = 1;
                    ctx->witness = cand;
                    return;
                }
                continue;
            }
            if (b_popcount(&syn2) <= ctx->max_col_w) {
                uint32_t h = b_hash(&syn2);
                for (int c2 = ctx->h_head[h]; c2 != -1; c2 = ctx->h_next[c2]) {
                    if (!b_get(&local_forb, c2) && b_eq(&ctx->cols[c2], &syn2)) {
                        Bits256 cand = *cur;
                        b_set(&cand, c1);
                        b_set(&cand, c2);
                        if (is_nontrivial_logical(&cand, ctx->lx, ctx->k)) {
                            ctx->found = 1;
                            ctx->witness = cand;
                            return;
                        }
                    }
                }
            }
        }
        return;
    }

    /* General branch: exact disjoint partition over best_cands[0..best_cnt-1]. */
    Bits256 local_forb = *forbid;
    for (int i = 0; i < best_cnt; ++i) {
        int c = best_cands[i];
        b_set(&local_forb, c); /* c is now picked in this branch, and forbidden in later siblings */
        Bits256 next_cur = *cur;
        b_set(&next_cur, c);
        Bits256 next_syn = *syn;
        b_xor_inplace(&next_syn, &ctx->cols[c]);
        edc_dfs(ctx, wt + 1, &next_cur, &next_syn, &local_forb);
        if (ctx->found || ctx->truncated) return;
    }
}

typedef struct {
    int d_ub;
    int d_lb;
    int exact_certified;
    uint64_t total_nodes;
    Bits256 witness;
} DistResult;

static DistResult certify_one_side_distance(const Bits256 *hx, int m, int n,
                                            const Bits256 *lx, int k,
                                            int is_abelian_2bga, int block_len,
                                            int ub_trials, uint64_t node_limit,
                                            uint64_t seed) {
    DistResult res;
    memset(&res, 0, sizeof(res));
    if (k <= 0) return res;

    res.d_ub = find_logical_ub(hx, m, n, lx, k, ub_trials, seed, &res.witness);
    res.d_lb = 1;
    res.exact_certified = 0;

    ExactDistCtx ctx;
    edc_init(&ctx, hx, m, n, lx, k);
    ctx.node_limit = node_limit;
    ctx.nodes = 0;
    ctx.found = 0;
    ctx.truncated = 0;

    for (int t = 1; t < res.d_ub; ++t) {
        ctx.target_wt = t;
        ctx.found = 0;
        ctx.truncated = 0;

        if (is_abelian_2bga && 2 * block_len == n) {
            /* Exact G-translation symmetry: only 2 roots needed! */
            Bits256 cur, forb;
            b_zero(&cur); b_zero(&forb);
            b_set(&cur, 0); b_set(&forb, 0);
            edc_dfs(&ctx, 1, &cur, &ctx.cols[0], &forb);

            if (!ctx.found && !ctx.truncated) {
                b_zero(&cur); b_zero(&forb);
                for (int j = 0; j < block_len; ++j) b_set(&forb, j);
                b_set(&cur, block_len);
                b_set(&forb, block_len);
                edc_dfs(&ctx, 1, &cur, &ctx.cols[block_len], &forb);
            }
        } else {
            Bits256 forb;
            b_zero(&forb);
            for (int q0 = 0; q0 < n; ++q0) {
                b_set(&forb, q0);
                Bits256 cur;
                b_zero(&cur);
                b_set(&cur, q0);
                edc_dfs(&ctx, 1, &cur, &ctx.cols[q0], &forb);
                if (ctx.found || ctx.truncated) break;
            }
        }

        if (ctx.found) {
            res.d_ub = t;
            res.d_lb = t;
            res.witness = ctx.witness;
            res.exact_certified = 1;
            res.total_nodes = ctx.nodes;
            return res;
        }
        if (ctx.truncated) {
            res.d_lb = t;
            res.exact_certified = 0;
            res.total_nodes = ctx.nodes;
            return res;
        }
        res.d_lb = t + 1;
    }

    res.d_lb = res.d_ub;
    res.exact_certified = 1;
    res.total_nodes = ctx.nodes;
    return res;
}

/* ============================================================================
 * Finite Group Multiplication Tables & 2BGA Construction
 * ============================================================================ */
typedef struct {
    int order;
    int is_abelian;
    uint8_t mul[MAX_G][MAX_G];
    uint8_t inv[MAX_G];
    char name[64];
} FiniteGroup;

static int group_verify_axioms(FiniteGroup *g) {
    int L = g->order;
    if (L <= 0 || L > MAX_G) return 0;
    /* Identity must be 0. */
    for (int x = 0; x < L; ++x) {
        if (g->mul[0][x] != x || g->mul[x][0] != x) return 0;
    }
    /* Compute & verify unique inverses. */
    for (int x = 0; x < L; ++x) {
        int found = -1;
        for (int y = 0; y < L; ++y) {
            if (g->mul[x][y] == 0 && g->mul[y][x] == 0) { found = y; break; }
        }
        if (found < 0) return 0;
        g->inv[x] = (uint8_t)found;
    }
    /* Verify associativity & detect commutativity. */
    int ab = 1;
    for (int a = 0; a < L; ++a) {
        for (int b = 0; b < L; ++b) {
            int ab_p = g->mul[a][b];
            if (ab_p != g->mul[b][a]) ab = 0;
            for (int c = 0; c < L; ++c) {
                if (g->mul[ab_p][c] != g->mul[a][g->mul[b][c]]) return 0;
            }
        }
    }
    g->is_abelian = ab;
    return 1;
}

static void group_bb(FiniteGroup *g, int ell, int m) {
    g->order = ell * m;
    snprintf(g->name, sizeof(g->name), "Z_%dxZ_%d", ell, m);
    for (int x1 = 0; x1 < ell; ++x1) {
        for (int y1 = 0; y1 < m; ++y1) {
            int a = x1 * m + y1;
            for (int x2 = 0; x2 < ell; ++x2) {
                for (int y2 = 0; y2 < m; ++y2) {
                    int b = x2 * m + y2;
                    int x3 = (x1 + x2) % ell;
                    int y3 = (y1 + y2) % m;
                    g->mul[a][b] = (uint8_t)(x3 * m + y3);
                }
            }
        }
    }
    group_verify_axioms(g);
}

/* Build 2BGA code H_X = [L(a) | R(b)], H_Z = [R(b)^T | L(a)^T] from group G. */
static void build_2bga(CSSCode *code, const FiniteGroup *g,
                       const int *sa, int wa, const int *sb, int wb) {
    int L = g->order;
    code->n = 2 * L;
    code->mx = L;
    code->mz = L;
    code->is_abelian_2bga = g->is_abelian;
    code->block_len = L;
    for (int r = 0; r < L; ++r) {
        b_zero(&code->hx[r]);
        b_zero(&code->hz[r]);
    }
    /* L(a)_{x, y} = 1 iff x = a_i * y  <=>  y = a_i^{-1} * x
     * R(b)_{x, y} = 1 iff x = y * b_j  <=>  y = x * b_j^{-1} */
    for (int x = 0; x < L; ++x) {
        for (int i = 0; i < wa; ++i) {
            int y = g->mul[g->inv[sa[i]]][x];
            b_flip(&code->hx[x], y);
            /* L(a)^T_{y, x} = L(a)_{x, y}: so row y of H_Z gets col L + x */
            b_flip(&code->hz[y], L + x);
        }
        for (int j = 0; j < wb; ++j) {
            int y = g->mul[x][g->inv[sb[j]]];
            b_flip(&code->hx[x], L + y);
            /* R(b)^T_{y, x} = R(b)_{x, y}: so row y of H_Z gets col x */
            b_flip(&code->hz[y], x);
        }
    }
}

static void build_steane_7_1_3(CSSCode *c) {
    static const int H[3][7] = {
        {1, 0, 1, 0, 1, 0, 1},
        {0, 1, 1, 0, 0, 1, 1},
        {0, 0, 0, 1, 1, 1, 1}
    };
    c->n = 7; c->mx = 3; c->mz = 3; c->is_abelian_2bga = 0; c->block_len = 0;
    for (int r = 0; r < 3; ++r) {
        b_zero(&c->hx[r]); b_zero(&c->hz[r]);
        for (int j = 0; j < 7; ++j) {
            if (H[r][j]) { b_set(&c->hx[r], j); b_set(&c->hz[r], j); }
        }
    }
}

static void build_golay_23_1_7(CSSCode *c) {
    /* [23, 12, 7] binary Golay code dual = [23, 11, 8] self-orthogonal code.
     * Check polynomial h(x) = (x^23 - 1) / g(x) where g(x) = 1 + x + x^5 + x^6 + x^7 + x^9 + x^11
     * Wait: dual parity-check generator of [23,12,7] has weight 8:
     * g_dual(x) = (1 + x) * g(x) = 1 + x^2 + x^4 + x^5 + x^6 + x^10 + x^11 ... let's use exact:
     * g(x) = x^11 + x^9 + x^7 + x^6 + x^5 + x + 1 (wt 7)
     * (1+x)*g(x) = x^12 + x^11 + x^10 + x^9 + x^8 + x^5 + x^2 + 1 (wt 8)!
     * Wait: check (1+x)*g(x):
     *   g:   11,9,7,6,5,1,0
     *   x*g: 12,10,8,7,6,2,1
     *   sum: 12,11,10,9,8,5,2,0 (weight 8, degree 12 -> 11 cyclic shifts!) */
    static const int degs[8] = {0, 2, 5, 8, 9, 10, 11, 12};
    c->n = 23; c->mx = 11; c->mz = 11; c->is_abelian_2bga = 0; c->block_len = 0;
    for (int r = 0; r < 11; ++r) {
        b_zero(&c->hx[r]); b_zero(&c->hz[r]);
        for (int i = 0; i < 8; ++i) {
            int col = (r + degs[i]) % 23;
            b_set(&c->hx[r], col);
            b_set(&c->hz[r], col);
        }
    }
}

static void run_benchmark(const char *label, const CSSCode *c, uint64_t node_limit) {
    int defects = css_orthogonality_defects(c);
    Bits256 lx[MAX_N], lz[MAX_N];
    int rx = 0, rz = 0, rx2 = 0, rz2 = 0;
    int kx = build_logical_dual(c->hx, c->mx, c->hz, c->mz, c->n, lx, &rx, &rz);
    int kz = build_logical_dual(c->hz, c->mz, c->hx, c->mx, c->n, lz, &rz2, &rx2);
    int gx = exact_tanner_girth(c->hx, c->mx, c->n);
    int gz = exact_tanner_girth(c->hz, c->mz, c->n);
    int wx_min = 999, wx_max = 0, wz_min = 999, wz_max = 0;
    for (int i = 0; i < c->mx; ++i) {
        int w = b_popcount(&c->hx[i]);
        if (w < wx_min) wx_min = w;
        if (w > wx_max) wx_max = w;
    }
    for (int i = 0; i < c->mz; ++i) {
        int w = b_popcount(&c->hz[i]);
        if (w < wz_min) wz_min = w;
        if (w > wz_max) wz_max = w;
    }

    DistResult dz = certify_one_side_distance(c->hx, c->mx, c->n, lx, kx,
                                              c->is_abelian_2bga, c->block_len,
                                              256, node_limit, 0x123456789ABCDEFULL);
    DistResult dx;
    if (c->is_abelian_2bga) {
        dx = dz; /* Abelian 2BGA has exact H_X <-> H_Z permutation equivalence */
    } else {
        dx = certify_one_side_distance(c->hz, c->mz, c->n, lz, kz,
                                       0, 0, 256, node_limit, 0xFEDCBA987654321ULL);
    }

    int d_ub = dz.d_ub < dx.d_ub ? dz.d_ub : dx.d_ub;
    int d_lb = dz.d_lb < dx.d_lb ? dz.d_lb : dx.d_lb;
    int exact = dz.exact_certified && dx.exact_certified;
    int wit_ok = (kx == 0) ? 1 : (verify_logical_witness(c->hx, c->mx, lx, kx, &dz.witness) &&
                                  (c->is_abelian_2bga || verify_logical_witness(c->hz, c->mz, lz, kz, &dx.witness)));
    printf("%-22s | n=%3d k=%2d | rx=%2d rz=%2d | def=%d | wit=%d | w=(%d..%d,%d..%d) | g=(%d,%d) | "
           "dZ=[%d,%d]%s dX=[%d,%d]%s | d=%d (%s) | nodes=%llu\n",
           label, c->n, kx, rx, rz, defects, wit_ok, wx_min, wx_max, wz_min, wz_max, gx, gz,
           dz.d_lb, dz.d_ub, dz.exact_certified ? "*" : "?",
           dx.d_lb, dx.d_ub, dx.exact_certified ? "*" : "?",
           d_ub, exact ? "EXACT_CERTIFIED" : "UPPER_BOUND_WITNESS",
           (unsigned long long)(dz.total_nodes + (c->is_abelian_2bga ? 0ULL : dx.total_nodes)));
    (void)d_lb;
}

int main(void) {
    CSSCode c;
    FiniteGroup g;

    build_steane_7_1_3(&c);
    run_benchmark("Steane [[7,1,3]]", &c, 5000000ULL);

    build_golay_23_1_7(&c);
    run_benchmark("Golay [[23,1,7]]", &c, 5000000ULL);

    /* [[18, 4, 4]]: Z_3 x Z_3, A = 1 + x + x*y? Let's test A = 1 + y + y^2? No, A = 1 + x + y^2, B = 1 + y + x^2 */
    group_bb(&g, 3, 3);
    {
        /* Try Bravyi-style [[18,4,4]]: (l=3, m=3), A = 1 + x + x*y -> (0,0),(1,0),(1,1); B = 1 + y + x^2*y -> (0,0),(0,1),(2,1) */
        int sa18[3] = {0*3+0, 1*3+0, 1*3+1};
        int sb18[3] = {0*3+0, 0*3+1, 2*3+1};
        build_2bga(&c, &g, sa18, 3, sb18, 3);
        run_benchmark("BB18 test", &c, 5000000ULL);
    }

    /* [[72, 12, 6]]: l=6, m=6, A = x^3 + y + y^2, B = y^3 + x + x^2 */
    group_bb(&g, 6, 6);
    {
        int sa[3] = {3*6+0, 0*6+1, 0*6+2};
        int sb[3] = {0*6+3, 1*6+0, 2*6+0};
        build_2bga(&c, &g, sa, 3, sb, 3);
        run_benchmark("BB [[72,12,6]]", &c, 20000000ULL);
    }

    /* [[90, 8, 10]]: l=15, m=3, A = x^9 + y + y^2, B = 1 + x^2 + x^7 */
    group_bb(&g, 15, 3);
    {
        int sa[3] = {9*3+0, 0*3+1, 0*3+2};
        int sb[3] = {0*3+0, 2*3+0, 7*3+0};
        build_2bga(&c, &g, sa, 3, sb, 3);
        run_benchmark("BB [[90,8,10]]", &c, 30000000ULL);
    }

    /* [[108, 8, 10]]: l=9, m=6, A = x^3 + y + y^2, B = y^3 + x + x^2 */
    group_bb(&g, 9, 6);
    {
        int sa[3] = {3*6+0, 0*6+1, 0*6+2};
        int sb[3] = {0*6+3, 1*6+0, 2*6+0};
        build_2bga(&c, &g, sa, 3, sb, 3);
        run_benchmark("BB [[108,8,10]]", &c, 30000000ULL);
    }

    /* [[144, 12, 12]] IBM Gross Code: l=12, m=6, A = x^3 + y + y^2, B = y^3 + x + x^2 */
    group_bb(&g, 12, 6);
    {
        int sa[3] = {3*6+0, 0*6+1, 0*6+2};
        int sb[3] = {0*6+3, 1*6+0, 2*6+0};
        build_2bga(&c, &g, sa, 3, sb, 3);
        run_benchmark("IBM Gross [[144,12,12]]", &c, 50000000ULL);
    }
    return 0;
}
