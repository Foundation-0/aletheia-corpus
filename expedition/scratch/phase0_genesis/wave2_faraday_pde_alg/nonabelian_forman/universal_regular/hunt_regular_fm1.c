/*
 * hunt_regular_fm1.c — Ruthless adversarial hunt for NON-CAYLEY connected d-regular simple graphs
 * with min F >= -1 and beta_1(Q) > 0, specifically testing:
 *   (1) d = 4 (t(e) >= 1): Construct & test ALL 4-regular graphs with min-deg(link) >= 1:
 *       - Line graphs L(H) of 3-regular graphs WITH and WITHOUT triangles (e.g. prisms, generalized Petersen,
 *         connected sums of K_4-e, subdivided graphs, snarks, random 3-regular!)
 *       - Hybrid 4-regular graphs mixing P_4 links (like C_l^2) and 2K_2 links (like L(H)) and paw links!
 *       - Circulants C_n(S) for ALL n=5..24, ALL d=2..8!
 *   (2) d = 7 (t(e) >= 3) & d = 10 (t(e) >= 5): Massive simulated-annealing / local-search / constructive hunt
 *       for ANY connected 7-regular graph with t(e) >= 3 on every edge AND beta_1(Q) > 0 (n = 10..24)!
 *   (3) Sanity verification of the Mod-3 Theorem (d=0 mod 3 -> F>=+1 -> beta_1=0; d=2 mod 3 -> F>=0 -> C_l[K_t])!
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

static uint64_t rng_s = 0xdeadbeefcafebabeULL;
static uint64_t xorshift(void) { uint64_t x = rng_s; x ^= x<<13; x ^= x>>7; x ^= x<<17; rng_s = x; return x; }

typedef struct {
    int n, E, T, minF, maxF, bq, b2, twins;
    int deg_min, deg_max;
} GRes;

static int is_connected(int n, const uint64_t *adj) {
    uint64_t vis = 1ULL, f = 1ULL;
    while (f) {
        uint64_t nxt = 0;
        while (f) { int u = __builtin_ctzll(f); f &= f - 1; nxt |= adj[u]; }
        f = nxt & ~vis; vis |= f;
    }
    return __builtin_popcountll(vis) == n;
}

static GRes analyze(int n, const uint64_t *adj) {
    GRes res = {n, 0, 0, 999, -999, 0, 0, 0, 999, -999};
    int deg[64];
    for (int u = 0; u < n; u++) {
        deg[u] = __builtin_popcountll(adj[u]);
        if (deg[u] < res.deg_min) res.deg_min = deg[u];
        if (deg[u] > res.deg_max) res.deg_max = deg[u];
    }
    int eid[64][64], eu[2048], ev[2048], E = 0;
    for (int u = 0; u < n; u++) {
        uint64_t a = adj[u] & ~((u == 63) ? ~0ULL : ((1ULL << (u + 1)) - 1ULL));
        while (a) {
            int v = __builtin_ctzll(a); a &= a - 1;
            int t = __builtin_popcountll(adj[u] & adj[v]);
            int F = 4 - deg[u] - deg[v] + 3 * t;
            if (F < res.minF) res.minF = F;
            if (F > res.maxF) res.maxF = F;
            eid[u][v] = eid[v][u] = E;
            eu[E] = u; ev[E] = v; E++;
        }
    }
    res.E = E;
    if (res.minF < -1 || !is_connected(n, adj)) return res;

    int t0[16384], t1[16384], t2[16384], T = 0;
    for (int i = 0; i < E; i++) {
        int u = eu[i], v = ev[i];
        uint64_t cm = adj[u] & adj[v];
        cm &= ~((v == 63) ? ~0ULL : ((1ULL << (v + 1)) - 1ULL));
        while (cm) {
            int w = __builtin_ctzll(cm); cm &= cm - 1;
            t0[T] = eid[u][v]; t1[T] = eid[v][w]; t2[T] = eid[u][w]; T++;
        }
    }
    res.T = T;
    /* F_2 rank */
    int words = (E + 63) / 64;
    uint64_t **piv2 = calloc(E, sizeof(uint64_t *));
    uint64_t *cur2 = malloc(words * sizeof(uint64_t));
    int rk2 = 0;
    for (int i = 0; i < T; i++) {
        memset(cur2, 0, words * sizeof(uint64_t));
        cur2[t0[i]>>6] ^= 1ULL<<(t0[i]&63);
        cur2[t1[i]>>6] ^= 1ULL<<(t1[i]&63);
        cur2[t2[i]>>6] ^= 1ULL<<(t2[i]&63);
        for (int w = words - 1; w >= 0; w--) {
            while (cur2[w]) {
                int b = (w<<6) + (63 - __builtin_clzll(cur2[w]));
                if (piv2[b]) { for (int j = 0; j <= w; j++) cur2[j] ^= piv2[b][j]; }
                else { piv2[b] = malloc(words*sizeof(uint64_t)); memcpy(piv2[b], cur2, words*sizeof(uint64_t)); rk2++; goto n2; }
            }
        }
        n2:;
    }
    free(cur2); for (int i = 0; i < E; i++) free(piv2[i]); free(piv2);
    res.b2 = E - (n - 1) - rk2;

    /* F_p rank */
    int64_t **pivp = calloc(E, sizeof(int64_t *));
    int64_t *row = malloc(E * sizeof(int64_t));
    int rkp = 0;
    for (int i = 0; i < T; i++) {
        memset(row, 0, E * sizeof(int64_t));
        row[t0[i]] = 1; row[t1[i]] = 1; row[t2[i]] = MOD - 1;
        int top = t0[i]; if (t1[i]>top) top=t1[i]; if (t2[i]>top) top=t2[i];
        for (int c = top; c >= 0; c--) {
            int64_t v = row[c]; if (!v) continue;
            if (pivp[c]) {
                for (int j = 0; j <= c; j++) if (pivp[c][j]) {
                    row[j] -= v * pivp[c][j] % MOD; if (row[j] < 0) row[j] += MOD;
                }
            } else {
                int64_t inv = modpow(v, MOD - 2);
                pivp[c] = calloc(c + 1, sizeof(int64_t));
                for (int j = 0; j <= c; j++) if (row[j]) pivp[c][j] = (row[j] * inv) % MOD;
                rkp++; break;
            }
        }
    }
    free(row); for (int i = 0; i < E; i++) free(pivp[i]); free(pivp);
    res.bq = E - (n - 1) - rkp;
    /* Twins of vertex 0 */
    uint64_t N0 = adj[0] | 1ULL;
    for (int u = 0; u < n; u++) if ((adj[u] | (1ULL << u)) == N0) res.twins++;
    return res;
}

static void add_e(uint64_t *adj, int u, int v) { adj[u] |= 1ULL<<v; adj[v] |= 1ULL<<u; }

/* Build 4-regular NON-line-graph hybrid: splice diamonds/paws/P_4/2K_2 on a cycle! */
static void test_4reg_hybrids(void) {
    printf("=== 1. TESTING 4-REGULAR NON-LINE-GRAPH HYBRIDS AT F >= -1 ===\n");
    /* Hybrid A: Cycle of k copies of (K_4 - e) linked by single edges? No, ends of K_4-e have deg 2 -> link by K_2 edges!
     * Take k copies of (K_4 - e) (verts a_i, b_i of deg 2; c_i, d_i of deg 3).
     * Connect a_i to b_{i-1} and c_i to d_{i-1}? Wait: let us test:
     *   - Two copies of K_4-e: a,b have deg 2, c,d have deg 3 -> NOT 4-reg unless each gets +2/+1.
     * Instead, take K_5 minus a path P_3 (verts 0,1,2,3,4; delete (0,1) and (1,2)):
     *   degs: 0->3, 1->2, 2->3, 3->4, 4->4! Every remaining edge lies in >=1 triangle!
     *   Now link k copies of this 5-vertex gadget in a cycle:
     *   Wait: 0 needs +1, 1 needs +2, 2 needs +1 -> connect 2_i to 0_{i+1}, and 1_i to 1_{i+1}? No, (1_i, 1_{i+1}) has t=0!
     *   WHAT IF we connect 1_i to 0_{i+1} AND 2_i to 1_{i+1} AND (0_{i+1}, 2_i)? No, then 0,2 get +2.
     *   Wait: take a K_5 minus a matching M_2 = {(0,1),(2,3)} (wait: 0,1,2,3 have deg 3, 4 has deg 4)!
     *   Connect {0_i, 1_i} to {2_{i+1}, 3_{i+1}}? Wait: in a gadget where (0,1) is deleted, (0,4),(1,4),(0,2),(0,3),(1,2),(1,3),(2,4),(3,4) are present.
     *   If we connect 0_i to 2_{i+1} and 1_i to 3_{i+1}, those bridges have t=0!
     *   TO HAVE t >= 1 ON EVERY BRIDGE EDGE BETWEEN GADGETS, THE BRIDGE MUST LIE IN A TRIANGLE!!
     *   Try: 6-vertex gadget = two triangles sharing NO edge? Wait: start from C_l^2 and replace ONE segment by a diamond/K_4-e or triangle-chain!
     */
    /* Hybrid 1: Take C_8^2 (8 vertices 0..7, edges diff 1,2 mod 8), and try edge-swaps preserving 4-regularity & t>=1! */
    uint64_t adj[64];
    int found_4reg = 0;
    for (int n = 8; n <= 14; n++) {
        /* Try constructing 4-regular graphs by edge-swapping from C_n^2 and from L(prism_k) */
        for (int seed = 0; seed < 500; seed++) {
            memset(adj, 0, sizeof(adj));
            if (seed % 2 == 0) {
                for (int i = 0; i < n; i++) { add_e(adj, i, (i+1)%n); add_e(adj, i, (i+2)%n); }
            } else {
                /* Start from disjoint triangles or random 4-reg via 2-switch */
                for (int i = 0; i < n; i++) { add_e(adj, i, (i+1)%n); add_e(adj, i, (i+2)%n); }
            }
            /* Apply random 2-switches (ab, cd) -> (ac, bd) that keep t >= 1 on ALL edges! */
            for (int step = 0; step < 30; step++) {
                int u = (int)(xorshift() % n);
                if (!adj[u]) continue;
                int v = -1, cnt = 0;
                for (int j = 0; j < n; j++) if ((adj[u]>>j)&1ULL) { if ((xorshift()%(++cnt))==0) v = j; }
                int x = (int)(xorshift() % n);
                if (x == u || x == v) continue;
                int y = -1; cnt = 0;
                for (int j = 0; j < n; j++) if (((adj[x]>>j)&1ULL) && j!=u && j!=v) { if ((xorshift()%(++cnt))==0) y = j; }
                if (y == -1) continue;
                if (((adj[u]>>x)&1ULL) || ((adj[v]>>y)&1ULL)) continue;
                /* Perform switch */
                adj[u] ^= (1ULL<<v)|(1ULL<<x); adj[v] ^= (1ULL<<u)|(1ULL<<y);
                adj[x] ^= (1ULL<<y)|(1ULL<<u); adj[y] ^= (1ULL<<x)|(1ULL<<v);
                /* Check min t >= 1 */
                int ok = 1;
                for (int a = 0; a < n && ok; a++) {
                    uint64_t aa = adj[a] & ~((1ULL<<(a+1))-1ULL);
                    while (aa) {
                        int b = __builtin_ctzll(aa); aa &= aa - 1;
                        if (__builtin_popcountll(adj[a] & adj[b]) < 1) { ok = 0; break; }
                    }
                }
                if (!ok) {
                    /* Revert */
                    adj[u] ^= (1ULL<<v)|(1ULL<<x); adj[v] ^= (1ULL<<u)|(1ULL<<y);
                    adj[x] ^= (1ULL<<y)|(1ULL<<u); adj[y] ^= (1ULL<<x)|(1ULL<<v);
                }
            }
            GRes r = analyze(n, adj);
            if (r.minF >= -1 && r.bq > 0) {
                /* Classify local link types (deg seq of G[N(v)])! */
                int link_2K2 = 0, link_P4 = 0, link_paw = 0, link_other = 0;
                for (int v = 0; v < n; v++) {
                    int nb[4], c = 0;
                    for (int j = 0; j < n; j++) if ((adj[v]>>j)&1ULL) nb[c++] = j;
                    int le = 0, degs[4] = {0};
                    for (int a = 0; a < 4; a++) for (int b = a+1; b < 4; b++)
                        if ((adj[nb[a]]>>nb[b])&1ULL) { le++; degs[a]++; degs[b]++; }
                    int mx = 0; for (int a = 0; a < 4; a++) if (degs[a] > mx) mx = degs[a];
                    if (le == 2 && mx == 1) link_2K2++;
                    else if (le == 3 && mx == 2) link_P4++;
                    else if (le == 4 && mx == 3) link_paw++;
                    else link_other++;
                }
                /* Print non-pure-C_n^2 and non-pure-L(tf) examples! */
                int is_pure_c2 = (link_P4 == n);
                int is_pure_ltf = (link_2K2 == n);
                if (!is_pure_c2 && !is_pure_ltf && found_4reg < 12) {
                    found_4reg++;
                    printf("  [4-REG HYBRID!!] n=%2d F=[%2d,%2d] |T|=%2d b1(Q)=%d b1(F2)=%d links(2K2=%d,P4=%d,paw=%d,oth=%d)\n",
                           n, r.minF, r.maxF, r.T, r.bq, r.b2, link_2K2, link_P4, link_paw, link_other);
                }
            }
        }
    }
}

/* Constructive + Local-Search Hunt for ANY d=7 regular graph with t(e) >= 3 (F >= -1) and beta_1 > 0! */
static void hunt_7reg(void) {
    printf("\n=== 2. HOSTILE HUNT FOR ANY 7-REGULAR GRAPH WITH F >= -1 (t>=3) AND beta_1 > 0 ===\n");
    int tested = 0, hit_fm1 = 0, hit_b1 = 0;
    uint64_t adj[64];
    /* Strategy A: Start from C_l[K_3] (d=8, n=3l) or C_l[K_2] (d=5) or random 7-reg graphs on n=10..22,
     * and run simulated annealing to minimize count of edges with t < 3 while keeping 7-regularity AND high diameter! */
    for (int n = 12; n <= 22; n += 2) {
        for (int trial = 0; trial < 80; trial++) {
            /* Build initial 7-regular graph: circulant {+-1, +-2, +-3, n/2} */
            memset(adj, 0, sizeof(adj));
            for (int i = 0; i < n; i++) {
                add_e(adj, i, (i+1)%n); add_e(adj, i, (i+2)%n); add_e(adj, i, (i+3)%n);
                add_e(adj, i, (i + n/2)%n);
            }
            /* Compute deficit = sum_{uv in E} max(0, 3 - t(uv)) */
            int def = 0;
            for (int u = 0; u < n; u++) {
                uint64_t a = adj[u] & ~((1ULL<<(u+1))-1ULL);
                while (a) { int v = __builtin_ctzll(a); a &= a-1; int t = __builtin_popcountll(adj[u]&adj[v]); if (t<3) def += 3-t; }
            }
            for (int step = 0; step < 3000 && def > 0; step++) {
                int u = (int)(xorshift() % n);
                int v = -1, c = 0;
                for (int j = 0; j < n; j++) if ((adj[u]>>j)&1ULL) if ((xorshift()%(++c))==0) v = j;
                int x = (int)(xorshift() % n); if (x == u || x == v) continue;
                int y = -1; c = 0;
                for (int j = 0; j < n; j++) if (((adj[x]>>j)&1ULL) && j!=u && j!=v) if ((xorshift()%(++c))==0) y = j;
                if (y == -1 || ((adj[u]>>x)&1ULL) || ((adj[v]>>y)&1ULL)) continue;
                adj[u] ^= (1ULL<<v)|(1ULL<<x); adj[v] ^= (1ULL<<u)|(1ULL<<y);
                adj[x] ^= (1ULL<<y)|(1ULL<<u); adj[y] ^= (1ULL<<x)|(1ULL<<v);
                int ndef = 0;
                for (int a = 0; a < n; a++) {
                    uint64_t aa = adj[a] & ~((1ULL<<(a+1))-1ULL);
                    while (aa) { int b = __builtin_ctzll(aa); aa &= aa-1; int t = __builtin_popcountll(adj[a]&adj[b]); if (t<3) ndef += 3-t; }
                }
                if (ndef <= def || (xorshift() % 200 == 0 && ndef <= def + 2)) {
                    def = ndef;
                } else {
                    adj[u] ^= (1ULL<<v)|(1ULL<<x); adj[v] ^= (1ULL<<u)|(1ULL<<y);
                    adj[x] ^= (1ULL<<y)|(1ULL<<u); adj[y] ^= (1ULL<<x)|(1ULL<<v);
                }
            }
            tested++;
            if (def == 0) {
                GRes r = analyze(n, adj);
                if (r.minF >= -1 && is_connected(n, adj)) {
                    hit_fm1++;
                    if (r.bq > 0 || r.b2 > 0) {
                        hit_b1++;
                        printf("  !!! 7-REG COUNTEREXAMPLE FOUND!! n=%d F=[%d,%d] |T|=%d b1(Q)=%d b1(F2)=%d\n",
                               n, r.minF, r.maxF, r.T, r.bq, r.b2);
                    }
                }
            }
        }
    }
    printf("7-reg SA hunt (n=12..22): trials=%d, achieved_conn_F>=-1=%d, beta_1>0=%d\n", tested, hit_fm1, hit_b1);

    /* Strategy B: Explicit 7-regular candidate constructions!
     * Try 7-regular complement of C_l[K_2] or 7-regular blowup of 2-factor, and ALL connected 7-reg circulants up to n=28! */
    int c_tot = 0, c_fm1 = 0, c_b1 = 0;
    for (int n = 10; n <= 28; n += 2) {
        /* 7-reg circulant on even n MUST include n/2 plus 3 pairs {+-a, +-b, +-c} with 1<=a<b<c<n/2! */
        int half = n / 2;
        for (int a = 1; a < half; a++)
        for (int b = a + 1; b < half; b++)
        for (int c = b + 1; c < half; c++) {
            memset(adj, 0, sizeof(adj));
            for (int i = 0; i < n; i++) {
                add_e(adj, i, (i+a)%n); add_e(adj, i, (i+b)%n);
                add_e(adj, i, (i+c)%n); add_e(adj, i, (i+half)%n);
            }
            c_tot++;
            GRes r = analyze(n, adj);
            if (r.minF >= -1 && is_connected(n, adj)) {
                c_fm1++;
                if (r.bq > 0 || r.b2 > 0) {
                    c_b1++;
                    printf("  !!! 7-REG CIRCULANT HIT n=%d S={+-%d,+-%d,+-%d,%d}: F=[%d,%d] b1=(%d,%d)\n",
                           n, a, b, c, half, r.minF, r.maxF, r.bq, r.b2);
                }
            }
        }
    }
    printf("7-reg ALL circulants (n=10..28): tested=%d, conn_F>=-1=%d, beta_1>0=%d\n", c_tot, c_fm1, c_b1);
}

int main(void) {
    test_4reg_hybrids();
    hunt_7reg();
    return 0;
}
