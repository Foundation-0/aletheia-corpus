#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

// Territory 2E: Non-Confluent Labeled Binary-Tree Combinators (Bidirectional Labeled Tamari / Spin-Trees)
// Internal nodes carry spin in {0, 1}. Leaves are unlabeled (size = n internal nodes, n+1 leaves).
// Number of unlabeled binary trees: C_3=5, C_4=14, C_5=42, C_6=132.
// With {0,1} labels on internal nodes:
//   n=3: 5 * 8 = 40 states
//   n=4: 14 * 16 = 224 states
//   n=5: 42 * 32 = 1344 states
//   n=6: 132 * 64 = 8448 states
//
// Bidirectional Spin-Rotation Rules (4 patterns for left-rotation + 4 for right-rotation,
// or 2 active rules: one left-child redex a(b(x,y), z) -> c(x, d(y,z)) AND one right-child redex p(x, q(y,z)) -> r(s(x,y), z)!)
// Because one rotates RIGHT and one rotates LEFT, termination SHOULD FAIL (infinite ping-pong!)
// and confluence SHOULD FAIL (critical pair overlaps on 3-node trees!).
// We hunt for:
//  (1) Miraculous GLOBAL TERMINATION despite bidirectional rotations (no trivial potential!),
//  (2) Non-confluent systems with EXACT INVARIANT STRATA (e.g. multiple normal forms per tree,
//      yet ALL normal forms have identical spin-weight / shape / step-count, or exact Catalan/Fibonacci strata!),
//  (3) Under deterministic preorder-first strategy, miraculous UNIVERSAL EXACT PERIOD QUANTIZATION across all n=3..6!

typedef struct {
    int l, r; // child index (0..n-1) or -1 for leaf
    int c;    // label 0 or 1
} Node;

// Encode a labeled binary tree of n internal nodes as a canonical bitstring (Catalan Dyck + labels)
// Preorder traversal: emit 1 + label_bit for internal node, 0 for leaf.
// Total bits = 2*n + 1 (structure) + n (labels) = 3*n + 1 <= 22 bits for n <= 7!
typedef struct {
    int n;
    int root;
    Node nd[8];
} Tree;

static void enc_rec(const Tree *t, int u, uint32_t *bits, int *pos) {
    if (u < 0) {
        (*pos)++; // 0 bit for leaf
        return;
    }
    *bits |= (1U << (*pos)++);
    if (t->nd[u].c) *bits |= (1U << (*pos)++);
    else (*pos)++;
    enc_rec(t, t->nd[u].l, bits, pos);
    enc_rec(t, t->nd[u].r, bits, pos);
}

static inline uint32_t encode_tree(const Tree *t) {
    uint32_t bits = 0;
    int pos = 0;
    enc_rec(t, t->root, &bits, &pos);
    return bits;
}

static int dec_rec(Tree *t, uint32_t bits, int *pos, int *next_id) {
    int is_int = (bits >> (*pos)++) & 1;
    if (!is_int) return -1;
    int id = (*next_id)++;
    t->nd[id].c = (bits >> (*pos)++) & 1;
    t->nd[id].l = dec_rec(t, bits, pos, next_id);
    t->nd[id].r = dec_rec(t, bits, pos, next_id);
    return id;
}

static inline void decode_tree(uint32_t code, int n, Tree *t) {
    t->n = n;
    int pos = 0, nid = 0;
    t->root = dec_rec(t, code, &pos, &nid);
}

// Generate all unlabeled binary trees of size n (Catalan)
static uint32_t shape_codes[7][150];
static int shape_cnt[7];

static void gen_shapes(int n) {
    if (n == 0) { shape_codes[0][0] = 0; shape_cnt[0] = 1; return; }
    int cnt = 0;
    for (int l = 0; l < n; l++) {
        int r = n - 1 - l;
        for (int i = 0; i < shape_cnt[l]; i++) {
            for (int j = 0; j < shape_cnt[r]; j++) {
                // shape code: 1 followed by left (2l+1 bits) then right (2r+1 bits)
                uint32_t sc = 1U | (shape_codes[l][i] << 1) | (shape_codes[r][j] << (2*l + 2));
                shape_codes[n][cnt++] = sc;
            }
        }
    }
    shape_cnt[n] = cnt;
}

static int build_from_shape(Tree *t, uint32_t sc, int *spos, int labels, int *nid) {
    int is_int = (sc >> (*spos)++) & 1;
    if (!is_int) return -1;
    int id = (*nid)++;
    t->nd[id].c = (labels >> id) & 1;
    t->nd[id].l = build_from_shape(t, sc, spos, labels, nid);
    t->nd[id].r = build_from_shape(t, sc, spos, labels, nid);
    return id;
}

// A bidirectional 2-rule system:
// Rule R (right-rotation): a(b(x,y), z) -> c(x, d(y,z))  [or with subtree swap: swap_R in {0,1}: 0=(x,y,z), 1=(x,z,y)]
// Rule L (left-rotation):  p(x, q(y,z)) -> r(s(x,y), z)  [swap_L in {0,1}: 0=(x,y,z), 1=(y,x,z)]
// Find ALL 1-step successors of tree t, and also return preorder-first successor!
typedef struct {
    int a, b, c, d, swR;
    int p, q, r, s, swL;
} Rule2;

static int preorder_step(Tree *t, int u, int *parent_ptr, const Rule2 *R) {
    if (u < 0) return 0;
    int l = t->nd[u].l, r = t->nd[u].r;
    // Check right-rotation rule at u: u.c==a and l>=0 and l.c==b
    if (t->nd[u].c == R->a && l >= 0 && t->nd[l].c == R->b) {
        int x = t->nd[l].l, y = t->nd[l].r, z = r;
        // New root is l (reused) with label c, left=x, right=u
        // u gets label d, left=y, right=z (or swapped if swR)
        t->nd[l].c = R->c;
        t->nd[u].c = R->d;
        if (!R->swR) {
            t->nd[l].l = x; t->nd[l].r = u;
            t->nd[u].l = y; t->nd[u].r = z;
        } else {
            t->nd[l].l = y; t->nd[l].r = u;
            t->nd[u].l = x; t->nd[u].r = z;
        }
        *parent_ptr = l;
        return 1;
    }
    // Check left-rotation rule at u: u.c==p and r>=0 and r.c==q
    if (t->nd[u].c == R->p && r >= 0 && t->nd[r].c == R->q) {
        int x = l, y = t->nd[r].l, z = t->nd[r].r;
        // New root is r with label r_new, left=u, right=z
        // u gets label s_new, left=x, right=y
        t->nd[r].c = R->r;
        t->nd[u].c = R->s;
        if (!R->swL) {
            t->nd[r].l = u; t->nd[r].r = z;
            t->nd[u].l = x; t->nd[u].r = y;
        } else {
            t->nd[r].l = u; t->nd[r].r = y;
            t->nd[u].l = x; t->nd[u].r = z;
        }
        *parent_ptr = r;
        return 1;
    }
    if (preorder_step(t, t->nd[u].l, &t->nd[u].l, R)) return 1;
    if (preorder_step(t, t->nd[u].r, &t->nd[u].r, R)) return 1;
    return 0;
}

static void collect_all_steps(const Tree *orig, int u, const Rule2 *R, uint32_t *out, int *cnt) {
    if (u < 0) return;
    int l = orig->nd[u].l, r = orig->nd[u].r;
    if (orig->nd[u].c == R->a && l >= 0 && orig->nd[l].c == R->b) {
        Tree t = *orig;
        int x = t.nd[l].l, y = t.nd[l].r, z = r;
        t.nd[l].c = R->c; t.nd[u].c = R->d;
        if (!R->swR) { t.nd[l].l = x; t.nd[l].r = u; t.nd[u].l = y; t.nd[u].r = z; }
        else         { t.nd[l].l = y; t.nd[l].r = u; t.nd[u].l = x; t.nd[u].r = z; }
        // Fix parent pointing to u -> l
        if (t.root == u) t.root = l;
        else {
            for (int i = 0; i < t.n; i++) if (i != l) {
                if (t.nd[i].l == u) { t.nd[i].l = l; break; }
                if (t.nd[i].r == u) { t.nd[i].r = l; break; }
            }
        }
        out[(*cnt)++] = encode_tree(&t);
    }
    if (orig->nd[u].c == R->p && r >= 0 && orig->nd[r].c == R->q) {
        Tree t = *orig;
        int x = l, y = t.nd[r].l, z = t.nd[r].r;
        t.nd[r].c = R->r; t.nd[u].c = R->s;
        if (!R->swL) { t.nd[r].l = u; t.nd[r].r = z; t.nd[u].l = x; t.nd[u].r = y; }
        else         { t.nd[r].l = u; t.nd[r].r = y; t.nd[u].l = x; t.nd[u].r = z; }
        if (t.root == u) t.root = r;
        else {
            for (int i = 0; i < t.n; i++) if (i != r) {
                if (t.nd[i].l == u) { t.nd[i].l = r; break; }
                if (t.nd[i].r == u) { t.nd[i].r = r; break; }
            }
        }
        out[(*cnt)++] = encode_tree(&t);
    }
    collect_all_steps(orig, l, R, out, cnt);
    collect_all_steps(orig, r, R, out, cnt);
}

static uint32_t all_trees[6][2000];
static int all_cnt[6];

static int find_idx(int n, uint32_t code) {
    // binary search in sorted all_trees[n]
    int lo = 0, hi = all_cnt[n] - 1;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        if (all_trees[n][mid] == code) return mid;
        if (all_trees[n][mid] < code) lo = mid + 1;
        else hi = mid - 1;
    }
    return -1;
}
static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t*)a, y = *(const uint32_t*)b;
    return (x > y) - (x < y);
}

int main() {
    for (int n = 0; n <= 5; n++) gen_shapes(n);
    for (int n = 3; n <= 5; n++) {
        int c = 0;
        for (int si = 0; si < shape_cnt[n]; si++) {
            for (int lab = 0; lab < (1 << n); lab++) {
                Tree t; t.n = n;
                int spos = 0, nid = 0;
                t.root = build_from_shape(&t, shape_codes[n][si], &spos, lab, &nid);
                all_trees[n][c++] = encode_tree(&t);
            }
        }
        qsort(all_trees[n], c, sizeof(uint32_t), cmp_u32);
        all_cnt[n] = c;
    }
    printf("Built labeled binary trees: n=3:%d, n=4:%d, n=5:%d\n", all_cnt[3], all_cnt[4], all_cnt[5]);
    printf("=== SWEEP 2E: BIDIRECTIONAL LABELED TREE COMBINATORS (n=3,4,5) ===\n");

    // 4 bits for (a,b,c,d), 4 bits for (p,q,r,s), 2 bits for (swR, swL) => 1024 systems!
    // Symmetry break: a=0 (512 systems!)
    #pragma omp parallel for schedule(dynamic)
    for (int id = 0; id < 512; id++) {
        Rule2 R;
        R.a = 0;
        R.b = (id >> 8) & 1;
        R.c = (id >> 7) & 1;
        R.d = (id >> 6) & 1;
        R.p = (id >> 5) & 1;
        R.q = (id >> 4) & 1;
        R.r = (id >> 3) & 1;
        R.s = (id >> 2) & 1;
        R.swR = (id >> 1) & 1;
        R.swL = id & 1;

        // Skip trivial inverse pairs where L literally undoes R on same labels: (c==p && d==q && r==a && s==b && swR==0 && swL==0)
        if (R.c == R.p && R.d == R.q && R.r == R.a && R.s == R.b && !R.swR && !R.swL) continue;
        // Skip spin-monotone rules where BOTH rules strictly increase or strictly decrease total #1s
        int dR = (R.c + R.d) - (R.a + R.b);
        int dL = (R.r + R.s) - (R.p + R.q);
        int spin_mono = (dR > 0 && dL > 0) || (dR < 0 && dL < 0);

        // Analyze n=4 (224 states) completely:
        // 1) Preorder deterministic dynamics (cycles, periods, max steps)
        // 2) Full non-deterministic reduction graph: strong normalization? confluence? normal-form strata!
        int cyc4 = 0, maxT4 = 0, maxP4 = 0, nP4 = 0, pers4[16];
        int N4 = all_cnt[4];
        int next4[224];
        for (int i = 0; i < N4; i++) {
            Tree t; decode_tree(all_trees[4][i], 4, &t);
            if (preorder_step(&t, t.root, &t.root, &R)) next4[i] = find_idx(4, encode_tree(&t));
            else next4[i] = -1;
        }
        for (int i = 0; i < N4; i++) {
            int vis[224]; memset(vis, -1, sizeof(vis));
            int cur = i, t = 0;
            while (cur >= 0 && vis[cur] < 0) { vis[cur] = t++; cur = next4[cur]; }
            if (cur >= 0) {
                int per = t - vis[cur];
                cyc4++;
                if (per > maxP4) maxP4 = per;
                int seen = 0; for (int k = 0; k < nP4; k++) if (pers4[k] == per) seen = 1;
                if (!seen && nP4 < 16) pers4[nP4++] = per;
            }
            if (t > maxT4) maxT4 = t;
        }

        // Check n=5 (1344 states) if n=4 looks exciting!
        int interesting = 0;
        if (cyc4 == 0 && !spin_mono && maxT4 >= 8) interesting = 1; // Non-monotone universal termination!
        if (cyc4 >= 20 && maxP4 >= 5 && nP4 <= 4) interesting = 2;  // Quantized high period!
        if (maxT4 >= 18) interesting = 3;                           // Super-long transients!
        if (!interesting) continue;

        int N5 = all_cnt[5];
        int next5[1344];
        int cyc5 = 0, maxT5 = 0, maxP5 = 0, nP5 = 0, pers5[32];
        for (int i = 0; i < N5; i++) {
            Tree t; decode_tree(all_trees[5][i], 5, &t);
            if (preorder_step(&t, t.root, &t.root, &R)) next5[i] = find_idx(5, encode_tree(&t));
            else next5[i] = -1;
        }
        for (int i = 0; i < N5; i++) {
            static __thread int vis5[1344], stamp5 = 0, vstep5[1344];
            stamp5++;
            if (stamp5 > 1000000000) { memset(vis5, 0, sizeof(vis5)); stamp5 = 1; }
            int cur = i, t = 0;
            while (cur >= 0 && vis5[cur] != stamp5) { vis5[cur] = stamp5; vstep5[cur] = t++; cur = next5[cur]; }
            if (cur >= 0) {
                int per = t - vstep5[cur];
                cyc5++;
                if (per > maxP5) maxP5 = per;
                int seen = 0; for (int k = 0; k < nP5; k++) if (pers5[k] == per) seen = 1;
                if (!seen && nP5 < 32) pers5[nP5++] = per;
            }
            if (t > maxT5) maxT5 = t;
        }

        // Also check full non-deterministic graph on n=4 for strong normalization & non-confluence!
        // Build adjacency list & check if DAG (Kahn's topo sort) and count distinct normal forms per start!
        int indeg[224] = {0}, outdeg[224] = {0};
        int adj[224][16];
        for (int i = 0; i < N4; i++) {
            Tree t; decode_tree(all_trees[4][i], 4, &t);
            uint32_t outs[16]; int oc = 0;
            collect_all_steps(&t, t.root, &R, outs, &oc);
            for (int k = 0; k < oc; k++) {
                int j = find_idx(4, outs[k]);
                int dup = 0; for (int m = 0; m < outdeg[i]; m++) if (adj[i][m] == j) dup = 1;
                if (!dup && j >= 0) { adj[i][outdeg[i]++] = j; indeg[j]++; }
            }
        }
        int q[224], qh = 0, qt = 0, visited_dag = 0;
        for (int i = 0; i < N4; i++) if (indeg[i] == 0) q[qt++] = i;
        while (qh < qt) {
            int u = q[qh++]; visited_dag++;
            for (int k = 0; k < outdeg[u]; k++) { int v = adj[u][k]; if (--indeg[v] == 0) q[qt++] = v; }
        }
        int strongly_norm4 = (visited_dag == N4);
        int nonconf4 = 0, max_nf_per_start = 0;
        if (strongly_norm4) {
            // Compute reachable normal forms for each node
            uint64_t rnf[224][4]; memset(rnf, 0, sizeof(rnf));
            for (int idx_q = N4 - 1; idx_q >= 0; idx_q--) {
                int u = q[idx_q];
                if (outdeg[u] == 0) rnf[u][u / 64] |= (1ULL << (u % 64));
                else {
                    for (int k = 0; k < outdeg[u]; k++) {
                        int v = adj[u][k];
                        for (int w = 0; w < 4; w++) rnf[u][w] |= rnf[v][w];
                    }
                }
                int pc = __builtin_popcountll(rnf[u][0]) + __builtin_popcountll(rnf[u][1]) +
                         __builtin_popcountll(rnf[u][2]) + __builtin_popcountll(rnf[u][3]);
                if (pc > 1) nonconf4++;
                if (pc > max_nf_per_start) max_nf_per_start = pc;
            }
        }

        int hit = 0;
        // (1) Strongly normalizing bidirectional non-spin-monotone AND non-confluent (or huge steps)!
        if (strongly_norm4 && !spin_mono && cyc5 == 0 && (nonconf4 > 0 || maxT5 >= 25)) hit = 1;
        // (2) Preorder ALWAYS terminates on n=4,5 even though full graph HAS cycles (not strongly normalizing)!
        if (!strongly_norm4 && cyc4 == 0 && cyc5 == 0 && maxT5 >= 15) hit = 2;
        // (3) Quantized high period across n=4,5!
        if (cyc5 >= 100 && maxP5 >= 6 && nP5 <= 5) hit = 3;
        // (4) Huge maxT5 >= 50
        if (maxT5 >= 50) hit = 4;

        if (hit) {
            #pragma omp critical
            {
                printf("[2E hit=%d] R:%d(%d)->%d,%d(sw%d) L:%d(%d)->%d,%d(sw%d) | SN4=%d NC4=%d maxNF=%d | n4:T=%d C=%d Pmax=%d | n5:T=%d C=%d P={",
                    hit, R.a,R.b,R.c,R.d,R.swR, R.p,R.q,R.r,R.s,R.swL,
                    strongly_norm4, nonconf4, max_nf_per_start,
                    maxT4, cyc4, maxP4, maxT5, cyc5);
                for (int k = 0; k < nP5 && k < 8; k++) printf("%s%d", k?",":"", pers5[k]);
                printf("}\n");
            }
        }
    }
    return 0;
}
