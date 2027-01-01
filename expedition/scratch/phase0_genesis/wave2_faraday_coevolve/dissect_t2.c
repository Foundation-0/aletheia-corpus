#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

// Territory 2 Deep Audit:
// Check our bidirectional labeled tree combinators at n=6 (8448 states) & n=7 (54912 states)
// Specifically check:
//  (1) Which SN4=1 non-confluent bidirectional rules remain strongly normalizing at n=5, 6
//      AND check for hidden normal-form invariants (spin count, root label, left-depth, step count, NF count)!
//  (2) Check the P={3,9} rules at n=6 and n=7 (do they stay {3,9} or grow to {3,9,27} or break?)!
//  (3) ALSO check if ANY non-erasing 2-combinator tree system has a wild miracle!

typedef struct { int l, r, c; } Node;
typedef struct { int n, root; Node nd[9]; } Tree;

static void enc_rec(const Tree *t, int u, uint32_t *bits, int *pos) {
    if (u < 0) { (*pos)++; return; }
    *bits |= (1U << (*pos)++);
    if (t->nd[u].c) *bits |= (1U << (*pos)++); else (*pos)++;
    enc_rec(t, t->nd[u].l, bits, pos);
    enc_rec(t, t->nd[u].r, bits, pos);
}
static inline uint32_t encode_tree(const Tree *t) {
    uint32_t bits = 0; int pos = 0; enc_rec(t, t->root, &bits, &pos); return bits;
}
static int dec_rec(Tree *t, uint32_t bits, int *pos, int *nid) {
    if (!((bits >> (*pos)++) & 1)) return -1;
    int id = (*nid)++;
    t->nd[id].c = (bits >> (*pos)++) & 1;
    t->nd[id].l = dec_rec(t, bits, pos, nid);
    t->nd[id].r = dec_rec(t, bits, pos, nid);
    return id;
}
static inline void decode_tree(uint32_t code, int n, Tree *t) {
    t->n = n; int pos = 0, nid = 0; t->root = dec_rec(t, code, &pos, &nid);
}

static uint32_t shape_codes[8][500];
static int shape_cnt[8];
static void gen_shapes(int n) {
    if (n == 0) { shape_codes[0][0] = 0; shape_cnt[0] = 1; return; }
    int cnt = 0;
    for (int l = 0; l < n; l++) {
        int r = n - 1 - l;
        for (int i = 0; i < shape_cnt[l]; i++)
            for (int j = 0; j < shape_cnt[r]; j++)
                shape_codes[n][cnt++] = 1U | (shape_codes[l][i] << 1) | (shape_codes[r][j] << (2*l + 2));
    }
    shape_cnt[n] = cnt;
}
static int build_from_shape(Tree *t, uint32_t sc, int *spos, int labels, int *nid) {
    if (!((sc >> (*spos)++) & 1)) return -1;
    int id = (*nid)++;
    t->nd[id].c = (labels >> id) & 1;
    t->nd[id].l = build_from_shape(t, sc, spos, labels, nid);
    t->nd[id].r = build_from_shape(t, sc, spos, labels, nid);
    return id;
}
static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t*)a, y = *(const uint32_t*)b;
    return (x > y) - (x < y);
}

typedef struct { int a, b, c, d, swR, p, q, r, s, swL; } Rule2;

static int preorder_step(Tree *t, int u, int *pptr, const Rule2 *R) {
    if (u < 0) return 0;
    int l = t->nd[u].l, r = t->nd[u].r;
    if (t->nd[u].c == R->a && l >= 0 && t->nd[l].c == R->b) {
        int x = t->nd[l].l, y = t->nd[l].r, z = r;
        t->nd[l].c = R->c; t->nd[u].c = R->d;
        if (!R->swR) { t->nd[l].l = x; t->nd[l].r = u; t->nd[u].l = y; t->nd[u].r = z; }
        else         { t->nd[l].l = y; t->nd[l].r = u; t->nd[u].l = x; t->nd[u].r = z; }
        *pptr = l; return 1;
    }
    if (t->nd[u].c == R->p && r >= 0 && t->nd[r].c == R->q) {
        int x = l, y = t->nd[r].l, z = t->nd[r].r;
        t->nd[r].c = R->r; t->nd[u].c = R->s;
        if (!R->swL) { t->nd[r].l = u; t->nd[r].r = z; t->nd[u].l = x; t->nd[u].r = y; }
        else         { t->nd[r].l = u; t->nd[r].r = y; t->nd[u].l = x; t->nd[u].r = z; }
        *pptr = r; return 1;
    }
    if (preorder_step(t, t->nd[u].l, &t->nd[u].l, R)) return 1;
    if (preorder_step(t, t->nd[u].r, &t->nd[u].r, R)) return 1;
    return 0;
}

static void collect_all(const Tree *orig, int u, const Rule2 *R, uint32_t *out, int *cnt) {
    if (u < 0) return;
    int l = orig->nd[u].l, r = orig->nd[u].r;
    if (orig->nd[u].c == R->a && l >= 0 && orig->nd[l].c == R->b) {
        Tree t = *orig; int x = t.nd[l].l, y = t.nd[l].r, z = r;
        t.nd[l].c = R->c; t.nd[u].c = R->d;
        if (!R->swR) { t.nd[l].l = x; t.nd[l].r = u; t.nd[u].l = y; t.nd[u].r = z; }
        else         { t.nd[l].l = y; t.nd[l].r = u; t.nd[u].l = x; t.nd[u].r = z; }
        if (t.root == u) t.root = l;
        else for (int i=0;i<t.n;i++) if (i!=l) { if (t.nd[i].l==u) {t.nd[i].l=l;break;} if (t.nd[i].r==u) {t.nd[i].r=l;break;} }
        out[(*cnt)++] = encode_tree(&t);
    }
    if (orig->nd[u].c == R->p && r >= 0 && orig->nd[r].c == R->q) {
        Tree t = *orig; int x = l, y = t.nd[r].l, z = t.nd[r].r;
        t.nd[r].c = R->r; t.nd[u].c = R->s;
        if (!R->swL) { t.nd[r].l = u; t.nd[r].r = z; t.nd[u].l = x; t.nd[u].r = y; }
        else         { t.nd[r].l = u; t.nd[r].r = y; t.nd[u].l = x; t.nd[u].r = z; }
        if (t.root == u) t.root = r;
        else for (int i=0;i<t.n;i++) if (i!=r) { if (t.nd[i].l==u) {t.nd[i].l=r;break;} if (t.nd[i].r==u) {t.nd[i].r=r;break;} }
        out[(*cnt)++] = encode_tree(&t);
    }
    collect_all(orig, l, R, out, cnt);
    collect_all(orig, r, R, out, cnt);
}

static uint32_t *trees_n[8];
static int cnt_n[8];

static int find_idx(int n, uint32_t code) {
    int lo = 0, hi = cnt_n[n] - 1;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        if (trees_n[n][mid] == code) return mid;
        if (trees_n[n][mid] < code) lo = mid + 1; else hi = mid - 1;
    }
    return -1;
}

static int tree_spin_sum(const Tree *t) {
    int s = 0; for (int i = 0; i < t->n; i++) s += t->nd[i].c; return s;
}

int main() {
    for (int n = 0; n <= 7; n++) gen_shapes(n);
    for (int n = 4; n <= 7; n++) {
        cnt_n[n] = shape_cnt[n] * (1 << n);
        trees_n[n] = malloc(cnt_n[n] * sizeof(uint32_t));
        int c = 0;
        for (int si = 0; si < shape_cnt[n]; si++)
            for (int lab = 0; lab < (1 << n); lab++) {
                Tree t; t.n = n; int sp = 0, nid = 0;
                t.root = build_from_shape(&t, shape_codes[n][si], &sp, lab, &nid);
                trees_n[n][c++] = encode_tree(&t);
            }
        qsort(trees_n[n], c, sizeof(uint32_t), cmp_u32);
    }
    printf("Built trees n=4:%d, n=5:%d, n=6:%d, n=7:%d\n", cnt_n[4], cnt_n[5], cnt_n[6], cnt_n[7]);

    // 1. Test the P={3,9} rules on n=4,5,6,7!
    Rule2 p9_rules[4] = {
        {0,0, 1,0, 0,  1,1, 0,0, 1},
        {0,0, 1,1, 1,  1,0, 0,0, 1},
        {0,0, 1,1, 1,  1,1, 0,1, 0},
        {0,1, 1,1, 1,  1,1, 0,0, 1},
    };
    printf("\n=== TEST P={3,9} TREE COMBINATORS ON n=4,5,6,7 ===\n");
    for (int ri = 0; ri < 4; ri++) {
        Rule2 R = p9_rules[ri];
        printf("Rule %d: R:%d(%d)->%d,%d(sw%d) L:%d(%d)->%d,%d(sw%d)\n",
            ri, R.a,R.b,R.c,R.d,R.swR, R.p,R.q,R.r,R.s,R.swL);
        for (int n = 4; n <= 7; n++) {
            int N = cnt_n[n];
            int *nxt = malloc(N * sizeof(int));
            #pragma omp parallel for
            for (int i = 0; i < N; i++) {
                Tree t; decode_tree(trees_n[n][i], n, &t);
                if (preorder_step(&t, t.root, &t.root, &R)) nxt[i] = find_idx(n, encode_tree(&t));
                else nxt[i] = -1;
            }
            int *vis = calloc(N, sizeof(int));
            int *st = calloc(N, sizeof(int));
            int pcnt[128] = {0}, over = 0, cycs = 0, maxT = 0;
            for (int i = 0; i < N; i++) {
                int cur = i, t = 0, id = i + 1;
                while (cur >= 0 && vis[cur] != id) {
                    vis[cur] = id; st[cur] = t++; cur = nxt[cur];
                }
                if (cur >= 0) {
                    int per = t - st[cur];
                    cycs++;
                    if (per < 128) pcnt[per]++; else over++;
                }
                if (t > maxT) maxT = t;
            }
            printf("  n=%d: N=%5d cyc=%5d maxT=%3d P={", n, N, cycs, maxT);
            int first = 1;
            for (int p = 1; p < 128; p++) if (pcnt[p]) { printf("%s%d:%d", first?"":",", p, pcnt[p]); first = 0; }
            if (over) printf(",>127:%d", over);
            printf("}\n");
            free(nxt); free(vis); free(st);
        }
    }

    // 2. Check ALL 512 bidirectional rules for:
    //    (a) Non-spin-monotone, STRONGLY NORMALIZING at n=5 AND n=6, NON-CONFLUENT,
    //        YET ALL normal forms of EVERY tree T have an EXACT INVARIANT (e.g. same spin sum, OR same root, OR same step length, OR exact non-trivial max step count)!
    printf("\n=== CHECK ALL 512 BIDIRECTIONAL TREE RULES FOR NON-CONFLUENT INVARIANTS AT n=5 ===\n");
    int N5 = cnt_n[5];
    #pragma omp parallel for schedule(dynamic)
    for (int id = 0; id < 512; id++) {
        Rule2 R = {0, (id>>8)&1, (id>>7)&1, (id>>6)&1, (id>>1)&1, (id>>5)&1, (id>>4)&1, (id>>3)&1, (id>>2)&1, id&1};
        int dR = (R.c + R.d) - (R.a + R.b), dL = (R.r + R.s) - (R.p + R.q);
        // Require genuinely opposite spin changes (or at least one 0 and one nonzero, OR both 0!)
        // Wait: if both dR==0 and dL==0, spin sum is trivially conserved! So check spin-invariant ONLY when dR!=0 || dL!=0!
        if ((dR > 0 && dL > 0) || (dR < 0 && dL < 0)) continue;

        int *indeg = calloc(N5, sizeof(int));
        int *outdeg = calloc(N5, sizeof(int));
        int (*adj)[16] = calloc(N5, sizeof(*adj));
        for (int i = 0; i < N5; i++) {
            Tree t; decode_tree(trees_n[5][i], 5, &t);
            uint32_t outs[16]; int oc = 0;
            collect_all(&t, t.root, &R, outs, &oc);
            for (int k = 0; k < oc; k++) {
                int j = find_idx(5, outs[k]);
                int dup = 0; for (int m = 0; m < outdeg[i]; m++) if (adj[i][m] == j) dup = 1;
                if (!dup && j >= 0) { adj[i][outdeg[i]++] = j; indeg[j]++; }
            }
        }
        int *q = malloc(N5 * sizeof(int));
        int qh = 0, qt = 0;
        for (int i = 0; i < N5; i++) if (indeg[i] == 0) q[qt++] = i;
        while (qh < qt) {
            int u = q[qh++];
            for (int k = 0; k < outdeg[u]; k++) if (--indeg[adj[u][k]] == 0) q[qt++] = adj[u][k];
        }
        if (qt == N5) { // Strongly normalizing at n=5!
            // Compute min_dist, max_dist to NF, spin_min/max of reachable NFs, root_mask of reachable NFs, #reachable NFs!
            int *dmin = malloc(N5 * sizeof(int)), *dmax = malloc(N5 * sizeof(int));
            int *smin = malloc(N5 * sizeof(int)), *smax = malloc(N5 * sizeof(int));
            int *rmask = malloc(N5 * sizeof(int));
            int *nf_ex = malloc(N5 * sizeof(int)); // -2 if multiple NFs, else unique NF index
            int nc = 0, same_len_all = 1, same_spin_all = 1, same_root_all = 1, glob_maxd = 0;
            for (int qi = N5 - 1; qi >= 0; qi--) {
                int u = q[qi];
                if (outdeg[u] == 0) {
                    Tree t; decode_tree(trees_n[5][u], 5, &t);
                    dmin[u] = dmax[u] = 0;
                    smin[u] = smax[u] = tree_spin_sum(&t);
                    rmask[u] = 1 << t.nd[t.root].c;
                    nf_ex[u] = u;
                } else {
                    dmin[u] = 999999; dmax[u] = -1;
                    smin[u] = 999999; smax[u] = -1;
                    rmask[u] = 0;
                    nf_ex[u] = -1;
                    for (int k = 0; k < outdeg[u]; k++) {
                        int v = adj[u][k];
                        if (dmin[v] + 1 < dmin[u]) dmin[u] = dmin[v] + 1;
                        if (dmax[v] + 1 > dmax[u]) dmax[u] = dmax[v] + 1;
                        if (smin[v] < smin[u]) smin[u] = smin[v];
                        if (smax[v] > smax[u]) smax[u] = smax[v];
                        rmask[u] |= rmask[v];
                        if (nf_ex[u] == -1) nf_ex[u] = nf_ex[v];
                        else if (nf_ex[u] != nf_ex[v]) nf_ex[u] = -2;
                    }
                    if (nf_ex[u] == -2) {
                        nc++;
                        if (dmin[u] != dmax[u]) same_len_all = 0;
                        if (smin[u] != smax[u]) same_spin_all = 0;
                        if (rmask[u] == 3) same_root_all = 0;
                    }
                    if (dmax[u] > glob_maxd) glob_maxd = dmax[u];
                }
            }
            int non_triv_spin = (same_spin_all && (dR != 0 || dL != 0));
            if ((nc >= 50 && (same_len_all || non_triv_spin || same_root_all)) || glob_maxd >= 25) {
                #pragma omp critical
                printf("[SN5] R:%d(%d)->%d,%d(sw%d) L:%d(%d)->%d,%d(sw%d) | dR=%d dL=%d | NC=%d maxD=%d | sameLen=%d sameSpin=%d sameRoot=%d\n",
                    R.a,R.b,R.c,R.d,R.swR, R.p,R.q,R.r,R.s,R.swL, dR, dL,
                    nc, glob_maxd, same_len_all, non_triv_spin, same_root_all);
            }
            free(dmin); free(dmax); free(smin); free(smax); free(rmask); free(nf_ex);
        }
        free(indeg); free(outdeg); free(adj); free(q);
    }
    return 0;
}
