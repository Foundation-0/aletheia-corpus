#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

// Verify Territory 2 bidirectional labeled tree combinators at n=6 (8,448) and n=7 (54,912):
// Candidate A: R: 0(1(x,y),z) -> 1(x, 1(y,z))  [dR = +1]
//              L: 0(x, 1(y,z)) -> 0(0(x,y),z)  [dL = -1]
// Candidate B (swapped!): R: 0(1(x,y),z) -> 1(y, 1(x,z)) [dR=+1], L: 0(x,1(y,z)) -> 0(0(x,z),y) [dL=-1]
// Candidate C: R: 0(1(x,y),z) -> 1(x, 0(y,z)) [dR=0], L: 1(x,1(y,z)) -> 0(1(x,z),y) [dL=-1]
// Candidate D: Check ALL 2E P={3,9} rules to see whether cycles are just local 3-node traps (GUILLOTINE CHECK)!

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

static void check_rule_at_n(const char *name, Rule2 R, int n) {
    int N = cnt_n[n];
    int *indeg = calloc(N, sizeof(int));
    int *outdeg = calloc(N, sizeof(int));
    int (*adj)[24] = calloc(N, sizeof(*adj));
    #pragma omp parallel for
    for (int i = 0; i < N; i++) {
        Tree t; decode_tree(trees_n[n][i], n, &t);
        uint32_t outs[24]; int oc = 0;
        collect_all(&t, t.root, &R, outs, &oc);
        int deg = 0;
        for (int k = 0; k < oc; k++) {
            int j = find_idx(n, outs[k]);
            int dup = 0; for (int m = 0; m < deg; m++) if (adj[i][m] == j) dup = 1;
            if (!dup && j >= 0) adj[i][deg++] = j;
        }
        outdeg[i] = deg;
    }
    for (int i = 0; i < N; i++)
        for (int k = 0; k < outdeg[i]; k++) indeg[adj[i][k]]++;

    int *q = malloc(N * sizeof(int));
    int qh = 0, qt = 0;
    for (int i = 0; i < N; i++) if (indeg[i] == 0) q[qt++] = i;
    while (qh < qt) {
        int u = q[qh++];
        for (int k = 0; k < outdeg[u]; k++) if (--indeg[adj[u][k]] == 0) q[qt++] = adj[u][k];
    }
    if (qt < N) {
        printf("[%s] n=%d: NOT STRONGLY NORMALIZING! (%d/%d in DAG)\n", name, n, qt, N);
    } else {
        int *dmin = malloc(N * sizeof(int)), *dmax = malloc(N * sizeof(int));
        int *smin = malloc(N * sizeof(int)), *smax = malloc(N * sizeof(int));
        int *rmask = malloc(N * sizeof(int)), *nf_ex = malloc(N * sizeof(int));
        int nc = 0, spin_viol = 0, root_viol = 0, len_diff = 0, maxD = 0, maxDiffLen = 0, nfs = 0;
        for (int qi = N - 1; qi >= 0; qi--) {
            int u = q[qi];
            if (outdeg[u] == 0) {
                nfs++;
                Tree t; decode_tree(trees_n[n][u], n, &t);
                int sp = 0; for (int i = 0; i < n; i++) sp += t.nd[i].c;
                dmin[u] = dmax[u] = 0; smin[u] = smax[u] = sp;
                rmask[u] = 1 << t.nd[t.root].c; nf_ex[u] = u;
            } else {
                dmin[u] = 999999; dmax[u] = -1; smin[u] = 999999; smax[u] = -1;
                rmask[u] = 0; nf_ex[u] = -1;
                for (int k = 0; k < outdeg[u]; k++) {
                    int v = adj[u][k];
                    if (dmin[v]+1 < dmin[u]) dmin[u] = dmin[v]+1;
                    if (dmax[v]+1 > dmax[u]) dmax[u] = dmax[v]+1;
                    if (smin[v] < smin[u]) smin[u] = smin[v];
                    if (smax[v] > smax[u]) smax[u] = smax[v];
                    rmask[u] |= rmask[v];
                    if (nf_ex[u] == -1) nf_ex[u] = nf_ex[v];
                    else if (nf_ex[u] != nf_ex[v]) nf_ex[u] = -2;
                }
                if (nf_ex[u] == -2) {
                    nc++;
                    if (smin[u] != smax[u]) spin_viol++;
                    if (rmask[u] == 3) root_viol++;
                    if (dmin[u] != dmax[u]) { len_diff++; if (dmax[u]-dmin[u] > maxDiffLen) maxDiffLen = dmax[u]-dmin[u]; }
                }
                if (dmax[u] > maxD) maxD = dmax[u];
            }
        }
        printf("[%s] n=%d (N=%5d): SN=YES! NFs=%5d NC=%5d maxD=%2d | spin_viol=%d root_viol=%d len_diff=%d(maxGap=%d)\n",
            name, n, N, nfs, nc, maxD, spin_viol, root_viol, len_diff, maxDiffLen);
        free(dmin); free(dmax); free(smin); free(smax); free(rmask); free(nf_ex);
    }
    free(indeg); free(outdeg); free(adj); free(q);
}

int main() {
    for (int n = 0; n <= 7; n++) gen_shapes(n);
    for (int n = 3; n <= 7; n++) {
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
    Rule2 A = {0,1, 1,1, 0,  0,1, 0,0, 0}; // dR=+1, dL=-1, no swaps
    Rule2 B = {0,1, 1,1, 1,  0,1, 0,0, 1}; // dR=+1, dL=-1, BOTH swaps!
    Rule2 C = {0,1, 1,0, 0,  1,1, 0,1, 1}; // dR=0, dL=-1, swap L
    Rule2 D = {0,1, 1,1, 0,  0,1, 0,1, 0}; // dR=+1, dL=0
    for (int n = 3; n <= 7; n++) check_rule_at_n("A:0(1)->11,0(1)->00", A, n);
    for (int n = 3; n <= 7; n++) check_rule_at_n("B:swapped A        ", B, n);
    for (int n = 3; n <= 7; n++) check_rule_at_n("C:0(1)->10,1(1)->01", C, n);
    for (int n = 3; n <= 7; n++) check_rule_at_n("D:0(1)->11,0(1)->01", D, n);
    return 0;
}
