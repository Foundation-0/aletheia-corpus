// bf.c -- independent slow brute force for full-support atoms on every 5-subset of R(m,n).
// No symmetry reduction, no lattice bases, no parallelepipeds.
// For each 5-subset: Lbig = sum of the three largest nonnegative-circuit lengths (Caratheodory bound:
// every atom has length < Lbig, or is a circuit). Enumerate ALL nonnegative kernel vectors with
// length <= Lbig by looping over 3 coordinates and solving the other two by Cramer's rule, sort by
// length, then sieve: x is an atom iff no previously found atom h satisfies h <= x.
// Output per subset: "i1 i2 i3 i4 i5 maxlen count" (full-support atoms), same as d5 -full.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>

static int VX[4096], VY[4096], NV;
static long gcdl(long a, long b) { if (a < 0) a = -a; if (b < 0) b = -b; while (b) { long t = a % b; a = b; b = t; } return a; }

typedef struct { short x[5]; short l; } P;
static int cmpP(const void *a, const void *b) { return ((const P *)a)->l - ((const P *)b)->l; }

int main(int argc, char **argv) {
    int m = atoi(argv[1]), n = atoi(argv[2]);
    NV = 0;
    for (int x = -m; x <= m; x++) for (int y = -n; y <= n; y++) if (x || y) { VX[NV] = x; VY[NV] = y; NV++; }
    int npairs = NV * (NV - 1) / 2, *A1 = malloc(npairs * sizeof(int)), *A2 = malloc(npairs * sizeof(int)), np = 0;
    for (int i = 0; i < NV; i++) for (int j = i + 1; j < NV; j++) { A1[np] = i; A2[np] = j; np++; }
    #pragma omp parallel
    {
        long cap = 1 << 16; P *pts = malloc(cap * sizeof(P)); P *hb = malloc(cap * sizeof(P));
        #pragma omp for schedule(dynamic, 1)
        for (int pp = 0; pp < np; pp++) {
            int s[5]; s[0] = A1[pp]; s[1] = A2[pp];
            for (s[2] = s[1] + 1; s[2] < NV; s[2]++) for (s[3] = s[2] + 1; s[3] < NV; s[3]++) for (s[4] = s[3] + 1; s[4] < NV; s[4]++) {
                long vx[5], vy[5];
                for (int i = 0; i < 5; i++) { vx[i] = VX[s[i]]; vy[i] = VY[s[i]]; }
                // nonnegative circuits: brute force over all supports of size 2 and 3 by direct search
                // of the 1-dim kernel restricted to the support (small integer search, independent code).
                long clen[32]; int nc = 0; int cover = 0;
                for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++) {
                    // pair: find smallest positive (a,b) with a vi + b vj = 0
                    for (long a = 1; a <= 2 * (m > n ? m : n); a++) {
                        int found = 0;
                        for (long b = 1; b <= 2 * (m > n ? m : n); b++) if (a * vx[i] + b * vx[j] == 0 && a * vy[i] + b * vy[j] == 0) { clen[nc++] = a + b; cover |= (1 << i) | (1 << j); found = 1; break; }
                        if (found) break;
                    }
                }
                for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++) for (int k = j + 1; k < 5; k++) {
                    long dij = vx[i] * vy[j] - vy[i] * vx[j], djk = vx[j] * vy[k] - vy[j] * vx[k], dki = vx[k] * vy[i] - vy[k] * vx[i];
                    if (!dij || !djk || !dki) continue;
                    if ((djk > 0) == (dki > 0) && (dki > 0) == (dij > 0)) {
                        long g = gcdl(gcdl(djk, dki), dij);
                        clen[nc++] = (labs(djk) + labs(dki) + labs(dij)) / g; cover |= (1 << i) | (1 << j) | (1 << k);
                    }
                }
                int maxlen = 0, count = 0;
                long anydet = 0; int p = -1, q = -1;
                for (int i = 0; i < 5 && p < 0; i++) for (int j = i + 1; j < 5; j++) if (vx[i] * vy[j] - vy[i] * vx[j]) { p = i; q = j; break; }
                if (p >= 0 && cover == 31) {
                    // Lbig = sum of 3 largest circuit lengths
                    for (int a = 0; a < nc; a++) for (int b = a + 1; b < nc; b++) if (clen[b] > clen[a]) { long t = clen[a]; clen[a] = clen[b]; clen[b] = t; }
                    long Lbig = 0; for (int a = 0; a < 3 && a < nc; a++) Lbig += clen[a];
                    int fr[3], f = 0; for (int i = 0; i < 5; i++) if (i != p && i != q) fr[f++] = i;
                    long D = vx[p] * vy[q] - vy[p] * vx[q];
                    long npts = 0;
                    for (long a0 = 0; a0 <= Lbig; a0++) for (long a1 = 0; a0 + a1 <= Lbig; a1++) for (long a2 = 0; a0 + a1 + a2 <= Lbig; a2++) {
                        long wx = -(a0 * vx[fr[0]] + a1 * vx[fr[1]] + a2 * vx[fr[2]]);
                        long wy = -(a0 * vy[fr[0]] + a1 * vy[fr[1]] + a2 * vy[fr[2]]);
                        long np_ = wx * vy[q] - wy * vx[q], nq = vx[p] * wy - vy[p] * wx;
                        if (np_ % D || nq % D) continue;
                        long ap = np_ / D, aq = nq / D;
                        if (ap < 0 || aq < 0) continue;
                        long L = a0 + a1 + a2 + ap + aq;
                        if (L == 0 || L > Lbig) continue;
                        if (npts == cap) { cap *= 2; pts = realloc(pts, cap * sizeof(P)); hb = realloc(hb, cap * sizeof(P)); }
                        P *X = &pts[npts++];
                        X->x[p] = ap; X->x[q] = aq; X->x[fr[0]] = a0; X->x[fr[1]] = a1; X->x[fr[2]] = a2; X->l = L;
                        // sanity
                        long sx = 0, sy = 0; for (int i = 0; i < 5; i++) { sx += X->x[i] * vx[i]; sy += X->x[i] * vy[i]; }
                        if (sx || sy) { fprintf(stderr, "bad kernel point\n"); exit(1); }
                    }
                    qsort(pts, npts, sizeof(P), cmpP);
                    long nh = 0;
                    for (long k = 0; k < npts; k++) {
                        int red = 0;
                        for (long h = 0; h < nh && !red; h++) {
                            int le = 1; for (int i = 0; i < 5; i++) if (hb[h].x[i] > pts[k].x[i]) { le = 0; break; }
                            if (le && hb[h].l < pts[k].l) red = 1;
                        }
                        if (!red) {
                            hb[nh++] = pts[k];
                            int full = 1; for (int i = 0; i < 5; i++) if (pts[k].x[i] <= 0) full = 0;
                            if (full) { count++; if (pts[k].l > maxlen) maxlen = pts[k].l; }
                        }
                    }
                    // sanity: no atom reaches Lbig (bound is strict for non-circuits)
                    if (maxlen >= Lbig) { fprintf(stderr, "Lbig reached!\n"); exit(1); }
                }
                (void)anydet;
                #pragma omp critical
                printf("%d %d %d %d %d %d %d\n", s[0], s[1], s[2], s[3], s[4], maxlen, count);
            }
        }
    }
    return 0;
}
