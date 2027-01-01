/* Probe 2: Synchronous cyclic quandle CA F_L(x)_i = x_i |> x_{i+1 mod L}
 * Exact exhaustive comparison of non-isomorphic S4_trans (involutory) vs S4_4cyc (order-4)
 * for L = 2..8 (up to 6^8 = 1,679,616 states). Verifies chromatic image defect & cohomological invariance. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <assert.h>

static const int T1[6][6] = {
    {0,0,5,4,3,2}, {1,1,4,5,2,3}, {5,4,2,2,1,0}, {4,5,3,3,0,1}, {3,2,1,0,4,4}, {2,3,0,1,5,5}
};
static const int T2[6][6] = {
    {0,0,5,4,2,3}, {1,1,4,5,3,2}, {4,5,2,2,1,0}, {5,4,3,3,0,1}, {3,2,0,1,4,4}, {2,3,1,0,5,5}
};

typedef struct { uint64_t N, im, attr; int maxT, ncyc, cyc[1200]; } Res;

static Res run_ca(const int T[6][6], int L) {
    Res R = {1, 0, 0, 0, 0, {0}};
    for (int i = 0; i < L; i++) R.N *= 6;
    uint32_t *nxt = malloc(R.N * sizeof(uint32_t)), *path = malloc(R.N * sizeof(uint32_t));
    uint8_t *img = calloc(R.N, 1), *st = calloc(R.N, 1);
    uint16_t *dist = calloc(R.N, sizeof(uint16_t));
    int d[10];
    for (uint64_t s = 0; s < R.N; s++) {
        uint64_t t = s, ns = 0;
        for (int i = L - 1; i >= 0; i--) { d[i] = t % 6; t /= 6; }
        for (int i = 0; i < L; i++) ns = ns * 6 + T[d[i]][d[(i + 1) % L]];
        nxt[s] = (uint32_t)ns; img[ns] = 1;
    }
    for (uint64_t s = 0; s < R.N; s++) R.im += img[s];
    for (uint64_t s = 0; s < R.N; s++) {
        if (st[s] == 2) continue;
        int pl = 0; uint32_t c = (uint32_t)s;
        while (st[c] == 0) { st[c] = 1; path[pl++] = c; c = nxt[c]; }
        if (st[c] == 1) {
            int k = pl - 1; while (path[k] != c) k--;
            int cl = pl - k; R.attr += cl;
            if (cl < 1200) R.cyc[cl]++;
            if (cl > R.ncyc) R.ncyc = cl;
            for (int j = k; j < pl; j++) { st[path[j]] = 2; dist[path[j]] = 0; }
            for (int j = k - 1; j >= 0; j--) {
                st[path[j]] = 2; dist[path[j]] = dist[path[j + 1]] + 1;
                if (dist[path[j]] > R.maxT) R.maxT = dist[path[j]];
            }
        } else {
            int d0 = dist[c];
            for (int j = pl - 1; j >= 0; j--) {
                st[path[j]] = 2; dist[path[j]] = ++d0;
                if (d0 > R.maxT) R.maxT = d0;
            }
        }
    }
    free(nxt); free(path); free(img); free(st); free(dist);
    return R;
}

int main(void) {
    for (int L = 2; L <= 8; L++) {
        Res a = run_ca(T1, L), b = run_ca(T2, L);
        uint64_t pred = (L % 2 == 0) ? (a.N / 3) : (a.N - (1ULL << (2*L - 1)) + (1ULL << L));
        assert(a.im == pred && b.im == pred && a.attr == b.attr && a.maxT == b.maxT);
        int same_cyc = (a.ncyc == b.ncyc);
        for (int c = 1; c <= a.ncyc && c < 1200 && same_cyc; c++)
            if (a.cyc[c] != b.cyc[c]) same_cyc = 0;
        printf("L=%d N=%7llu |Im|=%7llu (pred=OK) |Attr|=%6llu maxT=%2d same_cycles=%s\n",
               L, (unsigned long long)a.N, (unsigned long long)a.im,
               (unsigned long long)a.attr, a.maxT, same_cyc ? "YES" : "NO(2x-split)");
        if (!same_cyc) {
            printf("   trans:"); for (int c=1; c<=a.ncyc && c<1200; c++) if (a.cyc[c]) printf(" %d:%d", c, a.cyc[c]);
            printf("\n   4cyc :"); for (int c=1; c<=b.ncyc && c<1200; c++) if (b.cyc[c]) printf(" %d:%d", c, b.cyc[c]);
            printf("\n");
        }
    }
    return 0;
}
