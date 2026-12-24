// Round 2 (Model B) independent exact f(n). DIFFERENT algorithm from work/fexact.c:
// for EVERY k we recompute v_p(C(n,k)) from scratch via Legendre digit sums
//   v_p(C(n,k)) = (s_p(k) + s_p(n-k) - s_p(n)) / (p-1)
// No incremental state, so no drift is possible. Exact 64-bit integer arithmetic.
// usage: r2fexact n1 n2 ...   (n < 2^62)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned long long u64;
typedef long long i64;

static int factor(u64 n, u64 *p, int *a){
    int w = 0;
    for (u64 q = 2; q * q <= n; q++) if (n % q == 0) {
        p[w] = q; a[w] = 0;
        while (n % q == 0) { n /= q; a[w]++; }
        w++;
    }
    if (n > 1) { p[w] = n; a[w] = 1; w++; }
    return w;
}
static u64 dsum(u64 x, u64 p){ u64 s = 0; while (x) { s += x % p; x /= p; } return s; }

int main(int argc, char **argv){
    for (int ai = 1; ai < argc; ai++) {
        u64 n = strtoull(argv[ai], 0, 10);
        u64 p[64]; int a[64];
        int w = factor(n, p, a);
        if (w == 1 && a[0] == 1) { printf("n=%llu prime\n", n); continue; }
        u64 sn[64];
        for (int i = 0; i < w; i++) sn[i] = dsum(n, p[i]);
        u64 best = n + 1, bestk = 0;
        for (u64 k = 2; k <= n / 2; k++) {
            u64 g = 1;
            for (int i = 0; i < w; i++) {
                u64 v = (dsum(k, p[i]) + dsum(n - k, p[i]) - sn[i]) / (p[i] - 1);
                u64 e = v < (u64)a[i] ? v : (u64)a[i];
                for (u64 j = 0; j < e; j++) g *= p[i];
            }
            if (g < best) { best = g; bestk = k; }
        }
        u64 P = 0, Q = 0;
        for (int i = 0; i < w; i++) {
            if (p[i] > P) P = p[i];
            u64 pp = 1; for (int j = 0; j < a[i]; j++) pp *= p[i];
            if (pp > Q) Q = pp;
        }
        printf("n=%llu f=%llu R=n/f=%llu k*=%llu P=%llu Q=%llu n/P=%llu n/Q=%llu\n",
               n, best, n / best, bestk, P, Q, n / P, n / Q);
        fflush(stdout);
    }
    return 0;
}
