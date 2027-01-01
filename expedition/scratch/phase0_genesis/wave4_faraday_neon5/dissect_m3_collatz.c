#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

typedef __int128 i128;
static i128 iabs128(i128 x) { return x < 0 ? -x : x; }
static i128 gcd128(i128 a, i128 b) {
    a = iabs128(a); b = iabs128(b);
    while (b) { i128 t = a % b; a = b; b = t; }
    return a;
}
static i128 oddpart128(i128 x) {
    x = iabs128(x);
    if (x == 0) return 0;
    while ((x & 1) == 0) x >>= 1;
    return x;
}
static void print_i128(i128 x) {
    if (x == 0) { putchar('0'); return; }
    if (x < 0) { putchar('-'); x = -x; }
    char buf[64]; int n = 0;
    while (x > 0) { buf[n++] = '0' + (int)(x % 10); x /= 10; }
    while (n--) putchar(buf[n]);
}

static inline i128 step128(int id, i128 x0, i128 x1, i128 x2) {
    int ev = ((x0 & 1) == 0);
    switch (id) {
        case 1: return ev ? (x0/2 - x1 - x2) : (x0 + x1);
        case 4: return ev ? (x0/2 - x2) : (x1 + 1);
        case 5: return ev ? (x0/2 + x1) : (-x1 - x2);
    }
    return 0;
}

static int run128(int id, i128 a, i128 b, i128 c, int max_steps, int *out_tr, i128 *out_amp, i128 *cyc) {
    i128 t2=a, t1=b, t0=c, h2=a, h1=b, h0=c;
    int power=1, lam=1, steps=0;
    i128 lim = (i128)1 << 120;
    while (steps < max_steps) {
        i128 nx = step128(id, h0, h1, h2);
        if (iabs128(nx) > lim) return -2;
        h2=h1; h1=h0; h0=nx; steps++;
        if (h0==t0 && h1==t1 && h2==t2) break;
        if (lam == power) { t2=h2; t1=h1; t0=h0; power <<= 1; lam = 0; }
        lam++;
    }
    if (steps >= max_steps) return -1;
    t2=a; t1=b; t0=c; h2=a; h1=b; h0=c;
    for (int i=0;i<lam;i++) { i128 nx = step128(id, h0, h1, h2); h2=h1; h1=h0; h0=nx; }
    int mu=0;
    while (t0!=h0 || t1!=h1 || t2!=h2) {
        i128 nt = step128(id, t0, t1, t2); t2=t1; t1=t0; t0=nt;
        i128 nh = step128(id, h0, h1, h2); h2=h1; h1=h0; h0=nh;
        mu++;
    }
    *out_tr = mu;
    i128 amp = 0;
    for (int i=0;i<lam;i++) {
        if (cyc && i < 16) cyc[i] = t0;
        if (iabs128(t0) > amp) amp = iabs128(t0);
        i128 nt = step128(id, t0, t1, t2); t2=t1; t1=t0; t0=nt;
    }
    *out_amp = amp;
    return lam;
}

int main(void) {
    // 1. Re-verify the exact 500k stress test in __int128 for C1, C4, C5!
    printf("=== 1. EXACT __int128 500k STRESS TEST (up to +-10^12) ===\n");
    int ids[] = {1, 4, 5};
    for (int k=0; k<3; k++) {
        int id = ids[k];
        int fails=0, bad=0, maxT=0, zero_in=0;
        int c5_1g=0, c5_2g=0, c5_0=0, c5_other=0;
        #pragma omp parallel for reduction(+:fails,bad,zero_in,c5_1g,c5_2g,c5_0,c5_other) reduction(max:maxT)
        for (int i=0; i<500000; i++) {
            uint64_t s = 0x9e3779b97f4a7c15ULL * (uint64_t)(i + 1) ^ 0xbf58476d1ce4e5b9ULL;
            i128 v[3];
            for (int j=0;j<3;j++) {
                s ^= s >> 30; s *= 0xbf58476d1ce4e5b9ULL; s ^= s >> 27; s *= 0x94d049bb133111ebULL; s ^= s >> 31;
                int mode = i % 5;
                if (mode == 0) v[j] = (int64_t)(s % 2000000000001ULL) - 1000000000000LL;
                else if (mode == 1) v[j] = (int64_t)((s & 1) ? 1 : -1) * (1LL << (s % 40));
                else if (mode == 2) v[j] = (int64_t)((s & 1) ? 1 : -1) * ((1LL << (s % 40)) - 1);
                else if (mode == 3) v[j] = (int64_t)(s % 200001ULL) - 100000LL;
                else v[j] = ((int64_t)(s % 2000001ULL) - 1000000LL) * 1000003LL;
            }
            if (v[0]==0 && v[1]==0 && v[2]==0) zero_in++;
            int tr=0; i128 amp=0;
            int P = run128(id, v[0], v[1], v[2], 50000, &tr, &amp, NULL);
            if (P <= 0) { fails++; continue; }
            if (tr > maxT) maxT = tr;
            if (id == 1) {
                if (v[0]==0 && v[1]==0 && v[2]==0) { if (P!=1) bad++; }
                else if (P != 14) bad++;
            } else if (id == 4) {
                if (v[0]==0 && v[1]==0 && v[2]==0) { if (P!=1 || amp!=0) bad++; }
                else if (P != 7 || amp != 2) bad++;
            } else if (id == 5) {
                i128 g = oddpart128(gcd128(gcd128(v[0],v[1]), v[2]));
                if (P==1 && amp==0) c5_0++;
                else if (P==8 && amp==g) c5_1g++;
                else if (P==8 && amp==2*g) c5_2g++;
                else c5_other++;
            }
        }
        printf("  C%d: fails=%d bad=%d zero_in=%d maxT=%d", id, fails, bad, zero_in, maxT);
        if (id == 5) printf(" [0:%d, g:%d, 2g:%d, other:%d]", c5_0, c5_1g, c5_2g, c5_other);
        printf("\n");
    }

    // 2. Inspect C1's LONGEST transient and search for a 2-adic escape!
    printf("\n=== 2. C1 2-ADIC ESCAPE HUNT (testing triples mod 2^k) ===\n");
    // In C1, Case B was: (c, 4v, -2v) with c odd! Next: x = -5v - c.
    // Wait: to AVOID Case A (two consecutive odds with (b+c)/2 odd), what 2-adic orbit stays in even/avoiding?
    // Let's trace (2, 2, 0) and also search for longest transient in [-50,50]^3!
    int best_tr = 0, ba=0, bb=0, bc=0;
    for (int a=-40; a<=40; a++) for (int b=-40; b<=40; b++) for (int c=-40; c<=40; c++) {
        int tr=0; i128 amp=0;
        int P = run128(1, a, b, c, 5000, &tr, &amp, NULL);
        if (P != 14 && !(a==0&&b==0&&c==0)) { printf("  C1 COUNTEREXAMPLE (%d,%d,%d) P=%d!\n", a,b,c,P); }
        if (tr > best_tr) { best_tr = tr; ba=a; bb=b; bc=c; }
    }
    printf("  C1 maxT in [-40,40]^3 = %d at (%d,%d,%d): trajectory:\n  ", best_tr, ba, bb, bc);
    {
        i128 x2=ba, x1=bb, x0=bc;
        for (int t=0; t<best_tr+5; t++) {
            i128 nx = step128(1, x0, x1, x2);
            if (t < 20 || t >= best_tr - 3) { printf("%d:", t); print_i128(x0); printf("(%d) ", (int)(x0&1)); }
            x2=x1; x1=x0; x0=nx;
        }
        printf("\n");
    }

    // 3. Check C5's exact two 8-cycles and what distinguishes 0 vs g vs 2g!
    printf("\n=== 3. C5 EXACT CYCLES AND ZERO-SET ===\n");
    int tr; i128 amp, cyc[16];
    int P = run128(5, -23, -25, -25, 5000, &tr, &amp, cyc);
    printf("  (-23,-25,-25) P=%d amp=", P); print_i128(amp); printf(" cyc=[");
    for (int i=0;i<P;i++) { if(i)printf(","); print_i128(cyc[i]); } printf("]\n");
    // List triples in [-3,3]^3 that collapse to 0 under C5
    printf("  C5 zero-collapse triples in [-3,3]^3: ");
    int zc=0;
    for (int a=-3;a<=3;a++) for (int b=-3;b<=3;b++) for (int c=-3;c<=3;c++) {
        P = run128(5, a, b, c, 5000, &tr, &amp, cyc);
        if (P == 1) { if (zc < 12) printf("(%d,%d,%d) ", a,b,c); zc++; }
    }
    printf(" (total %d)\n", zc);

    // 4. Adversarial 2-adic attack on C1! Try constructing arbitrarily long transient!
    // Suppose we want a state (a, b, c) that stays EVEN for k steps: x0 even, x1=x0/2-x1-x2 even...
    // Wait: try (2^30 * p, 2^30 * q, 2^30 * r)! Homogeneity of C1!!
    // WAIT A SECOND! If (a, b, c) is multiplied by 2^m, how does C1 behave?!
    printf("\n=== 4. C1 HOMOGENEITY / 2^m SCALING TEST ===\n");
    for (int m=0; m<=30; m+=3) {
        i128 s = (i128)1 << m;
        int tr1=0; i128 amp1=0;
        int P1 = run128(1, s, 0, 0, 5000, &tr1, &amp1, NULL);
        printf("  (2^%2d, 0, 0) -> P=%d tr=%3d k=", m, P1, tr1); print_i128(amp1/2); printf("\n");
    }
    return 0;
}
