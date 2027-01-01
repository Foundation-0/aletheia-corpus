#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

typedef __int128 i128;
static i128 iabs128(i128 x) { return x < 0 ? -x : x; }

// Test 1 parameter tuple (a,b,c,d) on 400 diverse integer seeds (box + large random up to 1e9)
// Classify:
//   ALL_CONV_ZERO: all seeds converge to 0
//   ALL_LOCK_FIN:  all seeds hit finite cycles (nonzero cycles exist!), 0 diverges
//   MIXED_DIV:     some diverge (hit > 2^100 or > 4000 steps)
static int run_one(int a, int b, int c, int d, i128 x2, i128 x1, i128 x0, int max_steps, i128 *out_amp) {
    i128 t2=x2, t1=x1, t0=x0, h2=x2, h1=x1, h0=x0;
    int power=1, lam=1, steps=0;
    i128 lim = (i128)1 << 100;
    while (steps < max_steps) {
        i128 nx = ((h0 & 1) == 0) ? (h0/2 - a*h1 - b*h2) : (c*h0 + d*h1);
        if (iabs128(nx) > lim) return -2; // DIVERGED
        h2=h1; h1=h0; h0=nx; steps++;
        if (h0==t0 && h1==t1 && h2==t2) break;
        if (lam == power) { t2=h2; t1=h1; t0=h0; power <<= 1; lam = 0; }
        lam++;
    }
    if (steps >= max_steps) return -1;
    i128 amp = 0;
    for (int i=0;i<lam;i++) {
        if (iabs128(t0) > amp) amp = iabs128(t0);
        i128 nx = ((t0 & 1) == 0) ? (t0/2 - a*t1 - b*t2) : (c*t0 + d*t1);
        t2=t1; t1=t0; t0=nx;
    }
    *out_amp = amp;
    return lam;
}

int main(void) {
    // Prepare 200 seeds: 125 from [-2,2]^3 \ {0} + 75 large random up to 1e7
    i128 seeds[200][3]; int ns = 0;
    for (int x=-2;x<=2;x++) for (int y=-2;y<=2;y++) for (int z=-2;z<=2;z++)
        if (x||y||z) { seeds[ns][0]=x; seeds[ns][1]=y; seeds[ns][2]=z; ns++; }
    uint64_t rng = 0x123456789abcdef1ULL;
    while (ns < 200) {
        for (int j=0;j<3;j++) {
            rng^=rng>>30; rng*=0xbf58476d1ce4e5b9ULL; rng^=rng>>27; rng*=0x94d049bb133111ebULL; rng^=rng>>31;
            seeds[ns][j] = (int64_t)(rng % 20000001ULL) - 10000000LL;
        }
        if (seeds[ns][0]||seeds[ns][1]||seeds[ns][2]) ns++;
    }

    int total = 0, cnt_zero = 0, cnt_lock = 0, cnt_div = 0;
    printf("=== FULL SWEEP (a,b,c,d) in {-2,-1,0,1,2}^4 (625 tuples) ===\n");
    // Collect lock & zero tuples cleanly
    for (int a=-2;a<=2;a++) for (int b=-2;b<=2;b++) for (int c=-2;c<=2;c++) for (int d=-2;d<=2;d++) {
        total++;
        int divs=0, zeros=0, nz_cyc=0, maxP=0;
        int pers[16], np=0;
        i128 maxAmp=0;
        for (int i=0;i<ns;i++) {
            i128 amp=0;
            int P = run_one(a,b,c,d, seeds[i][0], seeds[i][1], seeds[i][2], 3000, &amp);
            if (P <= 0) { divs++; if (divs >= 5) break; }
            else {
                if (amp == 0) zeros++; else nz_cyc++;
                if (amp > maxAmp) maxAmp = amp;
                if (P > maxP) maxP = P;
                int seen=0; for (int k=0;k<np;k++) if (pers[k]==P) seen=1;
                if (!seen && np<16) pers[np++] = P;
            }
        }
        if (divs > 0) { cnt_div++; continue; }
        if (nz_cyc == 0) {
            cnt_zero++;
            printf("  [ZERO] (%2d,%2d,%2d,%2d)\n", a,b,c,d);
        } else {
            cnt_lock++;
            // sort pers
            for (int i=0;i<np;i++) for (int j=i+1;j<np;j++) if (pers[i]>pers[j]) { int t=pers[i]; pers[i]=pers[j]; pers[j]=t; }
            printf("  [LOCK] (%2d,%2d,%2d,%2d) ad-bc=%2d z=%3d nz=%3d maxAmp=%s P={",
                   a,b,c,d, a*d-b*c, zeros, nz_cyc, maxAmp > 100000000LL ? ">1e8" : (maxAmp > 100 ? ">100" : "<=100"));
            for (int k=0;k<np && k<8;k++) printf("%s%d", k?",":"", pers[k]);
            if (np>8) printf(",..");
            printf("}\n");
        }
    }
    printf("SUMMARY: total=%d ZERO=%d LOCK=%d DIV=%d\n", total, cnt_zero, cnt_lock, cnt_div);
    return 0;
}
