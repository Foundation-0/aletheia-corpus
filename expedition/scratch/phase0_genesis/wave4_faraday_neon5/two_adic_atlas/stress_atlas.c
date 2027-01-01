#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <omp.h>

typedef __int128 i128;
static i128 iabs128(i128 x) { return x < 0 ? -x : x; }

static int run_one(int a, int b, int c, int d, i128 x2, i128 x1, i128 x0, int max_steps, int *out_tr) {
    i128 t2=x2, t1=x1, t0=x0, h2=x2, h1=x1, h0=x0;
    int power=1, lam=1, steps=0;
    i128 lim = (i128)1 << 115;
    while (steps < max_steps) {
        i128 nx = ((h0 & 1) == 0) ? (h0/2 - a*h1 - b*h2) : (c*h0 + d*h1);
        if (iabs128(nx) > lim) return -2;
        h2=h1; h1=h0; h0=nx; steps++;
        if (h0==t0 && h1==t1 && h2==t2) break;
        if (lam == power) { t2=h2; t1=h1; t0=h0; power <<= 1; lam = 0; }
        lam++;
    }
    if (steps >= max_steps) return -1;
    *out_tr = steps;
    return lam;
}

int main(void) {
    int cands[][4] = {
        { 1,  1,  1,  1},
        { 1, -1, -1,  1},
        { 1, -1,  1,  1},
        { 0, -1,  1, -1},
        {-2, -1, -1, -1},
        {-1, -1, -2,  0},
        { 1, -1,  2,  0},
        {-1, -1,  0, -1},
        {-1,  1,  0, -1},
        { 1, -1,  0,  1},
        { 1,  1,  0,  1},
        {-1,  2,  1,  1}, // also check this ad-bc=-3 P={7} tuple!
        { 0,  0, -1,  1}  // pure zero contraction!
    };
    int nc = 13;
    int N = 100000;
    printf("=== 100,000-SEED EXACT __int128 STRESS TEST (up to +-10^12) ===\n");
    for (int ci=0; ci<nc; ci++) {
        int a=cands[ci][0], b=cands[ci][1], c=cands[ci][2], d=cands[ci][3];
        int fails=0, maxS=0;
        int pcnt[64]={0}, otherP=0;
        #pragma omp parallel for reduction(+:fails,otherP) reduction(max:maxS)
        for (int i=0; i<N; i++) {
            uint64_t s = 0x517cc1b727220a95ULL * (uint64_t)(i + 1) ^ 0xbf58476d1ce4e5b9ULL;
            i128 v[3];
            for (int j=0;j<3;j++) {
                s^=s>>30; s*=0xbf58476d1ce4e5b9ULL; s^=s>>27; s*=0x94d049bb133111ebULL; s^=s>>31;
                v[j] = (i < 10000) ? ((int64_t)(s % 201ULL) - 100) : ((int64_t)(s % 2000000000001ULL) - 1000000000000LL);
            }
            if (!v[0] && !v[1] && !v[2]) continue;
            int st=0;
            int P = run_one(a,b,c,d, v[0], v[1], v[2], 6000, &st);
            if (P <= 0) fails++;
            else {
                if (st > maxS) maxS = st;
                if (P < 64) {
                    #pragma omp atomic
                    pcnt[P]++;
                } else otherP++;
            }
        }
        printf("  (%2d,%2d,%2d,%2d): fails=%6d maxSteps=%4d P={", a,b,c,d, fails, maxS);
        int first=1;
        for (int p=1;p<64;p++) if (pcnt[p]) { printf("%s%d:%d", first?"":",", p, pcnt[p]); first=0; }
        if (otherP) printf(",>63:%d", otherP);
        printf("}\n");
    }
    return 0;
}
