#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

typedef __int128 i128;
static i128 iabs128(i128 x) { return x < 0 ? -x : x; }
static inline i128 step_c1(i128 x0, i128 x1, i128 x2) { return ((x0 & 1) == 0) ? (x0/2 - x1 - x2) : (x0 + x1); }
static inline i128 step_c4(i128 x0, i128 x1, i128 x2) { return ((x0 & 1) == 0) ? (x0/2 - x2) : (x1 + 1); }
static int check_c1(i128 a, i128 b, i128 c, int *out_tr) {
    i128 x2=a, x1=b, x0=c;
    if (!a && !b && !c) { *out_tr=0; return 1; }
    for (int t=0; t<2000; t++) {
        if (x0 == -x1 && x2 == 2*x0 && (x0 & 1)) { *out_tr = t; return 14; }
        i128 nx = step_c1(x0, x1, x2);
        if (iabs128(nx) > ((i128)1 << 120)) return -2;
        x2=x1; x1=x0; x0=nx;
    }
    return -1;
}
static int check_c4(i128 a, i128 b, i128 c, int *out_tr) {
    i128 x2=a, x1=b, x0=c;
    if (!a && !b && !c) { *out_tr=0; return 1; }
    for (int t=0; t<5000; t++) {
        if (x2==0 && x1==1 && x0==1) { *out_tr = t; return 7; }
        i128 nx = step_c4(x0, x1, x2);
        if (iabs128(nx) > ((i128)1 << 120)) return -2;
        x2=x1; x1=x0; x0=nx;
    }
    return -1;
}
static uint64_t modinv2_60(uint64_t a) {
    uint64_t x = 1; for (int i=0;i<6;i++) x *= 2 - a * x;
    return x & ((1ULL << 60) - 1);
}
static uint64_t sqrt2_60(uint64_t D) {
    uint64_t r = 1;
    for (int k=3; k<60; k++)
        if ((((__uint128_t)r * r - D) & ((1ULL << (k+1)) - 1)) != 0) r += (1ULL << (k-1));
    return r;
}
int main(void) {
    int f1=0, f4=0, maxT1=0, maxT4=0, tr=0;
    for (int a=-20;a<=20;a++) for (int b=-20;b<=20;b++) for (int c=-20;c<=20;c++) {
        if (!a && !b && !c) continue;
        if (check_c1(a,b,c,&tr) != 14) f1++; else if (tr > maxT1) maxT1 = tr;
        if (check_c4(a,b,c,&tr) != 7)  f4++; else if (tr > maxT4) maxT4 = tr;
    }
    uint64_t s = 0x517cc1b727220a95ULL;
    for (int i=0;i<200000;i++) {
        i128 v[3];
        for (int j=0;j<3;j++) {
            s^=s>>30; s*=0xbf58476d1ce4e5b9ULL; s^=s>>27; s*=0x94d049bb133111ebULL; s^=s>>31;
            v[j] = (int64_t)(s % 2000000000000001ULL) - 1000000000000000LL;
        }
        if (!v[0] && !v[1] && !v[2]) continue;
        if (check_c1(v[0],v[1],v[2],&tr) != 14) f1++; else if (tr > maxT1) maxT1 = tr;
        if (check_c4(v[0],v[1],v[2],&tr) != 7)  f4++; else if (tr > maxT4) maxT4 = tr;
    }
    uint64_t mask = (1ULL << 60) - 1, s481 = sqrt2_60(481);
    uint64_t clim = ((__uint128_t)((0ULL - 646ULL - 6ULL * s481) & mask) * modinv2_60(125)) & mask;
    i128 x2 = (i128)clim, x1 = 4, x0 = -2; int match = 0;
    for (int t=0; t<170; t++) {
        int exp = (t == 0) ? 0 : (((t - 1) % 8) < 2 ? 1 : 0);
        if (match == t && (int)(x0 & 1) == exp) match++;
        i128 nx = step_c1(x0, x1, x2); x2=x1; x1=x0; x0=nx;
    }
    printf("C1 (68920 box + 200k up to 1e15): fails=%d maxT=%d\n", f1, maxT1);
    printf("C4 (68920 box + 200k up to 1e15): fails=%d maxT=%d\n", f4, maxT4);
    printf("C1 Q(sqrt(481)) ray: c_lim mod 2^30 = 0x%llx, exact '0(11000000)^k' match = %d steps (%d bounces)\n",
           (unsigned long long)(clim & ((1ULL<<30)-1)), match, (match-1)/8);
    if (f1 || f4 || (clim & ((1ULL<<30)-1)) != 0x2d9fe264ULL || match != 159) return 1;
    printf("PASS MIRACLE W4-3\n"); return 0;
}
