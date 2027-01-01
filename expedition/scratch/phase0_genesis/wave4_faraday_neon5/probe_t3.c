#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

static int64_t iabs64(int64_t x) { return x < 0 ? -x : x; }
static int64_t gcd64(int64_t a, int64_t b) {
    a = iabs64(a); b = iabs64(b);
    while (b) { int64_t t = a % b; a = b; b = t; }
    return a;
}
static int64_t oddpart(int64_t x) {
    x = iabs64(x);
    if (x == 0) return 0;
    while ((x & 1) == 0) x >>= 1;
    return x;
}

static inline int64_t step_rule(int id, int64_t x0, int64_t x1, int64_t x2) {
    int ev = ((x0 & 1) == 0);
    switch (id) {
        case 1: return ev ? (x0/2 - x1 - x2) : (x0 + x1);           // C1: P=14
        case 2: return ev ? (x0/2 - x1) : (-x0 + x1 - x2 + 1);      // C2: P=16
        case 4: return ev ? (x0/2 - x2) : (x1 + 1);                 // C4: P=7 global unique!
        case 5: return ev ? (x0/2 + x1) : (-x1 - x2);               // C5: P=8 oddpart(gcd)!
        case 7: return ev ? (x0/2 - x1 + x2) : (x0 - x1);           // C7: P=4,6
    }
    return 0;
}

static int run_orbit(int id, int64_t a, int64_t b, int64_t c, int max_steps, int *out_tr, int64_t *out_amp, int64_t *out_peak, int64_t *cyc, int max_cyc) {
    int64_t x2 = a, x1 = b, x0 = c;
    int64_t peak = iabs64(a);
    if (iabs64(b) > peak) peak = iabs64(b);
    if (iabs64(c) > peak) peak = iabs64(c);
    // Brent's cycle detection
    int64_t t2 = x2, t1 = x1, t0 = x0;
    int64_t h2 = x2, h1 = x1, h0 = x0;
    int power = 1, lam = 1, steps = 0;
    while (steps < max_steps) {
        int64_t nx = step_rule(id, h0, h1, h2);
        if (iabs64(nx) > 4000000000000000000LL) return -2;
        if (iabs64(nx) > peak) peak = iabs64(nx);
        h2 = h1; h1 = h0; h0 = nx;
        steps++;
        if (h0 == t0 && h1 == t1 && h2 == t2) break;
        if (lam == power) {
            t2 = h2; t1 = h1; t0 = h0;
            power <<= 1; lam = 0;
        }
        lam++;
    }
    if (steps >= max_steps) return -1;
    // Find exact mu (transient)
    t2 = a; t1 = b; t0 = c;
    h2 = a; h1 = b; h0 = c;
    for (int i=0;i<lam;i++) { int64_t nx = step_rule(id, h0, h1, h2); h2=h1; h1=h0; h0=nx; }
    int mu = 0;
    while (t0 != h0 || t1 != h1 || t2 != h2) {
        int64_t nt = step_rule(id, t0, t1, t2); t2=t1; t1=t0; t0=nt;
        int64_t nh = step_rule(id, h0, h1, h2); h2=h1; h1=h0; h0=nh;
        mu++;
    }
    *out_tr = mu;
    *out_peak = peak;
    int64_t amp = 0;
    for (int i=0;i<lam;i++) {
        if (i < max_cyc) cyc[i] = t0;
        if (iabs64(t0) > amp) amp = iabs64(t0);
        int64_t nt = step_rule(id, t0, t1, t2); t2=t1; t1=t0; t0=nt;
    }
    *out_amp = amp;
    return lam;
}

int main(void) {
    // 1. Exhaustive box [-25, 25]^3 = 132,651 triples for C1, C4, C5, C7, C2
    int ids[] = {1, 4, 5, 7, 2};
    const char *names[] = {
        "C1 (ev:x0/2-x1-x2, od:x0+x1)",
        "C4 (ev:x0/2-x2, od:x1+1)",
        "C5 (ev:x0/2+x1, od:-x1-x2)",
        "C7 (ev:x0/2-x1+x2, od:x0-x1)",
        "C2 (ev:x0/2-x1, od:-x0+x1-x2+1)"
    };
    for (int k=0; k<5; k++) {
        int id = ids[k];
        int fails = 0, bad_law = 0, maxT = 0;
        int64_t maxPeak = 0;
        int pcnt[64] = {0}, otherP = 0;
        int bad_samples = 0;
        #pragma omp parallel for schedule(dynamic) reduction(+:fails,bad_law,otherP) reduction(max:maxT,maxPeak)
        for (int a=-25; a<=25; a++) {
            int lpcnt[64] = {0};
            for (int b=-25; b<=25; b++) for (int c=-25; c<=25; c++) {
                int tr=0; int64_t amp=0, peak=0, cyc[32];
                int P = run_orbit(id, a, b, c, 20000, &tr, &amp, &peak, cyc, 32);
                if (P <= 0) { fails++; continue; }
                if (tr > maxT) maxT = tr;
                if (peak > maxPeak) maxPeak = peak;
                if (P < 64) lpcnt[P]++; else otherP++;
                if (id == 4) {
                    if (P != 7 || amp != 2) {
                        bad_law++;
                        #pragma omp critical
                        if (bad_samples < 5) { printf("  [C4 EXC] (%d,%d,%d) P=%d amp=%lld\n", a,b,c,P,(long long)amp); bad_samples++; }
                    }
                } else if (id == 5) {
                    int64_t g = oddpart(gcd64(gcd64(a,b), c));
                    if (g == 0) { if (P != 1 || amp != 0) bad_law++; }
                    else if (P != 8 || amp != g) {
                        bad_law++;
                        #pragma omp critical
                        if (bad_samples < 5) { printf("  [C5 EXC] (%d,%d,%d) g=%lld P=%d amp=%lld\n", a,b,c,(long long)g,P,(long long)amp); bad_samples++; }
                    }
                } else if (id == 1) {
                    if (a==0 && b==0 && c==0) { if (P!=1) bad_law++; }
                    else if (P != 14) {
                        bad_law++;
                        #pragma omp critical
                        if (bad_samples < 5) { printf("  [C1 EXC] (%d,%d,%d) P=%d amp=%lld\n", a,b,c,P,(long long)amp); bad_samples++; }
                    }
                }
            }
            #pragma omp critical
            for (int p=0;p<64;p++) pcnt[p] += lpcnt[p];
        }
        printf("\n=== BOX [-25,25]^3 (132651) %s ===\n", names[k]);
        printf("  fails=%d bad_law=%d maxT=%d maxPeak=%lld periods:", fails, bad_law, maxT, (long long)maxPeak);
        for (int p=0;p<64;p++) if (pcnt[p]) printf(" %d:%d", p, pcnt[p]);
        if (otherP) printf(" >63:%d", otherP);
        printf("\n");
    }

    // 2. Massive 500,000 random/adversarial stress up to +-10^12 for C1, C4, C5!
    int big_ids[] = {1, 4, 5};
    for (int k=0; k<3; k++) {
        int id = big_ids[k];
        int fails = 0, bad_law = 0, maxT = 0;
        int64_t maxPeak = 0;
        int N = 500000;
        #pragma omp parallel for reduction(+:fails,bad_law) reduction(max:maxT,maxPeak)
        for (int i=0; i<N; i++) {
            uint64_t s = 0x9e3779b97f4a7c15ULL * (uint64_t)(i + 1) ^ 0xbf58476d1ce4e5b9ULL;
            int64_t v[3];
            for (int j=0;j<3;j++) {
                s ^= s >> 30; s *= 0xbf58476d1ce4e5b9ULL; s ^= s >> 27; s *= 0x94d049bb133111ebULL; s ^= s >> 31;
                int mode = i % 5;
                if (mode == 0) v[j] = (int64_t)(s % 2000000000001ULL) - 1000000000000LL; // +-10^12
                else if (mode == 1) v[j] = (int64_t)((s & 1) ? 1 : -1) * (1LL << (s % 40)); // +-2^k
                else if (mode == 2) v[j] = (int64_t)((s & 1) ? 1 : -1) * ((1LL << (s % 40)) - 1); // +-Mersenne
                else if (mode == 3) v[j] = (int64_t)(s % 200001ULL) - 100000LL;
                else v[j] = ((int64_t)(s % 2000001ULL) - 1000000LL) * 1000003LL; // common large odd factor!
            }
            int tr=0; int64_t amp=0, peak=0, cyc[32];
            int P = run_orbit(id, v[0], v[1], v[2], 50000, &tr, &amp, &peak, cyc, 32);
            if (P <= 0) { fails++; continue; }
            if (tr > maxT) maxT = tr;
            if (peak > maxPeak) maxPeak = peak;
            if (id == 4 && (P != 7 || amp != 2)) bad_law++;
            if (id == 5) {
                int64_t g = oddpart(gcd64(gcd64(v[0],v[1]), v[2]));
                if (g == 0) { if (P!=1 || amp!=0) bad_law++; }
                else if (P != 8 || amp != g) bad_law++;
            }
            if (id == 1) {
                if (v[0]==0 && v[1]==0 && v[2]==0) { if (P!=1) bad_law++; }
                else if (P != 14) bad_law++;
            }
        }
        printf("  [MASSIVE 500k up to 1e12] C%d: fails=%d bad_law=%d maxT=%d maxPeak=%lld\n", id, fails, bad_law, maxT, (long long)maxPeak);
    }

    // 3. Inspect C1's k = amp/2 on small triples to discover its EXACT invariant/formula!
    printf("\n=== C1 k = amp/2 TABLE (x2,x1,x0) ===\n");
    for (int a=-2; a<=2; a++) for (int b=-2; b<=2; b++) for (int c=0; c<=3; c++) {
        if (a==0&&b==0&&c==0) continue;
        int tr; int64_t amp, peak, cyc[32];
        int P = run_orbit(1, a, b, c, 5000, &tr, &amp, &peak, cyc, 32);
        if (a>=0 && b>=0 && c<=2)
            printf("  (%2d,%2d,%2d) -> tr=%2d P=%d k=%lld\n", a,b,c,tr,P,(long long)(amp/2));
    }
    return 0;
}
