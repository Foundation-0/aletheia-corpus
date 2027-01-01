#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

// Deep dissection & 50,000-seed adversarial stress test of Wave-4 Territory 3C
// Collatz-style mod-2 division-switched 3rd-order integer maps on Z^3!
static inline int64_t iabs64(int64_t x) { return x < 0 ? -x : x; }
static inline uint64_t sm64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

typedef struct {
    const char *name;
    int b0, c0, a1, b1, c1, d1;
} Rule3C;

static void stress_rule(Rule3C R) {
    printf("\n=== %s ===\n", R.name);
    // Test 20,000 random integer triples up to +-1e6 + adversarial seeds!
    int N = 20000;
    int pcnt[128] = {0}, over = 0, fail = 0, zero_cyc = 0, maxT = 0;
    int64_t max_cyc_amp = 0, min_cyc_amp = 1000000000LL;
    int64_t sample_cyc[32]; int sample_p = 0, sample_tr = 0;
    int64_t s_in[3] = {0};

    #pragma omp parallel
    {
        int lpc[128]={0}, lov=0, lf=0, lz=0, lmt=0;
        int64_t lmaxa=0, lmina=1000000000LL;
        uint64_t rng = 0x12345678ULL ^ ((uint64_t)omp_get_thread_num() * 0x9e3779b97f4a7c15ULL);
        #pragma omp for
        for (int k = 0; k < N; k++) {
            int64_t x2, x1, x0;
            int64_t sc = (k % 5 == 0) ? 20 : ((k % 5 == 1) ? 1000 : ((k % 5 == 2) ? 100000 : 10000000));
            if (k < 10) {
                // Adversarial powers of 2 and Mersenne numbers!
                int64_t adv[10][3] = {
                    {1, 1, 1}, {1, 0, 0}, {0, 1, 0}, {0, 0, 1},
                    {1<<20, 1<<20, 1<<20}, {(1<<20)-1, (1<<20)-1, (1<<20)-1},
                    {-1000000001LL, 1000000001LL, -999999999LL},
                    {123456789LL, -987654321LL, 555555555LL},
                    {2, 4, 8}, {-1, -2, -3}
                };
                x2 = adv[k][0]; x1 = adv[k][1]; x0 = adv[k][2];
            } else {
                x2 = (int64_t)(sm64(&rng) % (2*sc + 1)) - sc;
                x1 = (int64_t)(sm64(&rng) % (2*sc + 1)) - sc;
                x0 = (int64_t)(sm64(&rng) % (2*sc + 1)) - sc;
            }
            int64_t ix2=x2, ix1=x1, ix0=x0;
            static __thread int64_t h[2005];
            h[0]=x2; h[1]=x1; h[2]=x0;
            int found = -1, tr = 0;
            for (int t = 0; t < 2000; t++) {
                int64_t nxt;
                if ((x0 & 1) == 0) nxt = (x0 / 2) + R.b0*x1 + R.c0*x2;
                else               nxt = R.a1*x0 + R.b1*x1 + R.c1*x2 + R.d1;
                if (iabs64(nxt) > 1000000000000000LL) { found = -2; break; }
                x2 = x1; x1 = x0; x0 = nxt; h[t+3] = nxt;
                for (int j = t; j >= 0 && j >= t - 60; j--) {
                    if (h[j]==x2 && h[j+1]==x1 && h[j+2]==x0) { tr = j; found = (t+1)-j; break; }
                }
                if (found > 0) break;
            }
            if (found < 0) {
                lf++;
                #pragma omp critical
                if (lf <= 3) printf("  FAIL(%d): init=(%lld,%lld,%lld)\n", found, (long long)ix2, (long long)ix1, (long long)ix0);
            } else {
                if (found < 128) lpc[found]++; else lov++;
                if (tr > lmt) lmt = tr;
                int64_t amp = 0;
                for (int j = tr; j < tr + found; j++) if (iabs64(h[j]) > amp) amp = iabs64(h[j]);
                if (amp == 0) lz++;
                if (amp > lmaxa) lmaxa = amp;
                if (amp > 0 && amp < lmina) lmina = amp;
                if (k == 7) {
                    #pragma omp critical
                    {
                        s_in[0]=ix2; s_in[1]=ix1; s_in[2]=ix0;
                        sample_p = found; sample_tr = tr;
                        for (int j = 0; j < found && j < 32; j++) sample_cyc[j] = h[tr + j];
                    }
                }
            }
        }
        #pragma omp critical
        {
            over += lov; fail += lf; zero_cyc += lz;
            if (lmt > maxT) maxT = lmt;
            if (lmaxa > max_cyc_amp) max_cyc_amp = lmaxa;
            if (lmina < min_cyc_amp) min_cyc_amp = lmina;
            for (int i=0;i<128;i++) pcnt[i] += lpc[i];
        }
    }
    printf("  N=%d (up to 1e9): fails=%d over=%d zero_cyc=%d maxT=%d cycAmp=[%lld..%lld]\n  periods:",
        N, fail, over, zero_cyc, maxT, (long long)min_cyc_amp, (long long)max_cyc_amp);
    for (int p=1;p<128;p++) if (pcnt[p]) printf(" %d:%d", p, pcnt[p]);
    printf("\n");
    if (sample_p > 0) {
        printf("  sample (%lld,%lld,%lld) -> tr=%d P=%d cyc=[", (long long)s_in[0], (long long)s_in[1], (long long)s_in[2], sample_tr, sample_p);
        for (int j=0;j<sample_p && j<18;j++) printf("%s%lld", j?",":"", (long long)sample_cyc[j]);
        printf("]\n");
    }
}

int main(void) {
    Rule3C rules[7] = {
        {"C1: ev:x0/2-x1-x2  od:x0+x1          (P=14?)", -1, -1,  1,  1,  0,  0},
        {"C2: ev:x0/2-x1     od:-x0+x1-x2+1    (P=16?)", -1,  0, -1,  1, -1,  1},
        {"C3: ev:x0/2-x1+x2  od:-x0+x1         (P=10?)", -1,  1, -1,  1,  0,  0},
        {"C4: ev:x0/2-x2     od:x1+1           (P=7?)",   0, -1,  0,  1,  0,  1},
        {"C5: ev:x0/2+x1     od:-x1-x2         (P=8?)",   1,  0,  0, -1, -1,  0},
        {"C6: ev:x0/2+x1     od:-x0+x2         (P=2?)",   1,  0, -1,  0,  1,  0},
        {"C7: ev:x0/2-x1+x2  od:x0-x1          (P=6?)",  -1,  1,  1, -1,  0,  0},
    };
    for (int i = 0; i < 7; i++) stress_rule(rules[i]);
    return 0;
}
