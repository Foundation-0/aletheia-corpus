#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

// Ultra-fast C adversarial stress test & mathematical dissection of our top Territory 3 hits:
// (A) M1: x_{t+1} = sgn(x_t) * (x_t - x_{t-1} + x_{t-2})   [P in {4, 36, 44, 52}, T=0?!]
// (B) M2: x_{t+1} = (x_t > x_{t-1}) ? -x_{t-2} : (x_t - x_{t-1} + x_{t-2})  [P = 24, T=0?!]
// (C) M3: x_{t+1} = x_t - med(x_t, x_{t-1}, x_{t-2}) + sgn(x_t - x_{t-1})   [ALL R^3 -> 3 exact Z cycles P in {13, 32}?!]
// (D) M4: x_{t+1} = x_t - med(x_t, x_{t-1}, x_{t-2}) + sgn(x_t - x_{t-2})   [ALL R^3 -> unique chiral Z 7-cycle?!]
// (E) M5: x_{t+1} = (x_{t-2} > 0) ? (x_t - x_{t-1}) : (x_{t-1} - x_{t-2})   [ALL R^3 -> P=11?!]
// (F) M6: x_{t+1} = (x_t > x_{t-1}) ? (x_{t-1} - x_{t-2}) : x_{t-2}         [ALL R^3 -> P in 3Z, T=0?!]

static inline uint64_t sm64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static inline double rand_u(uint64_t *rng) {
    return ((double)(sm64(rng) >> 11) * (1.0 / 9007199254740992.0)) * 2.0 - 1.0;
}
static inline double med3(double a, double b, double c) {
    if (a > b) { double t=a; a=b; b=t; }
    if (b > c) { double t=b; b=c; c=t; }
    if (a > b) { double t=a; a=b; b=t; }
    return b;
}
static inline double sgnd(double x) { return (x > 1e-13) ? 1.0 : ((x < -1e-13) ? -1.0 : 0.0); }

int main() {
    uint64_t rng = 0xdeadbeefcafebabeULL;
    int N = 200000;

    // --- TEST M1: x_{t+1} = sgn(x_t)*(x_t - x_{t-1} + x_{t-2}) ---
    // Note: test strict >0 vs >=0 (on generic irrationals x_t never hits 0, check if any hit near 0!)
    int cnt1[256] = {0}, fail1 = 0, trans1 = 0, near0_1 = 0;
    for (int k = 0; k < N; k++) {
        double x0 = rand_u(&rng) * 100.0 + 1e-11 * M_PI;
        double x1 = rand_u(&rng) * 100.0 + 1e-11 * M_E;
        double x2 = rand_u(&rng) * 100.0 + 1e-11 * M_SQRT2;
        if (k % 10 == 0) { // near-boundary adversarial!
            x0 = rand_u(&rng) * 1e-4; x1 = rand_u(&rng) * 100.0; x2 = rand_u(&rng) * 1e-4;
        }
        double a = x0, b = x1, c = x2;
        double tol = 1e-7 * fmax(1.0, fmax(fabs(x0), fmax(fabs(x1), fabs(x2))));
        int per = -1;
        for (int t = 1; t <= 200; t++) {
            if (fabs(c) < 1e-12) near0_1++;
            double nxt = (c > 0.0) ? (c - b + a) : -(c - b + a);
            a = b; b = c; c = nxt;
            if (fabs(a - x0) < tol && fabs(b - x1) < tol && fabs(c - x2) < tol) {
                per = t; break;
            }
        }
        if (per < 0) {
            fail1++;
            if (fail1 <= 5) printf("  M1 FAIL: (%.9f, %.9f, %.9f)\n", x0, x1, x2);
        } else if (per < 256) cnt1[per]++;
    }
    printf("M1 [sgn(x_t)*(x_t-x_{t-1}+x_{t-2})] N=%d: fails=%d near0=%d periods:", N, fail1, near0_1);
    for (int p = 1; p < 256; p++) if (cnt1[p]) printf(" %d:%d", p, cnt1[p]);
    printf("\n");

    // --- TEST M2: x_{t+1} = (x_t > x_{t-1}) ? -x_{t-2} : (x_t - x_{t-1} + x_{t-2}) ---
    int cnt2[256] = {0}, fail2 = 0;
    for (int k = 0; k < N; k++) {
        double x0 = rand_u(&rng) * 100.0 + 1e-11 * M_PI;
        double x1 = rand_u(&rng) * 100.0 + 1e-11 * M_E;
        double x2 = rand_u(&rng) * 100.0 + 1e-11 * M_SQRT2;
        if (k % 10 == 0) { x1 = x2 + rand_u(&rng) * 1e-4; }
        double a = x0, b = x1, c = x2;
        double tol = 1e-7 * fmax(1.0, fmax(fabs(x0), fmax(fabs(x1), fabs(x2))));
        int per = -1;
        for (int t = 1; t <= 100; t++) {
            double nxt = (c > b) ? (-a) : (c - b + a);
            a = b; b = c; c = nxt;
            if (fabs(a - x0) < tol && fabs(b - x1) < tol && fabs(c - x2) < tol) {
                per = t; break;
            }
        }
        if (per < 0) {
            fail2++;
            if (fail2 <= 5) printf("  M2 FAIL: (%.9f, %.9f, %.9f)\n", x0, x1, x2);
        } else if (per < 256) cnt2[per]++;
    }
    printf("M2 [x_t>x_{t-1} ? -x_{t-2} : x_t-x_{t-1}+x_{t-2}] N=%d: fails=%d periods:", N, fail2);
    for (int p = 1; p < 256; p++) if (cnt2[p]) printf(" %d:%d", p, cnt2[p]);
    printf("\n");

    // --- TEST M3 & M4: 3B median + sgn on 50,000 random R^3 points across scales 1e-4 .. 1e4 ---
    int M = 50000;
    for (int mode = 0; mode < 3; mode++) {
        int cnt[100] = {0}, fails = 0, nonint = 0, maxT = 0;
        double max_amp = 0;
        for (int k = 0; k < M; k++) {
            double sc = pow(10.0, (k % 9) - 4); // 1e-4 to 1e4
            double a = rand_u(&rng) * sc + 1e-11 * M_PI;
            double b = rand_u(&rng) * sc + 1e-11 * M_E;
            double c = rand_u(&rng) * sc + 1e-11 * M_SQRT2;
            double hist[2005];
            hist[0] = a; hist[1] = b; hist[2] = c;
            int per = -1, tr = 0;
            for (int t = 0; t < 2000; t++) {
                double m = med3(c, b, a);
                double nxt;
                if (mode == 0) nxt = c - m + sgnd(c - b);      // P in {13, 32}?
                else if (mode == 1) nxt = c - m + sgnd(c - a); // P = 7?
                else nxt = m - c - sgnd(c - a);                // P = 22?
                a = b; b = c; c = nxt;
                hist[t + 3] = nxt;
                // Check against recent 40 states first for speed!
                for (int j = t; j >= 0 && j >= t - 50; j--) {
                    if (fabs(hist[j] - a) < 1e-9 && fabs(hist[j+1] - b) < 1e-9 && fabs(hist[j+2] - c) < 1e-9) {
                        tr = j; per = (t + 1) - j; break;
                    }
                }
                if (per > 0) break;
            }
            if (per < 0) {
                fails++;
                if (fails <= 3) printf("  M3B(%d) FAIL: sc=%g\n", mode, sc);
            } else {
                if (per < 100) cnt[per]++;
                if (tr > maxT) maxT = tr;
                // check integrality on cycle
                int ni = 0;
                for (int j = tr; j < tr + per; j++) {
                    if (fabs(hist[j] - round(hist[j])) > 1e-6) ni = 1;
                    if (fabs(hist[j]) > max_amp) max_amp = fabs(hist[j]);
                }
                if (ni) nonint++;
            }
        }
        const char *nm[3] = {"x_t-med+sgn(x_t-x_{t-1})", "x_t-med+sgn(x_t-x_{t-2})", "med-x_t-sgn(x_t-x_{t-2})"};
        printf("M3B[%s] M=%d (1e-4..1e4): fails=%d nonint=%d maxT=%d maxAmp=%.1f periods:", nm[mode], M, fails, nonint, maxT, max_amp);
        for (int p = 1; p < 100; p++) if (cnt[p]) printf(" %d:%d", p, cnt[p]);
        printf("\n");
    }
    return 0;
}
