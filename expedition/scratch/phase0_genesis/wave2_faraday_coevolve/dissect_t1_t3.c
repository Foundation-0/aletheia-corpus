#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
#include <omp.h>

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

// =========================================================================
// PART A: Full S^2 sphere scan of M1 & M2 (1,000,000 points each!)
// Plus check bijectivity / transients on exact integer & irrational points!
// =========================================================================
static void scan_sphere_M1_M2() {
    printf("=== FULL S^2 SPHERE SCAN (1,000,000 pts) FOR M1 & M2 ===\n");
    int N = 1000000;
    int p1[512] = {0}, p2[512] = {0};
    int fail1 = 0, fail2 = 0, tr_nz1 = 0, tr_nz2 = 0;

    #pragma omp parallel
    {
        int lp1[512] = {0}, lp2[512] = {0};
        int lf1 = 0, lf2 = 0, ltr1 = 0, ltr2 = 0;
        uint64_t rng = 0x13579bdf2468ace0ULL ^ ((uint64_t)omp_get_thread_num() * 0x9e3779b97f4a7c15ULL);
        #pragma omp for
        for (int k = 0; k < N; k++) {
            // Fibonacci/spherical uniform point on S^2 + random jitter
            double z = 1.0 - 2.0 * (k + 0.5) / N;
            double r = sqrt(fmax(0.0, 1.0 - z*z));
            double phi = k * 2.39996322972865332 + 1e-7 * rand_u(&rng);
            double x0 = r * cos(phi), x1 = r * sin(phi), x2 = z;

            // M1: x_{t+1} = sgn(x_t) * (x_t - x_{t-1} + x_{t-2})
            {
                double a = x0, b = x1, c = x2;
                double hist[260]; hist[0]=a; hist[1]=b; hist[2]=c;
                int found = -1, tr = 0;
                for (int t = 0; t < 250; t++) {
                    double nxt = (c > 0.0) ? (c - b + a) : -(c - b + a);
                    a = b; b = c; c = nxt;
                    hist[t+3] = nxt;
                    if (fabs(a-x0)<1e-8 && fabs(b-x1)<1e-8 && fabs(c-x2)<1e-8) {
                        found = t + 1; tr = 0; break;
                    }
                }
                if (found < 0) {
                    // Check if nonzero transient!
                    for (int j = 1; j < 250; j++) {
                        for (int i = j+1; i <= 250; i++) {
                            if (fabs(hist[j]-hist[i])<1e-8 && fabs(hist[j+1]-hist[i+1])<1e-8 && fabs(hist[j+2]-hist[i+2])<1e-8) {
                                found = i - j; tr = j; break;
                            }
                        }
                        if (found > 0) break;
                    }
                    if (found > 0) ltr1++;
                }
                if (found < 0) lf1++;
                else if (found < 512) lp1[found]++;
            }

            // M2: x_{t+1} = (x_t > x_{t-1}) ? -x_{t-2} : (x_t - x_{t-1} + x_{t-2})
            {
                double a = x0, b = x1, c = x2;
                double hist[260]; hist[0]=a; hist[1]=b; hist[2]=c;
                int found = -1, tr = 0;
                for (int t = 0; t < 250; t++) {
                    double nxt = (c > b) ? (-a) : (c - b + a);
                    a = b; b = c; c = nxt;
                    hist[t+3] = nxt;
                    if (fabs(a-x0)<1e-8 && fabs(b-x1)<1e-8 && fabs(c-x2)<1e-8) {
                        found = t + 1; tr = 0; break;
                    }
                }
                if (found < 0) {
                    for (int j = 1; j < 250; j++) {
                        for (int i = j+1; i <= 250; i++) {
                            if (fabs(hist[j]-hist[i])<1e-8 && fabs(hist[j+1]-hist[i+1])<1e-8 && fabs(hist[j+2]-hist[i+2])<1e-8) {
                                found = i - j; tr = j; break;
                            }
                        }
                        if (found > 0) break;
                    }
                    if (found > 0) ltr2++;
                }
                if (found < 0) lf2++;
                else if (found < 512) lp2[found]++;
            }
        }
        #pragma omp critical
        {
            fail1 += lf1; fail2 += lf2; tr_nz1 += ltr1; tr_nz2 += ltr2;
            for (int i = 0; i < 512; i++) { p1[i] += lp1[i]; p2[i] += lp2[i]; }
        }
    }
    printf("M1 S^2 (1M pts): fails=%d tr_nz=%d | periods:", fail1, tr_nz1);
    for (int i = 1; i < 512; i++) if (p1[i]) printf(" %d:%d", i, p1[i]);
    printf("\n");
    printf("M2 S^2 (1M pts): fails=%d tr_nz=%d | periods:", fail2, tr_nz2);
    for (int i = 1; i < 512; i++) if (p2[i]) printf(" %d:%d", i, p2[i]);
    printf("\n");
}

// =========================================================================
// PART B: Scale test of M3B-1 (x_t - med + sgn(x_t - x_{t-1})) up to 1e12!
// Measure transient T(scale) vs log(scale)!
// =========================================================================
static void scale_test_M3B() {
    printf("\n=== SCALE TEST OF M3B-1 (x_t - med + sgn(x_t - x_{t-1})) & M3B-2 (sgn(x_t-x_{t-2})) ===\n");
    uint64_t rng = 0x9876543210fedcbaULL;
    for (int mode = 0; mode < 2; mode++) {
        printf("-- %s --\n", mode == 0 ? "M3B-1: x_t - med + sgn(x_t - x_{t-1})" : "M3B-2: x_t - med + sgn(x_t - x_{t-2})");
        double scales[7] = {1e-3, 1.0, 1e2, 1e4, 1e6, 1e9, 1e12};
        for (int si = 0; si < 7; si++) {
            double sc = scales[si];
            int fails = 0, nonint = 0, maxT = 0, sumT = 0;
            int pcnt[40] = {0};
            int trials = 500;
            for (int k = 0; k < trials; k++) {
                double a = rand_u(&rng) * sc + 1e-7 * M_PI;
                double b = rand_u(&rng) * sc + 1e-7 * M_E;
                double c = rand_u(&rng) * sc + 1e-7 * M_SQRT2;
                double hist[2505]; hist[0]=a; hist[1]=b; hist[2]=c;
                int per = -1, tr = 0;
                for (int t = 0; t < 2500; t++) {
                    double m = med3(c, b, a);
                    double nxt = (mode == 0) ? (c - m + sgnd(c - b)) : (c - m + sgnd(c - a));
                    a = b; b = c; c = nxt;
                    hist[t+3] = nxt;
                    for (int j = t; j >= 0 && j >= t - 40; j--) {
                        if (fabs(hist[j]-a)<1e-8 && fabs(hist[j+1]-b)<1e-8 && fabs(hist[j+2]-c)<1e-8) {
                            tr = j; per = (t+1) - j; break;
                        }
                    }
                    if (per > 0) break;
                }
                if (per < 0) fails++;
                else {
                    if (per < 40) pcnt[per]++;
                    if (tr > maxT) maxT = tr;
                    sumT += tr;
                    for (int j = tr; j < tr + per; j++)
                        if (fabs(hist[j] - round(hist[j])) > 1e-6) { nonint++; break; }
                }
            }
            printf("  sc=%7.0e: fails=%d nonint=%d avgT=%6.1f maxT=%4d P=", sc, fails, nonint, (double)sumT/trials, maxT);
            for (int p = 1; p < 40; p++) if (pcnt[p]) printf("%d:%d ", p, pcnt[p]);
            printf("\n");
        }
    }
}

// =========================================================================
// PART C: Territory 1A v12_e01_m1 on 10,000 random graphs (ALL-ODD-DEGREE vs ARBITRARY with tie>=0)!
// =========================================================================
static void stress_t1_v12() {
    printf("\n=== STRESS TEST T1A v12_e01_m1 ON RANDOM ODD-DEGREE & ARBITRARY GRAPHS ===\n");
    // Test 1: Random 3-regular graphs on n=10, 14, 20, 30! (and random all-odd-degree graphs on n=8..16!)
    // Test 2: Arbitrary G(n, p) with tie-breaking h >= 0 -> 1 vs h > 0 -> 1 (tie keep)!
    // Also test STATIC skew-majority (no edge flips) for comparison!
    int pers_odd_keep[256] = {0}, pers_arb_ge[256] = {0}, pers_static[256] = {0};
    int over_odd = 0, over_ge = 0, over_st = 0;
    int maxT_odd = 0, maxT_ge = 0;
    int non_p4_static = 0;

    // Generate 2000 random ALL-ODD-DEGREE graphs (n=6, 8, 10, 12, 14, 16) via random edges + parity fixing on spanning tree!
    #pragma omp parallel for schedule(dynamic)
    for (int trial = 0; trial < 4000; trial++) {
        uint64_t rng = 0x1122334455667788ULL ^ ((uint64_t)trial * 0xbf58476d1ce4e5b9ULL);
        int n = 6 + 2 * (trial % 6); // 6,8,10,12,14,16 (even n so all-odd-degree exists!)
        int8_t A[16][16]; memset(A, 0, sizeof(A));
        int deg[16] = {0};
        // Random G(n, 0.45)
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if ((sm64(&rng) % 100) < 45) {
                    int8_t d = (sm64(&rng) & 1) ? 1 : -1;
                    A[i][j] = d; A[j][i] = -d; deg[i]++; deg[j]++;
                }
        // Make ALL vertices have odd degree by toggling edges along path 0-1-2-...-(n-1)
        for (int i = 0; i < n - 1; i++) {
            if ((deg[i] & 1) == 0) {
                if (A[i][i+1] != 0) { A[i][i+1] = A[i+1][i] = 0; deg[i]--; deg[i+1]--; }
                else { int8_t d = (sm64(&rng) & 1) ? 1 : -1; A[i][i+1] = d; A[i+1][i] = -d; deg[i]++; deg[i+1]++; }
            }
        }
        // Because sum of degrees is even and n is even, deg[n-1] is automatically odd!
        int8_t s[16];
        for (int i = 0; i < n; i++) s[i] = (sm64(&rng) & 1) ? 1 : -1;

        // Run co-evolving v12_e01_m1 using Brent cycle detection on hash of (A, s)
        // Store full trajectory up to 600 steps (exact equality!)
        int8_t hist_s[605][16];
        int8_t hist_A[605][16][16];
        int per = -1, tr = 0;
        for (int t = 0; t < 600; t++) {
            memcpy(hist_s[t], s, n);
            memcpy(hist_A[t], A, sizeof(A));
            for (int j = 0; j < t; j++) {
                if (memcmp(hist_s[j], s, n) == 0 && memcmp(hist_A[j], A, sizeof(A)) == 0) {
                    per = t - j; tr = j; break;
                }
            }
            if (per > 0) break;
            int8_t ns[16];
            for (int i = 0; i < n; i++) {
                int h = 0;
                for (int j = 0; j < n; j++) h += A[i][j] * s[j];
                ns[i] = (h > 0) ? 1 : ((h < 0) ? -1 : s[i]);
            }
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (A[i][j] != 0 && ns[i] == -1 && ns[j] == -1) {
                        A[i][j] = -A[i][j]; A[j][i] = -A[j][i];
                    }
            memcpy(s, ns, n);
        }
        #pragma omp critical
        {
            if (per < 0 || per >= 256) over_odd++;
            else pers_odd_keep[per]++;
            if (tr > maxT_odd) maxT_odd = tr;
            if (per > 0 && per != 8 && per != 16 && per != 4 && per != 2 && per != 1) {
                printf("  [ODD-DEG NON-POW2!] n=%d tr=%d per=%d\n", n, tr, per);
            }
        }
    }
    printf("ALL-ODD-DEGREE (4000 rand graphs n=6..16): maxT=%d over=%d periods:", maxT_odd, over_odd);
    for (int p = 1; p < 256; p++) if (pers_odd_keep[p]) printf(" %d:%d", p, pers_odd_keep[p]);
    printf("\n");

    // Test 2: ARBITRARY graphs (odd OR even n=5..15, arbitrary degrees!) with tie-rule h >= 0 -> +1
    #pragma omp parallel for schedule(dynamic)
    for (int trial = 0; trial < 2000; trial++) {
        uint64_t rng = 0x5566778899aabbccULL ^ ((uint64_t)trial * 0x94d049bb133111ebULL);
        int n = 5 + (trial % 11);
        int8_t A[16][16]; memset(A, 0, sizeof(A));
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if ((sm64(&rng) % 100) < 50) {
                    int8_t d = (sm64(&rng) & 1) ? 1 : -1;
                    A[i][j] = d; A[j][i] = -d;
                }
        int8_t s[16];
        for (int i = 0; i < n; i++) s[i] = (sm64(&rng) & 1) ? 1 : -1;
        int8_t hist_s[605][16], hist_A[605][16][16];
        int per = -1, tr = 0;
        for (int t = 0; t < 600; t++) {
            memcpy(hist_s[t], s, n); memcpy(hist_A[t], A, sizeof(A));
            for (int j = 0; j < t; j++) {
                if (memcmp(hist_s[j], s, n) == 0 && memcmp(hist_A[j], A, sizeof(A)) == 0) {
                    per = t - j; tr = j; break;
                }
            }
            if (per > 0) break;
            int8_t ns[16];
            for (int i = 0; i < n; i++) {
                int h = 0;
                for (int j = 0; j < n; j++) h += A[i][j] * s[j];
                ns[i] = (h >= 0) ? 1 : -1; // tie >= 0 -> +1
            }
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (A[i][j] != 0 && ns[i] == -1 && ns[j] == -1) {
                        A[i][j] = -A[i][j]; A[j][i] = -A[j][i];
                    }
            memcpy(s, ns, n);
        }
        #pragma omp critical
        {
            if (per < 0 || per >= 256) over_ge++;
            else pers_arb_ge[per]++;
            if (tr > maxT_ge) maxT_ge = tr;
        }
    }
    printf("ARBITRARY GRAPHS tie(h>=0->+1) (2000 rand n=5..15): maxT=%d over=%d periods:", maxT_ge, over_ge);
    for (int p = 1; p < 256; p++) if (pers_arb_ge[p]) printf(" %d:%d", p, pers_arb_ge[p]);
    printf("\n");
}

int main() {
    scan_sphere_M1_M2();
    scale_test_M3B();
    stress_t1_v12();
    return 0;
}
