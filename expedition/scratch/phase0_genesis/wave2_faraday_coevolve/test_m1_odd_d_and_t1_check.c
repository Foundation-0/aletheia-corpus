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

// 1. Test M1 generalized to d = 3, 5, 7, 9, 11!
//    x_{t+1} = sgn(x_t) * sum_{j=0}^{d-1} (-1)^j x_{t-j}
static void test_M1_higher_d() {
    printf("=== M1 GENERALIZED TO ODD d = 3, 5, 7, 9, 11 ===\n");
    int ds[5] = {3, 5, 7, 9, 11};
    for (int di = 0; di < 5; di++) {
        int d = ds[di];
        int trials = (d <= 5) ? 5000 : ((d == 7) ? 1000 : 300);
        int max_steps = (d <= 5) ? 4000 : 12000;
        int fails = 0, div_d1 = 0, max_p = 0, min_p = 1000000;
        int pcnt[4096] = {0}, over = 0;
        #pragma omp parallel for schedule(dynamic)
        for (int k = 0; k < trials; k++) {
            uint64_t rng = 0xabcdef1234567890ULL ^ ((uint64_t)d << 40) ^ ((uint64_t)k * 0x9e3779b97f4a7c15ULL);
            double v0[12], v[12];
            double norm = 0.0;
            for (int i = 0; i < d; i++) {
                v0[i] = rand_u(&rng) * 10.0 + 1e-11 * (i + 1.41421356);
                v[i] = v0[i];
                if (fabs(v0[i]) > norm) norm = fabs(v0[i]);
            }
            double tol = 1e-7 * fmax(1.0, norm);
            int per = -1;
            for (int t = 1; t <= max_steps; t++) {
                double s = 0.0;
                for (int j = 0; j < d; j++) s += ((j & 1) ? -1.0 : 1.0) * v[d - 1 - j];
                double nxt = (v[d - 1] > 0.0) ? s : -s;
                if (!isfinite(nxt) || fabs(nxt) > 1e10) break;
                for (int i = 0; i < d - 1; i++) v[i] = v[i + 1];
                v[d - 1] = nxt;
                int eq = 1;
                for (int i = 0; i < d; i++) if (fabs(v[i] - v0[i]) > tol) { eq = 0; break; }
                if (eq) { per = t; break; }
            }
            #pragma omp critical
            {
                if (per < 0) fails++;
                else {
                    if (per % (d + 1) == 0) div_d1++;
                    if (per > max_p) max_p = per;
                    if (per < min_p) min_p = per;
                    if (per < 4096) pcnt[per]++; else over++;
                }
            }
        }
        int distinct = 0;
        for (int p = 1; p < 4096; p++) if (pcnt[p]) distinct++;
        printf("  d=%2d (d+1=%2d): trials=%4d fails=%4d div(d+1)=%4d/%4d | distinct=%3d minP=%d maxP=%d | top P: ",
            d, d+1, trials, fails, div_d1, trials - fails, distinct, min_p, max_p);
        int shown = 0;
        for (int p = 1; p < 4096 && shown < 10; p++) if (pcnt[p]) { printf("%d:%d ", p, pcnt[p]); shown++; }
        printf("\n");
    }
}

// 2. Test M2 generalized to d = 3, 4, 5, 6, 7!
//    x_{t+1} = (x_t > x_{t-1}) ? -x_{t-d+1} : sum_{j=0}^{d-1} (-1)^j x_{t-j}
static void test_M2_higher_d() {
    printf("\n=== M2 GENERALIZED TO d = 2..8 ===\n");
    for (int d = 2; d <= 8; d++) {
        int trials = 500, fails = 0, max_p = 0, distinct = 0;
        int pcnt[2048] = {0};
        for (int k = 0; k < trials; k++) {
            uint64_t rng = 0x5544332211ULL ^ ((uint64_t)d << 32) ^ ((uint64_t)k * 0xbf58476d1ce4e5b9ULL);
            double v0[10], v[10], norm = 0.0;
            for (int i = 0; i < d; i++) { v0[i] = rand_u(&rng) * 10.0; v[i] = v0[i]; if (fabs(v0[i]) > norm) norm = fabs(v0[i]); }
            double tol = 1e-7 * fmax(1.0, norm);
            int per = -1;
            for (int t = 1; t <= 2000; t++) {
                double nxt;
                if (v[d-1] > v[d-2]) nxt = -v[0];
                else {
                    double s = 0.0;
                    for (int j = 0; j < d; j++) s += ((j & 1) ? -1.0 : 1.0) * v[d-1-j];
                    nxt = s;
                }
                if (!isfinite(nxt) || fabs(nxt) > 1e10) break;
                for (int i = 0; i < d - 1; i++) v[i] = v[i + 1];
                v[d - 1] = nxt;
                int eq = 1;
                for (int i = 0; i < d; i++) if (fabs(v[i] - v0[i]) > tol) { eq = 0; break; }
                if (eq) { per = t; break; }
            }
            if (per < 0) fails++;
            else { if (per < 2048) pcnt[per]++; if (per > max_p) max_p = per; }
        }
        printf("  d=%d: fails=%3d/%d P=", d, fails, trials);
        int shown = 0;
        for (int p = 1; p < 2048 && shown < 10; p++) if (pcnt[p]) { printf("%d:%d ", p, pcnt[p]); shown++; }
        printf("\n");
    }
}

// 3. Stress-test T1A (v12_e01_m1) on 2,000 arbitrary real-weighted graphs n=3..24 (including extreme weight ratios 1e-3..1e3)!
static void stress_T1A_weighted() {
    printf("\n=== T1A STRESS TEST: 2,000 ARBITRARY REAL-WEIGHTED GRAPHS (n=3..24, extreme ratios!) ===\n");
    int full_p[256] = {0}, spin_p[256] = {0}, wf_viol = 0, over = 0, maxT = 0;
    const int WF[8] = {1, 1, -1, 1, 1, -1, -1, -1};

    #pragma omp parallel for schedule(dynamic)
    for (int trial = 0; trial < 2000; trial++) {
        uint64_t rng = 0xfeedfacecafebeefULL ^ ((uint64_t)trial * 0x94d049bb133111ebULL);
        int n = 3 + (trial % 22); // n = 3..24
        double w[24][24];
        int8_t A[24][24];
        memset(w, 0, sizeof(w)); memset(A, 0, sizeof(A));
        double p_edge = (trial % 3 == 0) ? 0.25 : ((trial % 3 == 1) ? 0.6 : 1.0);
        // Ensure every vertex has >= 1 edge (no isolated vertices!)
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                if (j == i + 1 || ((double)(sm64(&rng) % 1000) / 1000.0) < p_edge) {
                    // Mix uniform weights and extreme log-uniform weights [1e-3, 1e3]!
                    double wt = (trial & 1) ? exp(rand_u(&rng) * 6.9) : (0.5 + fabs(rand_u(&rng)) * 5.0);
                    wt += 1e-9 * (i * 31 + j * 17 + 1);
                    w[i][j] = w[j][i] = wt;
                    int8_t d = (sm64(&rng) & 1) ? 1 : -1;
                    A[i][j] = d; A[j][i] = -d;
                }
            }
        }
        int8_t s[24];
        for (int i = 0; i < n; i++) s[i] = (sm64(&rng) & 1) ? 1 : -1;

        // Track trajectory up to 800 steps
        static __thread int8_t hs[805][24];
        static __thread uint64_t hA[805]; // 64-bit hash of A + exact check on match
        static __thread int8_t hA_full[805][24][24];
        int per = -1, tr = 0;
        for (int t = 0; t < 800; t++) {
            memcpy(hs[t], s, n);
            memcpy(hA_full[t], A, n * 24);
            uint64_t hv = 0;
            for (int i = 0; i < n; i++) for (int j = i+1; j < n; j++) hv = hv * 1315423911ULL ^ (uint64_t)(A[i][j] + 2);
            hA[t] = hv;
            for (int j = 0; j < t; j++) {
                if (hA[j] == hv && memcmp(hs[j], s, n) == 0 && memcmp(hA_full[j], A, n * 24) == 0) {
                    per = t - j; tr = j; break;
                }
            }
            if (per > 0) break;
            int8_t ns[24];
            for (int i = 0; i < n; i++) {
                double sum = 0.0;
                for (int j = 0; j < n; j++) if (A[i][j]) sum += w[i][j] * A[i][j] * s[j];
                ns[i] = (sum > 0.0) ? 1 : -1;
            }
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (A[i][j] && ns[i] == -1 && ns[j] == -1) { A[i][j] = -A[i][j]; A[j][i] = -A[j][i]; }
            memcpy(s, ns, n);
        }
        int sp = -1, bad_wf = 0;
        if (per > 0) {
            for (int d = 1; d <= per; d++) {
                if (per % d == 0) {
                    int ok = 1;
                    for (int t = 0; t < per && ok; t++)
                        if (memcmp(hs[tr + t], hs[tr + (t % d)], n) != 0) ok = 0;
                    if (ok) { sp = d; break; }
                }
            }
            if (sp == 8) {
                for (int i = 0; i < n; i++) {
                    int matched = 0;
                    for (int ph = 0; ph < 8; ph++) {
                        int ok = 1;
                        for (int t = 0; t < 8; t++) if (hs[tr + t][i] != WF[(t + ph) & 7]) { ok = 0; break; }
                        if (ok) { matched = 1; break; }
                    }
                    if (!matched) { bad_wf = 1; break; }
                }
            } else bad_wf = 1;
        }
        #pragma omp critical
        {
            if (per < 0 || per >= 256) over++;
            else { full_p[per]++; if (sp > 0 && sp < 256) spin_p[sp]++; }
            if (tr > maxT) maxT = tr;
            if (bad_wf) {
                wf_viol++;
                if (wf_viol <= 5) printf("  [WF VIOL!] trial=%d n=%d tr=%d per=%d sp=%d\n", trial, n, tr, per, sp);
            }
        }
    }
    printf("T1A weighted (2000 graphs n=3..24): over=%d wf_viol=%d maxT=%d\n  full_P:", over, wf_viol, maxT);
    for (int p = 1; p < 256; p++) if (full_p[p]) printf(" %d:%d", p, full_p[p]);
    printf("\n  spin_P:");
    for (int p = 1; p < 256; p++) if (spin_p[p]) printf(" %d:%d", p, spin_p[p]);
    printf("\n");
}

int main() {
    test_M1_higher_d();
    test_M2_higher_d();
    stress_T1A_weighted();
    return 0;
}
