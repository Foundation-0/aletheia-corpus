#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>

// Territory 3: Non-Markovian Delay-Coupled Integer & Rational Maps
// x_{t+1} = F(x_t, x_{t-1}, x_{t-2})
// 3A: Discontinuous 2-branch 3rd-order PWL maps on R^3 (tested on irrationals!)
// 3B: Non-reversible & reversible 3rd-order median + sign/step maps on R^3
// 3C: Carry / floor-division / parity-switched 3rd-order integer maps on Z^3
// 3D: Discontinuous sign/median-switched rational 3rd-order maps on R^3

static inline double med3d(double a, double b, double c) {
    if (a > b) { double t = a; a = b; b = t; }
    if (b > c) { double t = b; b = c; c = t; }
    if (a > b) { double t = a; a = b; b = t; }
    return b;
}
static inline int64_t med3i(int64_t a, int64_t b, int64_t c) {
    if (a > b) { int64_t t = a; a = b; b = t; }
    if (b > c) { int64_t t = b; b = c; c = t; }
    if (a > b) { int64_t t = a; a = b; b = t; }
    return b;
}
static inline int64_t fl_div(int64_t a, int64_t b) {
    int64_t q = a / b, r = a % b;
    if (r != 0 && ((r < 0) != (b < 0))) q--;
    return q;
}
static inline double sgnd(double x) { return (x > 1e-12) ? 1.0 : ((x < -1e-12) ? -1.0 : 0.0); }

// 10 deterministic incommensurable irrational triples
static const double IRR[10][3] = {
    {1.4142135623730951, 2.7182818284590451, -3.1415926535897931},
    {-0.6180339887498949, 1.7320508075688772, 2.2360679774997898},
    {5.1961524227066320, -1.3247179572447460, 0.5772156649015329},
    {-4.6692016091029907, -2.5029078750958928, -0.3010299956639812},
    {0.1234567891011121, 7.3890560989306502, -0.8346268416740732},
    {11.180339887498949, -6.2831853071795862, 1.6180339887498949},
    {-0.1100010000000001, 0.2614972128476428, 3.3598856662431776},
    {2.6854520010653064, -8.5397342226735671, -1.2020569031595943},
    {-13.703599908412345, 4.6692016091029907, 9.8696044010893586},
    {0.9159655941772190, 1.4513692348833811, -2.3025850929940459}
};

// Check period on R^3 (returns period > 0, or -1 if divergent/non-periodic up to max_t)
// Also sets *trans_out (transient before entering cycle)
static int find_real_period(double (*fn)(double, double, double, const int*), const int *p,
                            double x0, double x1, double x2, int max_t, int *trans_out, int *used_both) {
    double a = x0, b = x1, c = x2;
    double hist[610];
    hist[0] = a; hist[1] = b; hist[2] = c;
    int len = 3;
    for (int t = 0; t < max_t; t++) {
        double nxt = fn(c, b, a, p);
        if (!isfinite(nxt) || fabs(nxt) > 1e7) return -1;
        a = b; b = c; c = nxt;
        hist[len++] = nxt;
        // Check if (hist[len-3], hist[len-2], hist[len-1]) appeared earlier
        for (int k = 0; k <= len - 4; k++) {
            if (fabs(hist[k] - hist[len-3]) < 1e-8 &&
                fabs(hist[k+1] - hist[len-2]) < 1e-8 &&
                fabs(hist[k+2] - hist[len-1]) < 1e-8) {
                *trans_out = k;
                return (len - 3) - k;
            }
        }
    }
    return -1;
}

// ============================================================================
// PART 3A: Discontinuous 2-branch 3rd-order maps on R^3
// Condition: s = p0*x_t + p1*x_{t-1} + p2*x_{t-2} > 0
// Branch 1: a1*x_t + b1*x_{t-1} + c1*x_{t-2} + d1
// Branch 0: a0*x_t + b0*x_{t-1} + c0*x_{t-2} + d0
// Require true discontinuity (not continuous across s=0)!
// ============================================================================
static inline double eval_3a(double x0, double x1, double x2, const int *p) {
    double cond = p[0]*x0 + p[1]*x1 + p[2]*x2;
    if (cond > 0.0) return p[3]*x0 + p[4]*x1 + p[5]*x2 + p[6];
    else            return p[7]*x0 + p[8]*x1 + p[9]*x2 + p[10];
}

// Check if two branches are continuous across cond=0 (i.e. d1==d0 and (a1-a0,b1-b0,c1-c0) parallel to (p0,p1,p2))
static int is_continuous_3a(const int *p) {
    if (p[6] != p[10]) return 0;
    int da = p[3] - p[7], db = p[4] - p[8], dc = p[5] - p[9];
    // cross product with (p0,p1,p2) == 0?
    int cx = db*p[2] - dc*p[1];
    int cy = dc*p[0] - da*p[2];
    int cz = da*p[1] - db*p[0];
    return (cx == 0 && cy == 0 && cz == 0);
}

static void sweep_3a_discont_pwl() {
    printf("=== SWEEP 3A: DISCONTINUOUS 2-BRANCH 3RD-ORDER MAPS ON R^3 ===\n");
    // Conditions: (1,0,0), (0,1,0), (0,0,1), (1,-1,0), (1,0,-1), (1,1,0), (1,-1,1), (1,1,1)
    const int conds[8][3] = {
        {1,0,0}, {0,1,0}, {0,0,1}, {1,-1,0}, {1,0,-1}, {1,1,0}, {1,-1,1}, {1,1,1}
    };
    // Sweep branch coefficients in {-1, 0, 1}, d1 in {0, 1}, d0 in {0, -1, 1}
    // First sub-sweep: homogeneous (d1=d0=0), truly discontinuous!
    // 8 conds * 27 * 27 = 5832 * 2 (also non-homogeneous d1=1, d0=0 or -1)
    // Wait: let's sweep (a1,b1,c1) in {-1,0,1}^3, (a0,b0,c0) in {-1,0,1}^3, d in {(0,0), (1,0), (1,-1)}
    const int ds[3][2] = {{0,0}, {1,0}, {1,-1}};
    int total = 8 * 27 * 27 * 3; // 17496
    #pragma omp parallel for schedule(dynamic)
    for (int id = 0; id < total; id++) {
        int tmp = id;
        int di = tmp % 3; tmp /= 3;
        int b0i = tmp % 27; tmp /= 27;
        int b1i = tmp % 27; tmp /= 27;
        int ci = tmp;
        int p[11];
        p[0] = conds[ci][0]; p[1] = conds[ci][1]; p[2] = conds[ci][2];
        p[3] = (b1i / 9) - 1; p[4] = ((b1i / 3) % 3) - 1; p[5] = (b1i % 3) - 1; p[6] = ds[di][0];
        p[7] = (b0i / 9) - 1; p[8] = ((b0i / 3) % 3) - 1; p[9] = (b0i % 3) - 1; p[10] = ds[di][1];
        // Require both branches genuinely depend on x2 or non-trivial 3rd order
        if (p[5] == 0 && p[9] == 0 && p[2] == 0) continue;
        // Require discontinuous (not continuous PWL like max/abs, and not linear!)
        if (is_continuous_3a(p)) continue;
        // Must have a1!=a0 or b1!=b0 or c1!=c0 or d1!=d0
        if (p[3]==p[7] && p[4]==p[8] && p[5]==p[9] && p[6]==p[10]) continue;

        int pers[10], trans[10], ok = 1, max_p = 0, min_p = 1000000, max_tr = 0;
        int both_used_cnt = 0;
        for (int k = 0; k < 10; k++) {
            int tr = 0, ub = 0;
            int per = find_real_period(eval_3a, p, IRR[k][0], IRR[k][1], IRR[k][2], 300, &tr, &ub);
            if (per < 0) { ok = 0; break; }
            pers[k] = per; trans[k] = tr;
            if (per > max_p) max_p = per;
            if (per < min_p) min_p = per;
            if (tr > max_tr) max_tr = tr;
            // Verify BOTH branches actually fire along the orbit!
            double a = IRR[k][0], b = IRR[k][1], c = IRR[k][2];
            int u0 = 0, u1 = 0;
            for (int t = 0; t < tr + per + 2; t++) {
                double cond = p[0]*c + p[1]*b + p[2]*a;
                if (cond > 0) u1 = 1; else u0 = 1;
                double nxt = eval_3a(c, b, a, p);
                a = b; b = c; c = nxt;
            }
            if (u0 && u1) both_used_cnt++;
        }
        if (!ok || both_used_cnt < 8) continue;
        // Filter out trivial low period <= 4 with 0 transient (e.g. simple sign-flip)
        if (max_p <= 4 && max_tr == 0) continue;
        // Filter out trivial collapse to 0 or constant!
        int non_const = 0;
        for (int k = 0; k < 10; k++) if (pers[k] >= 2) non_const++;
        if (non_const < 8 && max_tr < 5) continue;

        // Check distinct periods and whether non-invertible (c1 != c0 or |c1| != 1 or |c0| != 1)
        int non_inv = (p[5] != p[9] || abs(p[5]) != 1 || abs(p[9]) != 1);
        if (max_p >= 7 || (non_inv && (max_p >= 5 || max_tr >= 6))) {
            #pragma omp critical
            {
                printf("[3A %s] C=(%d,%d,%d) B1=(%d,%d,%d;%d) B0=(%d,%d,%d;%d) | maxT=%d P=[",
                    non_inv ? "NONINV" : "INV",
                    p[0],p[1],p[2], p[3],p[4],p[5],p[6], p[7],p[8],p[9],p[10], max_tr);
                for (int k = 0; k < 10; k++) printf("%s%d", k?",":"", pers[k]);
                printf("]\n");
            }
        }
    }
}

// ============================================================================
// PART 3B: Median + Discontinuous Sign / Step 3rd-order maps on R^3
// x_{t+1} = a*med(x_t,x_{t-1},x_{t-2}) + b*x_t + c*x_{t-1} + d*x_{t-2} + e*sgn(...)
// and asymmetric min/max/med combinations!
// ============================================================================
static inline double eval_3b(double x0, double x1, double x2, const int *p) {
    double m = med3d(x0, x1, x2);
    double s = 0.0;
    if (p[4] != 0) {
        double arg = (p[5]==0) ? x0 : ((p[5]==1) ? (x0-x1) : ((p[5]==2) ? (x0-x2) : (x0+x1+x2)));
        s = p[4] * sgnd(arg);
    }
    return p[0]*m + p[1]*x0 + p[2]*x1 + p[3]*x2 + s;
}

static void sweep_3b_median() {
    printf("\n=== SWEEP 3B: MEDIAN + SIGN 3RD-ORDER MAPS ON R^3 ===\n");
    // p0 (med coeff) in {-2,-1,1,2} (4)
    // p1,p2,p3 in {-1,0,1} (27)
    // p4 (sgn coeff) in {0, 1, -1} (3), p5 (sgn arg) in {0..3} (4)
    int total = 4 * 27 * 3 * 4;
    const int p0v[4] = {-2, -1, 1, 2};
    #pragma omp parallel for schedule(dynamic)
    for (int id = 0; id < total; id++) {
        int tmp = id;
        int p5 = tmp % 4; tmp /= 4;
        int p4 = (tmp % 3) - 1; tmp /= 3;
        if (p4 == 0 && p5 > 0) continue;
        int p3 = (tmp % 3) - 1; tmp /= 3;
        int p2 = (tmp % 3) - 1; tmp /= 3;
        int p1 = (tmp % 3) - 1; tmp /= 3;
        int p0 = p0v[tmp];
        int p[6] = {p0, p1, p2, p3, p4, p5};

        int pers[10], ok = 1, max_p = 0, max_tr = 0;
        for (int k = 0; k < 10; k++) {
            int tr = 0, ub = 0;
            int per = find_real_period(eval_3b, p, IRR[k][0], IRR[k][1], IRR[k][2], 350, &tr, &ub);
            if (per < 0) { ok = 0; break; }
            pers[k] = per;
            if (per > max_p) max_p = per;
            if (tr > max_tr) max_tr = tr;
        }
        if (!ok) continue;
        // Skip trivial collapse to constant in 2 steps or simple period <= 4 with 0 transient
        if (max_p <= 4 && max_tr <= 4) continue;
        int non_inv = (abs(p3) != 1);
        #pragma omp critical
        {
            printf("[3B %s] med=%d (%d,%d,%d) sgn=%d(arg%d) | maxT=%d P=[",
                non_inv ? "NONINV" : "INV", p0, p1, p2, p3, p4, p5, max_tr);
            for (int k = 0; k < 10; k++) printf("%s%d", k?",":"", pers[k]);
            printf("]\n");
        }
    }
}

// ============================================================================
// PART 3C: Carry / Floor-Division / Parity-Switched 3rd-order Integer Maps on Z^3
// x_{t+1} = floor((a*x_t + b*x_{t-1} + c*x_{t-2} + d)/m) + e*x_t + f*x_{t-1} + g*x_{t-2}
// PLUS parity/carry switches!
// ============================================================================
static const int64_t ZSEEDS[12][3] = {
    {1, 0, 0}, {0, 1, 0}, {0, 0, 1}, {1, 2, 3},
    {-5, 7, -11}, {13, -17, 23}, {100, -37, 51}, {-211, 149, 83},
    {1000, 1, -999}, {1234, -5678, 9101}, {0, 777, -333}, {-42, -43, -44}
};

static void sweep_3c_carry_floor() {
    printf("\n=== SWEEP 3C: FLOOR/CARRY-COUPLED 3RD-ORDER INTEGER MAPS ON Z^3 ===\n");
    // Family 1: x_{t+1} = fl_div(a*x_t + b*x_{t-1} + c*x_{t-2}, m) + e*x_t + f*x_{t-1} + g*x_{t-2}
    // Wait: to avoid simple linear blowup, check boundedness on all 12 ZSEEDS (including 1000..9101!)
    // Focus on m in {2, 3}, a,b,c in {-2,-1,0,1,2} (skip gcd>1), g in {-1, 0, 1}, e,f in {-1, 0, 1}
    // Better: 2-term floor + linear, e.g. fl_div(a*x0 + b*x1 + c*x2, m) - x2 (reversible-ish) or + e*x0 + f*x1 + g*x2
    int total = 2 * 27 * 27; // m in {2,3}, (a,b,c) in {-1,0,1}^3, (e,f,g) in {-1,0,1}^3 -> wait also allow 2 in (a,b,c)!
    // Actually let (a,b,c) in {-2,-1,0,1,2}^3 (125) and (e,f,g) in {(0,0,-1), (0,-1,0), (-1,0,0), (0,0,0), (1,0,-1), (0,1,-1), (-1,1,-1), (1,-1,-1)} (8)
    const int efg[10][3] = {
        {0,0,-1}, {0,-1,0}, {-1,0,0}, {0,0,0},
        {1,0,-1}, {0,1,-1}, {-1,1,-1}, {1,-1,-1}, {-1,0,-1}, {0,-1,-1}
    };
    #pragma omp parallel for schedule(dynamic)
    for (int id = 0; id < 2 * 125 * 10; id++) {
        int tmp = id;
        int ei = tmp % 10; tmp /= 10;
        int c = (tmp % 5) - 2; tmp /= 5;
        int b = (tmp % 5) - 2; tmp /= 5;
        int a = (tmp % 5) - 2; tmp /= 5;
        int m = (tmp == 0) ? 2 : 3;
        int e = efg[ei][0], f = efg[ei][1], g = efg[ei][2];
        // Require genuinely non-divisible by m (true floor/carry nonlinearity!)
        if ((abs(a)%m == 0) && (abs(b)%m == 0) && (abs(c)%m == 0)) continue;
        // Require genuine 3rd order
        if (c == 0 && g == 0) continue;

        int pers[12], max_p = 0, max_tr = 0, ok = 1;
        int distinct_p = 0, plist[12];
        for (int k = 0; k < 12; k++) {
            int64_t x2 = ZSEEDS[k][0], x1 = ZSEEDS[k][1], x0 = ZSEEDS[k][2];
            int64_t hist[505];
            hist[0] = x2; hist[1] = x1; hist[2] = x0;
            int found_p = -1, found_tr = 0;
            for (int t = 0; t < 500; t++) {
                int64_t nxt = fl_div(a*x0 + b*x1 + c*x2, m) + e*x0 + f*x1 + g*x2;
                if (llabs(nxt) > 10000000LL) { ok = 0; break; }
                x2 = x1; x1 = x0; x0 = nxt;
                hist[t + 3] = nxt;
                for (int j = 0; j <= t; j++) {
                    if (hist[j] == hist[t+1] && hist[j+1] == hist[t+2] && hist[j+2] == hist[t+3]) {
                        found_tr = j; found_p = (t + 1) - j; break;
                    }
                }
                if (found_p > 0) break;
            }
            if (!ok || found_p < 0) { ok = 0; break; }
            pers[k] = found_p;
            if (found_p > max_p) max_p = found_p;
            if (found_tr > max_tr) max_tr = found_tr;
            int seen = 0;
            for (int j = 0; j < distinct_p; j++) if (plist[j] == found_p) seen = 1;
            if (!seen) plist[distinct_p++] = found_p;
        }
        if (!ok) continue;
        // Filter out trivial linear contraction to {0,-1} (max_p <= 2 with tiny cycles) unless huge transient or wild period!
        // Look for:
        // (1) High quantized global periodicity on Z^3 (max_p >= 6)
        // (2) Collapse to exact non-trivial periodic core with huge transient on large seeds (max_tr >= 40 and max_p >= 3)
        if (max_p >= 6 || (max_tr >= 40 && max_p >= 3)) {
            #pragma omp critical
            {
                printf("[3C] fl((%d,%d,%d)/%d)+(%d,%d,%d) | maxT=%d P=[", a,b,c,m,e,f,g, max_tr);
                for (int k = 0; k < 12; k++) printf("%s%d", k?",":"", pers[k]);
                printf("]\n");
            }
        }
    }
}

// ============================================================================
// PART 3D: Discontinuous Rational / Reciprocal 3rd-order maps on R^3
// e.g. x_{t+1} = (a + b*x_t + c*x_{t-1} + d*med + e*sgn(...)) / (f*x_{t-2} + g*...)
// ============================================================================
static inline double eval_3d(double x0, double x1, double x2, const int *p) {
    // p[0]: mode of numerator, p[1]: mode of denominator
    double num = 0.0, den = 1.0;
    double m = med3d(x0, x1, x2);
    switch (p[0]) {
        case 0: num = 1.0 + sgnd(x0) * x1; break;
        case 1: num = 1.0 + sgnd(x0 - x1) * x0; break;
        case 2: num = 1.0 + sgnd(x0 - x1) * m; break;
        case 3: num = sgnd(x0) + x1; break;
        case 4: num = sgnd(x0) + x0 + x1; break;
        case 5: num = (x0 > x1) ? (1.0 + x0) : (1.0 - x1); break;
        case 6: num = (x0 > x1) ? (1.0 + x0 + x1) : (1.0 - x0); break;
        case 7: num = (x0 > 0) ? (1.0 + x0) : (1.0 + x1); break;
        case 8: num = (x0 > x2) ? (1.0 + x0) : (1.0 + x1); break;
        case 9: num = (x0 > 0) ? (x0 + x1) : (1.0 + x1); break;
        case 10: num = 1.0 + m; break;
        case 11: num = 1.0 + m + x0; break;
        case 12: num = (x0 > 0) ? (1.0 + x1) : (1.0 - x1); break;
        case 13: num = (x0 * x1 > 0) ? (1.0 + x0) : (1.0 - x0); break;
        case 14: num = (x0 * x1 > 0) ? (1.0 + x0 + x1) : (1.0 + m); break;
        case 15: num = 1.0 + sgnd(x0 * x1) * fabs(x0); break;
        case 16: num = 1.0 + sgnd(x0 + x1) * x0; break;
        case 17: num = (x0 > x1) ? x0 : x1; break; // max(x0,x1)
        case 18: num = (x0 > x1) ? (1.0 + x0) : (1.0 + x1); break;
        case 19: num = (x0 > x1) ? (1.0 + x1) : (1.0 + x0); break;
    }
    switch (p[1]) {
        case 0: den = x2; break;
        case 1: den = (x2 > 0) ? x2 : -x2; break; // |x2|
        case 2: den = (x0 > 0) ? x2 : -x2; break;
        case 3: den = (x1 > 0) ? x2 : -x2; break;
        case 4: den = m; break;
        case 5: den = (x0 > x1) ? x2 : x1; break;
        case 6: den = (x0 > 0) ? x2 : x1; break;
        case 7: den = 1.0 + fabs(x2); break;
    }
    if (fabs(den) < 1e-12) return 1e30;
    return num / den;
}

static void sweep_3d_rational() {
    printf("\n=== SWEEP 3D: DISCONTINUOUS RATIONAL 3RD-ORDER MAPS ON R^3 ===\n");
    // Use positive irrationals too AND signed irrationals
    const double POS_IRR[6][3] = {
        {1.4142135623730951, 2.7182818284590451, 3.1415926535897931},
        {0.6180339887498949, 1.7320508075688772, 2.2360679774997898},
        {5.1961524227066320, 1.3247179572447460, 0.5772156649015329},
        {0.1234567891011121, 7.3890560989306502, 0.8346268416740732},
        {11.180339887498949, 6.2831853071795862, 1.6180339887498949},
        {2.6854520010653064, 8.5397342226735671, 1.2020569031595943}
    };
    for (int nm = 0; nm < 20; nm++) {
        for (int dm = 0; dm < 8; dm++) {
            int p[2] = {nm, dm};
            int ok_pos = 1, ok_all = 1;
            int pp[6], pa[6], maxp = 0, maxt = 0;
            for (int k = 0; k < 6; k++) {
                int tr = 0, ub = 0;
                pp[k] = find_real_period(eval_3d, p, POS_IRR[k][0], POS_IRR[k][1], POS_IRR[k][2], 300, &tr, &ub);
                if (pp[k] < 0) ok_pos = 0;
                else { if (pp[k] > maxp) maxp = pp[k]; if (tr > maxt) maxt = tr; }
            }
            for (int k = 0; k < 6; k++) {
                int tr = 0, ub = 0;
                pa[k] = find_real_period(eval_3d, p, IRR[k][0], IRR[k][1], IRR[k][2], 300, &tr, &ub);
                if (pa[k] < 0) ok_all = 0;
            }
            if (ok_pos || ok_all) {
                printf("[3D] num=%d den=%d | pos_ok=%d Ppos=[%d,%d,%d,%d,%d,%d] | all_ok=%d Pall=[%d,%d,%d,%d,%d,%d] maxT=%d\n",
                    nm, dm, ok_pos, pp[0],pp[1],pp[2],pp[3],pp[4],pp[5],
                    ok_all, pa[0],pa[1],pa[2],pa[3],pa[4],pa[5], maxt);
            }
        }
    }
}

int main() {
    sweep_3a_discont_pwl();
    sweep_3b_median();
    sweep_3c_carry_floor();
    sweep_3d_rational();
    return 0;
}
