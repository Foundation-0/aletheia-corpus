#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

// Wave-4 Miner #3: EXACT Integer Nonlinear Modular / Parity-Switched / Split-Floor Recurrences!
// ZERO FLOATS! Pure int64_t exact arithmetic!
// 3A: Parity-switched (mod-2 branched) 3rd-order integer maps on Z^3:
//     x_{t+1} = ((p*x_t + q*x_{t-1} + r*x_{t-2}) & 1) ? L1(x_t,x_{t-1},x_{t-2}) : L0(x_t,x_{t-1},x_{t-2})
//     Hunting for: NON-COLLAPSING (amplitude stays Theta(||x_0||)!) global periodicity on ALL Z^3,
//     OR inexplicable universal collapse to exact integer attractors / sublattices!
// 3B: Split-floor & Floor-abs 3rd-order integer maps on Z^3:
//     x_{t+1} = fl(a*x_t + b*|x_t|, m) + fl(c*x_{t-1} + d*|x_{t-1}|, m) - x_{t-2}
//     (and x_{t+1} = fl(a*x_t + b*x_{t-1} + c*|x_t - x_{t-1}|, m) - x_{t-2}!)
// 3C: Collatz-like reversible/non-reversible mod-2 & mod-3 division-switched 2D/3D maps on Z^2 & Z^3!

static inline int64_t fl_div(int64_t a, int64_t b) {
    int64_t q = a / b, r = a % b;
    if (r != 0 && ((r < 0) != (b < 0))) q--;
    return q;
}
static inline int64_t iabs64(int64_t x) { return x < 0 ? -x : x; }

static const int64_t SEEDS[12][3] = {
    {1, 2, 3}, {2, 3, 5}, {-7, 11, -13}, {17, -19, 23},
    {101, -37, 53}, {-211, 148, 83}, {1000, 1, -999}, {1234, -5678, 9101},
    {2048, 1024, 512}, {-333, -777, -111}, {0, 1, 1000}, {997, 991, 983}
};

static void sweep_3a_parity_branched(void) {
    printf("=== 3A: PARITY-SWITCHED (MOD-2 BRANCHED) 3RD-ORDER MAPS ON Z^3 ===\n");
    // Condition: ((p*x0 + q*x1 + r*x2) & 1) == 1
    const int conds[6][3] = {{1,0,0}, {0,1,0}, {0,0,1}, {1,1,0}, {1,0,1}, {1,1,1}};
    // Branch 1: a1*x0 + b1*x1 + c1*x2 + d1; Branch 0: a0*x0 + b0*x1 + c0*x2 + d0
    // Require homogeneous (d1=d0=0) first so we hunt for TRUE non-collapsing scale-rich orbits!
    // (Also test d1=1, d0=0!)
    int total = 6 * 27 * 27 * 2;
    #pragma omp parallel for schedule(dynamic)
    for (int id = 0; id < total; id++) {
        int tmp = id;
        int d1 = tmp & 1; tmp >>= 1;
        int b0i = tmp % 27; tmp /= 27;
        int b1i = tmp % 27; tmp /= 27;
        int ci = tmp;
        int p0 = conds[ci][0], p1 = conds[ci][1], p2 = conds[ci][2];
        int a1 = (b1i/9)-1, b1 = ((b1i/3)%3)-1, c1 = (b1i%3)-1;
        int a0 = (b0i/9)-1, b0 = ((b0i/3)%3)-1, c0 = (b0i%3)-1;
        if (a1==a0 && b1==b0 && c1==c0 && d1==0) continue; // linear!
        if (c1==0 && c0==0 && p2==0) continue; // 2nd order!

        int pers[12], trs[12], ok = 1, maxP = 0, minP = 999999, maxT = 0;
        int both_branches = 0, big_amp = 0;
        for (int k = 0; k < 12; k++) {
            int64_t x2 = SEEDS[k][0], x1 = SEEDS[k][1], x0 = SEEDS[k][2];
            int64_t h[355]; h[0]=x2; h[1]=x1; h[2]=x0;
            int found = -1, tr = 0, u0 = 0, u1 = 0;
            for (int t = 0; t < 350; t++) {
                int par = (int)((p0*x0 + p1*x1 + p2*x2) & 1);
                int64_t nxt;
                if (par) { u1 = 1; nxt = a1*x0 + b1*x1 + c1*x2 + d1; }
                else     { u0 = 1; nxt = a0*x0 + b0*x1 + c0*x2; }
                if (iabs64(nxt) > 1000000000LL) { ok = 0; break; }
                x2 = x1; x1 = x0; x0 = nxt; h[t+3] = nxt;
                for (int j = 0; j <= t; j++) {
                    if (h[j]==x2 && h[j+1]==x1 && h[j+2]==x0) { tr = j; found = (t+1) - j; break; }
                }
                if (found > 0) break;
            }
            if (!ok || found < 0) { ok = 0; break; }
            pers[k] = found; trs[k] = tr;
            if (found > maxP) maxP = found;
            if (found < minP) minP = found;
            if (tr > maxT) maxT = tr;
            if (u0 && u1) both_branches++;
            // Check if large seed stays large on cycle (non-collapsing!)
            if (k == 7) {
                int64_t amp = 0;
                for (int j = tr; j < tr + found; j++) if (iabs64(h[j]) > amp) amp = iabs64(h[j]);
                if (amp >= 1000) big_amp = 1;
            }
        }
        if (!ok || both_branches < 8) continue;
        // Filter: genuinely high period (>= 8) AND either non-collapsing (big_amp) OR wild universal period with nonzero transient!
        // Also check distinct periods
        int dp = 0, plist[12];
        for (int k = 0; k < 12; k++) {
            int s = 0; for (int j = 0; j < dp; j++) if (plist[j] == pers[k]) s = 1;
            if (!s) plist[dp++] = pers[k];
        }
        if ((big_amp && maxP >= 9 && dp <= 5) || (!big_amp && maxP >= 7 && maxT >= 10)) {
            // Check if BOTH branches are not trivially finite-order!
            #pragma omp critical
            {
                printf("[3A %s] C=(%d,%d,%d) B1=(%d,%d,%d;%d) B0=(%d,%d,%d) | maxT=%3d dp=%d P=[",
                    big_amp ? "BIG" : "COL", p0,p1,p2, a1,b1,c1,d1, a0,b0,c0, maxT, dp);
                for (int k = 0; k < 12; k++) printf("%s%d", k?",":"", pers[k]);
                printf("]\n");
            }
        }
    }
}

static void sweep_3b_nonlinear_floor(void) {
    printf("\n=== 3B: NONLINEAR FLOOR-ABS / SPLIT-FLOOR 3RD-ORDER MAPS ON Z^3 ===\n");
    // x_{t+1} = fl(a*x0 + b*|x0| + c*x1 + d*|x1|, m) - x2  (reversible in x2! NON-COLLAPSING!)
    // and x_{t+1} = fl(a*x0 + b*x1 + c*|x0 - x1|, m) - x2
    // m in {2, 3, 4}, a,b,c in {-2,-1,0,1,2}
    #pragma omp parallel for schedule(dynamic)
    for (int id = 0; id < 3 * 125 * 2; id++) {
        int tmp = id;
        int kind = tmp & 1; tmp >>= 1;
        int c = (tmp % 5) - 2; tmp /= 5;
        int b = (tmp % 5) - 2; tmp /= 5;
        int a = (tmp % 5) - 2; tmp /= 5;
        int m = 2 + tmp; // 2, 3, 4
        if (kind == 0 && b == 0) continue; // need |x0| nonlinearity!
        if (kind == 1 && c == 0) continue; // need |x0-x1| nonlinearity!

        int pers[12], ok = 1, maxP = 0, minP = 999999, maxT = 0;
        int non_lin_active = 0;
        for (int k = 0; k < 12; k++) {
            int64_t x2 = SEEDS[k][0], x1 = SEEDS[k][1], x0 = SEEDS[k][2];
            int64_t h[305]; h[0]=x2; h[1]=x1; h[2]=x0;
            int found = -1, tr = 0, pos = 0, neg = 0;
            for (int t = 0; t < 300; t++) {
                int64_t num;
                if (kind == 0) {
                    if (x0 > 0) pos = 1; else if (x0 < 0) neg = 1;
                    num = a*x0 + b*iabs64(x0) + c*x1;
                } else {
                    if (x0 > x1) pos = 1; else if (x0 < x1) neg = 1;
                    num = a*x0 + b*x1 + c*iabs64(x0 - x1);
                }
                int64_t nxt = fl_div(num, m) - x2;
                if (iabs64(nxt) > 100000000LL) { ok = 0; break; }
                x2 = x1; x1 = x0; x0 = nxt; h[t+3] = nxt;
                for (int j = 0; j <= t; j++) {
                    if (h[j]==x2 && h[j+1]==x1 && h[j+2]==x0) { tr = j; found = (t+1) - j; break; }
                }
                if (found > 0) break;
            }
            if (!ok || found < 0) { ok = 0; break; }
            pers[k] = found;
            if (found > maxP) maxP = found;
            if (found < minP) minP = found;
            if (tr > maxT) maxT = tr;
            if (pos && neg) non_lin_active++;
        }
        if (!ok || non_lin_active < 10) continue;
        // Skip trivial continuous PWL without floor effect? No, check floor effect vs real!
        // Require genuinely interesting periods (maxP >= 7)!
        int dp = 0, plist[12];
        for (int k = 0; k < 12; k++) { int s=0; for(int j=0;j<dp;j++) if(plist[j]==pers[k]) s=1; if(!s) plist[dp++]=pers[k]; }
        if (maxP >= 7 && dp <= 6) {
            #pragma omp critical
            {
                printf("[3B k=%d] fl((%d,%d,%d)/%d)-x2 | maxT=%3d dp=%d P=[", kind, a, b, c, m, maxT, dp);
                for (int k = 0; k < 12; k++) printf("%s%d", k?",":"", pers[k]);
                printf("]\n");
            }
        }
    }
}

static void sweep_3c_collatz_2d(void) {
    printf("\n=== 3C: COLLATZ-STYLE MOD-2 DIVISION-SWITCHED 2D/3D MAPS ON Z^3 ===\n");
    // x_{t+1} = ((x0 + p*x1) % 2 == 0) ? (a0*x0 + b0*x1 + c0*x2)/2 : (a1*x0 + b1*x1 + c1*x2 + d1)
    // Wait: to keep it exact integers when even, require a0*x0+b0*x1+c0*x2 always even under the branch condition!
    // Simple exact family:
    //   if (x0 % 2 == 0): x_{t+1} = x0/2 + b0*x1 + c0*x2
    //   else:             x_{t+1} = a1*x0 + b1*x1 + c1*x2 + d1
    // Sweep b0,c0 in {-1,0,1} (9), a1,b1,c1 in {-1,0,1} (27), d1 in {-1,0,1} (3) -> 729 maps!
    #pragma omp parallel for schedule(dynamic)
    for (int id = 0; id < 9 * 27 * 3; id++) {
        int tmp = id;
        int d1 = (tmp % 3) - 1; tmp /= 3;
        int c1 = (tmp % 3) - 1; tmp /= 3;
        int b1 = (tmp % 3) - 1; tmp /= 3;
        int a1 = (tmp % 3) - 1; tmp /= 3;
        int c0 = (tmp % 3) - 1; tmp /= 3;
        int b0 = (tmp % 3) - 1;
        if (c0 == 0 && c1 == 0) continue; // 2nd order

        int pers[12], ok = 1, maxP = 0, maxT = 0, both = 0;
        for (int k = 0; k < 12; k++) {
            int64_t x2 = SEEDS[k][0], x1 = SEEDS[k][1], x0 = SEEDS[k][2];
            int64_t h[405]; h[0]=x2; h[1]=x1; h[2]=x0;
            int found = -1, tr = 0, u0 = 0, u1 = 0;
            for (int t = 0; t < 400; t++) {
                int64_t nxt;
                if ((x0 & 1) == 0) { u0 = 1; nxt = (x0 / 2) + b0*x1 + c0*x2; }
                else               { u1 = 1; nxt = a1*x0 + b1*x1 + c1*x2 + d1; }
                if (iabs64(nxt) > 100000000LL) { ok = 0; break; }
                x2 = x1; x1 = x0; x0 = nxt; h[t+3] = nxt;
                for (int j = 0; j <= t; j++) {
                    if (h[j]==x2 && h[j+1]==x1 && h[j+2]==x0) { tr = j; found = (t+1) - j; break; }
                }
                if (found > 0) break;
            }
            if (!ok || found < 0) { ok = 0; break; }
            pers[k] = found;
            if (found > maxP) maxP = found;
            if (tr > maxT) maxT = tr;
            if (u0 && u1) both++;
        }
        if (!ok || both < 8) continue;
        if (maxP >= 6 || maxT >= 30) {
            #pragma omp critical
            {
                printf("[3C] ev:(x0/2 + %d*x1 + %d*x2) od:(%d,%d,%d;%d) | maxT=%3d P=[", b0,c0, a1,b1,c1,d1, maxT);
                for (int k = 0; k < 12; k++) printf("%s%d", k?",":"", pers[k]);
                printf("]\n");
            }
        }
    }
}

int main(void) {
    sweep_3a_parity_branched();
    sweep_3b_nonlinear_floor();
    sweep_3c_collatz_2d();
    return 0;
}
