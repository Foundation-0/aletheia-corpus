#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

// Exhaustively test Phi_G(x, y) = (x [x,y] x^-1, [x,y]) on PSL(2, q) and A_5, A_6, SL(2,5)
// Also test trace map on SL(2, F_p) directly for p = 5, 7, 11, 13, 17, 19, 23, 29, 31!

static int modp(int x, int p) { x %= p; return x < 0 ? x + p : x; }

// Exact 2x2 matrix over F_p
typedef struct { int a, b, c, d; } M2;
static M2 mmul(M2 x, M2 y, int p) {
    M2 r = {
        modp(x.a*y.a + x.b*y.c, p),
        modp(x.a*y.b + x.b*y.d, p),
        modp(x.c*y.a + x.d*y.c, p),
        modp(x.c*y.b + x.d*y.d, p)
    };
    return r;
}
static M2 minv(M2 x, int p) { // det = 1
    M2 r = { modp(x.d, p), modp(-x.b, p), modp(-x.c, p), modp(x.a, p) };
    return r;
}
static int meq(M2 x, M2 y, int p, int proj) {
    if (x.a==y.a && x.b==y.b && x.c==y.c && x.d==y.d) return 1;
    if (proj && x.a==modp(-y.a,p) && x.b==modp(-y.b,p) && x.c==modp(-y.c,p) && x.d==modp(-y.d,p)) return 1;
    return 0;
}

// Compute the EXACT Fricke trace map on SL(2)!
// Verify numerically on SL(2, F_p):
// Let x = tr(A), y = tr(B), z = tr(AB).
// After 1 step: A' = A[A,B]A^-1, B' = [A,B] -> tr(A') = tr(B') = u = x^2+y^2+z^2-xyz-2.
// What is v = tr(A' B') = tr(A [A,B] A^-1 [A,B])?
// Let's check if v depends ONLY on (u, ...) or (x,y,z), and what happens on subsequent steps when a=b=u!
static void test_fricke(int p) {
    // Wait: when tr(A)=tr(B)=u and tr(AB)=v:
    // tr([A,B]) = 2u^2 + v^2 - u^2 v - 2 = (v - 2)(v + 2 - u^2) + 2? Wait:
    // 2u^2 + v^2 - u^2 v - 2 = v^2 - u^2 v + 2u^2 - 2 = (v - 2)(v + 2 - u^2) + 2! Check: v^2 + 2v - u^2 v - 2v - 4 + 2u^2 + 2 = v^2 - u^2 v + 2u^2 - 2! YES!
    // What is v' = tr(A [A,B] A^-1 [A,B]) when tr(A)=tr(B)=u, tr(AB)=v?!
    // Test with actual SL(2, F_p) matrices!
    M2 mats[1500]; int nm = 0;
    for (int a=0;a<p;a++) for (int b=0;b<p;b++) for (int c=0;c<p;c++) for (int d=0;d<p;d++)
        if (modp(a*d - b*c, p) == 1 && nm < 1500) { mats[nm++] = (M2){a,b,c,d}; }

    // Check if (tr(A'), tr(A'B')) is a pure function of (tr(A)=tr(B)=u, tr(AB)=v)!
    int seen[32][32]; int next_u[32][32], next_v[32][32];
    memset(seen, 0, sizeof(seen));
    int conflict = 0;
    for (int i=0;i<nm;i+=3) for (int j=0;j<nm;j+=3) {
        M2 A = mats[i], B = mats[j];
        int ta = modp(A.a+A.d, p), tb = modp(B.a+B.d, p);
        if (ta != tb) continue;
        M2 AB = mmul(A, B, p);
        int u = ta, v = modp(AB.a+AB.d, p);
        M2 C = mmul(mmul(A, B, p), mmul(minv(A, p), minv(B, p), p), p);
        M2 A1 = mmul(mmul(A, C, p), minv(A, p), p);
        M2 B1 = C;
        M2 AB1 = mmul(A1, B1, p);
        int u1 = modp(B1.a+B1.d, p);
        int v1 = modp(AB1.a+AB1.d, p);
        if (!seen[u][v]) { seen[u][v]=1; next_u[u][v]=u1; next_v[u][v]=v1; }
        else if (next_u[u][v]!=u1 || next_v[u][v]!=v1) conflict++;
    }
    printf("SL(2, F_%d) (|SL|=%d): (u,v)->(u',v') conflicts=%d\n", p, nm, conflict);
    if (p == 7) {
        // Test formula for v1 in terms of u, v!
        // Wait: try v1 = ? Check several (u,v)
        int printed = 0;
        for (int u=0;u<p && printed<12;u++) for (int v=0;v<p && printed<12;v++) if (seen[u][v]) {
            int pred_u = modp(2*u*u + v*v - u*u*v - 2, p);
            // What is v1 = tr(A C A^-1 C) where C = [A, B]?
            // Recall tr(X Y) + tr(X Y^-1) = tr(X)tr(Y) -> tr(A C A^-1 C) = tr(C)^2 - tr(A C A^-1 C^-1) = u1^2 - tr([A, C])!
            // Wait: [A, C] = A C A^-1 C^-1! And tr(A) = u, tr(C) = u1, what is tr(A C)?
            // A C = A^2 B A^-1 B^-1 -> tr(A C) = tr(A B A^-1 B^-1 A) ... wait: let's check if v1 = u1^2 - ... or just print (u,v,u1,v1)!
            printf("  u=%d v=%d -> u1=%d (pred=%d) v1=%d\n", u, v, next_u[u][v], pred_u, next_v[u][v]);
            printed++;
        }
    }
}

static void exhaust_psl2(int p, int proj) {
    M2 mats[1500]; int nm = 0;
    for (int a=0;a<p;a++) for (int b=0;b<p;b++) for (int c=0;c<p;c++) for (int d=0;d<p;d++) {
        if (modp(a*d - b*c, p) != 1) continue;
        if (proj) {
            int m[4]={a,b,c,d}, f=0;
            for (int k=0;k<4;k++) if (m[k]) { f=m[k]; break; }
            if (f > p/2) continue;
        }
        mats[nm++] = (M2){a,b,c,d};
    }
    int pers[128], pcnt[128], np=0, maxT=0, ov=0;
    // Sample if nm > 200, exhaustive if nm <= 200!
    int step = (nm <= 200) ? 1 : 3;
    int total = 0;
    for (int i=0;i<nm;i+=step) for (int j=0;j<nm;j+=step) {
        total++;
        M2 x = mats[i], y = mats[j];
        M2 hx[200], hy[200];
        int found = 0;
        for (int t=0;t<200;t++) {
            hx[t]=x; hy[t]=y;
            for (int s=0;s<t;s++) {
                if (meq(hx[s], x, p, proj) && meq(hy[s], y, p, proj)) {
                    int P = t-s; if (s > maxT) maxT = s;
                    int idx=-1; for (int k=0;k<np;k++) if (pers[k]==P) { idx=k; break; }
                    if (idx==-1 && np<128) { pers[np]=P; pcnt[np]=1; np++; } else if (idx!=-1) pcnt[idx]++;
                    found=1; break;
                }
            }
            if (found) break;
            M2 c = mmul(mmul(x, y, p), mmul(minv(x, p), minv(y, p), p), p);
            x = mmul(mmul(x, c, p), minv(x, p), p);
            y = c;
        }
        if (!found) ov++;
    }
    // sort
    for (int a=0;a<np;a++) for (int b=a+1;b<np;b++) if (pers[a]>pers[b]) {
        int t=pers[a]; pers[a]=pers[b]; pers[b]=t; t=pcnt[a]; pcnt[a]=pcnt[b]; pcnt[b]=t;
    }
    printf("%s(2,%2d) |G|=%3d (%s %d pairs): ov=%d maxT=%2d periods:", proj?"PSL":"SL ", p, nm, step==1?"EXHAUSTIVE":"sampled", total, ov, maxT);
    for (int k=0;k<np;k++) printf(" %d:%d", pers[k], pcnt[k]);
    printf("\n");
}

int main(void) {
    printf("=== 1. FRICKE TRACE SLICE CHECK ===\n");
    test_fricke(5);
    test_fricke(7);
    test_fricke(11);

    printf("\n=== 2. EXHAUSTIVE / SAMPLED Phi_G(x,y)=(x[x,y]x^-1, [x,y]) ON PSL(2,p) & SL(2,p) ===\n");
    exhaust_psl2(5, 1);
    exhaust_psl2(5, 0);
    exhaust_psl2(7, 1);
    exhaust_psl2(7, 0);
    exhaust_psl2(11, 1);
    exhaust_psl2(13, 1);
    return 0;
}
