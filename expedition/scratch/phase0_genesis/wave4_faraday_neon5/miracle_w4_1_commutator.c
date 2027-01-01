#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

typedef struct { int a, b, c, d; } M2;
static int mp(int x, int p) { x %= p; return x < 0 ? x + p : x; }
static M2 mul(M2 x, M2 y, int p) {
    return (M2){mp(x.a*y.a+x.b*y.c,p), mp(x.a*y.b+x.b*y.d,p),
                mp(x.c*y.a+x.d*y.c,p), mp(x.c*y.b+x.d*y.d,p)};
}
static M2 inv(M2 x, int p) { return (M2){mp(x.d,p), mp(-x.b,p), mp(-x.c,p), mp(x.a,p)}; }
static M2 comm(M2 x, M2 y, int p) { return mul(mul(x,y,p), mul(inv(x,p),inv(y,p),p), p); }
static int eqp(M2 x, M2 y, int p) {
    return (x.a==y.a && x.b==y.b && x.c==y.c && x.d==y.d) ||
           (x.a==mp(-y.a,p) && x.b==mp(-y.b,p) && x.c==mp(-y.c,p) && x.d==mp(-y.d,p));
}
static int build_psl(M2 *out, int p) {
    int n = 0;
    for (int a=0;a<p;a++) for (int b=0;b<p;b++) for (int c=0;c<p;c++) for (int d=0;d<p;d++)
        if (mp(a*d - b*c, p) == 1 && (a ? a : (b ? b : (c ? c : d))) <= p/2)
            out[n++] = (M2){a,b,c,d};
    return n;
}
static void check_psl(int p, int exp_p, int exp_c1, int exp_cp) {
    M2 G[200]; int n = build_psl(G, p), c1 = 0, cp = 0, maxT = 0, bad = 0, tr_err = 0;
    for (int i=0;i<n;i++) for (int j=0;j<n;j++) {
        M2 x = G[i], y = G[j], hx[32], hy[32]; int found = 0, u0 = -1, u1 = -1;
        for (int t=0;t<32;t++) {
            hx[t] = x; hy[t] = y;
            int ut = mp(x.a + x.d, p), vt = mp(mul(x,y,p).a + mul(x,y,p).d, p);
            if (t >= 3) {
                int up = mp(2 + u0*u0 * mp(u1-2,p)*mp(u1-2,p) * mp(u0*u0-u1-2,p), p);
                if (ut != up) tr_err++;
            }
            if (t >= 2 && vt != mp(2 + u1*u1 * mp(ut-2,p), p)) tr_err++;
            if (t >= 1) { u0 = u1; u1 = ut; }
            for (int s=0;s<t;s++) if (eqp(hx[s],x,p) && eqp(hy[s],y,p)) {
                int P = t - s; if (s > maxT) maxT = s;
                if (P == 1) c1++; else if (P == exp_p) cp++; else bad++;
                found = 1; break;
            }
            if (found) break;
            M2 c = comm(x, y, p); x = mul(mul(x,c,p), inv(x,p), p); y = c;
        }
        if (!found) bad++;
    }
    printf("PSL(2,%d) EXHAUSTIVE (%d pairs): maxT=%d P1=%d P%d=%d bad=%d fricke_err=%d\n",
           p, n*n, maxT, c1, exp_p, cp, bad, tr_err);
    if (c1 != exp_c1 || cp != exp_cp || bad || tr_err) exit(1);
}
static void check_ring_ca(int p, int L, int exp_p) {
    M2 G[200], st[16], nx[16], hist[128][16]; int n = build_psl(G, p), c1=0, cp=0, bad=0;
    uint64_t rng = 0x9e3779b97f4a7c15ULL ^ (uint64_t)p;
    for (int tr=0;tr<100;tr++) {
        for (int i=0;i<L;i++) { rng^=rng<<13; rng^=rng>>7; rng^=rng<<17; st[i]=G[rng%n]; }
        int found = 0;
        for (int t=0;t<128;t++) {
            for (int i=0;i<L;i++) hist[t][i] = st[i];
            for (int s=0;s<t;s++) {
                int same = 1;
                for (int i=0;i<L;i++) if (!eqp(hist[s][i], st[i], p)) { same=0; break; }
                if (same) { int P=t-s; if (P==1) c1++; else if (P==exp_p) cp++; else bad++; found=1; break; }
            }
            if (found) break;
            for (int i=0;i<L;i++) nx[i] = mul(comm(st[(i+L-1)%L],st[i],p), comm(st[i],st[(i+1)%L],p), p);
            for (int i=0;i<L;i++) st[i] = nx[i];
        }
        if (!found) bad++;
    }
    printf("Ring CA PSL(2,%d) L=%d (100 seeds): P1=%d P%d=%d bad=%d\n", p, L, c1, exp_p, cp, bad);
    if (bad || !cp) exit(1);
}
int main(void) {
    check_psl(5, 3, 2640, 960); check_psl(7, 8, 14112, 14112);
    check_ring_ca(5, 12, 3);    check_ring_ca(7, 12, 8);
    printf("PASS MIRACLE W4-1\n"); return 0;
}
