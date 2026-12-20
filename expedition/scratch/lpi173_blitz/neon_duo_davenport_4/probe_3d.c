#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static inline long long llabs_v(long long x) { return x < 0 ? -x : x; }
static inline long long gcd_ll(long long a, long long b) {
    while (b) { long long t = a % b; a = b; b = t; }
    return a;
}

typedef struct { int x, y, z; } Pt;

static inline long long det3(Pt a, Pt b, Pt c) {
    return (long long)a.x * ((long long)b.y * c.z - (long long)b.z * c.y)
         - (long long)a.y * ((long long)b.x * c.z - (long long)b.z * c.x)
         + (long long)a.z * ((long long)b.x * c.y - (long long)b.y * c.x);
}

void solve_box(int m1, int m2, int m3, int only_boundary) {
    int cap = (2*m1+1)*(2*m2+1)*(2*m3+1);
    Pt *pts = malloc(sizeof(Pt) * cap);
    int n = 0;
    for (int x = -m1; x <= m1; x++)
      for (int y = -m2; y <= m2; y++)
        for (int z = -m3; z <= m3; z++) {
          if (x == 0 && y == 0 && z == 0) continue;
          if (only_boundary && abs(x) < m1 && abs(y) < m2 && abs(z) < m3) continue;
          pts[n++] = (Pt){x, y, z};
        }
    long long best = 0;
    Pt bv[4];
    long long ba[4] = {0};
    long long bg = 0;
    // Symmetry breaking: fix v1 to have x>=0, y>=0, z>=0 (wait: by sign flips we can map any v1 to x>=0,y>=0,z>=0!)
    // Actually v1 can be the vertex with max |x|+|y|+|z|? No, just require v1 has x>=0,y>=0,z>=0!
    // Every 4-tuple has SOME sign-flip image where v1 is in the first octant x>=0, y>=0, z>=0.
    // Wait: if we just require i0 has x>=0,y>=0,z>=0, then we only need to ensure no duplicate unordered tuples:
    // Actually iterating i0 over octant1, and i1<i2<i3 over all pts (different from i0) covers every unordered 4-tuple up to sign flip!
    int *oct1 = malloc(sizeof(int)*n);
    int no1 = 0;
    for (int i = 0; i < n; i++) {
        if (pts[i].x >= 0 && pts[i].y >= 0 && pts[i].z >= 0) oct1[no1++] = i;
    }
    for (int ii = 0; ii < no1; ii++) {
        int i0 = oct1[ii];
        Pt p0 = pts[i0];
        for (int i1 = 0; i1 < n; i1++) {
            if (i1 == i0) continue;
            Pt p1 = pts[i1];
            // cross product p0 x p1 for speed
            long long cx01 = (long long)p0.y * p1.z - (long long)p0.z * p1.y;
            long long cy01 = (long long)p0.z * p1.x - (long long)p0.x * p1.z;
            long long cz01 = (long long)p0.x * p1.y - (long long)p0.y * p1.x;
            if (cx01 == 0 && cy01 == 0 && cz01 == 0) continue;
            for (int i2 = i1 + 1; i2 < n; i2++) {
                if (i2 == i0) continue;
                Pt p2 = pts[i2];
                long long d4 = -(cx01 * p2.x + cy01 * p2.y + cz01 * p2.z);
                if (d4 == 0) continue;
                long long cx02 = (long long)p0.y * p2.z - (long long)p0.z * p2.y;
                long long cy02 = (long long)p0.z * p2.x - (long long)p0.x * p2.z;
                long long cz02 = (long long)p0.x * p2.y - (long long)p0.y * p2.x;
                long long cx12 = (long long)p1.y * p2.z - (long long)p1.z * p2.y;
                long long cy12 = (long long)p1.z * p2.x - (long long)p1.x * p2.z;
                long long cz12 = (long long)p1.x * p2.y - (long long)p1.y * p2.x;
                for (int i3 = i2 + 1; i3 < n; i3++) {
                    if (i3 == i0) continue;
                    Pt p3 = pts[i3];
                    long long d3 = cx01 * p3.x + cy01 * p3.y + cz01 * p3.z;
                    if ((d4 > 0) ? (d3 <= 0) : (d3 >= 0)) continue;
                    long long d2 = -(cx02 * p3.x + cy02 * p3.y + cz02 * p3.z);
                    if ((d4 > 0) ? (d2 <= 0) : (d2 >= 0)) continue;
                    long long d1 = cx12 * p3.x + cy12 * p3.y + cz12 * p3.z;
                    if ((d4 > 0) ? (d1 <= 0) : (d1 >= 0)) continue;
                    long long a1 = llabs_v(d1), a2 = llabs_v(d2), a3 = llabs_v(d3), a4 = llabs_v(d4);
                    long long sum = a1 + a2 + a3 + a4;
                    if (sum <= best) continue;
                    long long g = gcd_ll(gcd_ll(a1, a2), gcd_ll(a3, a4));
                    long long L = sum / g;
                    if (L > best) {
                        best = L;
                        bv[0] = p0; bv[1] = p1; bv[2] = p2; bv[3] = p3;
                        ba[0] = a1/g; ba[1] = a2/g; ba[2] = a3/g; ba[3] = a4/g;
                        bg = g;
                    }
                }
            }
        }
    }
    long long top = 16LL * m1 * m2 * m3;
    printf("Box(%d,%d,%d)%s: 16M=%lld, D4=%lld, gap=%lld, g=%lld | v=(%d,%d,%d),(%d,%d,%d),(%d,%d,%d),(%d,%d,%d) a=(%lld,%lld,%lld,%lld)\n",
           m1, m2, m3, only_boundary?"[bnd]":"[ALL]", top, best, top - best, bg,
           bv[0].x,bv[0].y,bv[0].z, bv[1].x,bv[1].y,bv[1].z, bv[2].x,bv[2].y,bv[2].z, bv[3].x,bv[3].y,bv[3].z,
           ba[0], ba[1], ba[2], ba[3]);
    fflush(stdout);
    free(oct1);
    free(pts);
}

int main() {
    solve_box(1,1,1,0);
    solve_box(1,1,2,0);
    solve_box(1,2,2,0);
    solve_box(2,2,2,0);
    solve_box(2,2,3,0);
    solve_box(2,2,4,1); solve_box(2,3,4,1);
    return 0;
}
