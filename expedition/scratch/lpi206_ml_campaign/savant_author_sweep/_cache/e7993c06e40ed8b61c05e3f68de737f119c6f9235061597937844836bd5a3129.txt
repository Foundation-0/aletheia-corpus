/*
 * Fast multithreaded C builder for C_57c (Univalent Bloch Constant) lower bound v3.
 *
 * Key upgrades over v2:
 *  1. Autonne-Takagi 1-vector symmetric cuts for G_{1/w}, G_0, E (2x smaller cert, 2x faster verifier).
 *  2. Exact disk bound |beta_4 - s*a| <= 2/5 (from |G_0(2,2)| <= 1) with L2 norm (2.2x tighter than 5/8 L1).
 *  3. Centered-form Taylor bound over (s, a_r, a_i) eliminating first-order dependency loss.
 *  4. 2D convex ellipsoid + Frank-Wolfe dual optimizer in beta_4 directly minimizing rigorous box bound.
 *  5. Exact __int128 fixed-point outward-rounded verification (S = 2^50) matching Python verifier bit-for-bit.
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <complex.h>
#include <pthread.h>
#include <time.h>

typedef double complex cpx;
typedef __int128 i128;
typedef long long i64;

#define FB 50
#define FS ((i128)1 << FB)
#define C_SCALE 1024
#define W_SCALE 4096
#define L_SCALE 4096
#define Z_SCALE 1024
#define SH_G 14
#define SH_P 26

#define E_UP_NUM 2718281829LL
#define E_UP_DEN 1000000000LL

static int R_NUM = 615;
static int R_DEN = 1000;
static double R_VAL = 0.615;

// ---------- Exact __int128 fixed-point outward-rounded arithmetic (S = 2^50) ----------

static inline i128 floor_div(i128 a, i128 b) {
    // b > 0
    i128 q = a / b;
    i128 r = a % b;
    if (r < 0) q -= 1;
    return q;
}

static inline i128 ceil_div(i128 a, i128 b) {
    return -floor_div(-a, b);
}

static inline i128 to_lo(i128 num, i128 den) {
    return floor_div(num << FB, den);
}

static inline i128 to_hi(i128 num, i128 den) {
    return -floor_div((-num) << FB, den);
}

static inline i128 rshift_lo(i128 a, int sh) {
    return a >> sh; // arithmetic right shift on signed __int128 is floor division by 2^sh
}

static inline i128 rshift_hi(i128 a, int sh) {
    return -((-a) >> sh);
}

static inline i128 mul_lo(i128 a, i128 b) { return (a * b) >> FB; }
static inline i128 mul_hi(i128 a, i128 b) { return -((-(a * b)) >> FB); }

static inline i128 div_lo_pos(i128 a, i128 b) { return floor_div(a << FB, b); }
static inline i128 div_hi_pos(i128 a, i128 b) { return -floor_div((-a) << FB, b); }

static inline i128 isqrt128(i128 n) {
    if (n <= 0) return 0;
    // Initial guess from double
    double d = (double)n;
    i128 x = (i128)sqrt(d);
    if (x < 1) x = 1;
    // Newton refinement
    for (int i = 0; i < 6; i++) {
        i128 nx = (x + n / x) >> 1;
        if (nx == x) break;
        x = nx;
    }
    while ((x + 1) * (x + 1) <= n) x++;
    while (x * x > n) x--;
    return x;
}

static inline i128 sqrt_lo(i128 x) { return isqrt128(x << FB); }
static inline i128 sqrt_hi(i128 x) {
    i128 v = x << FB;
    i128 r = isqrt128(v);
    return (r * r == v) ? r : (r + 1);
}

static inline i128 i128_min(i128 a, i128 b) { return a < b ? a : b; }
static inline i128 i128_max(i128 a, i128 b) { return a > b ? a : b; }
static inline i128 i128_abs(i128 a) { return a < 0 ? -a : a; }

static inline void iv_mul(i128 a0, i128 a1, i128 b0, i128 b1, i128 *lo, i128 *hi) {
    i128 p1 = a0 * b0, p2 = a0 * b1, p3 = a1 * b0, p4 = a1 * b1;
    i128 mn = i128_min(i128_min(p1, p2), i128_min(p3, p4));
    i128 mx = i128_max(i128_max(p1, p2), i128_max(p3, p4));
    *lo = mn >> FB;
    *hi = -((-mx) >> FB);
}

static inline void iv_sq(i128 a0, i128 a1, i128 *lo, i128 *hi) {
    if (a0 >= 0) {
        *lo = (a0 * a0) >> FB;
        *hi = -((-(a1 * a1)) >> FB);
    } else if (a1 <= 0) {
        *lo = (a1 * a1) >> FB;
        *hi = -((-(a0 * a0)) >> FB);
    } else {
        i128 m = (-a0 > a1) ? -a0 : a1;
        *lo = 0;
        *hi = -((-(m * m)) >> FB);
    }
}

static inline void iv_div_pos(i128 a0, i128 a1, i128 b0, i128 b1, i128 *lo, i128 *hi) {
    i128 inv_lo = floor_div(FS << FB, b1);
    i128 inv_hi = -floor_div(-(FS << FB), b0);
    iv_mul(a0, a1, inv_lo, inv_hi, lo, hi);
}

static inline void civ_mul(i128 ar0, i128 ar1, i128 ai0, i128 ai1,
                           i128 br0, i128 br1, i128 bi0, i128 bi1,
                           i128 *or0, i128 *or1, i128 *oi0, i128 *oi1) {
    i128 p10, p11, p20, p21, p30, p31, p40, p41;
    iv_mul(ar0, ar1, br0, br1, &p10, &p11);
    iv_mul(ai0, ai1, bi0, bi1, &p20, &p21);
    iv_mul(ar0, ar1, bi0, bi1, &p30, &p31);
    iv_mul(ai0, ai1, br0, br1, &p40, &p41);
    *or0 = p10 - p21; *or1 = p11 - p20;
    *oi0 = p30 + p40; *oi1 = p31 + p41;
}

static inline i128 civ_abs_hi(i128 ar0, i128 ar1, i128 ai0, i128 ai1) {
    i128 s0, s1, t0, t1;
    iv_sq(ar0, ar1, &s0, &s1);
    iv_sq(ai0, ai1, &t0, &t1);
    return sqrt_hi(s1 + t1);
}

// Exact rational C_up(|zeta|) upper bound (scaled by FS)
static i128 c_up_hi_exact(int zr, int zi) {
    i128 r2_num = (i128)zr * zr + (i128)zi * zi;
    i128 r2_den = (i128)Z_SCALE * Z_SCALE;
    i128 r2_hi = to_hi(r2_num, r2_den);
    i128 r_hi = sqrt_hi(r2_hi);
    // term1 = 1 / (1 - r2)
    i128 term1 = to_hi(r2_den, r2_den - r2_num);
    // term2 = (256/27) * r^6
    i128 r6_num = r2_num * r2_num * r2_num;
    i128 r6_den = r2_den * r2_den * r2_den;
    i128 term2 = to_hi(256 * r6_num, 27 * r6_den);
    // term3: (E_UP / 2) * r_hi^7 * (9 - 8 r_hi) / (1 - r_hi)^2
    // Since r_hi is scaled by FS, compute r^7_hi outward:
    i128 r2h = mul_hi(r_hi, r_hi);
    i128 r4h = mul_hi(r2h, r2h);
    i128 r6h = mul_hi(r4h, r2h);
    i128 r7h = mul_hi(r6h, r_hi);
    // Note: 9 - 8*r is decreasing, so using r_lo gives upper bound on (9 - 8*r)
    // Wait: r_hi >= r_true, and f(r) = r^7*(9-8r)/(1-r)^2 is increasing on [0,1).
    // Even simpler: 9 - 8*r_hi_lo where r_hi is a valid upper bound on r_true,
    // wait: in fixed-point, to get an upper bound on f(r_hi):
    // numerator <= r7h * (9*FS - 8*r_hi) (wait: r7h >= r_hi^7, and 9*FS - 8*r_hi is EXACT!)
    i128 num3 = mul_hi(r7h, 9 * FS - 8 * r_hi);
    i128 omr = FS - r_hi; // exact 1 - r_hi > 0
    i128 den3 = mul_lo(omr, omr); // <= (1 - r_hi)^2
    i128 frac3 = div_hi_pos(num3, den3);
    i128 e_half_hi = to_hi(E_UP_NUM, 2 * E_UP_DEN);
    i128 term3 = mul_hi(e_half_hi, frac3);
    return term1 + term2 + term3;
}

// ---------- Dyadic rational box representation ----------
// s in [s_k0, s_k1] / (3 * 2^s_sh)
// x in [x_k0, x_k1] / 2^x_sh
// t in [t_k0, t_k1] / 2^t_sh
// br in [br_k0, br_k1] / (16 * 2^br_sh)  (root: [-9, 9] / 16)
// bi in [bi_k0, bi_k1] / (16 * 2^bi_sh)

typedef struct {
    i64 k0[5], k1[5];
    int sh[5];
} Box;

static inline Box root_box(void) {
    Box b;
    b.k0[0] = 0; b.k1[0] = 1; b.sh[0] = 0;   // / 3
    b.k0[1] = 0; b.k1[1] = 1; b.sh[1] = 0;   // / 1
    b.k0[2] = 0; b.k1[2] = 1; b.sh[2] = 0;   // / 1
    b.k0[3] = -9; b.k1[3] = 9; b.sh[3] = 0;  // / 16
    b.k0[4] = -9; b.k1[4] = 9; b.sh[4] = 0;  // / 16
    return b;
}

static inline void split_box(const Box *b, int ax, Box *L, Box *R) {
    *L = *b; *R = *b;
    i64 m = b->k0[ax] + b->k1[ax];
    L->k0[ax] = b->k0[ax] * 2;
    L->k1[ax] = m;
    L->sh[ax] = b->sh[ax] + 1;
    R->k0[ax] = m;
    R->k1[ax] = b->k1[ax] * 2;
    R->sh[ax] = b->sh[ax] + 1;
}

typedef struct {
    i128 s_lo, s_hi, s_mid0, s_mid1, ds_half, ds2_max;
    i128 ar_lo, ar_hi, ar_mid0, ar_mid1, dar_half;
    i128 ai_lo, ai_hi, ai_mid0, ai_mid1, dai_half;
    i128 mb0, mb1, hb0, hb1; // exact for dyadic b3!
    // Double midpoints for fast solver
    double sm, x1m, tm, arm, aim, b3rm, b3im;
    double hs, har, hai, hb3r, hb3i;
} BoxBounds;

static void compute_box_bounds(const Box *b, BoxBounds *bb) {
    i128 s_den = (i128)3 << b->sh[0];
    i128 x_den = (i128)1 << b->sh[1];
    i128 t_den = (i128)1 << b->sh[2];
    i128 br_den = (i128)16 << b->sh[3];
    i128 bi_den = (i128)16 << b->sh[4];

    i128 s0 = b->k0[0], s1 = b->k1[0];
    i128 x0 = b->k0[1], x1 = b->k1[1];
    i128 t0 = b->k0[2], t1 = b->k1[2];

    bb->s_lo = to_lo(s0, s_den);
    bb->s_hi = to_hi(s1, s_den);
    bb->s_mid0 = to_lo(s0 + s1, 2 * s_den);
    bb->s_mid1 = to_hi(s0 + s1, 2 * s_den);
    bb->ds_half = to_hi(s1 - s0, 2 * s_den);

    // ds2_max = max(|s1^2 - sm^2|, |s0^2 - sm^2|) = (s1 - s0)/2 * (s1 + sm) = (s1 - s0)*(3*s1 + s0)/(4*s_den^2)
    i128 ds2_num = (s1 - s0) * (3 * s1 + s0);
    bb->ds2_max = to_hi(ds2_num, 4 * s_den * s_den);

    // b(s) = 2/3 - s^2/2:
    // b_lo = (4*s_den^2 - 3*s1^2) / (6*s_den^2)
    // b_hi = (4*s_den^2 - 3*s0^2) / (6*s_den^2)
    i128 b_lo = to_lo(4 * s_den * s_den - 3 * s1 * s1, 6 * s_den * s_den);
    i128 b_hi = to_hi(4 * s_den * s_den - 3 * s0 * s0, 6 * s_den * s_den);

    // cx(t) = (1-t^2)/(1+t^2), sy(t) = 2t/(1+t^2)
    i128 cx_lo = to_lo(t_den * t_den - t1 * t1, t_den * t_den + t1 * t1);
    i128 cx_hi = to_hi(t_den * t_den - t0 * t0, t_den * t_den + t0 * t0);
    i128 sy_lo = to_lo(2 * t0 * t_den, t_den * t_den + t0 * t0);
    i128 sy_hi = to_hi(2 * t1 * t_den, t_den * t_den + t1 * t1);

    i128 x_lo = to_lo(x0, x_den);
    i128 x_hi = to_hi(x1, x_den);

    bb->ar_lo = mul_lo(mul_lo(b_lo, x_lo), cx_lo);
    bb->ar_hi = mul_hi(mul_hi(b_hi, x_hi), cx_hi);
    bb->ai_lo = mul_lo(mul_lo(b_lo, x_lo), sy_lo);
    bb->ai_hi = mul_hi(mul_hi(b_hi, x_hi), sy_hi);

    // Midpoints & half-widths of [ar_lo, ar_hi], [ai_lo, ai_hi]
    // Using exact integer midpoint of the outward interval:
    // ar_mid = (ar_lo + ar_hi)/2, dar_half = ceil((ar_hi - ar_lo)/2)
    bb->ar_mid0 = (bb->ar_lo + bb->ar_hi) >> 1;
    bb->ar_mid1 = -((-(bb->ar_lo + bb->ar_hi)) >> 1);
    bb->dar_half = (bb->ar_hi - bb->ar_lo + 1) >> 1;

    bb->ai_mid0 = (bb->ai_lo + bb->ai_hi) >> 1;
    bb->ai_mid1 = -((-(bb->ai_lo + bb->ai_hi)) >> 1);
    bb->dai_half = (bb->ai_hi - bb->ai_lo + 1) >> 1;

    bb->mb0 = to_lo(b->k0[3] + b->k1[3], 2 * br_den); // exact!
    bb->mb1 = to_lo(b->k0[4] + b->k1[4], 2 * bi_den); // exact!
    bb->hb0 = to_hi(b->k1[3] - b->k0[3], 2 * br_den);
    bb->hb1 = to_hi(b->k1[4] - b->k0[4], 2 * bi_den);

    bb->sm = (double)(s0 + s1) / (double)(2 * s_den);
    bb->x1m = (double)(x0 + x1) / (double)(2 * x_den);
    bb->tm = (double)(t0 + t1) / (double)(2 * t_den);
    bb->arm = (double)(bb->ar_mid0) / (double)FS;
    bb->aim = (double)(bb->ai_mid0) / (double)FS;
    bb->b3rm = (double)(b->k0[3] + b->k1[3]) / (double)(2 * br_den);
    bb->b3im = (double)(b->k0[4] + b->k1[4]) / (double)(2 * bi_den);
    bb->hs = (double)bb->ds_half / (double)FS;
    bb->har = (double)bb->dar_half / (double)FS;
    bb->hai = (double)bb->dai_half / (double)FS;
    bb->hb3r = (double)bb->hb0 / (double)FS;
    bb->hb3i = (double)bb->hb1 / (double)FS;
}

// ---------- Quarter-circle stereographic geometry ----------

typedef struct {
    i128 wm_r0, wm_r1, wm_i0, wm_i1;
    i128 tang_r0, tang_r1, tang_i0, tang_i1;
    i128 delta_hi, r_wm_lo, r_wm_hi;
    cpx wm_d;
} ArcGeom;

static void stereo_e(int q, i64 k, i64 den, i64 *ex, i64 *ey, i64 *cd) {
    i64 nx = den * den - k * k;
    i64 ny = 2 * k * den;
    *cd = den * den + k * k;
    if (q == 0) { *ex = nx; *ey = ny; }
    else if (q == 1) { *ex = -ny; *ey = nx; }
    else if (q == 2) { *ex = -nx; *ey = -ny; }
    else { *ex = ny; *ey = -nx; }
}

static void compute_arc_geom(int cr, int ci, int q, int k0, int k1, int den, ArcGeom *g) {
    i64 e0x, e0y, d0, e1x, e1y, d1, emx, emy, dm;
    stereo_e(q, k0, den, &e0x, &e0y, &d0);
    stereo_e(q, k1, den, &e1x, &e1y, &d1);
    stereo_e(q, k0 + k1, 2 * den, &emx, &emy, &dm);

    i128 dx0 = (i128)e0x * dm - (i128)emx * d0;
    i128 dy0 = (i128)e0y * dm - (i128)emy * d0;
    i128 dd0 = (i128)d0 * dm;
    i128 dist0_sq = to_hi(dx0 * dx0 + dy0 * dy0, dd0 * dd0);

    i128 dx1 = (i128)e1x * dm - (i128)emx * d1;
    i128 dy1 = (i128)e1y * dm - (i128)emy * d1;
    i128 dd1 = (i128)d1 * dm;
    i128 dist1_sq = to_hi(dx1 * dx1 + dy1 * dy1, dd1 * dd1);

    i128 d_chord = sqrt_hi(i128_max(dist0_sq, dist1_sq));
    i128 R_hi = to_hi(R_NUM, R_DEN);
    g->delta_hi = mul_hi(R_hi, d_chord);

    i128 wmr_num = (i128)cr * R_DEN * dm + (i128)C_SCALE * R_NUM * emx;
    i128 wmi_num = (i128)ci * R_DEN * dm + (i128)C_SCALE * R_NUM * emy;
    i128 wm_den = (i128)C_SCALE * R_DEN * dm;
    g->wm_r0 = to_lo(wmr_num, wm_den); g->wm_r1 = to_hi(wmr_num, wm_den);
    g->wm_i0 = to_lo(wmi_num, wm_den); g->wm_i1 = to_hi(wmi_num, wm_den);

    // Overflow-safe |wm| bounds directly from fixed-point intervals (never exceeds 2^102!)
    i128 wr2_0, wr2_1, wi2_0, wi2_1;
    iv_sq(g->wm_r0, g->wm_r1, &wr2_0, &wr2_1);
    iv_sq(g->wm_i0, g->wm_i1, &wi2_0, &wi2_1);
    g->r_wm_lo = sqrt_lo(wr2_0 + wi2_0);
    g->r_wm_hi = sqrt_hi(wr2_1 + wi2_1);

    g->tang_r0 = to_lo(-emy, dm); g->tang_r1 = to_hi(-emy, dm);
    g->tang_i0 = to_lo(emx, dm);  g->tang_i1 = to_hi(emx, dm);
    g->wm_d = ((double)wmr_num + I * (double)wmi_num) / (double)wm_den;
}

// ---------- Cut structures & exact verifier ----------

typedef struct {
    int type; // 0=G_{1/w}, 1=G_0, 2=E, 3=P
    int lam;
    int v[6]; // for 0,1: qr0,qi0,qr1,qi1,qr2,qi2; for 2: qr0,qi0,qr1,qi1; for 3: zr,zi,nr,ni,mu
} Cut;

typedef struct {
    int q, k0, k1, den;
    int z1r, z1i, z2r, z2i;
} ArcT1;

typedef struct {
    int q, k0, k1, den;
    int ncuts;
    Cut cuts[8];
} ArcT3;

// Exact rigorous check of Type 1 arc (returns total_hi < 0 iff certified!)
static i128 verify_t1_arc_exact(const BoxBounds *bb, const ArcGeom *g,
                                int z1r, int z1i, int z2r, int z2i) {
    if (g->r_wm_hi + g->delta_hi <= (FS >> 1)) return -FS;
    i128 r_min_lo = g->r_wm_lo - g->delta_hi;
    if (r_min_lo <= 0) return FS;

    i128 WS2 = (i128)W_SCALE * W_SCALE;
    i128 z1sq_r = 3 * ((i128)z1r * z1r - (i128)z1i * z1i);
    i128 z1sq_i = 6 * (i128)z1r * z1i;
    i128 z1z2_r = 6 * ((i128)z1r * z2r - (i128)z1i * z2i);
    i128 z1z2_i = 6 * ((i128)z1r * z2i + (i128)z1i * z2r);
    i128 z2sq_r = (i128)z2r * z2r - (i128)z2i * z2i;
    i128 z2sq_i = 2 * (i128)z2r * z2i;

    i128 nrm2_num = 3 * ((i128)z1r * z1r + (i128)z1i * z1i) + ((i128)z2r * z2r + (i128)z2i * z2i);
    i128 nrm2_hi = to_hi(nrm2_num, WS2);

    i128 cs_num = z1z2_r, car_num = -3 * z2sq_r, cai_num = 3 * z2sq_i;
    i128 lin_hi =
        (cs_num >= 0 ? mul_hi(to_hi(cs_num, 2*WS2), bb->s_hi) : mul_hi(to_hi(cs_num, 2*WS2), bb->s_lo))
      + (car_num >= 0 ? mul_hi(to_hi(car_num, 2*WS2), bb->ar_hi) : mul_hi(to_hi(car_num, 2*WS2), bb->ar_lo))
      + (cai_num >= 0 ? mul_hi(to_hi(cai_num, 2*WS2), bb->ai_hi) : mul_hi(to_hi(cai_num, 2*WS2), bb->ai_lo));

    i128 c1r0 = to_lo(-z1sq_r, 2*WS2), c1r1 = to_hi(-z1sq_r, 2*WS2);
    i128 c1i0 = to_lo(-z1sq_i, 2*WS2), c1i1 = to_hi(-z1sq_i, 2*WS2);
    i128 c2r0 = to_lo(-z1z2_r, 8*WS2), c2r1 = to_hi(-z1z2_r, 8*WS2);
    i128 c2i0 = to_lo(-z1z2_i, 8*WS2), c2i1 = to_hi(-z1z2_i, 8*WS2);
    i128 c3r0 = to_lo(-z2sq_r, 8*WS2), c3r1 = to_hi(-z2sq_r, 8*WS2);
    i128 c3i0 = to_lo(-z2sq_i, 8*WS2), c3i1 = to_hi(-z2sq_i, 8*WS2);

    i128 w20, w21, w2i0, w2i1;
    iv_sq(g->wm_r0, g->wm_r1, &w20, &w21);
    iv_sq(g->wm_i0, g->wm_i1, &w2i0, &w2i1);
    i128 den0 = w20 + w2i0, den1 = w21 + w2i1;
    i128 umr0, umr1, umi0, umi1;
    iv_div_pos(g->wm_r0, g->wm_r1, den0, den1, &umr0, &umr1);
    iv_div_pos(-g->wm_i1, -g->wm_i0, den0, den1, &umi0, &umi1);

    i128 u2r0, u2r1, u2i0, u2i1, u3r0, u3r1, u3i0, u3i1, u4r0, u4r1, u4i0, u4i1;
    civ_mul(umr0, umr1, umi0, umi1, umr0, umr1, umi0, umi1, &u2r0, &u2r1, &u2i0, &u2i1);
    civ_mul(u2r0, u2r1, u2i0, u2i1, umr0, umr1, umi0, umi1, &u3r0, &u3r1, &u3i0, &u3i1);
    civ_mul(u3r0, u3r1, u3i0, u3i1, umr0, umr1, umi0, umi1, &u4r0, &u4r1, &u4i0, &u4i1);

    i128 t1r0, t1r1, t2r0, t2r1, t3r0, t3r1, dum0, dum1;
    civ_mul(c1r0, c1r1, c1i0, c1i1, umr0, umr1, umi0, umi1, &t1r0, &t1r1, &dum0, &dum1);
    civ_mul(c2r0, c2r1, c2i0, c2i1, u2r0, u2r1, u2i0, u2i1, &t2r0, &t2r1, &dum0, &dum1);
    civ_mul(c3r0, c3r1, c3i0, c3i1, u3r0, u3r1, u3i0, u3i1, &t3r0, &t3r1, &dum0, &dum1);
    i128 fm_re_hi = t1r1 + t2r1 + t3r1;

    i128 d1r0, d1r1, d1i0, d1i1, d2r0, d2r1, d2i0, d2i1, d3r0, d3r1, d3i0, d3i1;
    civ_mul(c1r0, c1r1, c1i0, c1i1, u2r0, u2r1, u2i0, u2i1, &d1r0, &d1r1, &d1i0, &d1i1);
    civ_mul(c2r0, c2r1, c2i0, c2i1, u3r0, u3r1, u3i0, u3i1, &d2r0, &d2r1, &d2i0, &d2i1);
    civ_mul(c3r0, c3r1, c3i0, c3i1, u4r0, u4r1, u4i0, u4i1, &d3r0, &d3r1, &d3i0, &d3i1);
    i128 dfmr0 = -(d1r1 + 2*d2r1 + 3*d3r1), dfmr1 = -(d1r0 + 2*d2r0 + 3*d3r0);
    i128 dfmi0 = -(d1i1 + 2*d2i1 + 3*d3i1), dfmi1 = -(d1i0 + 2*d2i0 + 3*d3i0);

    i128 dtr0, dtr1;
    civ_mul(dfmr0, dfmr1, dfmi0, dfmi1, g->tang_r0, g->tang_r1, g->tang_i0, g->tang_i1, &dtr0, &dtr1, &dum0, &dum1);
    i128 abs_dt_hi = i128_max(-dtr0, dtr1);
    i128 abs_dfm_hi = civ_abs_hi(dfmr0, dfmr1, dfmi0, dfmi1);

    i128 rm_hi = div_hi_pos(FS, r_min_lo);
    i128 rm2 = mul_hi(rm_hi, rm_hi);
    i128 rm3 = mul_hi(rm2, rm_hi);
    i128 rm4 = mul_hi(rm3, rm_hi);
    i128 rm5 = mul_hi(rm4, rm_hi);
    i128 M2_hi = 2 * mul_hi(civ_abs_hi(c1r0, c1r1, c1i0, c1i1), rm3)
               + 6 * mul_hi(civ_abs_hi(c2r0, c2r1, c2i0, c2i1), rm4)
               + 12 * mul_hi(civ_abs_hi(c3r0, c3r1, c3i0, c3i1), rm5);

    i128 R_lo = to_lo(R_NUM, R_DEN);
    i128 delta2 = mul_hi(g->delta_hi, g->delta_hi);
    i128 sag = div_hi_pos(delta2, 2 * R_lo);
    i128 err_hi = mul_hi(abs_dt_hi, g->delta_hi) + mul_hi(abs_dfm_hi, sag) + ((mul_hi(delta2, M2_hi) + 1) >> 1);
    return nrm2_hi + lin_hi + fm_re_hi + err_hi;
}

// Exact rigorous check of Type 2/3 cut sum (1-vector Takagi + centered form + L2 beta_4-sa disk!)
static i128 verify_qcut_exact(const Cut *cuts, int ncuts, const BoxBounds *bb,
                              int allow_K, const ArcGeom *g, double err_by_axis[5]) {
    if (ncuts <= 0) return FS;
    i128 P0_hi = 0;
    i128 Ps_0 = 0, Ps_1 = 0, Ps2_0 = 0, Ps2_1 = 0;
    i128 Par_0 = 0, Par_1 = 0, Pai_0 = 0, Pai_1 = 0;
    i128 Psar_0 = 0, Psar_1 = 0, Psai_0 = 0, Psai_1 = 0;
    i128 Lb0[4] = {0,0,0,0}, Lb1[4] = {0,0,0,0};

    i128 U0r0[6]={0}, U0r1[6]={0}, U0i0[6]={0}, U0i1[6]={0};
    i128 U1r0[4]={0}, U1r1[4]={0}, U1i0[4]={0}, U1i1[4]={0};
    i128 U2_1r0=0, U2_1r1=0, U2_1i0=0, U2_1i1=0;
    int has_K = 0;

    i128 sm2_0, sm2_1;
    iv_sq(bb->s_mid0, bb->s_mid1, &sm2_0, &sm2_1);

    for (int ci = 0; ci < ncuts; ci++) {
        const Cut *ct = &cuts[ci];
        i128 lam = ct->lam;
        if (lam <= 0) return FS;

        if (ct->type == 0 || ct->type == 1) {
            if (ct->type == 0) {
                if (!allow_K) return FS;
                has_K = 1;
            }
            i128 q0r = ct->v[0], q0i = ct->v[1];
            i128 q1r = ct->v[2], q1i = ct->v[3];
            i128 q2r = ct->v[4], q2i = ct->v[5];

            i128 A0 = (q0r*q0r + q0i*q0i) + 3*(q1r*q1r + q1i*q1i) + 5*(q2r*q2r + q2i*q2i);
            P0_hi += (lam * A0) << SH_G;

            // q_j * q_k (complex product, NOT conjugate!)
            i128 r00 = q0r*q0r - q0i*q0i, i00 = 2*q0r*q0i;
            i128 r01 = q0r*q1r - q0i*q1i, i01 = q0r*q1i + q0i*q1r;
            i128 r02 = q0r*q2r - q0i*q2i, i02 = q0r*q2i + q0i*q2r;
            i128 r11 = q1r*q1r - q1i*q1i, i11 = 2*q1r*q1i;
            i128 r12 = q1r*q2r - q1i*q2i, i12 = q1r*q2i + q1i*q2r;
            i128 r22 = q2r*q2r - q2i*q2i, i22 = 2*q2r*q2i;

            i128 W11r = (lam * r00) << SH_G,      W11i = (lam * i00) << SH_G;
            i128 W13r = (6 * lam * r01) << SH_G,  W13i = (6 * lam * i01) << SH_G;
            i128 W15r = (10 * lam * r02) << SH_G, W15i = (10 * lam * i02) << SH_G;
            i128 W33r = (9 * lam * r11) << SH_G,  W33i = (9 * lam * i11) << SH_G;
            i128 W35r = (30 * lam * r12) << SH_G, W35i = (30 * lam * i12) << SH_G;
            i128 W55r = (25 * lam * r22) << SH_G, W55i = (25 * lam * i22) << SH_G;

            Lb0[0] += W35r >> 1; Lb1[0] += W35r >> 1;
            Lb0[1] += -(W35i >> 1); Lb1[1] += -(W35i >> 1);
            // Note: we use tilde_b4 = b4 - s*a!
            // In G, W55 * (b4/2 - s*a/2) = W55 * (tilde_b4 / 2)!
            // So Psar/Psai gets ZERO from G!! (Huge cancellation already built in!)
            Lb0[2] += W55r >> 1; Lb1[2] += W55r >> 1;
            Lb0[3] += -(W55i >> 1); Lb1[3] += -(W55i >> 1);

            i128 v;
            v = W13r >> 1; Ps_0 += v; Ps_1 += v;
            v = W35r >> 3; Ps2_0 += v; Ps2_1 += v;
            v = -((W15r + W33r) >> 1); Par_0 += v; Par_1 += v;
            v = (W15i + W33i) >> 1; Pai_0 += v; Pai_1 += v;

            if (ct->type == 0) {
                i128 a0, a1, b0, b1;
                iv_mul(bb->s_mid0, bb->s_mid1, W15r >> 2, W15r >> 2, &a0, &a1);
                iv_mul(sm2_0, sm2_1, W55r >> 3, W55r >> 3, &b0, &b1);
                U0r0[1] += -(W11r >> 1) + a0 - b1; U0r1[1] += -(W11r >> 1) + a1 - b0;
                iv_mul(bb->s_mid0, bb->s_mid1, W15i >> 2, W15i >> 2, &a0, &a1);
                iv_mul(sm2_0, sm2_1, W55i >> 3, W55i >> 3, &b0, &b1);
                U0i0[1] += -(W11i >> 1) + a0 - b1; U0i1[1] += -(W11i >> 1) + a1 - b0;

                iv_mul(bb->s_mid0, bb->s_mid1, W35r >> 4, W35r >> 4, &a0, &a1);
                U0r0[2] += -(W13r >> 3) + a0; U0r1[2] += -(W13r >> 3) + a1;
                iv_mul(bb->s_mid0, bb->s_mid1, W35i >> 4, W35i >> 4, &a0, &a1);
                U0i0[2] += -(W13i >> 3) + a0; U0i1[2] += -(W13i >> 3) + a1;

                i128 w33r0 = floor_div(-W33r, 24), w33r1 = -floor_div(W33r, 24);
                i128 w33i0 = floor_div(-W33i, 24), w33i1 = -floor_div(W33i, 24);
                iv_mul(bb->s_mid0, bb->s_mid1, W55r >> 4, W55r >> 4, &a0, &a1);
                U0r0[3] += -(W15r >> 4) + w33r0 + a0; U0r1[3] += -(W15r >> 4) + w33r1 + a1;
                iv_mul(bb->s_mid0, bb->s_mid1, W55i >> 4, W55i >> 4, &a0, &a1);
                U0i0[3] += -(W15i >> 4) + w33i0 + a0; U0i1[3] += -(W15i >> 4) + w33i1 + a1;

                i128 v4r = (-3 * W35r) >> 7, v4i = (-3 * W35i) >> 7;
                U0r0[4] += v4r; U0r1[4] += v4r;
                U0i0[4] += v4i; U0i1[4] += v4i;

                U0r0[5] += floor_div(-9 * W55r, 640); U0r1[5] += -floor_div(9 * W55r, 640);
                U0i0[5] += floor_div(-9 * W55i, 640); U0i1[5] += -floor_div(9 * W55i, 640);

                U1r0[1] += W15r >> 2; U1r1[1] += W15r >> 2;
                U1i0[1] += W15i >> 2; U1i1[1] += W15i >> 2;
                U1r0[2] += W35r >> 4; U1r1[2] += W35r >> 4;
                U1i0[2] += W35i >> 4; U1i1[2] += W35i >> 4;
                U1r0[3] += W55r >> 4; U1r1[3] += W55r >> 4;
                U1i0[3] += W55i >> 4; U1i1[3] += W55i >> 4;
                U2_1r0 += -(W55r >> 3); U2_1r1 += -(W55r >> 3);
                U2_1i0 += -(W55i >> 3); U2_1i1 += -(W55i >> 3);
            }
        } else if (ct->type == 2) {
            i128 q0r = ct->v[0], q0i = ct->v[1], q1r = ct->v[2], q1i = ct->v[3];
            i128 A0 = (q0r*q0r + q0i*q0i) + 2*(q1r*q1r + q1i*q1i);
            P0_hi += (lam * A0) << SH_G;

            i128 r00 = q0r*q0r - q0i*q0i;
            i128 r01 = q0r*q1r - q0i*q1i, i01 = q0r*q1i + q0i*q1r;
            i128 r11 = q1r*q1r - q1i*q1i, i11 = 2*q1r*q1i;

            i128 E00r = (lam * r00) << SH_G;
            i128 E01r = (-4 * lam * r01) << SH_G, E01i = (-4 * lam * i01) << SH_G;
            i128 E11r = (2 * lam * r11) << SH_G,  E11i = (2 * lam * i11) << SH_G;

            Ps_0 += E00r; Ps_1 += E00r;
            Par_0 += E01r; Par_1 += E01r;
            Pai_0 += -E01i; Pai_1 += -E01i;
            Ps2_0 += E11r; Ps2_1 += E11r;
            Lb0[0] += E11r << 1; Lb1[0] += E11r << 1;
            Lb0[1] += -(E11i << 1); Lb1[1] += -(E11i << 1);
        } else if (ct->type == 3) {
            int zr = ct->v[0], zi = ct->v[1], nr = ct->v[2], ni = ct->v[3], mu = ct->v[4];
            if (mu < 0 || (i64)nr*nr + (i64)ni*ni > (i64)mu*mu) return FS;
            i128 Cr_hi = c_up_hi_exact(zr, zi);
            i128 lam_mu = (lam * mu) << SH_P;
            P0_hi += mul_hi(lam_mu, Cr_hi) + ((-lam * nr) << SH_P);

            i128 z2r = (i128)zr*zr - (i128)zi*zi, z2i = 2*(i128)zr*zi;
            i128 z3r = z2r*zr - z2i*zi, z3i = z2r*zi + z2i*zr;
            i128 z4r = z3r*zr - z3i*zi, z4i = z3r*zi + z3i*zr;
            i128 z5r = z4r*zr - z4i*zi, z5i = z4r*zi + z4i*zr;

            i128 nbr = lam * nr, nbi = -lam * ni;
            i128 t2r = (nbr*z2r - nbi*z2i) << 6;
            i128 raw3r = nbr*z3r - nbi*z3i, raw3i = nbr*z3i + nbi*z3r;
            i128 t3r0 = raw3r >> 4, t3r1 = -((-raw3r) >> 4);
            i128 t3i0 = raw3i >> 4, t3i1 = -((-raw3i) >> 4);
            i128 raw4r = nbr*z4r - nbi*z4i, raw4i = nbr*z4i + nbi*z4r;
            i128 t4r0 = raw4r >> 14, t4r1 = -((-raw4r) >> 14);
            i128 t4i0 = raw4i >> 14, t4i1 = -((-raw4i) >> 14);
            i128 raw5r = nbr*z5r - nbi*z5i, raw5i = nbr*z5i + nbi*z5r;
            i128 t5r0 = raw5r >> 24, t5r1 = -((-raw5r) >> 24);
            i128 t5i0 = raw5i >> 24, t5i1 = -((-raw5i) >> 24);

            Ps_0 += 3*t2r; Ps_1 += 3*t2r;
            Par_0 += -4*t3r1; Par_1 += -4*t3r0;
            Pai_0 += 4*t3i0; Pai_1 += 4*t3i1;
            Ps2_0 += -5*t4r1; Ps2_1 += -5*t4r0;
            // In P: -Re(conj(nu)*(-6*(b4 + 2*s*a)*z^5)) = +6*Re(conj(nu)*(tilde_b4 + 3*s*a)*z^5)!
            Psar_0 += 18*t5r0; Psar_1 += 18*t5r1;
            Psai_0 += -18*t5i1; Psai_1 += -18*t5i0;

            Lb0[0] += 5*t4r0; Lb1[0] += 5*t4r1;
            Lb0[1] += -5*t4i1; Lb1[1] += -5*t4i0;
            Lb0[2] += 6*t5r0; Lb1[2] += 6*t5r1;
            Lb0[3] += -6*t5i1; Lb1[3] += -6*t5i0;
        }
    }

    i128 total_hi = P0_hi;
    // beta_3 box terms:
    i128 p1 = mul_hi(Lb0[0], bb->mb0) + mul_hi(bb->hb0, i128_abs(Lb0[0]));
    i128 p2 = mul_hi(Lb1[0], bb->mb0) + mul_hi(bb->hb0, i128_abs(Lb1[0]));
    total_hi += i128_max(p1, p2);
    p1 = mul_hi(Lb0[1], bb->mb1) + mul_hi(bb->hb1, i128_abs(Lb0[1]));
    p2 = mul_hi(Lb1[1], bb->mb1) + mul_hi(bb->hb1, i128_abs(Lb1[1]));
    total_hi += i128_max(p1, p2);

    // tilde_beta_4 = beta_4 - s*a lies in disk |tilde_beta_4| <= 2/5:
    // max Re(L4 * tilde_b4) = (2/5) * sqrt(Lb[2]^2 + Lb[3]^2)
    i128 l4_abs = civ_abs_hi(Lb0[2], Lb1[2], Lb0[3], Lb1[3]);
    i128 two_fifths_hi = to_hi(2, 5);
    total_hi += mul_hi(two_fifths_hi, l4_abs);

    // Centered-form bound on P(s, ar, ai):
    // P(sm, arm, aim) + |Gs| hs + |Gar| har + |Gai| hai + max(0, Ps2_1)*hs^2 + |Psar|*hs*har + |Psai|*hs*hai
    i128 t0, t1;
    i128 sm_arm0, sm_arm1, sm_aim0, sm_aim1;
    iv_mul(bb->s_mid0, bb->s_mid1, bb->ar_mid0, bb->ar_mid1, &sm_arm0, &sm_arm1);
    iv_mul(bb->s_mid0, bb->s_mid1, bb->ai_mid0, bb->ai_mid1, &sm_aim0, &sm_aim1);

    iv_mul(Ps_0, Ps_1, bb->s_mid0, bb->s_mid1, &t0, &t1); total_hi += t1;
    iv_mul(Ps2_0, Ps2_1, sm2_0, sm2_1, &t0, &t1); total_hi += t1;
    iv_mul(Par_0, Par_1, bb->ar_mid0, bb->ar_mid1, &t0, &t1); total_hi += t1;
    iv_mul(Pai_0, Pai_1, bb->ai_mid0, bb->ai_mid1, &t0, &t1); total_hi += t1;
    iv_mul(Psar_0, Psar_1, sm_arm0, sm_arm1, &t0, &t1); total_hi += t1;
    iv_mul(Psai_0, Psai_1, sm_aim0, sm_aim1, &t0, &t1); total_hi += t1;

    // Gradients at midpoint
    i128 g0, g1, gs0 = Ps_0, gs1 = Ps_1;
    iv_mul(2*Ps2_0, 2*Ps2_1, bb->s_mid0, bb->s_mid1, &g0, &g1); gs0 += g0; gs1 += g1;
    iv_mul(Psar_0, Psar_1, bb->ar_mid0, bb->ar_mid1, &g0, &g1); gs0 += g0; gs1 += g1;
    iv_mul(Psai_0, Psai_1, bb->ai_mid0, bb->ai_mid1, &g0, &g1); gs0 += g0; gs1 += g1;

    i128 gar0 = Par_0, gar1 = Par_1;
    iv_mul(Psar_0, Psar_1, bb->s_mid0, bb->s_mid1, &g0, &g1); gar0 += g0; gar1 += g1;

    i128 gai0 = Pai_0, gai1 = Pai_1;
    iv_mul(Psai_0, Psai_1, bb->s_mid0, bb->s_mid1, &g0, &g1); gai0 += g0; gai1 += g1;

    i128 abs_gs = i128_max(-gs0, gs1);
    i128 abs_gar = i128_max(-gar0, gar1);
    i128 abs_gai = i128_max(-gai0, gai1);
    i128 err_s_poly = mul_hi(abs_gs, bb->ds_half);
    if (Ps2_1 > 0) err_s_poly += mul_hi(Ps2_1, mul_hi(bb->ds_half, bb->ds_half));
    i128 err_ar = mul_hi(abs_gar, bb->dar_half) + mul_hi(i128_max(-Psar_0, Psar_1), mul_hi(bb->ds_half, bb->dar_half));
    i128 err_ai = mul_hi(abs_gai, bb->dai_half) + mul_hi(i128_max(-Psai_0, Psai_1), mul_hi(bb->ds_half, bb->dai_half));
    total_hi += err_s_poly + err_ar + err_ai;

    i128 err_s_K = 0;
    if (has_K) {
        if (g->r_wm_hi + g->delta_hi <= (FS >> 1)) return -FS;
        i128 r_min_lo = g->r_wm_lo - g->delta_hi;
        if (r_min_lo <= 0) return FS;

        i128 w20, w21, w2i0, w2i1;
        iv_sq(g->wm_r0, g->wm_r1, &w20, &w21);
        iv_sq(g->wm_i0, g->wm_i1, &w2i0, &w2i1);
        i128 den0 = w20 + w2i0, den1 = w21 + w2i1;
        i128 umr0, umr1, umi0, umi1;
        iv_div_pos(g->wm_r0, g->wm_r1, den0, den1, &umr0, &umr1);
        iv_div_pos(-g->wm_i1, -g->wm_i0, den0, den1, &umi0, &umi1);

        i128 upr0[7]={0}, upr1[7]={0}, upi0[7]={0}, upi1[7]={0};
        upr0[1] = umr0; upr1[1] = umr1; upi0[1] = umi0; upi1[1] = umi1;
        for (int k = 2; k <= 6; k++)
            civ_mul(upr0[k-1], upr1[k-1], upi0[k-1], upi1[k-1], umr0, umr1, umi0, umi1,
                    &upr0[k], &upr1[k], &upi0[k], &upi1[k]);

        i128 fm_re_hi = 0, dfmr0 = 0, dfmr1 = 0, dfmi0 = 0, dfmi1 = 0;
        i128 rm_hi = div_hi_pos(FS, r_min_lo);
        i128 rmp[8]; rmp[0] = FS;
        for (int k = 1; k <= 7; k++) rmp[k] = mul_hi(rmp[k-1], rm_hi);
        i128 M2_hi = 0;

        for (int k = 1; k <= 5; k++) {
            i128 tr0, tr1, dum0, dum1, dr0, dr1, di0, di1;
            civ_mul(U0r0[k], U0r1[k], U0i0[k], U0i1[k], upr0[k], upr1[k], upi0[k], upi1[k], &tr0, &tr1, &dum0, &dum1);
            fm_re_hi += tr1;
            civ_mul(U0r0[k], U0r1[k], U0i0[k], U0i1[k], upr0[k+1], upr1[k+1], upi0[k+1], upi1[k+1], &dr0, &dr1, &di0, &di1);
            dfmr0 -= k * dr1; dfmr1 -= k * dr0;
            dfmi0 -= k * di1; dfmi1 -= k * di0;
            M2_hi += (i128)(k * (k + 1)) * mul_hi(civ_abs_hi(U0r0[k], U0r1[k], U0i0[k], U0i1[k]), rmp[k+2]);
        }

        i128 dtr0, dtr1, dum0, dum1;
        civ_mul(dfmr0, dfmr1, dfmi0, dfmi1, g->tang_r0, g->tang_r1, g->tang_i0, g->tang_i1, &dtr0, &dtr1, &dum0, &dum1);
        i128 abs_dt = i128_max(-dtr0, dtr1);
        i128 abs_dfm = civ_abs_hi(dfmr0, dfmr1, dfmi0, dfmi1);
        i128 R_lo = to_lo(R_NUM, R_DEN);
        i128 delta2 = mul_hi(g->delta_hi, g->delta_hi);
        i128 sag = div_hi_pos(delta2, 2 * R_lo);
        i128 err_w = mul_hi(abs_dt, g->delta_hi) + mul_hi(abs_dfm, sag) + ((mul_hi(delta2, M2_hi) + 1) >> 1);

        i128 s_sum = 0;
        for (int k = 1; k <= 3; k++)
            s_sum += mul_hi(civ_abs_hi(U1r0[k], U1r1[k], U1i0[k], U1i1[k]), rmp[k]);
        err_s_K = mul_hi(bb->ds_half, s_sum) + mul_hi(bb->ds2_max, mul_hi(civ_abs_hi(U2_1r0, U2_1r1, U2_1i0, U2_1i1), rmp[1]));

        total_hi += fm_re_hi + err_w + err_s_K;
    }

    if (err_by_axis) {
        double ea = (double)(err_ar + err_ai) / (double)FS;
        double bm = 2.0/3.0 - 0.5*bb->sm*bb->sm;
        double hx1 = 0.5 * (double)(1) / (double)(1); // computed below from actual box widths
        (void)hx1;
        double ws = bb->sm * bb->x1m * bb->hs;
        double wx = bm * bb->har; // placeholder, overridden properly below
        (void)ws; (void)wx;
        err_by_axis[0] = (double)(err_s_poly + err_s_K) / (double)FS;
        err_by_axis[1] = ea;
        err_by_axis[2] = ea;
        err_by_axis[3] = (double)mul_hi(bb->hb0, i128_max(-Lb0[0], Lb1[0])) / (double)FS;
        err_by_axis[4] = (double)mul_hi(bb->hb1, i128_max(-Lb0[1], Lb1[1])) / (double)FS;
    }
    return total_hi;
}

// ---------- Fast floating-point linear algebra & dual witness search ----------

// Exact 3x3 Hermitian Jacobi eigensolver -> top singular value & exact Takagi vector q
// with ||q||=1 and Re(q^T G q) = -sigma (zero power-iteration drift even when degenerate!)
static double svd3_sym(const cpx G[3][3], cpx q_out[3]) {
    cpx H[3][3];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            cpx s = 0;
            for (int k = 0; k < 3; k++) s += conj(G[k][i]) * G[k][j];
            H[i][j] = s;
        }
    cpx V[3][3] = {{1,0,0},{0,1,0},{0,0,1}};
    for (int sweep = 0; sweep < 8; sweep++) {
        for (int p = 0; p < 2; p++) {
            for (int q = p + 1; q < 3; q++) {
                cpx hpq = H[p][q];
                double apq = cabs(hpq);
                if (apq < 1e-15) continue;
                double hpp = creal(H[p][p]), hqq = creal(H[q][q]);
                cpx phase = hpq / apq; // H[p][q] = apq * phase
                double tau = (hqq - hpp) / (2.0 * apq);
                double t = (tau >= 0.0) ? (1.0 / (tau + sqrt(1.0 + tau*tau)))
                                        : (-1.0 / (-tau + sqrt(1.0 + tau*tau)));
                double c = 1.0 / sqrt(1.0 + t*t);
                double s = t * c;
                cpx sp = s * phase;
                cpx spc = conj(sp);
                // Update H <- U^* H U where U has [[c, sp], [-spc, c]] in (p,q)
                // Wait: U^* = [[c, -sp], [spc, c]]
                // First right-multiply H <- H U
                for (int i = 0; i < 3; i++) {
                    cpx a = H[i][p], b = H[i][q];
                    H[i][p] = c * a - spc * b;
                    H[i][q] = sp * a + c * b;
                }
                // Then left-multiply H <- U^* H
                for (int j = 0; j < 3; j++) {
                    cpx a = H[p][j], b = H[q][j];
                    H[p][j] = c * a - sp * b;
                    H[q][j] = spc * a + c * b;
                }
                // Accumulate V <- V U
                for (int i = 0; i < 3; i++) {
                    cpx a = V[i][p], b = V[i][q];
                    V[i][p] = c * a - spc * b;
                    V[i][q] = sp * a + c * b;
                }
            }
        }
    }
    int best = 0;
    if (creal(H[1][1]) > creal(H[best][best])) best = 1;
    if (creal(H[2][2]) > creal(H[best][best])) best = 2;
    cpx v[3] = {V[0][best], V[1][best], V[2][best]};
    cpx gv[3] = {0, 0, 0};
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            gv[i] += G[i][j] * v[j];
    double sigma = sqrt(creal(conj(gv[0])*gv[0] + conj(gv[1])*gv[1] + conj(gv[2])*gv[2]));
    if (sigma < 1e-15) { q_out[0]=1; q_out[1]=0; q_out[2]=0; return 0.0; }
    cpx w[3] = {gv[0]/sigma, gv[1]/sigma, gv[2]/sigma};
    cpx ip = conj(v[0])*conj(w[0]) + conj(v[1])*conj(w[1]) + conj(v[2])*conj(w[2]);
    double phi = (cabs(ip) > 1e-14) ? -carg(ip) : 0.0;
    cpx ephi = cexp(I * phi);
    cpx z[3] = {v[0] + ephi*conj(w[0]), v[1] + ephi*conj(w[1]), v[2] + ephi*conj(w[2])};
    double zn = sqrt(creal(conj(z[0])*z[0] + conj(z[1])*z[1] + conj(z[2])*z[2]));
    cpx rot = cexp(-0.5 * I * phi) / zn;
    // Multiply by I so Re(q^T G q) = -sigma!
    for (int i = 0; i < 3; i++) q_out[i] = I * z[i] * rot;
    return sigma;
}

static double svd2_sym_vec(cpx a00, cpx a01, cpx a11, cpx q_out[2]) {
    double h00 = creal(conj(a00)*a00 + conj(a01)*a01);
    double h11 = creal(conj(a01)*a01 + conj(a11)*a11);
    cpx h01 = conj(a00)*a01 + conj(a01)*a11;
    double tr = h00 + h11, diff = h00 - h11;
    double disc = sqrt(diff*diff + 4.0*creal(conj(h01)*h01));
    double lam = 0.5 * (tr + disc);
    double sigma = sqrt(lam > 0 ? lam : 0);
    if (sigma < 1e-15) { q_out[0]=1; q_out[1]=0; return 0.0; }
    cpx v[2];
    if (cabs(h01) > 1e-14) {
        v[0] = h01; v[1] = lam - h00;
    } else if (h00 >= h11) {
        v[0] = 1; v[1] = 0;
    } else {
        v[0] = 0; v[1] = 1;
    }
    double vn = sqrt(creal(conj(v[0])*v[0] + conj(v[1])*v[1]));
    v[0] /= vn; v[1] /= vn;
    cpx w[2] = {(a00*v[0] + a01*v[1])/sigma, (a01*v[0] + a11*v[1])/sigma};
    cpx ip = conj(v[0])*conj(w[0]) + conj(v[1])*conj(w[1]);
    double phi = (cabs(ip) > 1e-14) ? -carg(ip) : 0.0;
    cpx ephi = cexp(I * phi);
    cpx z[2] = {v[0] + ephi*conj(w[0]), v[1] + ephi*conj(w[1])};
    double zn = sqrt(creal(conj(z[0])*z[0] + conj(z[1])*z[1]));
    cpx rot = I * cexp(-0.5 * I * phi) / zn;
    q_out[0] = z[0] * rot; q_out[1] = z[1] * rot;
    return sigma;
}

static double norm_M2_vec(double s, cpx a, cpx w, cpx q_out[2]) {
    cpx u = 1.0 / w, u2 = u*u, u3 = u2*u;
    return svd2_sym_vec(-0.5*u, sqrt(3.0)*(0.5*s - 0.125*u2), -1.5*a - 0.125*u3, q_out);
}

static void build_G3(double s, cpx a, cpx b3, cpx b4, cpx u, cpx G[3][3]) {
    cpx u2 = u*u, u3 = u2*u, u4 = u3*u, u5 = u4*u;
    double s3 = sqrt(3.0), s5 = sqrt(5.0), s15 = sqrt(15.0);
    G[0][0] = -0.5 * u;
    G[0][1] = G[1][0] = s3 * (0.5*s - 0.125*u2);
    G[0][2] = G[2][0] = s5 * (-0.5*a + 0.25*s*u - 0.0625*u3);
    G[1][1] = -1.5*a - 0.125*u3;
    G[1][2] = G[2][1] = s15 * (0.5*b3 + 0.125*s*s + 0.0625*s*u2 - (3.0/128.0)*u4);
    G[2][2] = 5.0 * (0.5*b4 - 0.5*s*a - 0.125*s*s*u + 0.0625*s*u3 - (9.0/640.0)*u5);
}

static double c_up_d(double r) {
    double r2 = r*r, r6 = r2*r2*r2, r7 = r6*r;
    return 1.0/(1.0 - r2) + (256.0/27.0)*r6 + 0.5*2.718281829*r7*(9.0 - 8.0*r)/((1.0 - r)*(1.0 - r));
}

// Precomputed quantized zeta grid for P cuts
static int ZETA_N = 0;
static int ZETA_R[64], ZETA_I[64];
static cpx ZETA_C[64];
static double ZETA_CUP[64];

static void init_zetas(void) {
    double rs[4] = {0.36, 0.46, 0.55, 0.62};
    ZETA_N = 0;
    for (int ir = 0; ir < 4; ir++) {
        for (int ia = 0; ia < 16; ia++) {
            double ang = 2.0 * M_PI * ia / 16.0;
            int zr = (int)llround(rs[ir] * cos(ang) * Z_SCALE);
            int zi = (int)llround(rs[ir] * sin(ang) * Z_SCALE);
            ZETA_R[ZETA_N] = zr;
            ZETA_I[ZETA_N] = zi;
            ZETA_C[ZETA_N] = ((double)zr + I * (double)zi) / Z_SCALE;
            ZETA_CUP[ZETA_N] = c_up_d(cabs(ZETA_C[ZETA_N]));
            ZETA_N++;
        }
    }
}

static Cut make_G_cut(int type, cpx q[3]) {
    Cut ct;
    ct.type = type; ct.lam = L_SCALE;
    double inv[3] = {1.0, 1.0/sqrt(3.0), 1.0/sqrt(5.0)};
    for (int k = 0; k < 3; k++) {
        ct.v[2*k]   = (int)llround(creal(q[k]) * inv[k] * W_SCALE);
        ct.v[2*k+1] = (int)llround(cimag(q[k]) * inv[k] * W_SCALE);
    }
    return ct;
}

static Cut make_E_cut(cpx q[2]) {
    Cut ct;
    ct.type = 2; ct.lam = L_SCALE;
    double inv[2] = {1.0, 1.0/sqrt(2.0)};
    for (int k = 0; k < 2; k++) {
        ct.v[2*k]   = (int)llround(creal(q[k]) * inv[k] * W_SCALE);
        ct.v[2*k+1] = (int)llround(cimag(q[k]) * inv[k] * W_SCALE);
    }
    ct.v[4] = ct.v[5] = 0;
    return ct;
}

static Cut make_P_cut(int zidx, cpx nu) {
    Cut ct;
    ct.type = 3; ct.lam = L_SCALE;
    ct.v[0] = ZETA_R[zidx];
    ct.v[1] = ZETA_I[zidx];
    // quantize nu with |nu| <= 1, mu = ceil(|nu_q|)
    int nr = (int)llround(creal(nu) * (W_SCALE - 2));
    int ni = (int)llround(cimag(nu) * (W_SCALE - 2));
    i64 r2 = (i64)nr*nr + (i64)ni*ni;
    int mu = (int)ceil(sqrt((double)r2));
    while ((i64)mu * mu < r2) mu++;
    ct.v[2] = nr; ct.v[3] = ni; ct.v[4] = mu; ct.v[5] = 0;
    return ct;
}

// Evaluate a single cut's value at (s, a, b3, tilde_b4=0, w) and its linear gradient w.r.t. tilde_b4 = b4 - s*a
typedef struct {
    Cut cut;
    double val0;   // value at tilde_b4 = 0
    double gx, gy; // coeff of Re(tilde_b4), Im(tilde_b4)
    double bx, by; // coeff of Re(b3), Im(b3)
} CandCut;

// Run 2D ellipsoid in tilde_b4 to collect separating cuts, then exact 1/2/3-cut Caratheodory solve
// minimizing val0 + 0.4 * |g_b4| + hb3r * |L_b3r| + hb3i * |L_b3i|.
static int find_dual_cuts(double s, cpx a, cpx b3, int use_w, cpx w,
                          double hb3r, double hb3i, Cut out_cuts[8], double *out_val) {
    // 1. Fast check: E alone (only short-circuit for Type 2, or if margin is huge > 12%)
    cpx qe[2];
    double se = svd2_sym_vec(s, -sqrt(2.0)*a, 2.0*b3 + s*s, qe);
    if (se > (use_w ? 1.12 : 1.001)) {
        cpx q1sq = 2.0 * qe[1] * qe[1];
        double e_pen = hb3r * fabs(creal(q1sq)) + hb3i * fabs(cimag(q1sq));
        if (1.0 - se + e_pen < -0.0005) {
            out_cuts[0] = make_E_cut(qe);
            if (out_val) *out_val = 1.0 - se + e_pen;
            return 1;
        }
    }
    // 2. Fast check: M_2 alone (embed into G_{1/w} with q2 = 0!) ONLY when margin is huge (> 12%)
    if (use_w) {
        cpx qm[2];
        double sm2 = norm_M2_vec(s, a, w, qm);
        if (sm2 > 1.12) {
            cpx q3[3] = {qm[0], qm[1], 0.0};
            out_cuts[0] = make_G_cut(0, q3);
            if (out_val) *out_val = 1.0 - sm2;
            return 1;
        }
    }

    CandCut pool[32];
    int npool = 0;
    cpx u = use_w ? (1.0 / w) : 0.0;

    // Seed pool with E cut (zero b4-grad, helps cancel b3!) and M_2 cut if helpful
    if (se > 0.75) {
        CandCut cc;
        cc.cut = make_E_cut(qe);
        cc.val0 = 1.0 - se;
        cc.gx = 0.0; cc.gy = 0.0;
        cpx q1sq = 2.0 * qe[1] * qe[1];
        cc.bx = creal(q1sq); cc.by = -cimag(q1sq);
        pool[npool++] = cc;
    }
    if (use_w) {
        cpx qm[2];
        double sm2 = norm_M2_vec(s, a, w, qm);
        if (sm2 > 0.90) {
            cpx q3[3] = {qm[0], qm[1], 0.0};
            CandCut cc;
            cc.cut = make_G_cut(0, q3);
            cc.val0 = 1.0 - sm2;
            cc.gx = 0.0; cc.gy = 0.0;
            cc.bx = 0.0; cc.by = 0.0;
            pool[npool++] = cc;
        }
    }

    // Ellipsoid in tilde_b4 = (x0, x1) starting at 0, radius 0.42
    double x0 = 0.0, x1 = 0.0;
    double P00 = 0.18, P01 = 0.0, P11 = 0.18;
    double best_f = 1e9;

    for (int it = 0; it < 30; it++) {
        cpx tb4 = x0 + I * x1;
        cpx b4 = tb4 + s * a;
        double fmax = -1e9;
        int best_kind = -1; // 0=Gw, 1=G0, 3=P
        int best_zi = 0;
        cpx best_q[3] = {0,0,0};
        cpx best_nu = 1.0;
        double gx = 0, gy = 0; // subgradient of fmax w.r.t. (x0, x1) (fmax = -cut_val)

        // G_0
        cpx G0[3][3], q0[3];
        build_G3(s, a, b3, b4, 0.0, G0);
        double v0 = svd3_sym(G0, q0) - 1.0;
        if (v0 > fmax) {
            fmax = v0; best_kind = 1;
            for (int k=0;k<3;k++) best_q[k] = q0[k];
            // cut_val = 1 + Re(q^T G q) = -v0. d(cut_val)/d(tb4) = Re(2.5 q[2]^2 * dtb4)
            // So fmax = -cut_val has grad = -2.5 * (Re(q2^2), -Im(q2^2))
            cpx q2sq = 2.5 * q0[2] * q0[2];
            gx = -creal(q2sq); gy = cimag(q2sq);
        }

        // G_{1/w}
        if (use_w) {
            cpx Gw[3][3], qw[3];
            build_G3(s, a, b3, b4, u, Gw);
            double vw = svd3_sym(Gw, qw) - 1.0;
            if (vw > fmax) {
                fmax = vw; best_kind = 0;
                for (int k=0;k<3;k++) best_q[k] = qw[k];
                cpx q2sq = 2.5 * qw[2] * qw[2];
                gx = -creal(q2sq); gy = cimag(q2sq);
            }
        }

        // Bloch P (check when G0/Gw didn't already give > 1.5% violation)
        if (fmax < 0.015) {
            for (int j = 0; j < ZETA_N; j++) {
                cpx z = ZETA_C[j], z2 = z*z, z3 = z2*z, z4 = z3*z, z5 = z4*z;
                cpx val = 1.0 - 3.0*s*z2 + 4.0*a*z3 + 5.0*(s*s - b3)*z4 - 6.0*(b4 + 2.0*s*a)*z5;
                double av = cabs(val);
                double vp = av - ZETA_CUP[j];
                if (vp > fmax) {
                    fmax = vp; best_kind = 3; best_zi = j;
                    best_nu = (av > 1e-14) ? (val / av) : 1.0;
                    cpx c4 = 6.0 * conj(best_nu) * z5;
                    gx = -creal(c4); gy = cimag(c4);
                }
            }
        }

        if (fmax < best_f) best_f = fmax;
        if (best_f < -5e-4) {
            if (out_val) *out_val = -best_f;
            return 0; // feasible -> cannot exclude!
        }

        // Record cut into pool if fmax > 0
        if (fmax > 0.0 && npool < 30) {
            CandCut cc;
            if (best_kind == 0 || best_kind == 1) {
                cc.cut = make_G_cut(best_kind, best_q);
                cpx b3c = sqrt(15.0) * best_q[1] * best_q[2];
                cc.bx = creal(b3c); cc.by = -cimag(b3c);
            } else {
                cc.cut = make_P_cut(best_zi, best_nu);
                cpx z = ZETA_C[best_zi], z2 = z*z, z4 = z2*z2;
                cpx b3c = 5.0 * conj(best_nu) * z4;
                cc.bx = creal(b3c); cc.by = -cimag(b3c);
            }
            // cut_val(tb4) = -fmax = val0 + (-gx)*x0 + (-gy)*x1
            cc.gx = -gx; cc.gy = -gy;
            cc.val0 = -fmax - (cc.gx * x0 + cc.gy * x1);
            pool[npool++] = cc;
        }

        double Pg0 = P00*gx + P01*gy;
        double Pg1 = P01*gx + P11*gy;
        double gPg = gx*Pg0 + gy*Pg1;
        if (gPg < 1e-18) break;
        double sq = sqrt(gPg);
        x0 -= (1.0/3.0) * Pg0 / sq;
        x1 -= (1.0/3.0) * Pg1 / sq;
        double c1 = 4.0/3.0, c2 = 2.0/(3.0*gPg);
        P00 = c1 * (P00 - c2 * Pg0 * Pg0);
        P01 = c1 * (P01 - c2 * Pg0 * Pg1);
        P11 = c1 * (P11 - c2 * Pg1 * Pg1);
    }

    if (npool == 0) { if (out_val) *out_val = 1.0; return 0; }

    // Exact 1/2/3-cut Caratheodory solver in 2D (zero truncation loss, <= 3 cuts!)
    double best_obj = 1e9;
    int best_nc = 0;
    int best_idx[3] = {0, 0, 0};
    double best_w[3] = {1.0, 0.0, 0.0};

    // 1-cut
    for (int i = 0; i < npool; i++) {
        double obj = pool[i].val0 + 0.4 * hypot(pool[i].gx, pool[i].gy)
                   + hb3r * fabs(pool[i].bx) + hb3i * fabs(pool[i].by);
        if (obj < best_obj) {
            best_obj = obj; best_nc = 1; best_idx[0] = i; best_w[0] = 1.0;
        }
    }

    // 2-cut: minimize (1-t)v_i + t v_j + 0.4 * |(1-t)g_i + t g_j| + hb3r*|...| + hb3i*|...|
    for (int i = 0; i < npool; i++) {
        for (int j = i + 1; j < npool; j++) {
            double dv = pool[j].val0 - pool[i].val0;
            double dx = pool[j].gx - pool[i].gx;
            double dy = pool[j].gy - pool[i].gy;
            double d2 = dx*dx + dy*dy;
            double t_star = 0.5;
            if (d2 > 1e-14) {
                double t0 = -(pool[i].gx * dx + pool[i].gy * dy) / d2;
                double px = pool[i].gx + t0 * dx, py = pool[i].gy + t0 * dy;
                double h = hypot(px, py);
                double d = sqrt(d2);
                if (fabs(dv) < 0.4 * d - 1e-12) {
                    double sgn = (dv > 0) ? -1.0 : 1.0;
                    double num = fabs(dv) * h;
                    double den = d * sqrt(0.16 * d2 - dv * dv);
                    t_star = t0 + sgn * (num / den);
                } else {
                    t_star = (dv > 0) ? 0.0 : 1.0;
                }
                if (t_star < 0.0) t_star = 0.0;
                if (t_star > 1.0) t_star = 1.0;
            }
            double bx = (1.0 - t_star) * pool[i].bx + t_star * pool[j].bx;
            double by = (1.0 - t_star) * pool[i].by + t_star * pool[j].by;
            double obj = pool[i].val0 + t_star * dv
                       + 0.4 * hypot(pool[i].gx + t_star * dx, pool[i].gy + t_star * dy)
                       + hb3r * fabs(bx) + hb3i * fabs(by);
            if (obj < best_obj) {
                best_obj = obj; best_nc = 2;
                best_idx[0] = i; best_idx[1] = j;
                best_w[0] = 1.0 - t_star; best_w[1] = t_star;
            }
        }
    }

    // 3-cut: exact barycentric zero-gradient solve w0 g_i + w1 g_j + w2 g_k = 0
    for (int i = 0; i < npool; i++) {
        double gix = pool[i].gx, giy = pool[i].gy;
        for (int j = i + 1; j < npool; j++) {
            double gjx = pool[j].gx, gjy = pool[j].gy;
            double c_ij = gix * gjy - giy * gjx;
            for (int k = j + 1; k < npool; k++) {
                double gkx = pool[k].gx, gky = pool[k].gy;
                double a0 = gjx * gky - gjy * gkx;
                double a1 = gkx * giy - gky * gix;
                double a2 = c_ij;
                double det = a0 + a1 + a2;
                if (fabs(det) < 1e-12) continue;
                double w0 = a0 / det, w1 = a1 / det, w2 = a2 / det;
                if (w0 > 1e-4 && w1 > 1e-4 && w2 > 1e-4) {
                    double bx = w0 * pool[i].bx + w1 * pool[j].bx + w2 * pool[k].bx;
                    double by = w0 * pool[i].by + w1 * pool[j].by + w2 * pool[k].by;
                    double obj = w0 * pool[i].val0 + w1 * pool[j].val0 + w2 * pool[k].val0
                               + hb3r * fabs(bx) + hb3i * fabs(by);
                    if (obj < best_obj) {
                        best_obj = obj; best_nc = 3;
                        best_idx[0] = i; best_idx[1] = j; best_idx[2] = k;
                        best_w[0] = w0; best_w[1] = w1; best_w[2] = w2;
                    }
                }
            }
        }
    }

    if (out_val) *out_val = best_obj;
    if (best_obj >= 0.0 || best_nc == 0) return 0;

    int nc = 0;
    for (int k = 0; k < best_nc; k++) {
        int lam = (int)llround(best_w[k] * L_SCALE);
        if (lam < 1) continue;
        out_cuts[nc] = pool[best_idx[k]].cut;
        out_cuts[nc].lam = lam;
        nc++;
    }
    return nc;
}

// ---------- Tree Node representation ----------

typedef struct Node {
    int tag; // 0=split, 1=T1, 2=T2, 3=T3
    int axis;
    struct Node *left, *right;
    int cr, ci;
    int n_items;
    ArcT1 *arcs1;
    ArcT3 *arcs3;
    Cut *cuts2;
} Node;

static Node *new_node(int tag) {
    Node *n = (Node *)calloc(1, sizeof(Node));
    n->tag = tag;
    return n;
}

// Try certifying Type 1 on box with disk center (cr, ci)
static int try_type1_center(const BoxBounds *bb, int cr, int ci, ArcT1 *buf, int max_arcs) {
    int n = 0;
    // Stack per quarter
    typedef struct { int q, k0, k1, den; } QArc;
    QArc stk[256];
    int sp = 0;
    for (int q = 3; q >= 0; q--) {
        // Start with 4 arcs per quarter
        for (int k = 3; k >= 0; k--) {
            stk[sp++] = (QArc){q, k, k + 1, 4};
        }
    }
    while (sp > 0) {
        QArc a = stk[--sp];
        ArcGeom g;
        compute_arc_geom(cr, ci, a.q, a.k0, a.k1, a.den, &g);
        if (g.r_wm_hi + g.delta_hi <= (FS >> 1)) {
            if (n >= max_arcs) return -1;
            buf[n++] = (ArcT1){a.q, a.k0, a.k1, a.den, 0, 0, 0, 0};
            continue;
        }
        cpx qm[2];
        double sig = norm_M2_vec(bb->sm, bb->arm + I * bb->aim, g.wm_d, qm);
        if (sig <= 1.0002) return -1; // midpoint itself not excluded -> fail fast!
        // z1 = qm[0]/sqrt(3), z2 = qm[1]
        int z1r = (int)llround(creal(qm[0]) / sqrt(3.0) * W_SCALE);
        int z1i = (int)llround(cimag(qm[0]) / sqrt(3.0) * W_SCALE);
        int z2r = (int)llround(creal(qm[1]) * W_SCALE);
        int z2i = (int)llround(cimag(qm[1]) * W_SCALE);
        i128 res = verify_t1_arc_exact(bb, &g, z1r, z1i, z2r, z2i);
        if (res < 0) {
            if (n >= max_arcs) return -1;
            buf[n++] = (ArcT1){a.q, a.k0, a.k1, a.den, z1r, z1i, z2r, z2i};
        } else {
            if (a.den >= 128 || sp + 2 >= 256) return -1;
            int m = a.k0 + a.k1;
            stk[sp++] = (QArc){a.q, m, a.k1 * 2, a.den * 2};
            stk[sp++] = (QArc){a.q, a.k0 * 2, m, a.den * 2};
        }
    }
    return n;
}

static double fast_t1_margin(double s, cpx a, cpx c, double cutoff) {
    double worst = 1e9;
    for (int k = 0; k < 48; k++) {
        cpx w = c + R_VAL * cexp(I * (2.0 * M_PI * k / 48));
        if (cabs(w) <= 0.5) continue;
        cpx qm[2];
        double v = norm_M2_vec(s, a, w, qm) - 1.0;
        if (v < worst) worst = v;
        if (worst <= cutoff) return worst;
    }
    return worst;
}

static Node *try_type1(const BoxBounds *bb, int *t1_mid_ok) {
    *t1_mid_ok = 0;
    cpx am = bb->arm + I * bb->aim;
    cpx cands[48];
    int nc = 0;
    cands[nc++] = 0.0;
    cands[nc++] = -0.05 * am;
    cands[nc++] = -0.15 * am;
    double radii[4] = {0.015, 0.04, 0.10, 0.18};
    for (int ir = 0; ir < 4; ir++) {
        int na = (ir < 2) ? 8 : 12;
        for (int ia = 0; ia < na; ia++)
            cands[nc++] = radii[ir] * cexp(I * (2.0 * M_PI * ia / na));
    }
    int best_ic = 0;
    double best_m = -1e9;
    for (int ic = 0; ic < nc; ic++) {
        double m = fast_t1_margin(bb->sm, am, cands[ic], best_m);
        if (m > best_m) {
            best_m = m; best_ic = ic;
            if (m > 0.03) break;
        }
    }
    if (best_m < -0.15) return NULL;

    // 5-step local refinement around best center
    cpx bc = cands[best_ic];
    double step = 0.025;
    for (int it = 0; it < 5; it++) {
        int improved = 1;
        while (improved) {
            improved = 0;
            cpx dirs[4] = {step, -step, I*step, -I*step};
            for (int d = 0; d < 4; d++) {
                double m = fast_t1_margin(bb->sm, am, bc + dirs[d], best_m + 1e-5);
                if (m > best_m + 1e-5) { best_m = m; bc += dirs[d]; improved = 1; }
            }
        }
        step *= 0.5;
    }
    if (best_m <= 0.0002) return NULL;
    // Verify on 96 points before declaring t1_mid_ok so we never trap in a false-positive T1 loop
    double m96 = 1e9;
    for (int k = 0; k < 96; k++) {
        cpx w = bc + R_VAL * cexp(I * (2.0 * M_PI * k / 96));
        if (cabs(w) <= 0.5) continue;
        cpx qm[2];
        double v = norm_M2_vec(bb->sm, am, w, qm) - 1.0;
        if (v < m96) m96 = v;
    }
    if (m96 <= 0.0002) return NULL;
    if (m96 > 0.004) *t1_mid_ok = 1;

    int cr = (int)llround(creal(bc) * C_SCALE);
    int ci = (int)llround(cimag(bc) * C_SCALE);
    ArcT1 buf[256];
    int na = try_type1_center(bb, cr, ci, buf, 256);
    if (na > 0) {
        Node *nd = new_node(1);
        nd->cr = cr; nd->ci = ci; nd->n_items = na;
        nd->arcs1 = (ArcT1 *)malloc(na * sizeof(ArcT1));
        memcpy(nd->arcs1, buf, na * sizeof(ArcT1));
        return nd;
    }
    return NULL;
}

// Try certifying Type 2 exclusion on box
static Node *try_type2(const BoxBounds *bb, double err_axis[5]) {
    Cut cuts[8];
    double val = 0;
    int nc = find_dual_cuts(bb->sm, bb->arm + I * bb->aim, bb->b3rm + I * bb->b3im,
                            0, 0.0, bb->hb3r, bb->hb3i, cuts, &val);
    if (nc <= 0) return NULL;
    i128 res = verify_qcut_exact(cuts, nc, bb, 0, NULL, err_axis);
    if (res < 0) {
        Node *nd = new_node(2);
        nd->n_items = nc;
        nd->cuts2 = (Cut *)malloc(nc * sizeof(Cut));
        memcpy(nd->cuts2, cuts, nc * sizeof(Cut));
        return nd;
    }
    return NULL;
}

// Evaluate approximate circle margin at midpoint for center c (M points) with branch-and-bound cutoff
static double fast_circle_margin_M(double s, cpx a, cpx b3, cpx c, double cutoff, int M) {
    double worst = 1e9;
    for (int k = 0; k < M; k++) {
        cpx w = c + R_VAL * cexp(I * (2.0 * M_PI * k / M));
        if (cabs(w) <= 0.5) continue;
        cpx qm[2];
        double sm2 = norm_M2_vec(s, a, w, qm);
        if (sm2 > 1.12) {
            double v = sm2 - 1.0;
            if (v < worst) worst = v;
            if (worst <= cutoff) return worst;
            continue;
        }
        Cut dummy[8];
        double val = 0.1;
        int nc = find_dual_cuts(s, a, b3, 1, w, 0.0, 0.0, dummy, &val);
        double marg = -val;
        (void)nc;
        if (marg < worst) worst = marg;
        if (worst <= cutoff) return worst;
    }
    return worst;
}

static double fast_circle_margin(double s, cpx a, cpx b3, cpx c, double cutoff) {
    return fast_circle_margin_M(s, a, b3, c, cutoff, 48);
}

static int try_type3_center(const BoxBounds *bb, int cr, int ci, ArcT3 *buf, int max_arcs, double err_axis[5]) {
    int n = 0;
    typedef struct { int q, k0, k1, den; } QArc;
    QArc stk[256];
    int sp = 0;
    for (int q = 3; q >= 0; q--)
        for (int k = 3; k >= 0; k--)
            stk[sp++] = (QArc){q, k, k + 1, 4};

    cpx am = bb->arm + I * bb->aim;
    cpx b3m = bb->b3rm + I * bb->b3im;

    while (sp > 0) {
        QArc a = stk[--sp];
        ArcGeom g;
        compute_arc_geom(cr, ci, a.q, a.k0, a.k1, a.den, &g);
        if (g.r_wm_hi + g.delta_hi <= (FS >> 1)) {
            if (n >= max_arcs) return -1;
            buf[n].q = a.q; buf[n].k0 = a.k0; buf[n].k1 = a.k1; buf[n].den = a.den;
            buf[n].ncuts = 0;
            n++;
            continue;
        }
        // Try fast 1-cut M2 first; only keep if it passes exact check!
        Cut cuts[8];
        int nc = 0;
        double ea[5] = {0};
        i128 res = FS;
        {
            cpx qm[2];
            double sm2 = norm_M2_vec(bb->sm, am, g.wm_d, qm);
            if (sm2 > 1.002) {
                cpx q3[3] = {qm[0], qm[1], 0.0};
                cuts[0] = make_G_cut(0, q3);
                i128 r1 = verify_qcut_exact(cuts, 1, bb, 1, &g, ea);
                if (r1 < 0) { nc = 1; res = r1; }
            }
        }
        if (nc == 0) {
            double val = 0;
            nc = find_dual_cuts(bb->sm, am, b3m, 1, g.wm_d, bb->hb3r, bb->hb3i, cuts, &val);
            if (nc <= 0) {
                if (err_axis) {
                    err_axis[0] = bb->hs * 2.0;
                    err_axis[1] = bb->har + bb->hai;
                    err_axis[3] = bb->hb3r * 2.0;
                    err_axis[4] = bb->hb3i * 2.0;
                }
                return -1;
            }
            res = verify_qcut_exact(cuts, nc, bb, 1, &g, ea);
        }
        if (res < 0) {
            if (n >= max_arcs) return -1;
            buf[n].q = a.q; buf[n].k0 = a.k0; buf[n].k1 = a.k1; buf[n].den = a.den;
            buf[n].ncuts = nc;
            memcpy(buf[n].cuts, cuts, nc * sizeof(Cut));
            n++;
        } else {
            if (a.den >= 128 || sp + 2 >= 256) {
                if (err_axis) for (int i=0;i<5;i++) err_axis[i] = ea[i];
                return -1;
            }
            int m = a.k0 + a.k1;
            stk[sp++] = (QArc){a.q, m, a.k1 * 2, a.den * 2};
            stk[sp++] = (QArc){a.q, a.k0 * 2, m, a.den * 2};
        }
    }
    return n;
}

static Node *try_type3(const BoxBounds *bb, int hint_cr, int hint_ci, int *out_cr, int *out_ci, double err_axis[5]) {
    cpx am = bb->arm + I * bb->aim;
    cpx b3m = bb->b3rm + I * bb->b3im;

    // Fast path: try hint center directly first!
    if (hint_cr != 999999) {
        ArcT3 buf[256];
        int na = try_type3_center(bb, hint_cr, hint_ci, buf, 256, err_axis);
        if (na > 0) {
            *out_cr = hint_cr; *out_ci = hint_ci;
            Node *nd = new_node(3);
            nd->cr = hint_cr; nd->ci = hint_ci; nd->n_items = na;
            nd->arcs3 = (ArcT3 *)malloc(na * sizeof(ArcT3));
            memcpy(nd->arcs3, buf, na * sizeof(ArcT3));
            return nd;
        }
    }

    // Full search over candidate centers: 0 + polar rings (keep top 4 well-separated centers!)
    cpx cands[48];
    int nc = 0;
    cands[nc++] = 0.0;
    double radii[4] = {0.02, 0.07, 0.15, 0.22};
    for (int ir = 0; ir < 4; ir++) {
        int na = (ir < 2) ? 8 : 12;
        for (int ia = 0; ia < na; ia++)
            cands[nc++] = radii[ir] * cexp(I * (2.0 * M_PI * ia / na));
    }

    int top_ic[4] = {0, 0, 0, 0};
    double top_m[4] = {-1e9, -1e9, -1e9, -1e9};
    for (int ic = 0; ic < nc; ic++) {
        double m = fast_circle_margin_M(bb->sm, am, b3m, cands[ic], top_m[3], 48);
        if (m <= top_m[3]) continue;
        // Check if close to an existing top center; if so, only replace if better
        int near = -1;
        for (int r = 0; r < 4; r++) {
            if (top_m[r] > -1e8 && cabs(cands[ic] - cands[top_ic[r]]) < 0.09) { near = r; break; }
        }
        if (near >= 0) {
            if (m > top_m[near]) {
                top_m[near] = m; top_ic[near] = ic;
                // Bubble up
                while (near > 0 && top_m[near] > top_m[near - 1]) {
                    double tm = top_m[near]; top_m[near] = top_m[near - 1]; top_m[near - 1] = tm;
                    int ti = top_ic[near]; top_ic[near] = top_ic[near - 1]; top_ic[near - 1] = ti;
                    near--;
                }
            }
        } else {
            int pos = 3;
            top_m[3] = m; top_ic[3] = ic;
            while (pos > 0 && top_m[pos] > top_m[pos - 1]) {
                double tm = top_m[pos]; top_m[pos] = top_m[pos - 1]; top_m[pos - 1] = tm;
                int ti = top_ic[pos]; top_ic[pos] = top_ic[pos - 1]; top_ic[pos - 1] = ti;
                pos--;
            }
        }
    }
    if (top_m[0] < -0.25) return NULL;

    for (int rank = 0; rank < 4; rank++) {
        if (top_m[rank] < (rank == 0 ? -0.25 : -0.05)) break;
        cpx bc = cands[top_ic[rank]];
        double best_m = top_m[rank];
        double step = 0.02;
        for (int it = 0; it < 3; it++) {
            int improved = 1;
            while (improved) {
                improved = 0;
                cpx dirs[4] = {step, -step, I*step, -I*step};
                for (int d = 0; d < 4; d++) {
                    double m = fast_circle_margin_M(bb->sm, am, b3m, bc + dirs[d], best_m + 1e-5, 48);
                    if (m > best_m + 1e-5) { best_m = m; bc += dirs[d]; improved = 1; }
                }
            }
            step *= 0.5;
        }
        if (best_m <= 0.0001) continue;

        int cr = (int)llround(creal(bc) * C_SCALE);
        int ci = (int)llround(cimag(bc) * C_SCALE);
        if (rank == 0) { *out_cr = cr; *out_ci = ci; }

        ArcT3 buf[256];
        int na = try_type3_center(bb, cr, ci, buf, 256, err_axis);
        if (na > 0) {
            *out_cr = cr; *out_ci = ci;
            Node *nd = new_node(3);
            nd->cr = cr; nd->ci = ci; nd->n_items = na;
            nd->arcs3 = (ArcT3 *)malloc(na * sizeof(ArcT3));
            memcpy(nd->arcs3, buf, na * sizeof(ArcT3));
            return nd;
        }
    }
    return NULL;
}

// ---------- Recursive solver ----------

static volatile int g_t1 = 0, g_t2 = 0, g_t3 = 0, g_a1 = 0, g_a3 = 0, g_fail = 0;
static int MAX_DEPTH = 56;

static Node *solve_box(const Box *b, int depth, int hint_cr, int hint_ci) {
    BoxBounds bb;
    compute_box_bounds(b, &bb);

    // 1. Try Type 1 (always try! Only block T2/T3 while b3 unsplit and (s,x1,t) depth < 16)
    int t1_mid_ok = 0;
    {
        Node *nd1 = try_type1(&bb, &t1_mid_ok);
        if (nd1) {
            __sync_fetch_and_add(&g_t1, 1);
            __sync_fetch_and_add(&g_a1, nd1->n_items);
            return nd1;
        }
        if (b->sh[3] > 0 || b->sh[4] > 0 || (b->sh[0] + b->sh[1] + b->sh[2]) >= 16) {
            t1_mid_ok = 0;
        }
    }

    // 2. Try Type 2 exclusion (only if T1 midpoint isn't already promising, or b3 already split)
    double err_axis[5] = {0, 0, 0, 0, 0};
    if (!t1_mid_ok) {
        Node *nd2 = try_type2(&bb, err_axis);
        if (nd2) {
            __sync_fetch_and_add(&g_t2, 1);
            return nd2;
        }
    }

    // 3. Try Type 3 once box is small enough and T1 midpoint isn't promising
    int next_cr = hint_cr, next_ci = hint_ci;
    if (!t1_mid_ok && bb.hs <= 0.04 && bb.har <= 0.06 && bb.hai <= 0.06 && bb.hb3r <= 0.14 && bb.hb3i <= 0.14) {
        Node *nd3 = try_type3(&bb, hint_cr, hint_ci, &next_cr, &next_ci, err_axis);
        if (nd3) {
            __sync_fetch_and_add(&g_t3, 1);
            __sync_fetch_and_add(&g_a3, nd3->n_items);
            return nd3;
        }
    }

    if (depth >= MAX_DEPTH) {
        __sync_fetch_and_add(&g_fail, 1);
        fprintf(stderr, "FAIL depth=%d s=[%.4f,%.4f] x1=[%.4f,%.4f] t=[%.4f,%.4f] b3r=[%.3f,%.3f] b3i=[%.3f,%.3f]\n",
                depth, (double)bb.s_lo/FS, (double)bb.s_hi/FS,
                bb.x1m, bb.x1m, bb.tm, bb.tm, bb.b3rm, bb.b3rm, bb.b3im, bb.b3im);
        return new_node(0); // uncertified marker
    }

    // Choose split axis
    int ax = 0;
    // If T1 midpoint is feasible, ONLY split (s, x1, t) so T1 certifies it without touching b3!
    // Also before entering Type 3 region, split (s, x1, t) down to moderate size first.
    if (t1_mid_ok || (b->sh[3] == 0 && b->sh[4] == 0 && (bb.hs > 0.025 || bb.har > 0.04 || bb.hai > 0.04))) {
        double hx1 = 0.5 * (double)(b->k1[1] - b->k0[1]) / (double)(1LL << b->sh[1]);
        double ht  = 0.5 * (double)(b->k1[2] - b->k0[2]) / (double)(1LL << b->sh[2]);
        double bm  = 2.0/3.0 - 0.5*bb.sm*bb.sm;
        double w0 = bb.hs * 2.5;
        double w1 = bm * hx1;
        double w2 = bm * (bb.x1m + 0.03) * (2.0 / (1.0 + bb.tm * bb.tm)) * ht;
        if (w0 >= w1 && w0 >= w2) ax = 0;
        else if (w1 >= w2) ax = 1;
        else ax = 2;
    } else {
        // Always blend err_axis with a small width floor so no axis can ever starve!
        double hx1 = 0.5 * (double)(b->k1[1] - b->k0[1]) / (double)(1LL << b->sh[1]);
        double ht  = 0.5 * (double)(b->k1[2] - b->k0[2]) / (double)(1LL << b->sh[2]);
        double bm  = 2.0/3.0 - 0.5*bb.sm*bb.sm;
        double da_s = bb.sm * bb.x1m * bb.hs;
        double da_x = bm * hx1;
        double da_t = bm * (bb.x1m + 0.03) * (2.0 / (1.0 + bb.tm * bb.tm)) * ht;
        double da_tot = da_s + da_x + da_t + 1e-12;
        double ea = err_axis[1];
        double scores[5] = {
            err_axis[0] + ea * (da_s / da_tot) + 0.05 * (bb.hs * 2.5),
            ea * (da_x / da_tot) + 0.05 * da_x,
            ea * (da_t / da_tot) + 0.05 * da_t,
            err_axis[3] + 0.05 * bb.hb3r,
            err_axis[4] + 0.05 * bb.hb3i
        };
        double best_e = -1.0;
        for (int i = 0; i < 5; i++) {
            if (scores[i] > best_e) { best_e = scores[i]; ax = i; }
        }
    }

    Box L, R;
    split_box(b, ax, &L, &R);
    Node *nd = new_node(0);
    nd->axis = ax;
    nd->left = solve_box(&L, depth + 1, next_cr, next_ci);
    nd->right = solve_box(&R, depth + 1, next_cr, next_ci);
    return nd;
}

// ---------- Multithreaded top-level parallelization (4 threads) ----------

typedef struct {
    Box box;
    int depth;
    Node *result;
} Job;

static Job g_jobs[64];
static int g_njobs = 0;
static volatile int g_next_job = 0;

static void *worker_fn(void *arg) {
    (void)arg;
    while (1) {
        int idx = __sync_fetch_and_add(&g_next_job, 1);
        if (idx >= g_njobs) break;
        g_jobs[idx].result = solve_box(&g_jobs[idx].box, g_jobs[idx].depth, 999999, 999999);
    }
    return NULL;
}

static Node *build_top_skeleton(const Box *b, int depth, int target_depth) {
    if (depth == target_depth) {
        int idx = g_njobs++;
        g_jobs[idx].box = *b;
        g_jobs[idx].depth = depth;
        g_jobs[idx].result = NULL;
        // Return placeholder storing job index in axis
        Node *nd = new_node(-1);
        nd->axis = idx;
        return nd;
    }
    // Alternate splitting s (0), x1 (1), t (2), s (0)
    int axes[4] = {0, 1, 2, 0};
    int ax = axes[depth % 4];
    Box L, R;
    split_box(b, ax, &L, &R);
    Node *nd = new_node(0);
    nd->axis = ax;
    nd->left = build_top_skeleton(&L, depth + 1, target_depth);
    nd->right = build_top_skeleton(&R, depth + 1, target_depth);
    return nd;
}

static Node *fill_skeleton(Node *nd) {
    if (nd->tag == -1) {
        Node *res = g_jobs[nd->axis].result;
        free(nd);
        return res;
    }
    nd->left = fill_skeleton(nd->left);
    nd->right = fill_skeleton(nd->right);
    return nd;
}

// ---------- JSON serialization ----------

static void write_cut(FILE *f, const Cut *c) {
    if (c->type == 0 || c->type == 1) {
        fprintf(f, "[%d,%d,[%d,%d,%d,%d,%d,%d]]",
                c->type, c->lam, c->v[0], c->v[1], c->v[2], c->v[3], c->v[4], c->v[5]);
    } else if (c->type == 2) {
        fprintf(f, "[2,%d,[%d,%d,%d,%d]]",
                c->lam, c->v[0], c->v[1], c->v[2], c->v[3]);
    } else {
        fprintf(f, "[3,%d,%d,%d,%d,%d,%d]",
                c->lam, c->v[0], c->v[1], c->v[2], c->v[3], c->v[4]);
    }
}

static void write_node(FILE *f, const Node *nd) {
    if (nd->tag == 0) {
        if (!nd->left || !nd->right) { fprintf(f, "[0]"); return; }
        fprintf(f, "[0,%d,", nd->axis);
        write_node(f, nd->left);
        fputc(',', f);
        write_node(f, nd->right);
        fputc(']', f);
    } else if (nd->tag == 1) {
        fprintf(f, "[1,%d,%d,[", nd->cr, nd->ci);
        for (int i = 0; i < nd->n_items; i++) {
            const ArcT1 *a = &nd->arcs1[i];
            if (i) fputc(',', f);
            fprintf(f, "[%d,%d,%d,%d,%d,%d,%d,%d]",
                    a->q, a->k0, a->k1, a->den, a->z1r, a->z1i, a->z2r, a->z2i);
        }
        fprintf(f, "]]");
    } else if (nd->tag == 2) {
        fprintf(f, "[2,[");
        for (int i = 0; i < nd->n_items; i++) {
            if (i) fputc(',', f);
            write_cut(f, &nd->cuts2[i]);
        }
        fprintf(f, "]]");
    } else if (nd->tag == 3) {
        fprintf(f, "[3,%d,%d,[", nd->cr, nd->ci);
        for (int i = 0; i < nd->n_items; i++) {
            const ArcT3 *a = &nd->arcs3[i];
            if (i) fputc(',', f);
            fprintf(f, "[%d,%d,%d,%d,[", a->q, a->k0, a->k1, a->den);
            for (int j = 0; j < a->ncuts; j++) {
                if (j) fputc(',', f);
                write_cut(f, &a->cuts[j]);
            }
            fprintf(f, "]]");
        }
        fprintf(f, "]]");
    }
}

int main(int argc, char **argv) {
    if (argc >= 3) {
        R_NUM = atoi(argv[1]);
        R_DEN = atoi(argv[2]);
        R_VAL = (double)R_NUM / (double)R_DEN;
    }
    const char *out_path = (argc >= 4) ? argv[3] : NULL;
    int nthreads = (argc >= 5) ? atoi(argv[4]) : 4;
    if (nthreads > 4) nthreads = 4;

    init_zetas();
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    Box root = root_box();
    Node *skel = build_top_skeleton(&root, 0, 5); // 32 parallel jobs for smooth 4-thread balance

    pthread_t th[4];
    for (int i = 0; i < nthreads; i++) pthread_create(&th[i], NULL, worker_fn, NULL);
    for (int i = 0; i < nthreads; i++) pthread_join(th[i], NULL);

    Node *tree = fill_skeleton(skel);
    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double elapsed = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);

    printf("R=%d/%d (%.6f) | T1=%d T2=%d T3=%d (tot=%d) | A1=%d A3=%d (tot=%d) | FAIL=%d | %.2fs\n",
           R_NUM, R_DEN, R_VAL, g_t1, g_t2, g_t3, g_t1+g_t2+g_t3, g_a1, g_a3, g_a1+g_a3, g_fail, elapsed);

    if (out_path && g_fail == 0) {
        FILE *f = fopen(out_path, "w");
        if (!f) { perror("fopen"); return 1; }
        write_node(f, tree);
        fclose(f);
        printf("Wrote %s\n", out_path);
    }
    return g_fail ? 2 : 0;
}
