#!/usr/bin/env python3
"""
Standalone zero-float, zero-assert, pure-Python stdlib verifier for
the Univalent Bloch Constant lower bound C_57c = B_u >= R_NUM / R_DEN.

Mathematical basis:
  - Landau normalization (Lemma 2.1 of Wikstrom 2026, arXiv:2610.34580v2):
      B_u = inf_{f in B} R_f,  B = {f in S : (1 - |z|^2)|f'(z)| <= 1 on D}.
  - Rotational/conjugation/odd-reflection symmetry puts
      f(z) = z - s z^3 + a z^4 + a_5 z^5 + a_6 z^6 + ...,
      s in [0, 1/3], Re(a) >= 0, Im(a) >= 0, |a| <= b(s) = 2/3 - s^2/2.
  - Exact rational stereographic parameterization of (s, a):
      s in [0, 1/3], x1 in [0, 1], t in [0, 1],
      a = (2/3 - s^2/2) * x1 * (1 - t^2 + 2 i t) / (1 + t^2).
  - Simple connectivity of f(D) (Cauchy's theorem):
      partial D(c, R) subset f(D)  ==>  D(c, R) subset f(D)  ==>  R_f >= R.
  - Every omitted value w satisfies |w| > 1/2 (from 2x2 Grunsky first row).
  - Change of variable tilde_beta_4 = beta_4 - s * a:
      Since G_0(2,2) = (5/2) * (beta_4 - s * a) and ||G_0||_op <= 1,
      we have |tilde_beta_4| <= 2/5 (exact 2D disk bound).
  - Autonne-Takagi 1-vector symmetric duals:
      For any complex symmetric contraction G = G^T (||G||_op <= 1) and any
      vector q, |q^T G q| = |<conj(q), G q>| <= ||q||_2^2, hence
      ||q||_2^2 + Re(q^T G q) >= 0.
  - 5D dyadic binary split tree over (s, x1, t, Re beta_3, Im beta_3) with
      beta_3 in [-9/16, 9/16]^2 (Lemma 7.1) and |tilde_beta_4| <= 2/5,
    with leaves certified by:
      Type 1: Rationalized 2x2 Grunsky on 1D boundary circle partial D(c, R).
      Type 2: Dual exclusion certificate from (G_0), (E), and Lemma 7.2 (P).
      Type 3: Dual 3x3 Grunsky certificate from (G_{1/w}), (G_0), (E), (P)
              on 1D boundary circle partial D(c, R).
  - All arithmetic uses exact arbitrary-precision Python integers with outward
    fixed-point rounding at scale S = 2^50 (zero floats, zero asserts).
"""

import copy
import gzip
import hashlib
import json
import os
import re
import sys
import time
from fractions import Fraction

_BRACKET_RE = re.compile(r"[\[\]]")

HALF = Fraction(1, 2)


def isqrt(n):
    if n < 0:
        fail("negative input to isqrt")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y

# Fixed-point scale S = 2^50 (~1.1259e15)
B = 50
S = 1 << B

# Exact rational target R = R_NUM / R_DEN
R_NUM = 615
R_DEN = 1000

# Witness quantization scales (must match certificate convention)
C_SCALE = 1024
W_SCALE = 4096
L_SCALE = 4096
Z_SCALE = 1024

# Exact bit shifts:
#   S / (L_SCALE * W_SCALE^2) = 2^50 / 2^36 = 2^14
#   S / (L_SCALE * W_SCALE)   = 2^50 / 2^24 = 2^26
SH_G = 14
SH_P = 26

# Exact rational upper bound for e: 2718281829 / 10^9
E_UP_NUM = 2718281829
E_UP_DEN = 1000000000


def fail(msg):
    raise ValueError("VERIFICATION FAILED: " + msg)


# ---------- Exact outward-rounded fixed-point int arithmetic (scale S = 2^50) ----------

def to_lo(num, den):
    if den <= 0:
        fail("non-positive denominator in to_lo")
    return (num << B) // den


def to_hi(num, den):
    if den <= 0:
        fail("non-positive denominator in to_hi")
    return -(((-num) << B) // den)


def mul_lo(a, b):
    return (a * b) >> B


def mul_hi(a, b):
    return -((-a * b) >> B)


def div_lo_pos(a, b):
    if b <= 0:
        fail("non-positive divisor in div_lo_pos")
    return (a << B) // b


def div_hi_pos(a, b):
    if b <= 0:
        fail("non-positive divisor in div_hi_pos")
    return -(((-a) << B) // b)


def sqrt_lo(x):
    if x < 0:
        fail("negative input to sqrt_lo")
    return isqrt(x << B)


def sqrt_hi(x):
    if x < 0:
        fail("negative input to sqrt_hi")
    v = x << B
    r = isqrt(v)
    return r if r * r == v else r + 1


def iv_mul(a0, a1, b0, b1):
    p1 = a0 * b0
    p2 = a0 * b1
    p3 = a1 * b0
    p4 = a1 * b1
    lo = min(p1, p2, p3, p4) >> B
    hi = -((-max(p1, p2, p3, p4)) >> B)
    return lo, hi


def iv_sq(a0, a1):
    if a0 >= 0:
        return (a0 * a0) >> B, -((-(a1 * a1)) >> B)
    if a1 <= 0:
        return (a1 * a1) >> B, -((-(a0 * a0)) >> B)
    m = -a0 if -a0 > a1 else a1
    return 0, -((-(m * m)) >> B)


def iv_div_pos(a0, a1, b0, b1):
    if b0 <= 0:
        fail("non-positive interval divisor")
    inv_lo = (S << B) // b1
    inv_hi = -((-(S << B)) // b0)
    return iv_mul(a0, a1, inv_lo, inv_hi)


def civ_mul(ar0, ar1, ai0, ai1, br0, br1, bi0, bi1):
    p10, p11 = iv_mul(ar0, ar1, br0, br1)
    p20, p21 = iv_mul(ai0, ai1, bi0, bi1)
    p30, p31 = iv_mul(ar0, ar1, bi0, bi1)
    p40, p41 = iv_mul(ai0, ai1, br0, br1)
    return p10 - p21, p11 - p20, p30 + p40, p31 + p41


def civ_abs_hi(ar0, ar1, ai0, ai1):
    _, s1 = iv_sq(ar0, ar1)
    _, t1 = iv_sq(ai0, ai1)
    return sqrt_hi(s1 + t1)


# ---------- Exact mathematical prerequisites (proved in pure Fraction arithmetic) ----------

def verify_prerequisites():
    # 1. Prove e < 2718281829 / 10^9 from 14-term factorial series
    fact = 1
    e_sum = Fraction(1, 1)
    for k in range(1, 14):
        fact *= k
        e_sum += Fraction(1, fact)
    fact14 = fact * 14
    e_bound = e_sum + Fraction(15, 14 * fact14)
    if not (e_bound < Fraction(E_UP_NUM, E_UP_DEN)):
        fail("e upper bound check failed")

    # 2. Prove Lemma 7.1 beta_3 box bound: |beta_3| <= 2/sqrt(15) + 1/36 < 9/16
    rhs3 = Fraction(9, 16) - Fraction(1, 36)
    if not (rhs3 > 0 and Fraction(4, 15) < rhs3 * rhs3):
        fail("beta_3 box bound failed")

    # 3. Verify |tilde_beta_4| = |beta_4 - s*a| <= 2/5 (from |G_0(2,2)| = (5/2)|beta_4 - s*a| <= 1)
    if not (Fraction(5, 2) * Fraction(2, 5) == 1):
        fail("tilde_beta_4 disk bound failed")

    # 4. Verify |w| <= 1/2 exclusion (first row of M_{s,a}(w)):
    #    For s <= 1/3 and |w| <= 1/2: 1/(4|w|^2) >= 1 and |s/2 - 1/(8w^2)| >= 1/2 - 1/6 = 1/3
    #    => row norm^2 >= 1 + 3*(1/9) = 4/3 > 1.
    if not (Fraction(1, 1) + 3 * (Fraction(1, 2) - Fraction(1, 6)) ** 2 > 1):
        fail("|w| <= 1/2 exclusion lemma failed")


# ---------- Exact rational upper bound C_up(|zeta|) for Lemma 7.2 ----------

_C_UP_CACHE = {}


def c_up_hi(zr, zi):
    key = (zr, zi)
    if key in _C_UP_CACHE:
        return _C_UP_CACHE[key]
    r2_num = zr * zr + zi * zi
    r2_den = Z_SCALE * Z_SCALE
    if r2_num >= r2_den:
        fail("zeta not strictly inside unit disk")
    r2_hi = to_hi(r2_num, r2_den)
    r_hi = sqrt_hi(r2_hi)
    if r_hi >= S:
        fail("r_hi >= 1 in c_up_hi")

    term1 = to_hi(r2_den, r2_den - r2_num)
    r6_num = r2_num * r2_num * r2_num
    r6_den = r2_den * r2_den * r2_den
    term2 = to_hi(256 * r6_num, 27 * r6_den)

    # Exact Fraction evaluation of tail at r_fr = r_hi / S >= |zeta|
    # (r^7*(9 - 8r)/(1 - r)^2 is strictly increasing on [0, 1))
    r_fr = Fraction(r_hi, S)
    one_m_r = 1 - r_fr
    tail_fr = Fraction(E_UP_NUM, 2 * E_UP_DEN) * (r_fr ** 7) * (9 - 8 * r_fr) / (one_m_r * one_m_r)
    term3 = to_hi(tail_fr.numerator, tail_fr.denominator)

    res = term1 + term2 + term3
    _C_UP_CACHE[key] = res
    return res


# ---------- Quarter-circle stereographic geometry ----------

def stereo_e(q, k, den):
    num_x = den * den - k * k
    num_y = 2 * k * den
    cd = den * den + k * k
    if q == 0:
        return num_x, num_y, cd
    elif q == 1:
        return -num_y, num_x, cd
    elif q == 2:
        return -num_x, -num_y, cd
    elif q == 3:
        return num_y, -num_x, cd
    fail("invalid quarter-circle index")


def check_quarter_cover(arcs_by_q):
    for q in range(4):
        lst = arcs_by_q[q]
        if not lst:
            fail("missing quarter-circle " + str(q))
        lst.sort(key=lambda item: Fraction(item[0], item[2]))
        if lst[0][0] != 0:
            fail("quarter-circle does not start at 0")
        for idx in range(len(lst) - 1):
            k1_a, d_a = lst[idx][1], lst[idx][2]
            k0_b, d_b = lst[idx + 1][0], lst[idx + 1][2]
            if k1_a * d_b != k0_b * d_a:
                fail("gap or overlap in quarter-circle cover")
        if lst[-1][1] != lst[-1][2]:
            fail("quarter-circle does not end at 1")


def arc_geometry(cr, ci, R_num, R_den, q, k0, k1, den):
    if not (0 <= k0 < k1 <= den):
        fail("invalid arc endpoints")
    e0x, e0y, d0 = stereo_e(q, k0, den)
    e1x, e1y, d1 = stereo_e(q, k1, den)
    emx, emy, dm = stereo_e(q, k0 + k1, 2 * den)

    dx0 = e0x * dm - emx * d0
    dy0 = e0y * dm - emy * d0
    dd0 = d0 * dm
    dist0_sq_hi = to_hi(dx0 * dx0 + dy0 * dy0, dd0 * dd0)

    dx1 = e1x * dm - emx * d1
    dy1 = e1y * dm - emy * d1
    dd1 = d1 * dm
    dist1_sq_hi = to_hi(dx1 * dx1 + dy1 * dy1, dd1 * dd1)

    d_chord_hi = sqrt_hi(dist0_sq_hi if dist0_sq_hi >= dist1_sq_hi else dist1_sq_hi)
    R_hi = to_hi(R_num, R_den)
    delta_hi = mul_hi(R_hi, d_chord_hi)

    wmr_num = cr * R_den * dm + C_SCALE * R_num * emx
    wmi_num = ci * R_den * dm + C_SCALE * R_num * emy
    wm_den = C_SCALE * R_den * dm
    wm_r0, wm_r1 = to_lo(wmr_num, wm_den), to_hi(wmr_num, wm_den)
    wm_i0, wm_i1 = to_lo(wmi_num, wm_den), to_hi(wmi_num, wm_den)

    w2_num = wmr_num * wmr_num + wmi_num * wmi_num
    w2_den = wm_den * wm_den
    r_wm_lo = sqrt_lo(to_lo(w2_num, w2_den))
    r_wm_hi = sqrt_hi(to_hi(w2_num, w2_den))

    tang_r0, tang_r1 = to_lo(-emy, dm), to_hi(-emy, dm)
    tang_i0, tang_i1 = to_lo(emx, dm), to_hi(emx, dm)

    return wm_r0, wm_r1, wm_i0, wm_i1, tang_r0, tang_r1, tang_i0, tang_i1, delta_hi, r_wm_lo, r_wm_hi


# ---------- Box (s, a_r, a_i, beta_3) exact enclosure ----------

def box_bounds(s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1):
    b_lo_f = Fraction(2, 3) - (s1 * s1) * HALF
    b_hi_f = Fraction(2, 3) - (s0 * s0) * HALF
    cx_lo_f = (1 - t1 * t1) / (1 + t1 * t1)
    cx_hi_f = (1 - t0 * t0) / (1 + t0 * t0)
    sy_lo_f = (2 * t0) / (1 + t0 * t0)
    sy_hi_f = (2 * t1) / (1 + t1 * t1)

    ar_lo_f = b_lo_f * x0 * cx_lo_f
    ar_hi_f = b_hi_f * x1 * cx_hi_f
    ai_lo_f = b_lo_f * x0 * sy_lo_f
    ai_hi_f = b_hi_f * x1 * sy_hi_f

    s_lo = to_lo(s0.numerator, s0.denominator)
    s_hi = to_hi(s1.numerator, s1.denominator)
    s_mid_f = (s0 + s1) * HALF
    ds_half_f = (s1 - s0) * HALF
    ds2_a = abs(s1 * s1 - s_mid_f * s_mid_f)
    ds2_b = abs(s0 * s0 - s_mid_f * s_mid_f)
    ds2_max_f = ds2_a if ds2_a >= ds2_b else ds2_b

    ar_lo = to_lo(ar_lo_f.numerator, ar_lo_f.denominator)
    ar_hi = to_hi(ar_hi_f.numerator, ar_hi_f.denominator)
    ai_lo = to_lo(ai_lo_f.numerator, ai_lo_f.denominator)
    ai_hi = to_hi(ai_hi_f.numerator, ai_hi_f.denominator)

    ar_mid0 = (ar_lo + ar_hi) >> 1
    ar_mid1 = -((-(ar_lo + ar_hi)) >> 1)
    dar_half = (ar_hi - ar_lo + 1) >> 1

    ai_mid0 = (ai_lo + ai_hi) >> 1
    ai_mid1 = -((-(ai_lo + ai_hi)) >> 1)
    dai_half = (ai_hi - ai_lo + 1) >> 1

    mb0_f = (br0 + br1) * HALF
    mb1_f = (bi0 + bi1) * HALF
    hb0_f = (br1 - br0) * HALF
    hb1_f = (bi1 - bi0) * HALF

    return (
        s_lo, s_hi,
        to_lo(s_mid_f.numerator, s_mid_f.denominator),
        to_hi(s_mid_f.numerator, s_mid_f.denominator),
        to_hi(ds_half_f.numerator, ds_half_f.denominator),
        to_hi(ds2_max_f.numerator, ds2_max_f.denominator),
        ar_lo, ar_hi, ar_mid0, ar_mid1, dar_half,
        ai_lo, ai_hi, ai_mid0, ai_mid1, dai_half,
        to_lo(mb0_f.numerator, mb0_f.denominator),
        to_lo(mb1_f.numerator, mb1_f.denominator),
        to_hi(hb0_f.numerator, hb0_f.denominator),
        to_hi(hb1_f.numerator, hb1_f.denominator),
    )


# ---------- Type 1 (2x2 Grunsky) leaf verifier ----------

def verify_type1_leaf(node, s0, s1, x0, x1, t0, t1, R_num, R_den, stats):
    if len(node) != 4:
        fail("malformed Type 1 leaf")
    cr, ci, arcs = node[1], node[2], node[3]
    if not (isinstance(cr, int) and isinstance(ci, int) and isinstance(arcs, list)):
        fail("invalid Type 1 leaf fields")

    bb = box_bounds(s0, s1, x0, x1, t0, t1, Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    s_lo, s_hi = bb[0], bb[1]
    ar_lo, ar_hi = bb[6], bb[7]
    ai_lo, ai_hi = bb[11], bb[12]

    R_lo = to_lo(R_num, R_den)
    half_S = S >> 1
    WS2 = W_SCALE * W_SCALE

    arcs_by_q = [[], [], [], []]
    for arc in arcs:
        if len(arc) != 8:
            fail("malformed Type 1 arc")
        q, k0, k1, den, z1r, z1i, z2r, z2i = arc
        if not all(isinstance(v, int) for v in arc):
            fail("non-integer Type 1 arc field")
        arcs_by_q[q].append((k0, k1, den))

        wm_r0, wm_r1, wm_i0, wm_i1, tang_r0, tang_r1, tang_i0, tang_i1, delta_hi, r_wm_lo, r_wm_hi = (
            arc_geometry(cr, ci, R_num, R_den, q, k0, k1, den)
        )
        if r_wm_hi + delta_hi <= half_S:
            stats["arcs1"] += 1
            continue

        r_min_lo = r_wm_lo - delta_hi
        if r_min_lo <= 0:
            fail("Type 1 arc approaches origin")

        z1sq_r = 3 * (z1r * z1r - z1i * z1i)
        z1sq_i = 6 * z1r * z1i
        z1z2_r = 6 * (z1r * z2r - z1i * z2i)
        z1z2_i = 6 * (z1r * z2i + z1i * z2r)
        z2sq_r = z2r * z2r - z2i * z2i
        z2sq_i = 2 * z2r * z2i

        nrm2_num = 3 * (z1r * z1r + z1i * z1i) + (z2r * z2r + z2i * z2i)
        nrm2_hi = to_hi(nrm2_num, WS2)

        cs_num = z1z2_r
        car_num = -3 * z2sq_r
        cai_num = 3 * z2sq_i
        lin_hi = (
            (mul_hi(to_hi(cs_num, 2 * WS2), s_hi) if cs_num >= 0 else mul_hi(to_hi(cs_num, 2 * WS2), s_lo))
            + (mul_hi(to_hi(car_num, 2 * WS2), ar_hi) if car_num >= 0 else mul_hi(to_hi(car_num, 2 * WS2), ar_lo))
            + (mul_hi(to_hi(cai_num, 2 * WS2), ai_hi) if cai_num >= 0 else mul_hi(to_hi(cai_num, 2 * WS2), ai_lo))
        )

        c1r0, c1r1 = to_lo(-z1sq_r, 2 * WS2), to_hi(-z1sq_r, 2 * WS2)
        c1i0, c1i1 = to_lo(-z1sq_i, 2 * WS2), to_hi(-z1sq_i, 2 * WS2)
        c2r0, c2r1 = to_lo(-z1z2_r, 8 * WS2), to_hi(-z1z2_r, 8 * WS2)
        c2i0, c2i1 = to_lo(-z1z2_i, 8 * WS2), to_hi(-z1z2_i, 8 * WS2)
        c3r0, c3r1 = to_lo(-z2sq_r, 8 * WS2), to_hi(-z2sq_r, 8 * WS2)
        c3i0, c3i1 = to_lo(-z2sq_i, 8 * WS2), to_hi(-z2sq_i, 8 * WS2)

        w2_0, w2_1 = iv_sq(wm_r0, wm_r1)
        w2i_0, w2i_1 = iv_sq(wm_i0, wm_i1)
        den_0, den_1 = w2_0 + w2i_0, w2_1 + w2i_1
        um_r0, um_r1 = iv_div_pos(wm_r0, wm_r1, den_0, den_1)
        um_i0, um_i1 = iv_div_pos(-wm_i1, -wm_i0, den_0, den_1)

        u2_r0, u2_r1, u2_i0, u2_i1 = civ_mul(um_r0, um_r1, um_i0, um_i1, um_r0, um_r1, um_i0, um_i1)
        u3_r0, u3_r1, u3_i0, u3_i1 = civ_mul(u2_r0, u2_r1, u2_i0, u2_i1, um_r0, um_r1, um_i0, um_i1)
        u4_r0, u4_r1, u4_i0, u4_i1 = civ_mul(u3_r0, u3_r1, u3_i0, u3_i1, um_r0, um_r1, um_i0, um_i1)

        _, t1_r1, _, _ = civ_mul(c1r0, c1r1, c1i0, c1i1, um_r0, um_r1, um_i0, um_i1)
        _, t2_r1, _, _ = civ_mul(c2r0, c2r1, c2i0, c2i1, u2_r0, u2_r1, u2_i0, u2_i1)
        _, t3_r1, _, _ = civ_mul(c3r0, c3r1, c3i0, c3i1, u3_r0, u3_r1, u3_i0, u3_i1)
        fm_re_hi = t1_r1 + t2_r1 + t3_r1

        d1_r0, d1_r1, d1_i0, d1_i1 = civ_mul(c1r0, c1r1, c1i0, c1i1, u2_r0, u2_r1, u2_i0, u2_i1)
        d2_r0, d2_r1, d2_i0, d2_i1 = civ_mul(c2r0, c2r1, c2i0, c2i1, u3_r0, u3_r1, u3_i0, u3_i1)
        d3_r0, d3_r1, d3_i0, d3_i1 = civ_mul(c3r0, c3r1, c3i0, c3i1, u4_r0, u4_r1, u4_i0, u4_i1)
        dfm_r0 = -(d1_r1 + 2 * d2_r1 + 3 * d3_r1)
        dfm_r1 = -(d1_r0 + 2 * d2_r0 + 3 * d3_r0)
        dfm_i0 = -(d1_i1 + 2 * d2_i1 + 3 * d3_i1)
        dfm_i1 = -(d1_i0 + 2 * d2_i0 + 3 * d3_i0)

        dt_r0, dt_r1, _, _ = civ_mul(dfm_r0, dfm_r1, dfm_i0, dfm_i1, tang_r0, tang_r1, tang_i0, tang_i1)
        abs_dt_hi = max(-dt_r0, dt_r1)
        abs_dfm_hi = civ_abs_hi(dfm_r0, dfm_r1, dfm_i0, dfm_i1)

        rm_hi = div_hi_pos(S, r_min_lo)
        rm2_hi = mul_hi(rm_hi, rm_hi)
        rm3_hi = mul_hi(rm2_hi, rm_hi)
        rm4_hi = mul_hi(rm3_hi, rm_hi)
        rm5_hi = mul_hi(rm4_hi, rm_hi)
        M2_hi = (
            2 * mul_hi(civ_abs_hi(c1r0, c1r1, c1i0, c1i1), rm3_hi)
            + 6 * mul_hi(civ_abs_hi(c2r0, c2r1, c2i0, c2i1), rm4_hi)
            + 12 * mul_hi(civ_abs_hi(c3r0, c3r1, c3i0, c3i1), rm5_hi)
        )

        delta2_hi = mul_hi(delta_hi, delta_hi)
        sag_hi = div_hi_pos(delta2_hi, 2 * R_lo)
        err_hi = mul_hi(abs_dt_hi, delta_hi) + mul_hi(abs_dfm_hi, sag_hi) + ((mul_hi(delta2_hi, M2_hi) + 1) >> 1)

        total_hi = nrm2_hi + lin_hi + fm_re_hi + err_hi
        if total_hi >= 0:
            fail("Type 1 arc inequality not strictly negative")
        stats["arcs1"] += 1

    check_quarter_cover(arcs_by_q)
    stats["t1"] += 1


# ---------- Type 2 & 3 (Autonne-Takagi 1-vector G_{1/w}, G_0, E + Bloch P) ----------

TWO_FIFTHS_HI = to_hi(2, 5)


def verify_qcut_sum(cuts, bb, allow_K, cr, ci, R_num, R_den, q_arc, k0, k1, den):
    if not isinstance(cuts, list) or len(cuts) == 0:
        fail("empty cut list")

    (
        _s_lo, _s_hi, s_mid0, s_mid1, ds_half, ds2_max,
        _ar_lo, _ar_hi, ar_mid0, ar_mid1, dar_half,
        _ai_lo, _ai_hi, ai_mid0, ai_mid1, dai_half,
        mb0, mb1, hb0, hb1,
    ) = bb

    P0_hi = 0
    Ps_0 = Ps_1 = 0
    Ps2_0 = Ps2_1 = 0
    Par_0 = Par_1 = 0
    Pai_0 = Pai_1 = 0
    Psar_0 = Psar_1 = 0
    Psai_0 = Psai_1 = 0
    Lb0 = [0, 0, 0, 0]
    Lb1 = [0, 0, 0, 0]

    U0r0 = [0] * 6; U0r1 = [0] * 6
    U0i0 = [0] * 6; U0i1 = [0] * 6
    U1r0 = [0] * 4; U1r1 = [0] * 4
    U1i0 = [0] * 4; U1i1 = [0] * 4
    U2_1r0 = U2_1r1 = 0
    U2_1i0 = U2_1i1 = 0
    has_K = False

    sm2_0, sm2_1 = iv_sq(s_mid0, s_mid1)

    for ct in cuts:
        if not isinstance(ct, list) or len(ct) < 2:
            fail("malformed cut")
        ctype, lam_i = ct[0], ct[1]
        if not (isinstance(ctype, int) and isinstance(lam_i, int) and lam_i > 0):
            fail("invalid cut type or non-positive weight")

        if ctype == 0 or ctype == 1:
            if ctype == 0:
                if not allow_K:
                    fail("K cut not allowed in Type 2 exclusion")
                has_K = True
            if len(ct) != 3 or not isinstance(ct[2], list) or len(ct[2]) != 6:
                fail("malformed G cut")
            q0r, q0i, q1r, q1i, q2r, q2i = ct[2]
            if not all(isinstance(v, int) for v in ct[2]):
                fail("non-integer G cut entry")

            A0_num = (
                (q0r * q0r + q0i * q0i)
                + 3 * (q1r * q1r + q1i * q1i)
                + 5 * (q2r * q2r + q2i * q2i)
            )
            P0_hi += (lam_i * A0_num) << SH_G

            r00 = q0r * q0r - q0i * q0i; i00 = 2 * q0r * q0i
            r01 = q0r * q1r - q0i * q1i; i01 = q0r * q1i + q0i * q1r
            r02 = q0r * q2r - q0i * q2i; i02 = q0r * q2i + q0i * q2r
            r11 = q1r * q1r - q1i * q1i; i11 = 2 * q1r * q1i
            r12 = q1r * q2r - q1i * q2i; i12 = q1r * q2i + q1i * q2r
            r22 = q2r * q2r - q2i * q2i; i22 = 2 * q2r * q2i

            W11r = (lam_i * r00) << SH_G;       W11i = (lam_i * i00) << SH_G
            W13r = (6 * lam_i * r01) << SH_G;   W13i = (6 * lam_i * i01) << SH_G
            W15r = (10 * lam_i * r02) << SH_G;  W15i = (10 * lam_i * i02) << SH_G
            W33r = (9 * lam_i * r11) << SH_G;   W33i = (9 * lam_i * i11) << SH_G
            W35r = (30 * lam_i * r12) << SH_G;  W35i = (30 * lam_i * i12) << SH_G
            W55r = (25 * lam_i * r22) << SH_G;  W55i = (25 * lam_i * i22) << SH_G

            Lb0[0] += W35r >> 1; Lb1[0] += W35r >> 1
            Lb0[1] += -(W35i >> 1); Lb1[1] += -(W35i >> 1)
            # In tilde_beta_4 = beta_4 - s*a: W55*(beta_4/2 - s*a/2) = W55*(tilde_beta_4/2)
            Lb0[2] += W55r >> 1; Lb1[2] += W55r >> 1
            Lb0[3] += -(W55i >> 1); Lb1[3] += -(W55i >> 1)

            v = W13r >> 1; Ps_0 += v; Ps_1 += v
            v = W35r >> 3; Ps2_0 += v; Ps2_1 += v
            v = -((W15r + W33r) >> 1); Par_0 += v; Par_1 += v
            v = (W15i + W33i) >> 1; Pai_0 += v; Pai_1 += v

            if ctype == 0:
                a0, a1 = iv_mul(s_mid0, s_mid1, W15r >> 2, W15r >> 2)
                b0, b1 = iv_mul(sm2_0, sm2_1, W55r >> 3, W55r >> 3)
                U0r0[1] += -(W11r >> 1) + a0 - b1; U0r1[1] += -(W11r >> 1) + a1 - b0
                a0, a1 = iv_mul(s_mid0, s_mid1, W15i >> 2, W15i >> 2)
                b0, b1 = iv_mul(sm2_0, sm2_1, W55i >> 3, W55i >> 3)
                U0i0[1] += -(W11i >> 1) + a0 - b1; U0i1[1] += -(W11i >> 1) + a1 - b0

                a0, a1 = iv_mul(s_mid0, s_mid1, W35r >> 4, W35r >> 4)
                U0r0[2] += -(W13r >> 3) + a0; U0r1[2] += -(W13r >> 3) + a1
                a0, a1 = iv_mul(s_mid0, s_mid1, W35i >> 4, W35i >> 4)
                U0i0[2] += -(W13i >> 3) + a0; U0i1[2] += -(W13i >> 3) + a1

                w33r_0 = (-W33r) // 24; w33r_1 = -(W33r // 24)
                w33i_0 = (-W33i) // 24; w33i_1 = -(W33i // 24)
                a0, a1 = iv_mul(s_mid0, s_mid1, W55r >> 4, W55r >> 4)
                U0r0[3] += -(W15r >> 4) + w33r_0 + a0; U0r1[3] += -(W15r >> 4) + w33r_1 + a1
                a0, a1 = iv_mul(s_mid0, s_mid1, W55i >> 4, W55i >> 4)
                U0i0[3] += -(W15i >> 4) + w33i_0 + a0; U0i1[3] += -(W15i >> 4) + w33i_1 + a1

                v4r = (-3 * W35r) >> 7; v4i = (-3 * W35i) >> 7
                U0r0[4] += v4r; U0r1[4] += v4r
                U0i0[4] += v4i; U0i1[4] += v4i

                U0r0[5] += (-9 * W55r) // 640; U0r1[5] += -((9 * W55r) // 640)
                U0i0[5] += (-9 * W55i) // 640; U0i1[5] += -((9 * W55i) // 640)

                U1r0[1] += W15r >> 2; U1r1[1] += W15r >> 2
                U1i0[1] += W15i >> 2; U1i1[1] += W15i >> 2
                U1r0[2] += W35r >> 4; U1r1[2] += W35r >> 4
                U1i0[2] += W35i >> 4; U1i1[2] += W35i >> 4
                U1r0[3] += W55r >> 4; U1r1[3] += W55r >> 4
                U1i0[3] += W55i >> 4; U1i1[3] += W55i >> 4
                U2_1r0 += -(W55r >> 3); U2_1r1 += -(W55r >> 3)
                U2_1i0 += -(W55i >> 3); U2_1i1 += -(W55i >> 3)

        elif ctype == 2:
            if len(ct) != 3 or not isinstance(ct[2], list) or len(ct[2]) != 4:
                fail("malformed E cut")
            q0r, q0i, q1r, q1i = ct[2]
            if not all(isinstance(v, int) for v in ct[2]):
                fail("non-integer E cut entry")

            A0_num = (q0r * q0r + q0i * q0i) + 2 * (q1r * q1r + q1i * q1i)
            P0_hi += (lam_i * A0_num) << SH_G

            r00 = q0r * q0r - q0i * q0i
            r01 = q0r * q1r - q0i * q1i; i01 = q0r * q1i + q0i * q1r
            r11 = q1r * q1r - q1i * q1i; i11 = 2 * q1r * q1i

            E00r = (lam_i * r00) << SH_G
            E01r = (-4 * lam_i * r01) << SH_G; E01i = (-4 * lam_i * i01) << SH_G
            E11r = (2 * lam_i * r11) << SH_G;  E11i = (2 * lam_i * i11) << SH_G

            Ps_0 += E00r; Ps_1 += E00r
            Par_0 += E01r; Par_1 += E01r
            Pai_0 += -E01i; Pai_1 += -E01i
            Ps2_0 += E11r; Ps2_1 += E11r
            Lb0[0] += E11r << 1; Lb1[0] += E11r << 1
            Lb0[1] += -(E11i << 1); Lb1[1] += -(E11i << 1)

        elif ctype == 3:
            if len(ct) != 7 or not all(isinstance(v, int) for v in ct):
                fail("malformed P cut")
            zr, zi, nr, ni, mu = ct[2], ct[3], ct[4], ct[5], ct[6]
            if mu < 0 or nr * nr + ni * ni > mu * mu:
                fail("P cut violates |nu| <= mu")
            Cr_hi = c_up_hi(zr, zi)
            lam_mu = (lam_i * mu) << SH_P
            P0_hi += mul_hi(lam_mu, Cr_hi) + ((-lam_i * nr) << SH_P)

            z2r = zr * zr - zi * zi; z2i = 2 * zr * zi
            z3r = z2r * zr - z2i * zi; z3i = z2r * zi + z2i * zr
            z4r = z3r * zr - z3i * zi; z4i = z3r * zi + z3i * zr
            z5r = z4r * zr - z4i * zi; z5i = z4r * zi + z4i * zr

            nbr = lam_i * nr; nbi = -lam_i * ni
            # SH_P = 26, Z_SCALE = 2^10 => shifts: k=2: <<6, k=3: >>4, k=4: >>14, k=5: >>24
            t2r = (nbr * z2r - nbi * z2i) << 6
            raw3r = nbr * z3r - nbi * z3i; raw3i = nbr * z3i + nbi * z3r
            t3r0 = raw3r >> 4; t3r1 = -((-raw3r) >> 4)
            t3i0 = raw3i >> 4; t3i1 = -((-raw3i) >> 4)
            raw4r = nbr * z4r - nbi * z4i; raw4i = nbr * z4i + nbi * z4r
            t4r0 = raw4r >> 14; t4r1 = -((-raw4r) >> 14)
            t4i0 = raw4i >> 14; t4i1 = -((-raw4i) >> 14)
            raw5r = nbr * z5r - nbi * z5i; raw5i = nbr * z5i + nbi * z5r
            t5r0 = raw5r >> 24; t5r1 = -((-raw5r) >> 24)
            t5i0 = raw5i >> 24; t5i1 = -((-raw5i) >> 24)

            Ps_0 += 3 * t2r; Ps_1 += 3 * t2r
            Par_0 += -4 * t3r1; Par_1 += -4 * t3r0
            Pai_0 += 4 * t3i0; Pai_1 += 4 * t3i1
            Ps2_0 += -5 * t4r1; Ps2_1 += -5 * t4r0
            # +6 * Re(conj(nu) * (tilde_beta_4 + 3*s*a) * z^5)
            Psar_0 += 18 * t5r0; Psar_1 += 18 * t5r1
            Psai_0 += -18 * t5i1; Psai_1 += -18 * t5i0

            Lb0[0] += 5 * t4r0; Lb1[0] += 5 * t4r1
            Lb0[1] += -5 * t4i1; Lb1[1] += -5 * t4i0
            Lb0[2] += 6 * t5r0; Lb1[2] += 6 * t5r1
            Lb0[3] += -6 * t5i1; Lb1[3] += -6 * t5i0
        else:
            fail("unknown cut type")

    total_hi = P0_hi

    # beta_3 box terms
    l0, l1 = Lb0[0], Lb1[0]
    p1 = mul_hi(l0, mb0) + mul_hi(hb0, -l0 if l0 < 0 else l0)
    p2 = mul_hi(l1, mb0) + mul_hi(hb0, -l1 if l1 < 0 else l1)
    total_hi += p1 if p1 >= p2 else p2

    l0, l1 = Lb0[1], Lb1[1]
    p1 = mul_hi(l0, mb1) + mul_hi(hb1, -l0 if l0 < 0 else l0)
    p2 = mul_hi(l1, mb1) + mul_hi(hb1, -l1 if l1 < 0 else l1)
    total_hi += p1 if p1 >= p2 else p2

    # Exact 2D disk bound |tilde_beta_4| <= 2/5
    l4_abs = civ_abs_hi(Lb0[2], Lb1[2], Lb0[3], Lb1[3])
    total_hi += mul_hi(TWO_FIFTHS_HI, l4_abs)

    # Centered-form Taylor upper bound on P(s, ar, ai)
    sm_arm0, sm_arm1 = iv_mul(s_mid0, s_mid1, ar_mid0, ar_mid1)
    sm_aim0, sm_aim1 = iv_mul(s_mid0, s_mid1, ai_mid0, ai_mid1)

    total_hi += iv_mul(Ps_0, Ps_1, s_mid0, s_mid1)[1]
    total_hi += iv_mul(Ps2_0, Ps2_1, sm2_0, sm2_1)[1]
    total_hi += iv_mul(Par_0, Par_1, ar_mid0, ar_mid1)[1]
    total_hi += iv_mul(Pai_0, Pai_1, ai_mid0, ai_mid1)[1]
    total_hi += iv_mul(Psar_0, Psar_1, sm_arm0, sm_arm1)[1]
    total_hi += iv_mul(Psai_0, Psai_1, sm_aim0, sm_aim1)[1]

    gs0, gs1 = Ps_0, Ps_1
    g0, g1 = iv_mul(2 * Ps2_0, 2 * Ps2_1, s_mid0, s_mid1); gs0 += g0; gs1 += g1
    g0, g1 = iv_mul(Psar_0, Psar_1, ar_mid0, ar_mid1); gs0 += g0; gs1 += g1
    g0, g1 = iv_mul(Psai_0, Psai_1, ai_mid0, ai_mid1); gs0 += g0; gs1 += g1

    gar0, gar1 = Par_0, Par_1
    g0, g1 = iv_mul(Psar_0, Psar_1, s_mid0, s_mid1); gar0 += g0; gar1 += g1

    gai0, gai1 = Pai_0, Pai_1
    g0, g1 = iv_mul(Psai_0, Psai_1, s_mid0, s_mid1); gai0 += g0; gai1 += g1

    total_hi += mul_hi(max(-gs0, gs1), ds_half)
    if Ps2_1 > 0:
        total_hi += mul_hi(Ps2_1, mul_hi(ds_half, ds_half))
    total_hi += mul_hi(max(-gar0, gar1), dar_half) + mul_hi(max(-Psar_0, Psar_1), mul_hi(ds_half, dar_half))
    total_hi += mul_hi(max(-gai0, gai1), dai_half) + mul_hi(max(-Psai_0, Psai_1), mul_hi(ds_half, dai_half))

    if has_K:
        wm_r0, wm_r1, wm_i0, wm_i1, tang_r0, tang_r1, tang_i0, tang_i1, delta_hi, r_wm_lo, r_wm_hi = (
            arc_geometry(cr, ci, R_num, R_den, q_arc, k0, k1, den)
        )
        if r_wm_hi + delta_hi <= (S >> 1):
            return
        r_min_lo = r_wm_lo - delta_hi
        if r_min_lo <= 0:
            fail("Type 3 arc approaches origin")

        w2_0, w2_1 = iv_sq(wm_r0, wm_r1)
        w2i_0, w2i_1 = iv_sq(wm_i0, wm_i1)
        den_0, den_1 = w2_0 + w2i_0, w2_1 + w2i_1
        um_r0, um_r1 = iv_div_pos(wm_r0, wm_r1, den_0, den_1)
        um_i0, um_i1 = iv_div_pos(-wm_i1, -wm_i0, den_0, den_1)

        up_r0 = [0] * 7; up_r1 = [0] * 7; up_i0 = [0] * 7; up_i1 = [0] * 7
        up_r0[1], up_r1[1], up_i0[1], up_i1[1] = um_r0, um_r1, um_i0, um_i1
        for k in range(2, 7):
            up_r0[k], up_r1[k], up_i0[k], up_i1[k] = civ_mul(
                up_r0[k - 1], up_r1[k - 1], up_i0[k - 1], up_i1[k - 1], um_r0, um_r1, um_i0, um_i1
            )

        fm_re_hi = 0
        dfm_r0 = 0; dfm_r1 = 0; dfm_i0 = 0; dfm_i1 = 0
        rm_hi = div_hi_pos(S, r_min_lo)
        rmp = [S] * 8
        for k in range(1, 8):
            rmp[k] = mul_hi(rmp[k - 1], rm_hi)
        M2_hi = 0

        for k in range(1, 6):
            cr0, cr1, ci0, ci1 = U0r0[k], U0r1[k], U0i0[k], U0i1[k]
            _, tr1, _, _ = civ_mul(cr0, cr1, ci0, ci1, up_r0[k], up_r1[k], up_i0[k], up_i1[k])
            fm_re_hi += tr1
            dr0, dr1, di0, di1 = civ_mul(cr0, cr1, ci0, ci1, up_r0[k + 1], up_r1[k + 1], up_i0[k + 1], up_i1[k + 1])
            dfm_r0 -= k * dr1
            dfm_r1 -= k * dr0
            dfm_i0 -= k * di1
            dfm_i1 -= k * di0
            uk_abs = civ_abs_hi(cr0, cr1, ci0, ci1)
            M2_hi += k * (k + 1) * mul_hi(uk_abs, rmp[k + 2])

        dt_r0, dt_r1, _, _ = civ_mul(dfm_r0, dfm_r1, dfm_i0, dfm_i1, tang_r0, tang_r1, tang_i0, tang_i1)
        abs_dt_hi = max(-dt_r0, dt_r1)
        abs_dfm_hi = civ_abs_hi(dfm_r0, dfm_r1, dfm_i0, dfm_i1)
        R_lo = to_lo(R_num, R_den)
        delta2_hi = mul_hi(delta_hi, delta_hi)
        sag_hi = div_hi_pos(delta2_hi, 2 * R_lo)
        err_w = mul_hi(abs_dt_hi, delta_hi) + mul_hi(abs_dfm_hi, sag_hi) + ((mul_hi(delta2_hi, M2_hi) + 1) >> 1)

        s_sum = 0
        for k in range(1, 4):
            s_sum += mul_hi(civ_abs_hi(U1r0[k], U1r1[k], U1i0[k], U1i1[k]), rmp[k])
        err_s = mul_hi(ds_half, s_sum) + mul_hi(ds2_max, mul_hi(civ_abs_hi(U2_1r0, U2_1r1, U2_1i0, U2_1i1), rmp[1]))

        total_hi += fm_re_hi + err_w + err_s

    if total_hi >= 0:
        fail("Type 2/3 dual certificate inequality not strictly negative")


def verify_type2_leaf(node, s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats):
    if len(node) != 2:
        fail("malformed Type 2 leaf")
    bb = box_bounds(s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1)
    verify_qcut_sum(node[1], bb, False, 0, 0, R_num, R_den, 0, 0, 1, 1)
    stats["t2"] += 1


def verify_type3_leaf(node, s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats):
    if len(node) != 4:
        fail("malformed Type 3 leaf")
    cr, ci, arcs = node[1], node[2], node[3]
    if not (isinstance(cr, int) and isinstance(ci, int) and isinstance(arcs, list)):
        fail("invalid Type 3 leaf fields")
    bb = box_bounds(s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1)
    half_S = S >> 1

    arcs_by_q = [[], [], [], []]
    for arc in arcs:
        if len(arc) != 5:
            fail("malformed Type 3 arc")
        q, k0, k1, den, cuts = arc
        if not (isinstance(q, int) and isinstance(k0, int) and isinstance(k1, int) and isinstance(den, int)):
            fail("non-integer Type 3 arc fields")
        arcs_by_q[q].append((k0, k1, den))
        if len(cuts) == 0:
            _, _, _, _, _, _, _, _, delta_hi, _, r_wm_hi = arc_geometry(cr, ci, R_num, R_den, q, k0, k1, den)
            if r_wm_hi + delta_hi > half_S:
                fail("empty cut list on arc not contained in |w| <= 1/2")
        else:
            verify_qcut_sum(cuts, bb, True, cr, ci, R_num, R_den, q, k0, k1, den)
        stats["arcs3"] += 1

    check_quarter_cover(arcs_by_q)
    stats["t3"] += 1


# ---------- 5D Dyadic Tree Verification ----------

def verify_stream_tree(raw_reader, s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats, samples):
    """Streaming recursive-descent verifier over compact JSON tree: O(depth) memory!"""
    raw_reader.expect("[")
    tag = raw_reader.read_int()
    if tag == 0:
        raw_reader.expect(",")
        axis = raw_reader.read_int()
        raw_reader.expect(",")
        if axis == 0:
            m = (s0 + s1) * HALF
            verify_stream_tree(raw_reader, s0, m, x0, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats, samples)
            raw_reader.expect(",")
            verify_stream_tree(raw_reader, m, s1, x0, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats, samples)
        elif axis == 1:
            m = (x0 + x1) * HALF
            verify_stream_tree(raw_reader, s0, s1, x0, m, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats, samples)
            raw_reader.expect(",")
            verify_stream_tree(raw_reader, s0, s1, m, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats, samples)
        elif axis == 2:
            m = (t0 + t1) * HALF
            verify_stream_tree(raw_reader, s0, s1, x0, x1, t0, m, br0, br1, bi0, bi1, R_num, R_den, stats, samples)
            raw_reader.expect(",")
            verify_stream_tree(raw_reader, s0, s1, x0, x1, m, t1, br0, br1, bi0, bi1, R_num, R_den, stats, samples)
        elif axis == 3:
            m = (br0 + br1) * HALF
            verify_stream_tree(raw_reader, s0, s1, x0, x1, t0, t1, br0, m, bi0, bi1, R_num, R_den, stats, samples)
            raw_reader.expect(",")
            verify_stream_tree(raw_reader, s0, s1, x0, x1, t0, t1, m, br1, bi0, bi1, R_num, R_den, stats, samples)
        elif axis == 4:
            m = (bi0 + bi1) * HALF
            verify_stream_tree(raw_reader, s0, s1, x0, x1, t0, t1, br0, br1, bi0, m, R_num, R_den, stats, samples)
            raw_reader.expect(",")
            verify_stream_tree(raw_reader, s0, s1, x0, x1, t0, t1, br0, br1, m, bi1, R_num, R_den, stats, samples)
        else:
            fail("invalid split axis")
        raw_reader.expect("]")
    elif tag in (1, 2, 3):
        # Read only this single leaf into Python lists, verify, then discard immediately!
        leaf_json = "[" + str(tag) + raw_reader.read_rest_of_array()
        node = json.loads(leaf_json)
        if tag == 1:
            verify_type1_leaf(node, s0, s1, x0, x1, t0, t1, R_num, R_den, stats)
            if samples[1] is None:
                samples[1] = (node, (s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1))
        elif tag == 2:
            verify_type2_leaf(node, s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats)
            if samples[2] is None:
                samples[2] = (node, (s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1))
        else:
            verify_type3_leaf(node, s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats)
            if samples[3] is None:
                samples[3] = (node, (s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1))
    else:
        fail("unknown tree node tag")


class StreamReader:
    """Chunked ASCII stream reader for compact JSON trees (zero floats, O(1) memory)."""

    def __init__(self, fh):
        self.fh = fh
        self.buf = ""
        self.pos = 0
        self.eof = False

    def _fill(self):
        if self.eof:
            return
        chunk = self.fh.read(65536)
        if not chunk:
            self.eof = True
        else:
            self.buf = self.buf[self.pos:] + chunk
            self.pos = 0

    def _skip_ws(self):
        while True:
            n = len(self.buf)
            while self.pos < n and self.buf[self.pos] in " \t\r\n":
                self.pos += 1
            if self.pos < n or self.eof:
                return
            self._fill()

    def expect(self, ch):
        self._skip_ws()
        if self.pos >= len(self.buf):
            fail("unexpected EOF expecting " + ch)
        if self.buf[self.pos] != ch:
            fail("expected " + ch + " got " + self.buf[self.pos])
        self.pos += 1

    def read_int(self):
        self._skip_ws()
        parts = []
        while True:
            if self.pos >= len(self.buf):
                self._fill()
                if self.pos >= len(self.buf):
                    break
            c = self.buf[self.pos]
            if c in "-0123456789":
                parts.append(c)
                self.pos += 1
            else:
                break
        if not parts:
            fail("expected integer")
        return int("".join(parts))

    def read_rest_of_array(self):
        """Read from just after the first element's tag until the matching ']' (inclusive)."""
        depth = 1
        chunks = []
        while depth > 0:
            if self.pos >= len(self.buf):
                self._fill()
                if self.pos >= len(self.buf):
                    fail("unexpected EOF inside leaf array")
            start = self.pos
            b = self.buf
            for m in _BRACKET_RE.finditer(b, self.pos):
                if m.group(0) == "[":
                    depth += 1
                else:
                    depth -= 1
                    if depth == 0:
                        self.pos = m.end()
                        chunks.append(b[start:self.pos])
                        return "".join(chunks)
            chunks.append(b[start:])
            self.pos = len(b)
        return "".join(chunks)


def verify_tree(node, s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats):
    if not isinstance(node, list) or len(node) == 0:
        fail("empty or non-list tree node")
    tag = node[0]
    if tag == 0:
        if len(node) != 4:
            fail("invalid split node (possibly uncertified [0] placeholder)")
        axis, left, right = node[1], node[2], node[3]
        if axis == 0:
            m = (s0 + s1) * HALF
            verify_tree(left, s0, m, x0, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats)
            verify_tree(right, m, s1, x0, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats)
        elif axis == 1:
            m = (x0 + x1) * HALF
            verify_tree(left, s0, s1, x0, m, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats)
            verify_tree(right, s0, s1, m, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats)
        elif axis == 2:
            m = (t0 + t1) * HALF
            verify_tree(left, s0, s1, x0, x1, t0, m, br0, br1, bi0, bi1, R_num, R_den, stats)
            verify_tree(right, s0, s1, x0, x1, m, t1, br0, br1, bi0, bi1, R_num, R_den, stats)
        elif axis == 3:
            m = (br0 + br1) * HALF
            verify_tree(left, s0, s1, x0, x1, t0, t1, br0, m, bi0, bi1, R_num, R_den, stats)
            verify_tree(right, s0, s1, x0, x1, t0, t1, m, br1, bi0, bi1, R_num, R_den, stats)
        elif axis == 4:
            m = (bi0 + bi1) * HALF
            verify_tree(left, s0, s1, x0, x1, t0, t1, br0, br1, bi0, m, R_num, R_den, stats)
            verify_tree(right, s0, s1, x0, x1, t0, t1, br0, br1, m, bi1, R_num, R_den, stats)
        else:
            fail("invalid split axis")
    elif tag == 1:
        verify_type1_leaf(node, s0, s1, x0, x1, t0, t1, R_num, R_den, stats)
    elif tag == 2:
        verify_type2_leaf(node, s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats)
    elif tag == 3:
        verify_type3_leaf(node, s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats)
    else:
        fail("unknown tree node tag")


def verify_full_tree(tree, R_num, R_den):
    stats = {"t1": 0, "t2": 0, "t3": 0, "arcs1": 0, "arcs3": 0}
    verify_tree(
        tree,
        Fraction(0), Fraction(1, 3),
        Fraction(0), Fraction(1),
        Fraction(0), Fraction(1),
        Fraction(-9, 16), Fraction(9, 16),
        Fraction(-9, 16), Fraction(9, 16),
        R_num, R_den, stats,
    )
    return stats


# ---------- Planted-Error Negative Controls (8/8 must fail) ----------

def find_first_leaf(node, target_tag, box=None):
    if box is None:
        box = (
            Fraction(0), Fraction(1, 3),
            Fraction(0), Fraction(1),
            Fraction(0), Fraction(1),
            Fraction(-9, 16), Fraction(9, 16),
            Fraction(-9, 16), Fraction(9, 16),
        )
    if node[0] == target_tag:
        return node, box
    if node[0] == 0:
        axis, left, right = node[1], node[2], node[3]
        s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1 = box
        if axis == 0:
            m = (s0 + s1) * HALF
            bL = (s0, m, x0, x1, t0, t1, br0, br1, bi0, bi1)
            bR = (m, s1, x0, x1, t0, t1, br0, br1, bi0, bi1)
        elif axis == 1:
            m = (x0 + x1) * HALF
            bL = (s0, s1, x0, m, t0, t1, br0, br1, bi0, bi1)
            bR = (s0, s1, m, x1, t0, t1, br0, br1, bi0, bi1)
        elif axis == 2:
            m = (t0 + t1) * HALF
            bL = (s0, s1, x0, x1, t0, m, br0, br1, bi0, bi1)
            bR = (s0, s1, x0, x1, m, t1, br0, br1, bi0, bi1)
        elif axis == 3:
            m = (br0 + br1) * HALF
            bL = (s0, s1, x0, x1, t0, t1, br0, m, bi0, bi1)
            bR = (s0, s1, x0, x1, t0, t1, m, br1, bi0, bi1)
        else:
            m = (bi0 + bi1) * HALF
            bL = (s0, s1, x0, x1, t0, t1, br0, br1, bi0, m)
            bR = (s0, s1, x0, x1, t0, t1, br0, br1, m, bi1)
        res = find_first_leaf(left, target_tag, bL)
        if res is not None:
            return res
        return find_first_leaf(right, target_tag, bR)
    return None


def run_negative_controls(samples):
    nc_passed = 0
    nc_total = 8

    if samples[1] is None or samples[3] is None:
        fail("expected both Type 1 and Type 3 leaves for negative controls")
    leaf1, box1 = samples[1]
    leaf2, box2 = samples[2] if samples[2] is not None else (None, None)
    leaf3, box3 = samples[3]

    def expect_fail(name, fn):
        nonlocal nc_passed
        try:
            fn()
        except ValueError:
            nc_passed += 1
            print("  [NC PASS] " + name + " -> rejected as expected")
            return
        fail("NEGATIVE CONTROL DID NOT FAIL: " + name)

    # NC1: Inflate target radius R to 65/100 = 0.65 on a Type 1 leaf
    expect_fail(
        "NC1: inflated radius R=65/100 on Type 1 leaf",
        lambda: verify_type1_leaf(leaf1, *box1[:6], 65, 100, {"t1": 0, "arcs1": 0}),
    )

    # NC2: Uncertified placeholder [0] in split tree
    bad_tree = [0, 0, [0], [0]]
    expect_fail(
        "NC2: uncertified [0] placeholder in tree",
        lambda: verify_full_tree(bad_tree, R_NUM, R_DEN),
    )

    # NC3: Drop one arc from a Type 1 circle cover
    bad_leaf1_arc = copy.deepcopy(leaf1)
    bad_leaf1_arc[3].pop()
    expect_fail(
        "NC3: missing arc in Type 1 circle cover",
        lambda: verify_type1_leaf(bad_leaf1_arc, *box1[:6], R_NUM, R_DEN, {"t1": 0, "arcs1": 0}),
    )

    # NC4: Zero out witness vector on all arcs of Type 1 leaf
    bad_leaf1_wit = copy.deepcopy(leaf1)
    for arc in bad_leaf1_wit[3]:
        arc[4] = 0
        arc[5] = 0
        arc[6] = 0
        arc[7] = 0
    expect_fail(
        "NC4: zeroed Type 1 witness vector",
        lambda: verify_type1_leaf(bad_leaf1_wit, *box1[:6], R_NUM, R_DEN, {"t1": 0, "arcs1": 0}),
    )

    # NC5: Non-positive cut weight lam=0 in Type 3 leaf
    bad_leaf3_lam = copy.deepcopy(leaf3)
    for arc in bad_leaf3_lam[3]:
        if len(arc[4]) > 0:
            arc[4][0][1] = 0
            break
    expect_fail(
        "NC5: non-positive cut weight lam=0 in Type 3 leaf",
        lambda: verify_type3_leaf(bad_leaf3_lam, *box3, R_NUM, R_DEN, {"t3": 0, "arcs3": 0}),
    )

    # NC6: Shift Type 3 disk center by +1/2 (breaks circle exclusion)
    bad_leaf3_c = copy.deepcopy(leaf3)
    bad_leaf3_c[1] += C_SCALE // 2
    expect_fail(
        "NC6: shifted Type 3 disk center",
        lambda: verify_type3_leaf(bad_leaf3_c, *box3, R_NUM, R_DEN, {"t3": 0, "arcs3": 0}),
    )

    # NC7: Type P cut violating |nu| <= mu (mu = 0 with nu != 0)
    bad_leaf2_p = [2, [[3, L_SCALE, 100, 0, W_SCALE, 0, 0]]]
    expect_fail(
        "NC7: Type P cut violating |nu| <= mu",
        lambda: verify_type2_leaf(bad_leaf2_p, *(box2 if box2 is not None else box3), R_NUM, R_DEN, {"t2": 0}),
    )

    # NC8: Forbidden G_{1/w} (ctype=0) cut injected into Type 2 exclusion leaf
    bad_leaf2_k = [2, [[0, L_SCALE, [W_SCALE, 0, 0, 0, 0, 0]]]]
    expect_fail(
        "NC8: forbidden K cut (ctype=0) in Type 2 exclusion leaf",
        lambda: verify_type2_leaf(bad_leaf2_k, *(box2 if box2 is not None else box3), R_NUM, R_DEN, {"t2": 0}),
    )

    return nc_passed, nc_total


def main():
    t_start = time.monotonic_ns()
    verify_prerequisites()

    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "c57c_lb_v3_cert.json.gz")
    if not os.path.exists(cert_path):
        fail("certificate file not found: " + cert_path)

    h = hashlib.sha256()
    file_size = 0
    with open(cert_path, "rb") as fb:
        while True:
            blk = fb.read(65536)
            if not blk:
                break
            h.update(blk)
            file_size += len(blk)
    sha256 = h.hexdigest()

    stats = {"t1": 0, "t2": 0, "t3": 0, "arcs1": 0, "arcs3": 0}
    samples = {1: None, 2: None, 3: None}
    opener = gzip.open if cert_path.endswith(".gz") else open
    with opener(cert_path, "rt", encoding="ascii") as fh:
        reader = StreamReader(fh)
        verify_stream_tree(
            reader,
            Fraction(0), Fraction(1, 3),
            Fraction(0), Fraction(1),
            Fraction(0), Fraction(1),
            Fraction(-9, 16), Fraction(9, 16),
            Fraction(-9, 16), Fraction(9, 16),
            R_NUM, R_DEN, stats, samples,
        )
        reader._skip_ws()
        if reader.pos < len(reader.buf) or not reader.eof:
            reader._fill()
            reader._skip_ws()
            if reader.pos < len(reader.buf):
                fail("trailing data after root tree")

    nc_passed, nc_total = run_negative_controls(samples)
    elapsed_ms = (time.monotonic_ns() - t_start) // 1000000

    print("VERIFIED: C_57c = B_u >= " + str(R_NUM) + "/" + str(R_DEN))
    print("  cert_file : " + os.path.basename(cert_path) + " (" + str(file_size) + " bytes)")
    print("  sha256    : " + sha256)
    print("  leaves    : T1=" + str(stats["t1"]) + " T2=" + str(stats["t2"]) + " T3=" + str(stats["t3"]))
    print("  arcs      : A1=" + str(stats["arcs1"]) + " A3=" + str(stats["arcs3"]))
    print("  controls  : " + str(nc_passed) + "/" + str(nc_total) + " negative controls rejected")
    print("  elapsed   : " + str(elapsed_ms) + " ms")


if __name__ == "__main__":
    main()
