#!/usr/bin/env python3
"""Exact-arithmetic audit of the comparison numbers in CANDIDATE_REPORT.md and
PRIOR_ART_SPIN_LIQUIDS.md.  Fraction + integer square roots only (radicals are enclosed in
rational intervals of width 10^-40).  No floating point.
"""
import math
import sys
from fractions import Fraction as F

PREC = 10 ** 40


def sqrt_iv(r):
    r = F(r)
    if r < 0:
        raise SystemExit("negative radicand")
    lo = F(math.isqrt(r.numerator * PREC * PREC // r.denominator), PREC)
    return lo, lo + F(1, PREC)


def dec(x, places):
    s = 10 ** places
    q, rem = divmod(x.numerator * s, x.denominator)
    if 2 * rem >= x.denominator:
        q += 1
    sign = "-" if q < 0 else ""
    q = abs(q)
    return "%s%d.%0*d" % (sign, q // s, places, q % s)


def dec_iv(iv, places):
    a, b = dec(iv[0], places), dec(iv[1], places)
    if a != b:
        raise SystemExit("rounding ambiguous at %d places" % places)
    return a


def mid(iv):
    return (iv[0] + iv[1]) / 2


def report(label, ok):
    print("%-118s %s" % (label, "OK" if ok else "MISMATCH"))
    return ok


# exact lower endpoints (independently re-verified by independent_spin_liquids_recheck.py)
L = {
    ("ss", F(1, 2)): F(-3, 8), ("ss", F(27, 40)): F(-797569, 2000000), ("ss", F(7, 10)): F(-4117097, 10000000),
    ("ss", F(3, 4)): F(-4403443, 10000000), ("ss", F(39, 50)): F(-1145837, 2500000),
    ("ss", F(4, 5)): F(-2356013, 5000000), ("ss", F(17, 20)): F(-1258921, 2500000),
    ("ss", F(1)): F(-3024267, 5000000),
    ("tri", F(0)): F(-1172459, 2000000), ("tri", F(3, 50)): F(-2811713, 5000000),
    ("tri", F(1, 10)): F(-5517897, 10000000), ("tri", F(1, 8)): F(-2737231, 5000000),
    ("tri", F(3, 20)): F(-5441961, 10000000), ("tri", F(1, 5)): F(-5435389, 10000000),
}
U = {
    ("ss", F(1, 2)): F(-3, 8), ("ss", F(27, 40)): F(-3, 8), ("ss", F(7, 10)): F(-3, 8),
    ("ss", F(3, 4)): F(-22626850600870373, 57372452352647392),
    ("ss", F(39, 50)): F(-138677983731367151, 337526581522514600),
    ("ss", F(4, 5)): F(-27505595348473357, 65193655480523760),
    ("ss", F(17, 20)): F(-109056282336921341, 242531161730150720),
    ("ss", F(1)): F(-401585779135197, 752341099073912),
    ("tri", F(0)): F(-11073231996762909, 22980532929861824),
    ("tri", F(3, 50)): F(-2715525183651544847, 5715716422313731200),
    ("tri", F(1, 10)): F(-481117658564393699, 1020738212635670400),
    ("tri", F(1, 8)): F(-51251213969614853, 109207465621097984),
    ("tri", F(3, 20)): F(-419754969486366971, 897880873315639040),
    ("tri", F(1, 5)): F(-46554096669930321, 100205211361943840),
}

ok = True
print("== 1. report table width column (rounded to nearest, 6 dp) ==")
width_table = {("ss", F(1, 2)): "0", ("ss", F(27, 40)): "0.023785", ("ss", F(7, 10)): "0.036710",
               ("ss", F(3, 4)): "0.045959", ("ss", F(39, 50)): "0.047469", ("ss", F(4, 5)): "0.049297",
               ("ss", F(17, 20)): "0.053910", ("ss", F(1)): "0.071072", ("tri", F(0)): "0.104377",
               ("tri", F(3, 50)): "0.087245", ("tri", F(1, 10)): "0.080447", ("tri", F(1, 8)): "0.078145",
               ("tri", F(3, 20)): "0.076701", ("tri", F(1, 5)): "0.078951"}
for k, s in width_table.items():
    w = U[k] - L[k]
    got = "0" if w == 0 else dec(w, 6)
    tie = (w * 10 ** 6 * 2).denominator == 1 and w != 0
    ok &= report("width %s %s = %s -> %s (table %s)%s" % (k[0], k[1], w if w.denominator < 10 ** 8 else "...", got, s,
                                                         " [exact half-way tie, half-up]" if tie else ""), got == s)

print("== 2. SS comparison line B_a(g) = -3/8 - 0.673529 max(0, g-a) ==")
slope = F(673529, 10 ** 6)
a1, a2 = F(657072465, 10 ** 9), F(655062, 10 ** 6)
ledger = {F(1, 2): ("-0.375", "-0.375"), F(27, 40): ("-0.387074715", "-0.388428821"),
          F(7, 10): ("-0.403912940", "-0.405267046"), F(3, 4): ("-0.437589390", "-0.438943496"),
          F(39, 50): ("-0.457795260", "-0.459149366"), F(4, 5): ("-0.471265840", "-0.472619946"),
          F(17, 20): ("-0.504942290", "-0.506296396"), F(1): ("-0.605971640", "-0.607325746")}
report_col = {F(1, 2): "-0.3750000", F(27, 40): "-0.3870747", F(7, 10): "-0.4039129", F(3, 4): "-0.4375894",
              F(39, 50): "-0.4577953", F(4, 5): "-0.4712658", F(17, 20): "-0.5049423", F(1): "-0.6059716"}
tags_claimed = {F(1, 2): "N0", F(27, 40): "N0", F(7, 10): "N0", F(3, 4): "N0", F(39, 50): "N0",
                F(4, 5): "N1", F(17, 20): "N1", F(1): "N1"}


def B(g, a):
    return F(-3, 8) - slope * max(F(0), g - a)


for g, (s1, s2) in ledger.items():
    b1, b2 = B(g, a1), B(g, a2)
    m1 = s1 if g == F(1, 2) else dec(b1, 9)
    m2 = s2 if g == F(1, 2) else dec(b2, 9)
    ok &= report("B_a1(%s) = %s (ledger %s); B_a2 = %s (ledger %s); report col %s vs %s"
                 % (g, dec(b1, 9), s1, dec(b2, 9), s2, dec(b1, 7), report_col[g]),
                 (g == F(1, 2) or (m1 == s1 and m2 == s2)) and dec(b1, 7) == report_col[g])
    lo = L[("ss", g)]
    if g == F(1, 2):
        tag = "N0"
    else:
        tag = "N1" if lo > b1 else "N0"
    margin = lo - b1
    eps_star = (F(-3, 8) - lo) / (g - a1) if g > a1 else None
    a_star = g - (F(-3, 8) - lo) / slope
    ok &= report("  g=%s L=%s margin vs strongest line %s -> tag %s (claimed %s); square bound breaking tag: > %s; dimer anchor breaking tag: > %s"
                 % (g, dec(lo, 7), dec(margin, 8), tag, tags_claimed[g],
                    dec(-eps_star, 7) if eps_star else "n/a", dec(a_star, 7)), tag == tags_claimed[g])
    if g == F(39, 50):
        ok &= report("  g=0.78 vs less aggressive anchor 0.655062: L beats it: %s" % (lo > b2), lo > b2)

print("== 3. Su curve, tangent interpolation, triangular tags ==")
x_a = (F(9), F(2))  # x_a = (9 - 2 sqrt6)/57


def su(x):
    x = F(x)
    s6 = sqrt_iv(6)
    xa_lo, xa_hi = (9 - 2 * s6[1]) / 57, (9 - 2 * s6[0]) / 57
    if x <= xa_lo:
        s = sqrt_iv(121 * x * x - 50 * x + 5)
        f = lambda r: F(-3, 4) + (11 * x - 2 + r) / 2 + 3 * x / 4
        return (f(s[0]), f(s[1]))
    if x >= xa_hi:
        s = sqrt_iv(61 * x * x - 30 * x + 5)
        f = lambda r: -3 * (1 + 5 * x + r) / 16
        return (f(s[1]), f(s[0]))
    raise SystemExit("x too close to branch point")


s6 = sqrt_iv(6)
xa = ((9 - 2 * s6[1]) / 57, (9 - 2 * s6[0]) / 57)
x0 = mid(xa)
s_first = sqrt_iv(121 * x0 * x0 - 50 * x0 + 5)
s_second = sqrt_iv(61 * x0 * x0 - 30 * x0 + 5)
b_first = F(-3, 4) + (11 * x0 - 2 + mid(s_first)) / 2 + 3 * x0 / 4
b_second = -3 * (1 + 5 * x0 + mid(s_second)) / 16
ok &= report("branch point x_a = %s; branches agree there to %s" % (dec(x0, 10), dec(abs(b_first - b_second), 12)),
             abs(b_first - b_second) < F(1, 10 ** 20))
s141 = sqrt_iv(141)
closed = (-(39 + 3 * s141[1]) / 128, -(39 + 3 * s141[0]) / 128)
b18 = su(F(1, 8))
ok &= report("b(1/8) = %s equals -(39+3 sqrt141)/128 = %s" % (dec_iv(b18, 12), dec_iv(closed, 12)),
             abs(mid(b18) - mid(closed)) < F(1, 10 ** 30))
ok &= report("b(1/5) = %s equals -3/5" % dec_iv(su(F(1, 5)), 12), abs(mid(su(F(1, 5))) + F(3, 5)) < F(1, 10 ** 30))
s5 = sqrt_iv(5)
xstar = ((45 - 10 * s5[1]) / 183, (45 - 10 * s5[0]) / 183)
bmax = (-(51 + 9 * s5[1]) / 122, -(51 + 9 * s5[0]) / 122)
ok &= report("second-branch maximum at x* = %s in [x_a, 1/5]: value %s = -(51+9 sqrt5)/122 < -0.58; b(x*) = %s"
             % (dec_iv(xstar, 10), dec_iv(bmax, 10), dec_iv(su(mid(xstar)), 10)),
             xa[1] < xstar[0] and xstar[1] < F(1, 5) and bmax[1] < F(-58, 100)
             and abs(mid(su(mid(xstar))) - mid(bmax)) < F(1, 10 ** 20))
A = F(-568440, 10 ** 6)
R = -16 * A / 3 - 1


def h(t):
    s = sqrt_iv(61 * t * t - 30 * t + 5)
    return ((5 - 15 * t) / s[1] - R, (5 - 15 * t) / s[0] - R)


lo_t, hi_t = F(12, 100), F(17, 100)
ok &= report("tangent equation brackets: h(0.12)>0>h(0.17)", h(lo_t)[0] > 0 and h(hi_t)[1] < 0)
for _ in range(110):
    m = (lo_t + hi_t) / 2
    hv = h(m)
    if hv[0] > 0:
        lo_t = m
    elif hv[1] < 0:
        hi_t = m
    else:
        break
t = (lo_t + hi_t) / 2
ok &= report("tangent point t = %s (ledger 0.1451088933)" % dec(t, 12), dec(t, 10) == "0.1451088933")
bt = mid(su(t))
line_slope = (bt - A) / t
interp = lambda x: A + x * line_slope if x <= t else mid(su(x))
tri_ledger = {F(0): ("-0.631966011", "-0.568440000"), F(3, 50): ("-0.594679553", "-0.574916330"),
              F(1, 10): ("-0.584165520", "-0.579233883"), F(1, 8): ("-0.582992393", "-0.581932353"),
              F(3, 20): ("-0.584698728", "-0.584698728"), F(1, 5): ("-0.600000000", "-0.600000000")}
tri_report = {F(0): "-0.5684400", F(3, 50): "-0.5749163", F(1, 10): "-0.5792339", F(1, 8): "-0.5819324",
              F(3, 20): "-0.5846987", F(1, 5): "-0.6000000"}
tri_tags = {F(0): "N0", F(3, 50): "N2", F(1, 10): "N2", F(1, 8): "N2", F(3, 20): "N2", F(1, 5): "N2"}
for q, (s_su, s_int) in tri_ledger.items():
    bq = mid(su(q))
    iq = interp(q)
    # the comparison is the larger of the two valid lower bounds
    comp = max(bq, iq)
    lo = L[("tri", q)]
    tag = "N0" if lo <= comp else "N2"
    ok &= report("q=%s Su %s (ledger %s) interp %s (ledger %s, report %s/%s) L=%s tag %s (claimed %s)"
                 % (q, dec(bq, 9), s_su, dec(comp, 9), s_int, dec(comp, 7), tri_report[q], dec(lo, 7), tag, tri_tags[q]),
                 dec(bq, 9) == s_su and dec(comp, 9) == s_int and dec(comp, 7) == tri_report[q] and tag == tri_tags[q])
ok &= report("improvement at 1/8 over interpolated comparator = %s (report: about 0.03448615)"
             % dec(L[("tri", F(1, 8))] - interp(F(1, 8)), 8), dec(L[("tri", F(1, 8))] - interp(F(1, 8)), 8) == "0.03448615")
ok &= report("margin at g=0.80 = %s (report: 0.00006324)" % dec(L[("ss", F(4, 5))] - B(F(4, 5), a1), 8),
             dec(L[("ss", F(4, 5))] - B(F(4, 5), a1), 8) == "0.00006324")
ok &= report("chord A -> b(1/5) at 0.06 = %s beats Su %s" % (dec(A + F(3, 50) * (F(-3, 5) - A) / F(1, 5), 9),
                                                          dec(mid(su(F(3, 50))), 9)),
             A + F(3, 50) * (F(-3, 5) - A) / F(1, 5) > mid(su(F(3, 50))))
minL = min(L[("tri", q)] for q in (F(3, 50), F(1, 10), F(1, 8), F(3, 20), F(1, 5)))
ok &= report("min positive-q L = %s > A = -0.568440 (adjacent chords stay above A on [0.06,0.20])" % dec(minL, 7), minL > A)
# alternative implied comparator: Y >= A per site and Z = three NN triangular sublattices >= A per site
for q in (F(3, 50), F(1, 5)):
    ok &= report("Anderson-sublattice comparator A(1+q) at q=%s = %s is weaker than L" % (q, dec(A * (1 + q), 7)),
                 A * (1 + q) < L[("tri", q)])
# robustness: a valid q=0 bound can never exceed the true e0(0) ~ -0.5517; even A' = -0.5516 keeps 0.06 an improvement
Ap = F(-5516, 10 ** 4)
Rp = -16 * Ap / 3 - 1


def hp(tt):
    s = sqrt_iv(61 * tt * tt - 30 * tt + 5)
    return ((5 - 15 * tt) / s[1] - Rp, (5 - 15 * tt) / s[0] - Rp)


lo2, hi2 = F(10, 100), F(19, 100)
for _ in range(100):
    m = (lo2 + hi2) / 2
    hv = hp(m)
    if hv[0] > 0:
        lo2 = m
    elif hv[1] < 0:
        hi2 = m
    else:
        break
tp = (lo2 + hi2) / 2
val = Ap + F(3, 50) * (mid(su(tp)) - Ap) / tp
ok &= report("hypothetical q=0 anchor -0.5516 (~true e0): tangent line at 0.06 = %s still below L=%s"
             % (dec(val, 7), dec(L[("tri", F(3, 50))], 7)), val < L[("tri", F(3, 50))])

print("== 4. unit conventions ==")
ok &= report("SS: dimer singlet -3/4 per dimer, 1/2 dimer per site -> -3/8 per site", F(-3, 4) / 2 == F(-3, 8))
ok &= report("triangle Anderson bound per site -3(1+q)/4: triangle min sum S.S = -3/4, 2 triangles/site per shell, each bond in 1 up-triangle",
             F(-3, 4) * 2 / 2 == F(-3, 4))
ok &= report("sigma.sigma normalisation would multiply energies by 4", F(1, 4) * 4 == 1)
print("")
print("RESULT %s" % ("ALL LITERATURE NUMBERS CONSISTENT" if ok else "MISMATCHES FOUND"))
sys.exit(0 if ok else 1)
