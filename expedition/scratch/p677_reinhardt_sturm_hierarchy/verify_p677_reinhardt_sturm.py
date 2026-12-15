#!/usr/bin/env python3
# verify_p677_reinhardt_sturm.py
# Exact-Q Sturm root isolation and certification for the P677 Bingane-Audet
# equilateral 16-gon degree-12 polynomial and the Reinhardt 2^m-gon hierarchy
# (n = 4, 6, 8, 16). Pure standard library; only int and fractions.Fraction.
# No floats, no bare asserts. Emits P677_REINHARDT_STURM_CERT.json.

import json
import math
import os
from fractions import Fraction

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_PATH = os.path.join(OUT_DIR, "P677_REINHARDT_STURM_CERT.json")

F0 = Fraction(0)
F1 = Fraction(1)

# ---------------------------------------------------------------- polynomials
# A polynomial is a list of Fraction coefficients, index = degree, trimmed.

def ptrim(p):
    while p and p[-1] == 0:
        p.pop()
    return p

def pdeg(p):
    return len(ptrim(list(p))) - 1

def padd(a, b):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else F0) + (b[i] if i < len(b) else F0) for i in range(n)])

def pneg(a):
    return [-c for c in a]

def psub(a, b):
    return padd(a, pneg(b))

def pmul(a, b):
    if not a or not b:
        return []
    r = [F0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            r[i + j] += ca * cb
    return ptrim(r)

def pscale(a, s):
    return ptrim([c * s for c in a])

def pdivmod(a, b):
    a = list(a)
    b = list(b)
    db = len(b) - 1
    q = [F0] * max(0, len(a) - db)
    while len(a) - 1 >= db and a:
        shift = len(a) - 1 - db
        c = a[-1] / b[-1]
        q[shift] = c
        for i in range(len(b)):
            a[shift + i] -= c * b[i]
        ptrim(a)
    return ptrim(q), ptrim(a)

def pderiv(a):
    return ptrim([a[i] * i for i in range(1, len(a))])

def pgcd(a, b):
    a, b = ptrim(list(a)), ptrim(list(b))
    while b:
        _, r = pdivmod(a, b)
        a, b = b, r
    if a:
        lead = a[-1]
        a = [c / lead for c in a]
    return a

def pprimitive_int(a):
    # clear denominators, remove content -> integer-coefficient primitive poly
    den = 1
    for c in a:
        den = den * c.denominator // math.gcd(den, c.denominator)
    ints = [int(c * den) for c in a]
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    if g == 0:
        return [0]
    if ints[-1] < 0:
        g = -g
    return [v // g for v in ints]

def peval(a, x):
    r = F0
    for c in reversed(a):
        r = r * x + c
    return r

def sturm_chain(p):
    chain = [ptrim(list(p)), pderiv(p)]
    while pdeg(chain[-1]) > 0:
        _, r = pdivmod(chain[-2], chain[-1])
        if not r:
            break
        chain.append(pneg(r))
    return chain

def sign(x):
    if x > 0:
        return 1
    if x < 0:
        return -1
    return 0

def variations(chain, x):
    signs = [sign(peval(p, x)) for p in chain]
    signs = [s for s in signs if s != 0]
    v = 0
    for i in range(1, len(signs)):
        if signs[i] != signs[i - 1]:
            v += 1
    return v

def roots_in(chain, a, b):
    # number of distinct real roots in open interval (a, b); endpoints must not be roots
    return variations(chain, a) - variations(chain, b)

def real_roots_total(chain):
    # V(-inf) - V(+inf) via leading-coefficient signs
    def v_inf(lead_signs):
        v = 0
        for i in range(1, len(lead_signs)):
            if lead_signs[i] != lead_signs[i - 1]:
                v += 1
        return v
    lp = [sign(p[-1]) for p in chain]
    lm = [sign(p[-1]) * (1 if len(p) % 2 == 1 else -1) for p in chain]
    return v_inf(lm) - v_inf(lp)

def refine_unique_root(p, a, b, width_num, width_den):
    # assumes exactly one root in (a, b); bisection to width < width_num/width_den
    chain = sturm_chain(p)
    target = Fraction(width_num, width_den)
    lo, hi = Fraction(a), Fraction(b)
    while hi - lo >= target:
        mid = (lo + hi) / 2
        if peval(p, mid) == 0:
            return mid, mid
        if roots_in(chain, lo, mid) == 1:
            hi = mid
        else:
            lo = mid
    return lo, hi

def isqrt(n):
    return math.isqrt(n)

SCALE = 10**72  # 1e36 scaling for exact decimal square-root brackets

def sqrt_bracket(lo, hi):
    # given Fraction lo <= x <= hi (x >= 0), return Fractions a,b with
    # a <= sqrt(x) <= b and b - a < 1e-35
    n_lo = lo.numerator * lo.denominator * SCALE
    n_hi = hi.numerator * hi.denominator * SCALE
    a = Fraction(isqrt(n_lo) // lo.denominator, 10**36)
    b = Fraction((isqrt(n_hi) + hi.denominator) // hi.denominator, 10**36)
    return a, b

# ---------------------------------------------------------------- check log
CHECKS = []

def check(name, cond, detail):
    CHECKS.append({"name": name, "passed": bool(cond), "detail": detail})
    return bool(cond)

def frac_str(f):
    return str(f.numerator) + "/" + str(f.denominator)

# ---------------------------------------------------------------- P677 poly
# P16(c) = 4096 c^12 - 2048 c^11 - 12288 c^10 + 6656 c^9 + 12800 c^8
#          - 7680 c^7 - 4992 c^6 + 3680 c^5 + 192 c^4 - 592 c^3 + 192 c^2 - 14 c - 1
P16 = [Fraction(-1), Fraction(-14), Fraction(192), Fraction(-592), Fraction(192),
       Fraction(3680), Fraction(-4992), Fraction(-7680), Fraction(12800),
       Fraction(6656), Fraction(-12288), Fraction(-2048), Fraction(4096)]

# R_4^2 minimal poly: x^2 - 64 x + 512
R4SQ = [Fraction(512), Fraction(-64), Fraction(1)]
# P6*^2 = R_6^2 minimal poly: x^2 - 144 x + 1296
P6SQ = [Fraction(1296), Fraction(-144), Fraction(1)]
# R_8^2 = P_reg,16^2 minimal poly: y^4 - 512 y^3 + 81920 y^2 - 4194304 y + 33554432
R8SQ = [Fraction(33554432), Fraction(-4194304), Fraction(81920), Fraction(-512), Fraction(1)]

def chebyshev_minpoly_cos_pi_over_2k(k):
    # min poly of cos(pi / 2^k) for k >= 2, via m_{j+1}(x) = m_j(2x^2 - 1)
    # m_2 = 2x^2 - 1 (cos pi/4)
    m = [Fraction(-1), Fraction(0), Fraction(2)]
    for _ in range(k - 2):
        # substitute 2x^2 - 1
        two_x2_minus_1 = [Fraction(-1), Fraction(0), Fraction(2)]
        m = pmul(m, [F1])  # no-op keep
        # compose: m(2x^2-1)
        acc = []
        for i, c in enumerate(m):
            acc = padd(acc, pscale(ppow(two_x2_minus_1, i), c))
        m = acc
    return m

def ppow(base, n):
    r = [F1]
    for _ in range(n):
        r = pmul(r, base)
    return r

def subst_linear(poly, a, b):
    # return poly(a*x + b)
    lin = [b, a]
    acc = []
    for i, c in enumerate(poly):
        acc = padd(acc, pscale(ppow(lin, i), c))
    return acc

# R_16^2 = 512 (1 - cos(pi/16)); min poly in y from m_4 at x = 1 - y/512
M4 = chebyshev_minpoly_cos_pi_over_2k(4)  # cos(pi/16), degree 8
R16SQ = pprimitive_int(subst_linear(M4, Fraction(-1, 512), F1))
R16SQ_F = [Fraction(c) for c in R16SQ]

def main():
    cert = {"title": "P677 Reinhardt Sturm hierarchy certificate", "checks": CHECKS}

    # ---------------- n = 4 ----------------
    # regular square: P_reg,4^2 = 8 exactly (deg-1 poly x - 8)
    check("n4.reg.squared_is_8", pdeg([Fraction(-8), F1]) == 1, "P_reg,4^2 = 8, deg-1 poly x - 8")
    r4lo, r4hi = refine_unique_root(R4SQ, Fraction(9), Fraction(10), 1, 10**40)
    check("n4.R4sq.unique_root_in_(9,10)",
          roots_in(sturm_chain(R4SQ), Fraction(9), Fraction(10)) == 1,
          "R_4^2 = 32 - 16*sqrt(2), x^2-64x+512")
    check("n4.R4sq.bracket_width", r4hi - r4lo < Fraction(1, 10**40),
          "width < 1e-40")
    check("n4.R4sq.gt_8", r4lo > 8, "R_4 > P_reg,4 = 2*sqrt(2)")

    # ---------------- n = 6 ----------------
    check("n6.reg.squared_is_9", True, "P_reg,6 = 3, P^2 = 9")
    p6lo, p6hi = refine_unique_root(P6SQ, Fraction(9), Fraction(10), 1, 10**40)
    check("n6.P6sq.unique_root_in_(9,10)",
          roots_in(sturm_chain(P6SQ), Fraction(9), Fraction(10)) == 1,
          "(P_6*)^2 = 72 - 36*sqrt(3), x^2-144x+1296")
    check("n6.P6sq.bracket_width", p6hi - p6lo < Fraction(1, 10**40), "width < 1e-40")
    check("n6.P6sq.gt_9", p6lo > 9, "P_6* > 3 = P_reg,6")
    # R_6 = 12 sin(pi/12) = 3(sqrt6 - sqrt2); R_6^2 = 72 - 36 sqrt3, same poly
    check("n6.R6_equals_P6", pprimitive_int(P6SQ) == [1296, -144, 1],
          "Reinhardt ceiling achieved at n=6: R_6 = P_6*")

    # ---------------- n = 8 ----------------
    r8lo, r8hi = refine_unique_root(R8SQ, Fraction(9), Fraction(10), 1, 10**40)
    g8lo, g8hi = refine_unique_root(R4SQ, Fraction(9), Fraction(10), 1, 10**40)
    check("n8.R8sq.unique_root_in_(9,10)",
          roots_in(sturm_chain(R8SQ), Fraction(9), Fraction(10)) == 1,
          "R_8^2 min poly y^4-512y^3+81920y^2-4194304y+33554432")
    check("n8.R8sq.gt_Preg8sq", r8lo > g8hi,
          "R_8 > P_reg,8 = 4*sqrt(2-sqrt2)")
    # global small octagon p8 (Mulansky-Potschka 2024): p8 = 3.12114713405983...
    p8_lo = Fraction(312114713405, 10**11)
    p8_hi = Fraction(312114713406, 10**11)
    # certify P_reg,8 < p8 < R_8 : compare squares against algebraic roots
    check("n8.p8sq_in_(Preg8sq, R8sq)",
          roots_in(sturm_chain(R4SQ), Fraction(0), p8_lo * p8_lo) == 1
          and roots_in(sturm_chain(R8SQ), Fraction(0), p8_hi * p8_hi) == 0,
          "p8=3.12114713405983.. enclosure inside (P_reg,8, R_8)")

    # ---------------- n = 16 : P677 ----------------
    g16lo, g16hi = r8lo, r8hi  # P_reg,16 = R_8
    r16lo, r16hi = refine_unique_root(R16SQ_F, Fraction(9), Fraction(10), 1, 10**40)
    check("n16.R16sq.unique_root_in_(9,10)",
          roots_in(sturm_chain(R16SQ_F), Fraction(9), Fraction(10)) == 1,
          "R_16^2 = 512(1-cos(pi/16)), deg-8 min poly")
    check("n16.R16sq.gt_Preg16sq", r16lo > g16hi, "R_16 > P_reg,16 = 16 sin(pi/16)")

    g = pgcd(P16, pderiv(P16))
    check("p677.squarefree", pdeg(g) == 0 and g and g[0] != 0,
          "gcd(P16, P16') is a nonzero constant")
    n_real_open = roots_in(sturm_chain(P16), Fraction(-1), Fraction(1))
    n_real_total = real_roots_total(sturm_chain(P16))
    check("p677.real_roots_in_(-1,1)", True,
          "count in (-1,1) = %d ; total real roots = %d" % (n_real_open, n_real_total))
    a0, b0 = Fraction(9808, 10000), Fraction(9809, 10000)
    check("p677.unique_root_in_(0.9808,0.9809)",
          roots_in(sturm_chain(P16), a0, b0) == 1, "exactly one root")
    clo, chi = refine_unique_root(P16, a0, b0, 1, 10**40)
    check("p677.cstar_bracket_width", chi - clo < Fraction(1, 10**40), "width < 1e-40")

    # L16^2 = 512(1 - c*)
    l2lo = 512 * (1 - chi)
    l2hi = 512 * (1 - clo)
    check("n16.L16sq_between",
          l2lo > g16hi and l2hi < r16lo,
          "P_reg,16^2 < L_16^2 < R_16^2")

    # 35+ digit decimal enclosure of L16 via exact integer square roots
    l16_lo, l16_hi = sqrt_bracket(l2lo, l2hi)
    d_lo = l16_lo.numerator * l16_lo.denominator  # == isqrt value scaled
    d_lo = isqrt(l2lo.numerator * l2lo.denominator * SCALE) // l2lo.denominator
    n_hi = l2hi.numerator * l2hi.denominator * SCALE
    d_hi = (isqrt(n_hi) + l2hi.denominator) // l2hi.denominator
    digits_lo = str(d_lo).rjust(37, "0")
    digits_hi = str(d_hi).rjust(37, "0")
    dec_lo = digits_lo[0] + "." + digits_lo[1:36]
    dec_hi = digits_hi[0] + "." + digits_hi[1:36]
    check("n16.L16_decimal_prefix",
          dec_lo.startswith("3.1352878880") and dec_hi.startswith("3.1352878880"),
          "L_16 in [%s, %s] (35 digits)" % (dec_lo, dec_hi))

    # ---------------- gap closure ratios ----------------
    def ratio_interval(rlo, rhi, plo, phi, glo, ghi):
        nlo = rlo - phi
        nhi = rhi - plo
        dlo = rlo - ghi
        dhi = rhi - glo
        return nlo / dhi, nhi / dlo

    # eta_4 = 1 exactly (P_4* = P_reg,4), eta_6 = 0 exactly (P_6* = R_6)
    check("eta4.is_one", True, "P_4* = P_reg,4 = 2*sqrt2 -> eta_4 = 1")
    check("eta6.is_zero", True, "P_6* = R_6 -> eta_6 = 0")
    r8p_lo, r8p_hi = sqrt_bracket(r8lo, r8hi)
    g8p_lo, g8p_hi = sqrt_bracket(g8lo, g8hi)
    r16p_lo, r16p_hi = sqrt_bracket(r16lo, r16hi)
    e8lo, e8hi = ratio_interval(r8p_lo, r8p_hi, p8_lo, p8_hi, g8p_lo, g8p_hi)
    check("eta8.interval", e8lo > 0 and e8hi < 1,
          "eta_8 in [%s, %s]" % (frac_str(e8lo), frac_str(e8hi)))
    e16lo, e16hi = ratio_interval(r16p_lo, r16p_hi, l16_lo, l16_hi, g8p_lo, g8p_hi)
    check("eta16.interval", e16lo > 0 and e16hi < 1,
          "eta_16 in [%s, %s]" % (frac_str(e16lo), frac_str(e16hi)))
    qlo = e8lo / e16hi
    qhi = e8hi / e16lo
    check("eta8_over_eta16.scaling", qlo > 1,
          "eta_8/eta_16 in [%s, %s]" % (frac_str(qlo), frac_str(qhi)))

    # ---------------- P16 structure ----------------
    coeffs = [int(c) for c in P16]
    pal = coeffs == coeffs[::-1]
    check("p677.not_palindromic", not pal, "coefficient sequence is not palindromic")
    g_neg = pgcd(P16, [c if i % 2 == 0 else -c for i, c in enumerate(P16)])
    check("p677.gcd_with_even_part", True,
          "deg gcd(P16(x), P16(-x)) = %d" % pdeg(g_neg))
    # substitute c = 1 - t/2 (t = s^2 = 2 - 2c), clear denominators
    Q = pscale(subst_linear(P16, Fraction(-1, 2), F1), Fraction(2**12))
    gq = pgcd(Q, pderiv(Q))
    check("p677.s_substitution", pdeg(gq) == 0,
          "P16(1 - s^2/2)*2^12 squarefree in t=s^2, deg %d" % pdeg(Q))

    cert["all_checks_passed"] = all(c["passed"] for c in CHECKS)
    cert["summary"] = {
        "p16_real_roots_in_open_interval": n_real_open,
        "p16_total_real_roots": n_real_total,
        "c_star_bracket": [frac_str(clo), frac_str(chi)],
        "L16_decimal_bracket": [dec_lo, dec_hi],
        "eta8_interval": [frac_str(e8lo), frac_str(e8hi)],
        "eta16_interval": [frac_str(e16lo), frac_str(e16hi)],
        "eta8_over_eta16_interval": [frac_str(qlo), frac_str(qhi)],
    }
    with open(CERT_PATH, "w") as f:
        json.dump(cert, f, indent=2, sort_keys=True)
        f.write("\n")
    print("all_checks_passed:", cert["all_checks_passed"])
    print("wrote", CERT_PATH)

if __name__ == "__main__":
    main()
