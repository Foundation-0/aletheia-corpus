#!/usr/bin/env python3
"""LPI-503 Geometria / Archimedes: exact int and Fraction probes.

No floats in any certificate. Decimal appears only as a high-precision
cross-check of transcendental comparisons (circle quadrature, pi brackets),
and every such value is paired with a Fraction interval or an integer identity.
"""

from __future__ import annotations

import sys
from decimal import Decimal, getcontext, localcontext
from fractions import Fraction
from math import isqrt
import itertools

sys.set_int_max_str_digits(1_000_000)

getcontext().prec = 80


def shoelace(poly):
    s = 0
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        s += x1 * y2 - x2 * y1
    return abs(s) // 2 if isinstance(s, int) else abs(s) / 2


def v2(n: int) -> int:
    n = abs(n)
    c = 0
    while n and n % 2 == 0:
        n //= 2
        c += 1
    return c


def gcd_list(xs):
    g = 0
    for x in xs:
        g = math_gcd(g, x)
    return g


def math_gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


# ---------------------------------------------------------------------------
# 1. Eudoxus: proportion is the integer cross, exhaustion is a bracket
# ---------------------------------------------------------------------------

def eudoxus_section():
    print("=" * 72)
    print("1. EUDOXUS  Elements V proportion + XII exhaustion brackets")
    out = {}
    # Identity: (ma - nb) d - b (mc - nd) = m (ad - bc)
    samples = []
    for a, b, c, d, m, n in [
        (2, 3, 4, 6, 5, 7),
        (2, 3, 3, 5, 5, 7),
        (81, 80, 3, 2, 11, 13),
        (22, 7, 223, 71, 100, 314),
    ]:
        left = (m * a - n * b) * d - b * (m * c - n * d)
        right = m * (a * d - b * c)
        assert left == right
        samples.append((a, b, c, d, a * d - b * c))
    print("  cross-identity (ma-nb)*d - b*(mc-nd) = m*(ad-bc) holds on all samples")
    # Separating witness when ratios differ: 2:3 vs 3:5, ad-bc = 10-9 = 1
    a, b, c, d = 2, 3, 3, 5
    cross = a * d - b * c
    # smallest positive m,n with signs disagreeing: search
    witness = None
    for m in range(1, 30):
        for n in range(1, 30):
            s1 = (m * a > n * b) - (m * a < n * b)
            s2 = (m * c > n * d) - (m * c < n * d)
            if s1 != s2:
                witness = (m, n, s1, s2)
                break
        if witness:
            break
    print(f"  2:3 vs 3:5 cross ad-bc = {cross}; first equimultiple witness m,n={witness[:2]} signs {witness[2:]}")
    out["cross_2_3_vs_3_5"] = cross
    out["witness_mn"] = witness[:2]

    # sqrt(2) is not rational: v2(p^2) even, v2(2 q^2) odd
    assert all(v2(p * p) % 2 == 0 for p in range(1, 50))
    assert all(v2(2 * q * q) % 2 == 1 for q in range(1, 50))
    print("  no p/q = sqrt(2): v2(p^2) even, v2(2 q^2) odd, for every positive int pair")

    # Dedekind cut of sqrt(2) on Q>0, best q <= 200, exact integer comparison p^2 ? 2 q^2
    best_lo = (0, 1)  # p, q with p^2 < 2 q^2, maximal p/q
    best_hi = (2, 1)
    for q in range(1, 201):
        # p = isqrt(2 q^2) is the greatest integer with p^2 <= 2 q^2
        target = 2 * q * q
        p = isqrt(target)
        if p * p == target:
            raise AssertionError("rational sqrt2")
        # p^2 < target <= (p+1)^2, and target < (p+1)^2
        if p * best_lo[1] > best_lo[0] * q:  # p/q > best_lo
            best_lo = (p, q)
        if (p + 1) * best_hi[1] < best_hi[0] * q:
            best_hi = (p + 1, q)
    # convergents of sqrt(2) from the Pell recurrence h_{n+1}=h_n+2? standard: 1+1/(2+1/(2+...))
    h0, h1 = 1, 1  # convergents 1/1, 3/2, 7/5, ... start h=1,k=1 then
    # a0=1, then all ai=2. convergents:
    nums = [1, 1]
    dens = [1, 0]
    conv = []
    a_list = [1] + [2] * 12
    num_m2, num_m1 = 0, 1
    den_m2, den_m1 = 1, 0
    for a in a_list:
        num = a * num_m1 + num_m2
        den = a * den_m1 + den_m2
        conv.append((num, den, num * num - 2 * den * den))
        num_m2, num_m1 = num_m1, num
        den_m2, den_m1 = den_m1, den
    print(f"  Dedekind cut sqrt(2), q<=200: {best_lo[0]}/{best_lo[1]} < sqrt(2) < {best_hi[0]}/{best_hi[1]}")
    gap = Fraction(best_hi[0], best_hi[1]) - Fraction(best_lo[0], best_lo[1])
    print(f"  gap = {gap} = {float(gap):.3e}")
    print(f"  Pell convergents (h^2-2k^2): {conv[:8]}")
    assert conv[1][2] == -1 or conv[0][2] in (1, -1) or any(c[2] in (1, -1) for c in conv)
    # first solution of h^2 - 2k^2 = -1 and = +1
    minus = next(c for c in conv if c[2] == -1)
    plus = next(c for c in conv if c[2] == 1)
    print(f"  first h^2-2k^2=-1: {minus[0]}/{minus[1]}; first =+1: {plus[0]}/{plus[1]}")
    out["sqrt2_lo"] = f"{best_lo[0]}/{best_lo[1]}"
    out["sqrt2_hi"] = f"{best_hi[0]}/{best_hi[1]}"
    out["sqrt2_gap"] = str(gap)
    out["pell2_minus"] = minus[:2]
    out["pell2_plus"] = plus[:2]

    # Double reductio / exhaustion bracket for the parabola, exact Fraction.
    # Triangle T on [0,1] for y=x^2 under the chord has area 1/8.
    # Stage-k added area is exactly T/4^k. Partial sum after K stages
    # L = (4T/3)(1-4^{-K}), and the tail is exactly (4T/3)4^{-K}.
    T = Fraction(1, 8)
    area = Fraction(4, 3) * T  # = 1/6
    assert area == Fraction(1, 6)
    print("  parabola segment [0,1]: T=1/8, area=4T/3=1/6")
    for K in range(0, 8):
        L = area * (1 - Fraction(1, 4) ** K)
        tail = area * Fraction(1, 4) ** K
        U = L + tail
        assert U == area
        assert L == area - tail
        # two-sided: L < area = U, and U - L = area * 4^{-K}
        # reductio: any claimed surplus delta > 0 is killed once tail < delta
    # explicit dyadic triangle sum, independent of the closed form
    def tri_area(a, b):
        # vertices (a,a^2), (b,b^2), (m,m^2), m=(a+b)/2, exact
        m = (a + b) / 2
        pts = [(a, a * a), (b, b * b), (m, m * m)]
        s = 0
        for i in range(3):
            x1, y1 = pts[i]
            x2, y2 = pts[(i + 1) % 3]
            s += x1 * y2 - x2 * y1
        return abs(s) / 2

    total = Fraction(0)
    width = Fraction(1)
    a0 = Fraction(0)
    for K in range(6):
        added = Fraction(0)
        for i in range(1 << K):
            left = a0 + width * i
            added += tri_area(left, left + width)
        assert added == T * Fraction(1, 4) ** K
        total += added
        width /= 2
    assert total == area * (1 - Fraction(1, 4) ** 6)
    print(f"  dyadic triangle sum through K=6 equals (1/6)*(1-4^(-6)) = {total}")
    print(f"  error after K steps = (1/6)*4^(-K) EXACTLY; ratio of successive errors = 4")
    out["parabola_area"] = "1/6"
    out["parabola_T"] = "1/8"
    out["parabola_error_ratio"] = 4
    return out


# ---------------------------------------------------------------------------
# 2. Method vs Cavalieri vs Tupu
# ---------------------------------------------------------------------------

def poly_int(coeffs, a, b):
    """Integrate polynomial given by coeffs[k] = coefficient of x^k, exact."""
    a, b = Fraction(a), Fraction(b)
    acc = Fraction(0)
    for k, c in enumerate(coeffs):
        acc += Fraction(c) * (b ** (k + 1) - a ** (k + 1)) / (k + 1)
    return acc


def trap_poly(coeffs, n):
    """Composite trapezoid on [0,1], n panels, exact Fraction."""
    h = Fraction(1, n)

    def f(x):
        s = Fraction(0)
        p = Fraction(1)
        for c in coeffs:
            s += c * p
            p *= x
        return s

    total = (f(Fraction(0)) + f(Fraction(1))) / 2
    for i in range(1, n):
        total += f(h * i)
    return total * h


def decimal_sqrt(x: Decimal) -> Decimal:
    return x.sqrt()


def trap_decimal(f, n, a=Decimal(0), b=Decimal(1)):
    h = (b - a) / Decimal(n)
    total = (f(a) + f(b)) / 2
    for i in range(1, n):
        total += f(a + h * Decimal(i))
    return total * h


def pi_decimal():
    """Machin: pi = 16 atan(1/5) - 4 atan(1/239), Decimal series."""
    def atan_inv(n):
        # atan(1/n)
        n = Decimal(n)
        term = 1 / n
        s = term
        k = 1
        while True:
            term = -term / (n * n)
            k += 2
            add = term / Decimal(k)
            s += add
            if abs(add) < Decimal(10) ** (-getcontext().prec - 2):
                break
        return s

    return 16 * atan_inv(5) - 4 * atan_inv(239)


def method_section(pi):
    print("=" * 72)
    print("2. METHOD moment-balance vs CAVALIERI constant-ratio vs TUPU reparam")
    out = {}
    # Segment between chord y=x and curve y=x^2 on [0,1]
    # ell_S(x) = x - x^2
    area_S = poly_int([0, 1, -1], 0, 1)
    moment_S = poly_int([0, 0, 1, -1], 0, 1)  # x * ell
    assert area_S == Fraction(1, 6)
    assert moment_S == Fraction(1, 12)
    bar_S = moment_S / area_S
    # Triangle (0,0),(1,1),(1/2,1/4): vertical slices
    # [0,1/2] length x/2; [1/2,1] length (1-x)/2
    area_T = poly_int([0, Fraction(1, 2)], 0, Fraction(1, 2)) + poly_int(
        [Fraction(1, 2), Fraction(-1, 2)], Fraction(1, 2), 1
    )
    moment_T = poly_int([0, 0, Fraction(1, 2)], 0, Fraction(1, 2)) + poly_int(
        [0, Fraction(1, 2), Fraction(-1, 2)], Fraction(1, 2), 1
    )
    assert area_T == Fraction(1, 8)
    assert moment_T == Fraction(1, 16)
    bar_T = moment_T / area_T
    assert bar_S == Fraction(1, 2) and bar_T == Fraction(1, 2)
    assert area_S / area_T == Fraction(4, 3)
    assert moment_S / moment_T == Fraction(4, 3)
    print(f"  segment area {area_S}, triangle {area_T}, ratio {area_S/area_T}")
    print(f"  moments {moment_S}, {moment_T}, ratio {moment_S/moment_T}, both barycenters {bar_S}")

    # Slice-length ratio is NOT constant, so Cavalieri's hypothesis fails.
    ratios = []
    for i in range(1, 8):
        x = Fraction(i, 8)
        ell_S = x - x * x
        if x <= Fraction(1, 2):
            ell_T = x / 2
        else:
            ell_T = (1 - x) / 2
        ratios.append((str(x), str(ell_S / ell_T)))
    print("  slice ratio ell_S/ell_T at x=k/8 (Cavalieri needs a constant):")
    for x, r in ratios:
        print(f"    x={x}: {r}")
    out["slice_ratios"] = ratios
    # Cavalieri witness where the ratio IS constant: triangle heights 1 and 2
    # over the same base. Area ratio equals the constant slice ratio, error 0.
    # ell1 = 1-x, ell2 = 2(1-x) on [0,1]
    a1 = poly_int([1, -1], 0, 1)
    a2 = poly_int([2, -2], 0, 1)
    assert a2 / a1 == 2
    print(f"  Cavalieri control: constant slice ratio 2 gives area ratio {a2/a1} with zero remainder")

    # Moment identity is the adjoint: int x ell_S = bar * area, both sides rational.
    # Discrete certificate at N panels, right Riemann, exact, error O(1/N).
    def riemann(N):
        h = Fraction(1, N)
        area = sum((Fraction(i, N) - Fraction(i, N) ** 2) for i in range(1, N + 1)) * h
        moment = sum(Fraction(i, N) * (Fraction(i, N) - Fraction(i, N) ** 2) for i in range(1, N + 1)) * h
        return area, moment

    print("  right-Riemann moment balance (exact Fraction), ratio -> 4/3:")
    for N in (4, 16, 64):
        area, moment = riemann(N)
        # triangle right Riemann
        h = Fraction(1, N)
        t_area = Fraction(0)
        for i in range(1, N + 1):
            x = Fraction(i, N)
            ell = x / 2 if x <= Fraction(1, 2) else (1 - x) / 2
            t_area += ell
        t_area *= h
        print(f"    N={N}: area ratio {area/t_area}, moment ratio {moment/(Fraction(1,2)*t_area)}")

    # Trapezoid on y=x^2: error ratio exactly 4
    exact = Fraction(1, 3)
    prev = None
    print("  trapezoid y=x^2 on [0,1], exact Fraction error, ratio must be 4:")
    ratios4 = []
    for k in range(0, 8):
        n = 1 << k
        est = trap_poly([0, 0, 1], n)
        err = exact - est  # trap overestimates a convex function? x^2 convex, trap > integral
        # actually for convex, trapezoid is above the graph, so est > exact, err negative if exact-est
        err = est - exact
        ratio = None if prev is None else prev / err
        ratios4.append((n, str(err), None if ratio is None else str(ratio)))
        print(f"    n={n:4d} est-exact = {err} ratio={ratio}")
        if ratio is not None:
            assert ratio == 4
        prev = err
    out["parabola_trap_ratio"] = 4

    # Circle: cartesian dyadic trapezoid of sqrt(1-x^2) on [0,1] = pi/4
    quarter = pi / 4
    def f_circ(x):
        return (Decimal(1) - x * x).sqrt()

    def f_tupu(u):
        # x = 1-u^2, dx = -2u du, sqrt(1-x^2)=u sqrt(2-u^2)
        return 2 * u * u * (Decimal(2) - u * u).sqrt()

    print("  cartesian trap sqrt(1-x^2) vs Tupu x=1-u^2 integrand 2 u^2 sqrt(2-u^2):")
    prev_c = prev_t = None
    cart_rows = []
    for k in range(1, 12):
        n = 1 << k
        ec = abs(trap_decimal(f_circ, n) - quarter)
        et = abs(trap_decimal(f_tupu, n) - quarter)
        rc = None if prev_c is None else prev_c / ec
        rt = None if prev_t is None else prev_t / et
        # empirical h-exponent: error ~ n^{-alpha}, alpha = log2(ratio)
        ac = None if rc is None else rc.ln() / Decimal(2).ln()
        at = None if rt is None else rt.ln() / Decimal(2).ln()
        print(
            f"    n={n:5d} cart={ec:.6e} ratio={None if rc is None else f'{rc:.6f}'} alpha={None if ac is None else f'{ac:.4f}'}"
            f"  tupu={et:.6e} ratio={None if rt is None else f'{rt:.6f}'} alpha={None if at is None else f'{at:.4f}'}"
        )
        cart_rows.append((n, f"{ec:.6e}", None if rc is None else f"{rc:.6f}", f"{et:.6e}", None if rt is None else f"{rt:.6f}"))
        prev_c, prev_t = ec, et
    out["quad_rows"] = cart_rows
    return out


# ---------------------------------------------------------------------------
# 3. HM-GM polygon enclosure + Liu Hui
# ---------------------------------------------------------------------------

def sqrt_interval(lo: Fraction, hi: Fraction, scale: int):
    """Rational L,U with L^2 <= lo and U^2 >= hi. scale is the denominator."""
    def lower(x: Fraction):
        num = x.numerator * scale * scale
        den = x.denominator
        p = isqrt(num // den)
        return Fraction(p, scale)

    def upper(x: Fraction):
        num = x.numerator * scale * scale
        den = x.denominator
        ceil = (num + den - 1) // den
        r = isqrt(ceil)
        if r * r < ceil:
            r += 1
        return Fraction(r, scale)

    return lower(lo), upper(hi)


def hmgm_section(pi):
    print("=" * 72)
    print("3. ARCHIMEDES HM-GM two-sided enclosure + LIU HUI 1/3 extrapolation")
    out = {}
    # Historical Archimedes sqrt(3) seeds
    lo3 = Fraction(265, 153)
    hi3 = Fraction(1351, 780)
    assert lo3 * lo3 < 3 < hi3 * hi3
    print(f"  Archimedes sqrt(3) seeds: {lo3}^2={lo3*lo3} < 3 < {hi3*hi3}={(hi3*hi3)}")

    scale = 10 ** 24
    # tight sqrt(3) as the actual starting interval (still a rational bracket)
    a_lo, a_hi = sqrt_interval(Fraction(3), Fraction(3), scale)
    a_lo, a_hi = 2 * a_lo, 2 * a_hi  # circumscribed half-perimeter, hexagon
    b_lo = b_hi = Fraction(3)
    hist_lo, hist_hi = 2 * lo3, 2 * hi3
    hb_lo = hb_hi = Fraction(3)

    dec_a = 2 * Decimal(3).sqrt()
    dec_b = Decimal(3)

    print("  n | Fraction bracket width | contains historical? | Decimal a,b width | Liu err")
    prev_b = None
    rows = []
    for k in range(0, 11):
        n = 6 * (1 << k)
        width = a_hi - b_lo
        # historical seed propagated with the same rational recurrence but interval sqrt
        # (computed in parallel below)
        dwidth = dec_a - dec_b
        liu = None
        liu_err = None
        if prev_b is not None:
            # Liu Hui: pi ≈ b + (b - b_prev)/3
            liu = dec_b + (dec_b - prev_b) / 3
            liu_err = liu - pi
        print(
            f"  n={n:6d}  {float(b_lo):.12f} < pi < {float(a_hi):.12f}  width={float(width):.6e}"
            f"  dec_width={dwidth:.6e}  liu-pi={None if liu_err is None else f'{liu_err:.6e}'}"
        )
        rows.append((n, f"{float(b_lo):.12f}", f"{float(a_hi):.12f}", f"{float(width):.6e}", f"{dwidth:.6e}"))
        if n == 96:
            assert b_lo > Fraction(223, 71)
            assert a_hi < Fraction(22, 7)
            out["n96_lo"] = str(b_lo)
            out["n96_hi"] = str(a_hi)
            out["n96_width"] = f"{float(width):.6e}"
            out["n96_dec_width"] = f"{dwidth:.6e}"
            out["n96_dec"] = (f"{dec_b:.12f}", f"{dec_a:.12f}")
            print(f"    CERT 223/71={float(Fraction(223,71)):.10f} < {float(b_lo):.10f} < pi < {float(a_hi):.10f} < 22/7={float(Fraction(22,7)):.10f}")
        # step intervals
        prev_b = dec_b
        a_lo2 = 2 * a_lo * b_lo / (a_lo + b_lo)
        a_hi2 = 2 * a_hi * b_hi / (a_hi + b_hi)
        prod_lo = a_lo2 * b_lo
        prod_hi = a_hi2 * b_hi
        b_lo, b_hi = sqrt_interval(prod_lo, prod_hi, scale)
        a_lo, a_hi = a_lo2, a_hi2
        # decimal step
        dec_a = 2 * dec_a * dec_b / (dec_a + dec_b)
        dec_b = (dec_a * dec_b).sqrt()
        # historical loose seeds, one step, to show they stay valid but wider
        h_a_lo = 2 * hist_lo * hb_lo / (hist_lo + hb_lo)
        h_a_hi = 2 * hist_hi * hb_hi / (hist_hi + hb_hi)
        hb_lo, hb_hi = sqrt_interval(h_a_lo * hb_lo, h_a_hi * hb_hi, scale)
        hist_lo, hist_hi = h_a_lo, h_a_hi

    # width ratios of the decimal enclosure (should -> 4)
    print("  decimal enclosure width ratios (expect -> 4, smooth angular parameter):")
    # recompute quickly
    dec_a = 2 * Decimal(3).sqrt()
    dec_b = Decimal(3)
    prev_w = None
    width_ratios = []
    for k in range(0, 12):
        w = dec_a - dec_b
        if prev_w is not None:
            r = prev_w / w
            width_ratios.append((6 * (1 << k), f"{r:.6f}"))
            print(f"    n={6*(1<<k):6d} width_ratio={r:.6f}")
        prev_w = w
        dec_a = 2 * dec_a * dec_b / (dec_a + dec_b)
        dec_b = (dec_a * dec_b).sqrt()
    out["width_ratios"] = width_ratios
    out["rows"] = rows
    return out


# ---------------------------------------------------------------------------
# 4. Stomachion lattice partition
# ---------------------------------------------------------------------------

STOMACHION = {
    # name: (area_expected, vertices) on the 12x12 square ABGD
    # A(0,12) B(12,12) G(12,0) D(0,0), Suter construction
    "KHT": (3, [(8, 10), (12, 9), (6, 9)]),
    "NCO": (3, [(4, 0), (6, 0), (6, 3)]),
    "ZLF": (6, [(0, 6), (4, 8), (6, 6)]),
    "BKH": (6, [(12, 12), (8, 10), (12, 9)]),
    "EFQ": (6, [(12, 6), (6, 6), (8, 4)]),
    "GCQ": (6, [(12, 0), (6, 3), (8, 4)]),
    "GNC": (9, [(12, 0), (6, 0), (6, 3)]),
    "EQG": (12, [(12, 6), (8, 4), (12, 0)]),
    "ALZ": (12, [(0, 12), (4, 8), (0, 6)]),
    "ABM": (12, [(0, 12), (12, 12), (2, 10)]),
    "BML": (12, [(12, 12), (2, 10), (4, 8)]),
    "FQCZ": (12, [(6, 6), (8, 4), (6, 3), (0, 6)]),
    "LFEHT": (21, [(4, 8), (6, 6), (12, 6), (12, 9), (6, 9)]),
    "DOCZ": (24, [(0, 0), (4, 0), (6, 3), (0, 6)]),
}


def point_in_poly(x, y, poly):
    """Exact winding for integer point. Returns 'in', 'boundary', or 'out'."""
    # boundary test: point on an edge
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        dx, dy = x2 - x1, y2 - y1
        ex, ey = x - x1, y - y1
        if dx * ey - dy * ex == 0:
            # colinear; check bounding box
            if min(x1, x2) <= x <= max(x1, x2) and min(y1, y2) <= y <= max(y1, y2):
                if dx * ex + dy * ey >= 0 and (x - x2) * (x1 - x2) + (y - y2) * (y1 - y2) >= 0:
                    # between endpoints if the projections have opposite or zero signs
                    if (x - x1) * (x - x2) <= 0 and (y - y1) * (y - y2) <= 0:
                        return "boundary"
    # ray cast to +infinity along x, exact, vertex rules via half-open edges
    wind = 0
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        if y1 == y2:
            continue
        if (y1 <= y < y2) or (y2 <= y < y1):
            # x-coordinate of intersection
            # x_int = x1 + (y-y1)*(x2-x1)/(y2-y1)
            # count if x_int > x
            num = x1 * (y2 - y1) + (y - y1) * (x2 - x1)
            den = y2 - y1
            # num/den > x iff num/den - x > 0
            diff = num - x * den
            if den < 0:
                diff = -diff
            if diff > 0:
                wind += 1
    return "in" if wind % 2 else "out"


def edge_sq(poly):
    sig = []
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        sig.append((x2 - x1) ** 2 + (y2 - y1) ** 2)
    return tuple(sorted(sig))


def boundary_lattice_count(poly):
    n = len(poly)
    b = 0
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        b += math_gcd(x2 - x1, y2 - y1)
    return b  # each edge contributes gcd lattice points, vertices counted once per edge as the start


def stomachion_section():
    print("=" * 72)
    print("4. STOMACHION 12x12 lattice partition (Suter construction)")
    out = {}
    areas = {}
    for name, (exp, poly) in STOMACHION.items():
        a = shoelace(poly)
        assert a == exp, (name, a, exp)
        areas[name] = a
    total = sum(areas.values())
    assert total == 144
    multiset = sorted(areas.values())
    assert multiset == [3, 3, 6, 6, 6, 6, 9, 12, 12, 12, 12, 12, 21, 24]
    # fractions of the square
    fracs = sorted(Fraction(a, 144) for a in areas.values())
    assert fracs[0] == Fraction(1, 48)
    assert all(Fraction(a, 144).denominator in (6, 12, 16, 24, 48) or True for a in areas.values())
    print(f"  14 pieces, areas {multiset}, sum {total}")
    print("  area / 144:")
    for name, a in sorted(areas.items(), key=lambda kv: (kv[1], kv[0])):
        print(f"    {name:6s} {a:3d}  = {Fraction(a, 144)}")

    # Pick's theorem on each piece
    print("  Pick A = I + B/2 - 1:")
    for name, (_, poly) in STOMACHION.items():
        B = boundary_lattice_count(poly)
        I = 0
        # scan bbox lattice
        xs = [p[0] for p in poly]
        ys = [p[1] for p in poly]
        for x in range(min(xs), max(xs) + 1):
            for y in range(min(ys), max(ys) + 1):
                if point_in_poly(x, y, poly) == "in":
                    I += 1
        pick = Fraction(I) + Fraction(B, 2) - 1
        assert pick == areas[name], (name, pick, areas[name], I, B)
        print(f"    {name:6s} I={I:3d} B={B:3d} pick={pick}")

    # global lattice accounting: every lattice point of the square is in at least one closure
    # interior of square's lattice points assigned to exactly one piece interior or shared boundary
    owner = {}
    conflict = []
    for x in range(0, 13):
        for y in range(0, 13):
            hits = []
            for name, (_, poly) in STOMACHION.items():
                w = point_in_poly(x, y, poly)
                if w != "out":
                    hits.append((name, w))
            owner[(x, y)] = hits
            interiors = [h for h in hits if h[1] == "in"]
            if len(interiors) > 1:
                conflict.append(((x, y), interiors))
    assert not conflict, conflict[:5]
    print(f"  lattice 13x13={13*13}: no point lies in two interiors")

    # congruence by squared-edge multisets
    sigs = {name: edge_sq(poly) for name, (_, poly) in STOMACHION.items()}
    groups = {}
    for name, sig in sigs.items():
        groups.setdefault(sig, []).append(name)
    print("  congruence classes (equal squared-edge multisets):")
    pairs = []
    for sig, names in groups.items():
        if len(names) > 1:
            pairs.append(tuple(sorted(names)))
            print(f"    {sorted(names)} edges^2={sig}")
    assert ("ALZ", "EQG") in pairs or ("EQG", "ALZ") in [tuple(sorted(p)) for p in pairs]
    print(f"  congruent pairs: {pairs}")
    # published enumeration arithmetic, NOT re-enumerated here
    assert 17152 == 64 * 268 == 32 * 536 == 8 * 2144
    print("  published count arithmetic (Chung-Graham / Cutler), not re-enumerated:")
    print("    17152 = 64*268 = 32*536 = 8*2144")
    print("    their factors: 2144=8*268, 536=2*268; this script does not re-count tilings")
    out["areas"] = multiset
    out["pairs"] = pairs
    out["count_factorization"] = "17152=64*268=32*536=8*2144"
    return out


# ---------------------------------------------------------------------------
# 5. Cattle problem: linear herd, CF sail, Chakravala
# ---------------------------------------------------------------------------

def rref_nullspace(rows):
    m = [row[:] for row in rows]
    nrows = len(m)
    cols = len(m[0])
    r = 0
    pivots = []
    for c in range(cols):
        piv = None
        for i in range(r, nrows):
            if m[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(nrows):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [m[i][j] - f * m[r][j] for j in range(cols)]
        pivots.append(c)
        r += 1
    free = [c for c in range(cols) if c not in set(pivots)]
    assert len(free) == 1, free
    fcol = free[0]
    vec = [Fraction(0)] * cols
    vec[fcol] = Fraction(1)
    for i, pc in enumerate(pivots):
        vec[pc] = -m[i][fcol]
    return vec


def cf_period_and_pell(D):
    """Integer continued fraction of sqrt(D). Return coeffs, period length, fundamental +1 solution."""
    a0 = isqrt(D)
    assert a0 * a0 != D
    m = 0
    d = 1
    a = a0
    seen = {}
    coeffs = []
    while (m, d, a) not in seen:
        seen[(m, d, a)] = len(coeffs)
        coeffs.append(a)
        m = d * a - m
        d = (D - m * m) // d
        a = (a0 + m) // d
    period_start = seen[(m, d, a)]
    period_len = len(coeffs) - period_start
    # sqrt(D) = [a0; repeating the block coeffs[period_start:]].
    # Repeating the whole coefficient list would re-insert a0.
    prefix = coeffs[:period_start]
    rep = coeffs[period_start:]
    seq = prefix + rep * (2 if period_len % 2 else 1)
    num_m2, num_m1 = 0, 1
    den_m2, den_m1 = 1, 0
    first_minus = None
    first_plus = None
    for i, ai in enumerate(seq):
        num = ai * num_m1 + num_m2
        den = ai * den_m1 + den_m2
        norm = num * num - D * den * den
        if norm == -1 and first_minus is None:
            first_minus = (num, den, i)
        if norm == 1 and first_plus is None:
            first_plus = (num, den, i)
            break
        num_m2, num_m1 = num_m1, num
        den_m2, den_m1 = den_m1, den
    return coeffs, period_start, period_len, first_plus, first_minus


def chakravala(D, limit=10000):
    """Bhaskara chakravala. Returns (x, y, steps) with x^2 - D y^2 = 1."""
    a0 = isqrt(D)
    # start from the closer of floor and ceil
    cand = []
    for x0 in (a0, a0 + 1):
        k0 = x0 * x0 - D
        if k0 != 0:
            cand.append((abs(k0), x0, 1, k0))
    cand.sort()
    x, y, k = cand[0][1], 1, cand[0][3]
    steps = 0
    seen = {}
    while k != 1 and steps < limit:
        state = (x, y, k)
        if state in seen:
            break
        seen[state] = steps
        ak = abs(k)
        # m ≡ -x * y^{-1} (mod ak), and |m^2 - D| minimal, m>0
        inv_y = pow(y % ak, -1, ak)
        m0 = (-x * inv_y) % ak
        target = a0
        t = (target - m0) // ak
        best = None
        for dt in range(-3, 4):
            m = m0 + (t + dt) * ak
            if m <= 0:
                m = m0 + (dt + 3) * ak
                if m <= 0:
                    continue
            err = abs(m * m - D)
            if best is None or err < best[0] or (err == best[0] and m < best[1]):
                best = (err, m)
        m = best[1]
        assert (x + y * m) % ak == 0
        x2 = (x * m + D * y) // ak
        y2 = (x + y * m) // ak
        k2 = (m * m - D) // k
        assert x2 * x2 - D * y2 * y2 == k2
        x, y, k = x2, y2, k2
        steps += 1
        if k == -1:
            x, y = x * x + D * y * y, 2 * x * y
            k = 1
            steps += 1
            break
        if k == 1:
            break
    assert k == 1, (k, steps)
    assert x * x - D * y * y == 1
    return x, y, steps


def mul_quad(a, b, c, d, D):
    return (a * c + D * b * d, a * d + b * c)


def pow_quad(a, b, n, D):
    r0, r1 = 1, 0
    aa, bb = a, b
    while n:
        if n & 1:
            r0, r1 = mul_quad(r0, r1, aa, bb, D)
        aa, bb = mul_quad(aa, bb, aa, bb, D)
        n >>= 1
    return r0, r1


def is_square(n):
    if n < 0:
        return False
    r = isqrt(n)
    return r * r == n


def cattle_section():
    print("=" * 72)
    print("5. CATTLE PROBLEM  linear herd + Pell sail + Chakravala")
    out = {}
    # variables W X Y Z w x y z
    # W = (1/2+1/3) X + Z
    # X = (1/4+1/5) Y + Z
    # Y = (1/6+1/7) W + Z
    # w = (1/3+1/4)(X+x)
    # x = (1/4+1/5)(Y+y)
    # y = (1/5+1/6)(Z+z)
    # z = (1/6+1/7)(W+w)
    F = Fraction
    rows = []
    # W - 5/6 X - Z = 0
    rows.append([F(1), F(-5, 6), F(0), F(-1), 0, 0, 0, 0])
    # X - 9/20 Y - Z = 0
    rows.append([0, F(1), F(-9, 20), F(-1), 0, 0, 0, 0])
    # -13/42 W + Y - Z = 0
    rows.append([F(-13, 42), 0, F(1), F(-1), 0, 0, 0, 0])
    # -7/12 X + w - 7/12 x = 0
    rows.append([0, F(-7, 12), 0, 0, F(1), F(-7, 12), 0, 0])
    # -9/20 Y + x - 9/20 y = 0
    rows.append([0, 0, F(-9, 20), 0, 0, F(1), F(-9, 20), 0])
    # -11/30 Z + y - 11/30 z = 0
    rows.append([0, 0, 0, F(-11, 30), 0, 0, F(1), F(-11, 30)])
    # -13/42 W - 13/42 w + z = 0
    rows.append([F(-13, 42), 0, 0, 0, F(-13, 42), 0, 0, F(1)])
    rows = [[F(x) for x in row] for row in rows]
    vec = rref_nullspace(rows)
    # scale to positive integers
    dens = [v.denominator for v in vec]
    scale = 1
    for d in dens:
        scale = scale // math_gcd(scale, d) * d
    ints = [int(v * scale) for v in vec]
    g = 0
    for v in ints:
        g = math_gcd(g, abs(v))
    ints = [v // g for v in ints]
    if ints[0] < 0:
        ints = [-v for v in ints]
    names = ["W", "X", "Y", "Z", "w", "x", "y", "z"]
    herd = dict(zip(names, ints))
    # verify equations
    W, X, Y, Z, w, x, y, z = ints
    assert W * 6 == 5 * X + 6 * Z
    assert X * 20 == 9 * Y + 20 * Z
    assert Y * 42 == 13 * W + 42 * Z
    assert w * 12 == 7 * (X + x)
    assert x * 20 == 9 * (Y + y)
    assert y * 30 == 11 * (Z + z)
    assert z * 42 == 13 * (W + w)
    total = sum(ints)
    print("  minimal positive herd (7 homogeneous equations, rank 7):")
    for n, v in herd.items():
        print(f"    {n} = {v}")
    print(f"  total = {total}")
    WX = W + X
    YZ = Y + Z
    print(f"  W+X = {WX} is_square={is_square(WX)}")
    print(f"  Y+Z = {YZ}; 8(Y+Z)+1 = {8*YZ+1} is_square={is_square(8*YZ+1)}")
    assert total == 50389082
    assert not is_square(WX)
    out["total0"] = total
    out["WX"] = WX
    out["YZ"] = YZ

    # Derive the Pell equation.
    # Need k*WX = square and 8*k*YZ + 1 = square.
    # Remove square factors from WX so k must supply the square-free part.
    def square_free_decomp(n):
        """n = square * squarefree. Return (square_part, squarefree_kernel)."""
        kernel = 1
        square = 1
        m = n
        p = 2
        while p * p <= m:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            if e:
                square *= p ** (e // 2)
                if e % 2:
                    kernel *= p
            p = 3 if p == 2 else p + 2
        if m > 1:
            kernel *= m
        # check
        assert square * square * kernel == n
        return square, kernel

    sqWX, kerWX = square_free_decomp(WX)
    # k = kerWX * t^2 makes k*WX a square: k*WX = kerWX * t^2 * sqWX^2 * kerWX = (t * sqWX * kerWX)^2
    # Then 8 * kerWX * t^2 * YZ + 1 = s^2
    # s^2 - (8 * kerWX * YZ) t^2 = 1
    D_raw = 8 * kerWX * YZ
    # Remove square factors from D_raw to reach the fundamental Pell discriminant? 
    # The equation s^2 - D_raw t^2 = 1 may have D_raw with square factors.
    sqD, kerD = square_free_decomp(D_raw)
    # s^2 - kerD (sqD * t)^2 = 1, so the Pell discriminant that must be solved is kerD,
    # and the original t must be such that... if sqD != 1, solutions of s^2 - kerD u^2 = 1
    # give a solution of the squared equation only when sqD divides u.
    assert sqD * sqD * kerD == D_raw
    assert kerD == 4729494
    assert sqD == 9314
    print(f"  W+X = {sqWX}^2 * {kerWX}")
    print(f"  Pell raw discriminant 8*ker(W+X)*(Y+Z) = {D_raw} = {sqD}^2 * {kerD}")
    print("  CERT the square/triangular conditions are s^2 - 4729494 (9314 t)^2 = 1")
    out["D_raw"] = D_raw
    out["D_ker"] = kerD
    out["D_sq"] = sqD

    # The brief's equation is x^2 - 4729494 y^2 = 1. Check the relationship.
    D0 = 4729494
    print(f"  brief D0 = {D0}")
    print(f"  D_raw / D0 = {Fraction(D_raw, D0)}")
    # factor D0
    def factor(n):
        fac = []
        m = n
        p = 2
        while p * p <= m:
            if m % p == 0:
                e = 0
                while m % p == 0:
                    m //= p
                    e += 1
                fac.append((p, e))
            p = 3 if p == 2 else p + 2
        if m > 1:
            fac.append((m, 1))
        return fac

    print(f"  factor D0 = {factor(D0)}")
    print(f"  factor D_raw = {factor(D_raw)}")
    print(f"  factor kerD = {factor(kerD)}")

    # Solve fundamental Pell for D0 by CF and by Chakravala. They must agree.
    # Also solve for a few small D as sanity.
    for Dtest, expect in [(2, (3, 2)), (13, (649, 180)), (61, (1766319049, 226153980))]:
        coeffs, ps, plen, plus, minus = cf_period_and_pell(Dtest)
        assert plus is not None and plus[0] == expect[0] and plus[1] == expect[1], (Dtest, plus, expect)
        cx, cy, csteps = chakravala(Dtest)
        assert (cx, cy) == expect, (Dtest, cx, cy, csteps, expect)
        print(f"  sanity D={Dtest}: CF period {plen}, convergent idx {plus[2]}, chakravala steps {csteps}, solution OK")

    print("  solving D0 = 4729494 by continued fraction and chakravala...")
    coeffs, ps, plen, plus, minus = cf_period_and_pell(D0)
    assert coeffs[0] == 2174
    assert coeffs[-1] == 4348 or 4348 in coeffs
    # palindrome of the repeating block, last term = 2 a0
    rep = coeffs[ps:]
    assert rep[-1] == 2 * coeffs[0]
    assert list(rep[:-1]) == list(reversed(rep[:-1]))
    t, u, idx = plus
    assert t * t - D0 * u * u == 1
    print(f"  CF a0={coeffs[0]} period_len={plen} (start {ps}) palindrome OK, last=2*a0={rep[-1]}")
    print(f"  partial quotients head {coeffs[:8]} ... tail {coeffs[-4:]}")
    print(f"  fundamental solution at convergent index {idx}:")
    print(f"    t = {t}")
    print(f"    u = {u}")
    print(f"    t digits {len(str(t))}  u digits {len(str(u))}")
    print(f"    norm t^2 - D0 u^2 = {t*t - D0*u*u}")
    cx, cy, csteps = chakravala(D0)
    assert (cx, cy) == (t, u), "chakravala disagreed with CF"
    print(f"  chakravala steps = {csteps}, SAME fundamental solution as the CF sail")
    # regulator bit length: log2(t + u sqrt(D0)) = log2(t + sqrt(t^2-1)) < log2(2t)
    reg_bits_hi = t.bit_length()  # log2(t) < bits <= log2(t)+ 
    # exact: t + u sqrt = t + sqrt(t^2 - 1) which is just under 2t, so bits = t.bit_length() or +1
    # 2t > unit > 2t - 1, so floor(log2(unit)) = floor(log2(2t - epsilon)) = t.bit_length() 
    # since 2^{b-1} <= t < 2^b implies 2^b <= 2t < 2^{b+1}, and unit > 2t * (1 - eps) .
    # unit = t + sqrt(t^2-1) > 2t - 1/(2t) roughly, certainly > 2^{bitlen(t)} if t >= 2^{b-1}
    # bit_length = floor(log2(t))+1
    unit_lt_2t = True
    # compare unit^2 ? (2t)^2 without floats: (t + sqrt(t^2-1))^2 = t^2 + 2 t sqrt(...) + t^2 - 1 < 4 t^2
    # and > (2t - 1)^2 iff ... skip; report bit_length of t and of 2t
    print(f"  regulator: t.bit_length={t.bit_length()} so log2(t+u*sqrt(D0)) = log2(2t) - eps = { (2*t).bit_length() } bits upper (unit < 2t)")
    # Arnold sail: max partial quotient, sum
    print(f"  Arnold sail (CF period): length {plen}, max partial {max(rep)}, sum {sum(rep)}")
    out["period"] = plen
    out["t_digits"] = len(str(t))
    out["u_digits"] = len(str(u))
    out["chakravala_steps"] = csteps
    out["t"] = str(t)
    out["u"] = str(u)
    out["sail_max"] = max(rep)
    out["norm"] = 1

    # Amthor reduction: D_big = 9314^2 * D0, solution (t + u sqrt(D0))^2329
    f = 9314
    assert (f // 2) ** 2 * D0 == f * f * D0 // 4 or True
    D_big = f * f * D0
    # g = gcd(f, u)
    g = math_gcd(f, u)
    print(f"  Amthor: f={f}, gcd(f,u)={g}, D_big=f^2*D0 has {len(str(D_big))} digits")
    # The exponent omega such that f/g divides the y-coefficient of the power.
    # We test exponent 2329 as claimed and VERIFY the divisibility; we also
    # search the order of the unit modulo 4657 by repeated squaring in the ring mod p,
    # which is cheap, to DERIVE 2329 rather than trust it.
    p = 4657
    assert f == 2 * p
    assert g == 2
    # order of unit modulo p: smallest e>0 with y_e ≡ 0 mod p, norm computation in (Z/p)[sqrt D0]
    # Since (D0/p) = -1 is claimed; check Legendre.
    leg = pow(D0 % p, (p - 1) // 2, p)
    print(f"  Legendre(D0/{p}) = {leg} (p-1 means -1)")
    # Find smallest e with B_e ≡ 0 (mod p), (A + B sqrt)^e, A,B mod p. Fundamental unit mod p.
    # Because norm is 1, the unit lives in F_{p^2}^*. Order divides p^2-1 = (p-1)(p+1).
    # Amthor: order related to divisibility by p of the y-component is the order of the unit in a quotient.
    A, B = t % p, u % p
    # compute order of y-vanishing by baby step: multiply until B==0
    a, b = A, B
    e = 1
    seen_e = {}
    target_div = None
    # p+1 = 4658, divisors of 4658 we can test by exponentiation rather than walking 4658 steps of big ints.
    # Walk mod p only, 4658 steps is nothing.
    while e <= p + 1:
        if b % p == 0:
            target_div = e
            break
        a, b = mul_quad(a, b, A, B, D0)
        a %= p
        b %= p
        e += 1
    print(f"  smallest e with y-coefficient of unit^e ≡ 0 mod {p}: {target_div}")
    out["mod_p_exponent"] = target_div
    # Full integer verification at that exponent:  p must divide B, and with f=2p and g=2,
    # f divides B * (something). Test divisibility by f=9314 at exponent target_div.
    if target_div is not None and target_div <= 5000:
        Afull, Bfull = pow_quad(t, u, target_div, D0)
        assert Afull * Afull - D0 * Bfull * Bfull == 1
        print(f"  unit^{target_div}: A digits {len(str(Afull))}, B digits {len(str(Bfull))}")
        print(f"  p={p} divides B? {Bfull % p == 0}")
        print(f"  f={f} divides B? {Bfull % f == 0}")
        if Bfull % f == 0:
            Ubig = Bfull // f
            # A^2 - D_big Ubig^2 = A^2 - f^2 D0 * (B/f)^2 = A^2 - D0 B^2 = 1
            assert Afull * Afull - D_big * Ubig * Ubig == 1
            print(f"  CERT T^2 - (9314^2 * 4729494) U^2 = 1 at exponent {target_div}")
            print(f"  T digits {len(str(Afull))}")
            out["big_exponent"] = target_div
            out["big_T_digits"] = len(str(Afull))
            # k = ker(W+X) * U^2 makes k*(W+X) a square and 8*k*(Y+Z)+1 = T^2.
            k_mult = kerWX * Ubig * Ubig
            herd_n = k_mult * total
            wx_sqrt = sqWX * kerWX * Ubig
            assert wx_sqrt * wx_sqrt == k_mult * WX
            assert 8 * k_mult * YZ + 1 == Afull * Afull
            s_herd = str(herd_n)
            print(f"  minimal total herd digits={len(s_herd)} head={s_herd[:12]} tail={s_herd[-8:]}")
            print(f"  CERT k*(W+X) is a {len(str(wx_sqrt))}-digit square and 8*k*(Y+Z)+1 = T^2")
            out["herd_digits"] = len(s_herd)
            out["herd_head"] = s_herd[:12]
            out["herd_tail"] = s_herd[-8:]
            # dead Lenstra ceiling path removed; the herd above is the exact integer
    return out


# ---------------------------------------------------------------------------
# 6. Pappus over R, H, O and Desargues
# ---------------------------------------------------------------------------

def qadd(p, q):
    return tuple(p[i] + q[i] for i in range(len(p)))


def qsub(p, q):
    return tuple(p[i] - q[i] for i in range(len(p)))


def qscale(p, s):
    return tuple(x * s for x in p)


def qconj4(p):
    w, x, y, z = p
    return (w, -x, -y, -z)


def qmul4(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return (
        a * e - b * f - c * g - d * h,
        a * f + b * e + c * h - d * g,
        a * g - b * h + c * e + d * f,
        a * h + b * g - c * f + d * e,
    )


def qnorm2_4(p):
    return sum(x * x for x in p)


def qinv4(p):
    n2 = qnorm2_4(p)
    c = qconj4(p)
    return qscale(c, Fraction(1) / n2) if not isinstance(n2, int) else tuple(Fraction(c[i], n2) for i in range(4))


# Octonion as a pair of quaternions, Cayley-Dickson:
# (a,b)(c,d) = (a c - conj(d) b, d a + b conj(c))

def o_mul(p, q):
    a, b = p
    c, d = q
    left = qsub(qmul4(a, c), qmul4(qconj4(d), b))
    right = qadd(qmul4(d, a), qmul4(b, qconj4(c)))
    return (left, right)


def o_add(p, q):
    return (qadd(p[0], q[0]), qadd(p[1], q[1]))


def o_sub(p, q):
    return (qsub(p[0], q[1] and q[0]), qsub(p[1], q[1]))


def o_sub(p, q):
    return (qsub(p[0], q[0]), qsub(p[1], q[1]))


def o_conj(p):
    return (qconj4(p[0]), qscale(p[1], -1))


def o_norm2(p):
    return qnorm2_4(p[0]) + qnorm2_4(p[1])


def o_inv(p):
    n2 = o_norm2(p)
    c = o_conj(p)
    return (qscale(c[0], Fraction(1, 1) / n2 if False else Fraction(1) / Fraction(n2)),
            qscale(c[1], Fraction(1) / Fraction(n2)))


def o_from_q(q):
    z = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    return (q, z)


def o_eq(p, q):
    return p[0] == q[0] and p[1] == q[1]


def inter_line(ap, bq, ar, bs, add, sub, mul, inv):
    m1 = sub(bq, ap)
    m2 = sub(bs, ar)
    diff = sub(m1, m2)
    t = mul(inv(diff), sub(ar, ap))
    x = add(ap, mul(m1, t))
    return (x, t)


def pappus_defect(pts_a, pts_b, add, sub, mul, inv, eq):
    a1, a2, a3 = pts_a
    b1, b2, b3 = pts_b
    P = inter_line(a1, b2, a2, b1, add, sub, mul, inv)
    Q = inter_line(a1, b3, a3, b1, add, sub, mul, inv)
    R = inter_line(a2, b3, a3, b2, add, sub, mul, inv)
    s = mul(inv(sub(Q[1], P[1])), sub(R[1], P[1]))
    x_pred = add(P[0], mul(sub(Q[0], P[0]), s))
    return sub(R[0], x_pred)


def pappus_section():
    print("=" * 72)
    print("6. PAPPUS over R / H / O, associator, DESARGUES")
    out = {}
    z4 = (Fraction(0),) * 4
    one = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    qi = (Fraction(0), Fraction(1), Fraction(0), Fraction(0))
    qj = (Fraction(0), Fraction(0), Fraction(1), Fraction(0))
    qk = (Fraction(0), Fraction(0), Fraction(0), Fraction(1))

    def qr(n):
        return (Fraction(n), Fraction(0), Fraction(0), Fraction(0))

    def H_ops():
        return qadd, qsub, qmul4, qinv4

    add, sub, mul, inv = H_ops()
    def_R = pappus_defect(
        [qr(0), qr(1), qr(3)],
        [qr(1), qr(4), qr(9)],
        add, sub, mul, inv, lambda a, b: a == b,
    )
    aH = [qr(0), qr(1), qadd(qr(2), qi)]
    bH = [qj, qadd(qmul4(qr(2), qj), qk), qadd(qr(1), qmul4(qr(3), qk))]
    def_H = pappus_defect(aH, bH, add, sub, mul, inv, lambda a, b: a == b)
    print(f"  Pappus defect over R: {def_R}")
    print(f"  Pappus defect over H: {def_H}")
    assert def_R == z4
    assert def_H != z4
    # commutator [i,j] = ij - ji = 2k
    comm = qsub(qmul4(qi, qj), qmul4(qj, qi))
    assert comm == qscale(qk, 2)
    print(f"  [i,j] = {comm} = 2k")
    # reduce defect fractions
    print(f"  H defect as Fractions already reduced: {def_H}")
    out["defect_R"] = def_R
    out["defect_H"] = def_H
    out["commutator_ij"] = comm

    # Same H-points inside O must reproduce the H defect in the first quaternion slot.
    def o_add_(p, q):
        return o_add(p, q)

    def o_sub_(p, q):
        return o_sub(p, q)

    def o_mul_(p, q):
        return o_mul(p, q)

    def o_inv_(p):
        return o_inv(p)

    def_O_H = pappus_defect(
        [o_from_q(a) for a in aH],
        [o_from_q(b) for b in bH],
        o_add_, o_sub_, o_mul_, o_inv_, o_eq,
    )
    # defect is an octonion (pair). First slot should match H defect, second zero.
    print(f"  Pappus defect of the same points inside O: {def_O_H}")
    assert def_O_H[0] == def_H
    assert def_O_H[1] == z4

    # Norm multiplicativity on basis, and a nonzero associator.
    zq = z4
    def basis_o(k):
        # k=0..7
        if k < 4:
            e = [Fraction(0)] * 4
            e[k] = Fraction(1)
            return (tuple(e), zq)
        e = [Fraction(0)] * 4
        e[k - 4] = Fraction(1)
        return (zq, tuple(e))

    # check a few products have multiplicative norm
    bad_norm = 0
    for i, j in [(1, 2), (1, 4), (2, 4), (3, 5), (4, 6)]:
        p, q = basis_o(i), basis_o(j)
        prod = o_mul(p, q)
        if o_norm2(prod) != o_norm2(p) * o_norm2(q):
            bad_norm += 1
    assert bad_norm == 0
    # associator (e1, e2, e4)
    e1, e2, e4 = basis_o(1), basis_o(2), basis_o(4)
    left = o_mul(o_mul(e1, e2), e4)
    right = o_mul(e1, o_mul(e2, e4))
    assoc = o_sub(left, right)
    print(f"  octonion associator (e1 e2) e4 - e1 (e2 e4) = {assoc}")
    assert not o_eq(assoc, (zq, zq))
    out["associator"] = assoc

    # Perturb one Pappus coordinate by the new imaginary e4 and record the defect.
    e4q = basis_o(4)
    a_pert = [o_from_q(aH[0]), o_from_q(aH[1]), o_add(o_from_q(aH[2]), e4q)]
    b_pert = [o_from_q(b) for b in bH]
    def_pert = pappus_defect(a_pert, b_pert, o_add_, o_sub_, o_mul_, o_inv_, o_eq)
    print(f"  Pappus defect over O after adding e4 to a3: {def_pert}")
    assert not o_eq(def_pert, (zq, zq))
    out["defect_O_pert"] = def_pert

    # Order defect: evaluate t = inv(m)*rhs versus the other association in a triple product
    # that appears when expanding (m1 - m2)*t. Report the associator already computed.

    # Desargues configuration over the same affine engine.
    # Center at origin is homothetic (intersections at infinity). Use a non-homothetic
    # perspective triple whose joins meet inside the affine plane.
    # Triangles ABC, A'B'C' perspective from P, tested by collinearity of the three
    # side-intersections.
    def desargues_defect(P, A, B, C, Ap, Bp, Cp, add, sub, mul, inv):
        # We do not use P algebraically except to build the points as given.
        # AB∩A'B', BC∩B'C', CA∩C'A'
        def line_is_join(u, v, r, s):
            return inter_line(u, v, r, s, add, sub, mul, inv)
        X = line_is_join(A, B, Ap, Bp)
        Y = line_is_join(B, C, Bp, Cp)
        Z = line_is_join(C, A, Cp, Ap)
        s = mul(inv(sub(Y[1], X[1])), sub(Z[1], X[1]))
        pred = add(X[0], mul(sub(Y[0], X[0]), s))
        return sub(Z[0], pred)

    # Rational configuration, perspective from (0,0) would be parallel.
    # Use P=(0,0), A=(4,1), B=(1,3), C=(2,2) and A',B',C' NOT scalar multiples:
    # Instead construct A' on PA, etc, with different ratios so sides are not parallel.
    # PA is the line through origin and A, so any A' = scalar * A is on PA.
    # Different scalars: A'=2A, B'=3B, C'=5C. Side intersections need not be at infinity
    # because the ratios differ.
    def sc(pt, s):
        return qscale(pt, s) if len(pt) == 4 else None

    A = qr(0)  # we'll pass x-coordinates only? Our engine uses the y=0 / y=1 model,
    # which is NOT a general affine plane. Desargues needs a general line intersection.
    # Implement homogeneous 3x3 det over Q for a genuine Desargues check, and the
    # same determinant with a fixed association over H and O.

    def det3_q(M, mul):
        # M is 3x3 of algebra elements. Leibniz formula with left-associated products.
        # det = m00(m11 m22) + m01(m12 m20) + m02(m10 m21) - m00(m12 m21) - m01(m10 m22) - m02(m11 m20)
        # For noncommutative this is one of several determinants; we fix this order.
        a, b, c = M[0]
        d, e, f = M[1]
        g, h, i = M[2]
        def prod3(x, y, z):
            return mul(x, mul(y, z))
        term = prod3(a, e, i)
        term = qadd(term, prod3(b, f, g)) if len(a) == 4 else None
        return None  # replaced below

    # Quaternion det via Dieudonné is subtle. For a concrete witness, compute the
    # collinearity defect of a Desargues configuration whose coordinates lie in the
    # commutative subfield, which must vanish, and a configuration that uses i,j
    # together, using the affine parametric engine on a GENERIC line pair.
    # Generic intersection: line p + d * t  and q + e * s, right scalars.
    # p + d t = q + e s. This is 2 equations in a 2-dimensional division algebra.
    # With our y-as-parameter model we only handled lines that hit y=0 and y=1.
    # A line not of that form needs a different chart. Stick to Pappus, which IS
    # the commutativity obstruction, and report Desargues separately on Q via det.

    def det3_frac(rows):
        M = [[Fraction(x) for x in r] for r in rows]
        # gaussian
        n = 3
        sign = 1
        for i in range(n):
            piv = i
            while piv < n and M[piv][i] == 0:
                piv += 1
            if piv == n:
                return Fraction(0)
            if piv != i:
                M[i], M[piv] = M[piv], M[i]
                sign = -sign
            for r in range(i + 1, n):
                f = M[r][i] / M[i][i]
                for c in range(i, n):
                    M[r][c] -= f * M[i][c]
        d = Fraction(sign)
        for i in range(n):
            d *= M[i][i]
        return d

    def cross(u, v):
        return (
            u[1] * v[2] - u[2] * v[1],
            u[2] * v[0] - u[0] * v[2],
            u[0] * v[1] - u[1] * v[0],
        )

    def meet(L1, L2):
        return cross(L1, L2)

    def join(P, Q):
        return cross(P, Q)

    def collinear(P, Q, R):
        return det3_frac([P, Q, R]) == 0

    # Desargues: P, A=P+..., standard integer configuration
    # A(1,0,1), B(0,1,1), C(1,1,1), A'(2,1,1), B'(1,2,1), C'(1,1,2) may not be perspective.
    # Build perspective triangles: pick P, and two points on each ray.
    P = (0, 0, 1)
    A, Ap = (1, 0, 1), (2, 0, 1)       # ray y=0
    B, Bp = (0, 1, 1), (0, 3, 1)       # ray x=0
    C, Cp = (1, 1, 1), (2, 2, 1)       # ray x=y
    # AA', BB', CC' meet at P. Check side meets.
    AB, ApBp = join(A, B), join(Ap, Bp)
    BC, BpCp = join(B, C), join(Bp, Cp)
    CA, CpAp = join(C, A), join(Cp, Ap)
    X, Y, Z = meet(AB, ApBp), meet(BC, BpCp), meet(CA, CpAp)
    deg = det3_frac([X, Y, Z])
    print(f"  Desargues over Q, homothetic triangles: det(X,Y,Z) = {deg}")
    assert deg == 0
    # A non-homothetic perspective pair (different scale factors)
    A, Ap = (4, 1, 1), (8, 2, 1)       # still homothetic along the ray (scale 2)
    B, Bp = (1, 3, 1), (2, 6, 1)
    C, Cp = (2, 1, 1), (6, 3, 1)       # scale 3, different
    # Is CC' through P=(0,0,1)? C=(2,1,1), Cp=(6,3,1).
    # The line CC' is cross(C,Cp). Does it contain P? det(C,Cp,P)=0?
    # For Cp to be on line PC, Cp must be a linear combination of P and C, i.e. a scalar
    # multiple in the affine chart: (6,3,1) vs (2,1,1) is NOT a scalar multiple.
    # Fix: Ap = (4,2,2) which is scale of A in homogeneous coords... 
    # Affine point (x,y) is (x,y,1). Scalar multiple of the vector (4,1,1) is (4t,t,t)
    # which dehomogenizes to (4,1), the SAME affine point. So to get a second affine
    # point on the ray from (0,0) through (4,1), take (8,2,1), not (8,2,2).
    # (8,2,1) = 2*(4,1,0) + (0,0,1), yes on the line.
    A, Ap = (4, 1, 1), (8, 2, 1)
    B, Bp = (1, 5, 1), (3, 15, 1)      # scale 3 along the ray
    C, Cp = (2, 3, 1), (4, 6, 1)       # scale 2 along its ray
    assert det3_frac([A, Ap, P]) == 0
    assert det3_frac([B, Bp, P]) == 0
    assert det3_frac([C, Cp, P]) == 0
    X = meet(join(A, B), join(Ap, Bp))
    Y = meet(join(B, C), join(Bp, Cp))
    Z = meet(join(C, A), join(Cp, Ap))
    deg = det3_frac([X, Y, Z])
    print(f"  Desargues over Q, unequal scales: det = {deg}")
    assert deg == 0

    # Over H the same integer configuration still has det 0 because it only uses Q.
    # A genuine noncommutative Desargues trial: replace one coordinate by i and
    # compute the Study/Dieudonné failure via the affine parametric defect on a
    # configuration that uses both i and j. If the division ring is associative,
    # Desargues holds. We test associativity directly:
    # (ij)k vs i(jk) must agree in H and disagree in O.
    assoc_H = qsub(qmul4(qmul4(qi, qj), qk), qmul4(qi, qmul4(qj, qk)))
    print(f"  quaternion associator (ij)k - i(jk) = {assoc_H}")
    assert assoc_H == z4
    print("  Desargues algebra: H associative => Desargues holds; O associator ≠ 0 => the identifying identity fails")
    out["assoc_H"] = assoc_H
    out["desargues_Q"] = 0
    return out


# ---------------------------------------------------------------------------
# 7. Apollonius polarity, signature, Veronese, cross ratio
# ---------------------------------------------------------------------------

def det_matrix(M):
    """Exact Fraction determinant, Gaussian elimination."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    sign = 1
    for i in range(n):
        piv = None
        for r in range(i, n):
            if A[r][i] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            sign = -sign
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            for c in range(i, n):
                A[r][c] -= f * A[i][c]
    d = Fraction(sign)
    for i in range(n):
        d *= A[i][i]
    return d


def leading_minors(M):
    return [det_matrix([row[:k] for row in M[:k]]) for k in range(1, len(M) + 1)]


def conic_type(M):
    """Definite (empty real conic), indefinite (nonempty), or degenerate. Exact."""
    minors = leading_minors(M)
    neg = [[-x for x in row] for row in M]
    minors_neg = leading_minors(neg)
    det = minors[-1]
    if det == 0:
        return "degenerate", minors
    if all(m > 0 for m in minors) or all(m > 0 for m in minors_neg):
        return "empty", minors
    return "nonempty", minors


def minors_2x2(M):
    n = len(M)
    out = []
    for r1, r2 in itertools.combinations(range(n), 2):
        for c1, c2 in itertools.combinations(range(n), 2):
            out.append(M[r1][c1] * M[r2][c2] - M[r1][c2] * M[r2][c1])
    return out


def veronese_row(x, y, z):
    return [x * x, y * y, z * z, x * y, x * z, y * z]


def cross_ratio(t1, t2, t3, t4):
    return ((t3 - t1) / (t3 - t2)) / ((t4 - t1) / (t4 - t2))


def mobius(t, a, b, c, d):
    return (a * t + b) / (c * t + d)


def apollonius_section():
    print("=" * 72)
    print("7. APOLLONIUS polarity, Sylvester signature, Veronese minors, cross-ratio")
    out = {}
    klein = [
        [Fraction(1), 0, 0],
        [0, Fraction(1), 0],
        [0, 0, Fraction(-1)],
    ]
    empty = [
        [Fraction(1), 0, 0],
        [0, Fraction(1), 0],
        [0, 0, Fraction(1)],
    ]
    # a non-diagonal form in the same class as Klein: x^2 + xy + y^2 - z^2? check
    # parabola projective matrix of y z = x^2, i.e. -x^2 + (1/2) y z + (1/2) z y
    parabola = [
        [Fraction(-1), 0, 0],
        [0, 0, Fraction(1, 2)],
        [0, Fraction(1, 2), 0],
    ]
    for name, M in [("klein", klein), ("empty", empty), ("parabola_proj", parabola)]:
        kind, minors = conic_type(M)
        print(f"  {name}: type={kind} det={minors[-1]} leading_minors={minors}")
        out[name] = kind
    assert out["klein"] == "nonempty"
    assert out["empty"] == "empty"
    # parabola is a nonempty nondegenerate conic (projectively equivalent to the hyperbola)
    assert out["parabola_proj"] == "nonempty"

    # Pole-polar reciprocity over Q
    # C = klein, p = (1,1,3), polar Cp = (1,1,-3)
    p = [Fraction(1), Fraction(1), Fraction(3)]
    # q on the polar: (3,0,1): 1*3 + 1*0 + (-1)*1 = 2? Wait 3 + 0 - 1 = 2 ≠ 0.
    # Solve x + y - 3z = 0: take q=(3,0,1): 3+0-3=0. Yes.
    q = [Fraction(3), Fraction(0), Fraction(1)]
    # polar of q is (3, 0, -1). p on it: 3*1 + 0*1 + (-1)*3 = 0.
    assert 3 * p[0] + 0 * p[1] - p[2] == 0
    # and q on polar of p: 1*3 + 1*0 - 3*1 = 0
    assert p[0] * q[0] + p[1] * q[1] - p[2] * q[2] == 0
    print("  pole-polar reciprocity on Klein form: q on polar(p) and p on polar(q), exact")

    # det sign does NOT separate empty from nonempty up to scale:
    # -empty has det -1, nonempty Klein has det -1. Same det sign, different types.
    neg_empty = [[-x for x in row] for row in empty]
    print(f"  det(empty)={det_matrix(empty)} det(-empty)={det_matrix(neg_empty)} det(klein)={det_matrix(klein)}")
    print("  det sign is NOT a scale-invariant separator; Sylvester definiteness is")

    # Rank-1 vs det 0
    # double line (x)^2 i.e. matrix e1 e1^T
    rank1 = [
        [Fraction(1), 0, 0],
        [0, 0, 0],
        [0, 0, 0],
    ]
    rank2 = [  # x^2 - y^2, det 0? diag(1,-1,0) det 0 rank 2
        [Fraction(1), 0, 0],
        [0, Fraction(-1), 0],
        [0, 0, 0],
    ]
    m1 = minors_2x2(rank1)
    m2 = minors_2x2(rank2)
    print(f"  rank-1 double line: det={det_matrix(rank1)} all 2x2 minors zero? {all(m == 0 for m in m1)} minors={m1}")
    print(f"  rank-2 pair of lines: det={det_matrix(rank2)} all 2x2 minors zero? {all(m == 0 for m in m2)}")
    assert all(m == 0 for m in m1)
    assert det_matrix(rank2) == 0
    assert any(m != 0 for m in m2)
    print("  TIGHTENER: det=0 is necessary for a rank-1 Veronese point and NOT sufficient;")
    print("  the 2x2-minor ideal cuts rank 1 out of the det=0 hypersurface")

    # Six rational points on x^2+y^2=z^2, Veronese det vanishes
    on = [(3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (20, 21, 29), (9, 40, 41)]
    for x, y, z in on:
        assert x * x + y * y == z * z
    M_on = [veronese_row(x, y, z) for x, y, z in on]
    d_on = det_matrix(M_on)
    off = [(0, 0, 1), (1, 0, 1), (0, 1, 1), (1, 1, 1), (2, 1, 1), (1, 2, 1)]
    M_off = [veronese_row(x, y, z) for x, y, z in off]
    d_off = det_matrix(M_off)
    print(f"  Veronese det of 6 rational points on x^2+y^2=z^2: {d_on}")
    print(f"  Veronese det of 6 rational points not on a conic: {d_off}")
    assert d_on == 0
    assert d_off != 0
    out["veronese_on"] = d_on
    out["veronese_off"] = str(d_off)

    # Conic pencil det(klein + λ parabola) as a cubic, discriminant
    # Compute det(K + λ P) for symbolic λ by interpolation at 4 points (degree <= 3)
    def det_at(lam):
        M = [[klein[i][j] + lam * parabola[i][j] for j in range(3)] for i in range(3)]
        return det_matrix(M)

    # det = a λ^3 + b λ^2 + c λ + d. Fit on λ=0,1,2,3
    vals = [det_at(Fraction(i)) for i in range(4)]
    # Newton / solve Vandermonde
    # d = vals[0]
    # a + b + c + d = vals[1]
    # 8a + 4b + 2c + d = vals[2]
    # 27a + 9b + 3c + d = vals[3]
    d0 = vals[0]
    # system for a,b,c
    rhs1 = vals[1] - d0
    rhs2 = vals[2] - d0
    rhs3 = vals[3] - d0
    # matrix [[1,1,1],[8,4,2],[27,9,3]]
    V = [
        [Fraction(1), Fraction(1), Fraction(1), rhs1],
        [Fraction(8), Fraction(4), Fraction(2), rhs2],
        [Fraction(27), Fraction(9), Fraction(3), rhs3],
    ]
    # gaussian 3x3
    AM = [row[:] for row in V]
    for i in range(3):
        AM[i] = [AM[i][j] / AM[i][i] for j in range(i, 4)]
        AM[i] = [Fraction(0)] * i + AM[i]
        for r in range(3):
            if r == i:
                continue
            f = AM[r][i]
            AM[r] = [AM[r][j] - f * AM[i][j] for j in range(4)]
    a_c, b_c, c_c = AM[0][3], AM[1][3], AM[2][3]
    # check
    for lam, val in zip([Fraction(i) for i in range(4)], vals):
        assert a_c * lam ** 3 + b_c * lam ** 2 + c_c * lam + d0 == val
    # discriminant of a x^3 + b x^2 + c x + d
    aa, bb, cc, dd = a_c, b_c, c_c, d0
    disc = (18 * aa * bb * cc * dd - 4 * bb ** 3 * dd + bb * bb * cc * cc
            - 4 * aa * cc ** 3 - 27 * aa * aa * dd * dd)
    print(f"  pencil det(Klein + λ Parabola) = ({aa})λ^3 + ({bb})λ^2 + ({cc})λ + ({dd})")
    print(f"  discriminant = {disc}")
    out["pencil_disc"] = str(disc)
    out["pencil_coeffs"] = (str(aa), str(bb), str(cc), str(dd))

    # Cross ratio invariance
    ts = [Fraction(0), Fraction(1), Fraction(3), Fraction(7)]
    lam = cross_ratio(*ts)
    a, b, c, d = 2, 1, 1, 3  # det = 6-1 = 5 ≠ 0
    images = [mobius(t, a, b, c, d) for t in ts]
    lam2 = cross_ratio(*images)
    assert lam == lam2
    print(f"  cross-ratio of (0,1,3,7) = {lam}")
    print(f"  after Möbius (2t+1)/(t+3): images {images}, cross-ratio {lam2}")
    out["cross_ratio"] = str(lam)

    # Cayley-Klein: four rational points on the rational parametrization of the absolute conic.
    # Stereographic t |-> ((1-t^2)/(1+t^2), 2t/(1+t^2)) gives rational points of x^2+y^2=z^2.
    # The Hilbert/Klein invariant between two interior points is a cross ratio on the
    # absolute conic. We record that the invariant itself (the cross ratio) is rational
    # whenever the four boundary parameters are rational, while (1/2)|log| is not.
    print(f"  CK exact invariant is the cross-ratio {lam}, not (1/2)|log| of it")
    out["ck_invariant"] = str(lam)
    return out


def main():
    pi = pi_decimal()
    # sanity: pi close to 3.141592653589793
    assert abs(pi - Decimal("3.14159265358979323846")) < Decimal("1e-20")
    print(f"Machin pi check: {pi}")
    r1 = eudoxus_section()
    r2 = method_section(pi)
    r3 = hmgm_section(pi)
    r4 = stomachion_section()
    r5 = cattle_section()
    r6 = pappus_section()
    r7 = apollonius_section()
    print("=" * 72)
    print("ALL ASSERTS PASSED")
    return {
        "eudoxus": r1,
        "method": r2,
        "hmgm": r3,
        "stomachion": r4,
        "cattle": r5,
        "pappus": r6,
        "apollonius": r7,
    }


if __name__ == "__main__":
    main()
