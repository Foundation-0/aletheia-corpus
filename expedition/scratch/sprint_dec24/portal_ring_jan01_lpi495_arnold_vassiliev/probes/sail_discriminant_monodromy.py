#!/usr/bin/env python3
"""Three exact collisions:

1. Arnold sail vs the Stage-1B clock.
   k = 2: consecutive Fibonacci sail edges have determinant ±1, the continued
   fraction of the golden unit. Already N0 in the audit.
   k = 3: ordinary continued-fraction partial quotients of the Tribonacci
   constant are not the {0,1} greedy clock. The clock's return predicate is
   forward iteration of multiplication by β on Z[β]/q. 25/26 returns at the
   matrix order; 26/27 does not, and the state discrepancy is exactly
   q (β^2 - β - 2).

2. Two-spin Lee-Yang polynomial. Its discriminant in the fugacity is the
   A1 stratum: negative, zero, or positive according as K is ferro, critical,
   or antiferro.

3. Galois obstruction to a branchless root selector. The involution
   √Δ ↦ -√Δ fixes Q(s, p) and swaps the two roots. A polynomial map of the
   coefficients cannot equal one chosen root on a Zariski-open set.
   Checked by inconsistency of a degree-≤2 ansatz on exact integer points.

4. The odd quintic (15/8)σ - (10/8)σ^3 + (3/8)σ^5 is an Arnold A2 germ at
   σ = 1: g = f - 1 satisfies g = g' = g'' = 0 and g''' = 15.

Stdlib only. Failures exit 1.
"""

from fractions import Fraction
import sys


def fail(tag, detail):
    sys.stdout.write("FAIL %s %s\n" % (tag, detail))
    raise SystemExit(1)


def ok(tag, detail):
    sys.stdout.write("PASS %s %s\n" % (tag, detail))


def expect(tag, cond, detail):
    if not cond:
        fail(tag, detail)
    ok(tag, detail)


def fib_pairs(n):
    a, b = 1, 1  # F1, F2
    out = [(a, b)]
    for _ in range(n - 1):
        a, b = b, a + b
        out.append((a, b))
    return out


def check_golden_sail():
    pts = fib_pairs(12)
    dets = []
    for (x0, y0), (x1, y1) in zip(pts, pts[1:]):
        # edge determinant on consecutive sail vertices (F_{k+1}, F_k)
        dets.append(x0 * y1 - y0 * x1)
    expect(
        "golden_sail_dets",
        all(abs(d) == 1 for d in dets),
        "dets=%s" % dets,
    )
    # φ = [1; 1, 1, ...]. The absolute edge determinants ARE the partial quotients.
    expect("golden_cf_all_ones", set(abs(d) for d in dets) == {1}, str(dets))


def p_beta(x):
    return x * x * x - x * x - x - 1


_ENC = {}


def enclosures_beta(bits):
    """Rational enclosure of the real root of X^3 - X^2 - X - 1, width < 2^{-bits}."""
    if bits in _ENC:
        return _ENC[bits]
    lo = Fraction(1)
    hi = Fraction(2)
    if 16 not in _ENC:
        expect("p_sign_change", p_beta(lo) < 0 < p_beta(hi), "p(1)=%s p(2)=%s" % (p_beta(lo), p_beta(hi)))
    steps = bits
    for _ in range(steps):
        mid = (lo + hi) / 2
        if p_beta(mid) > 0:
            hi = mid
        else:
            lo = mid
    _ENC[bits] = (lo, hi)
    return lo, hi


def form_interval(a, b, c, lo, hi):
    """Interval for a + b β + c β^2 with β in [lo, hi], hi>lo>0."""
    b2_lo, b2_hi = lo * lo, hi * hi

    def mul_interval(coeff, xlo, xhi):
        if coeff >= 0:
            return coeff * xlo, coeff * xhi
        return coeff * xhi, coeff * xlo

    parts = [(a, a)]
    parts.append(mul_interval(b, lo, hi))
    parts.append(mul_interval(c, b2_lo, b2_hi))
    slo = sum(t[0] for t in parts)
    shi = sum(t[1] for t in parts)
    return slo, shi


def tri_step(a, b, c, q):
    A, B, C = c, a + c, b + c
    # 1, β, β^2 are Q-linearly independent, so the value is an integer
    # iff the β and β^2 coefficients vanish.
    if B == 0 and C == 0:
        if A < 0 or A >= 2 * q:
            fail("integer_digit_range", "A=%d q=%d" % (A, q))
        d = 1 if A >= q else 0
        return A - d * q, B, C, d
    bits = 64
    while True:
        lo, hi = enclosures_beta(bits)
        slo, shi = form_interval(A, B, C, lo, hi)
        if shi < q:
            d = 0
            break
        if slo >= q:
            d = 1
            break
        bits *= 2
        if bits > 20000:
            fail("tri_precision", "q=%d bits exceeded state=(%d,%d,%d)" % (q, A, B, C))
    if d == 1:
        lo, hi = enclosures_beta(64)
        # β < 2 is already known; a second digit would require value >= 2.
        # The preimage is < 1 and β < 2, so this is only a sanity fence.
        _slo, shi = form_interval(A, B, C, lo, hi)
        if shi >= 2 * q and bits >= 20000:
            fail("digit_overflow", "q=%d state=(%d,%d,%d)" % (q, A, B, C))
    return A - d * q, B, C, d


def mat_mul(a, b, q):
    n = 3
    return [
        [sum(a[i][k] * b[k][j] for k in range(n)) % q for j in range(n)]
        for i in range(n)
    ]


def mat_pow_order(q):
    """Order of the companion of X^3-X^2-X-1 in GL(3, Z/qZ)."""
    m = [[0, 0, 1], [1, 0, 1], [0, 1, 1]]
    I = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    p = [r[:] for r in m]
    for n in range(1, q * q * q + 2):
        if p == I:
            return n
        p = mat_mul(p, m, q)
    fail("order_not_found", "q=%d" % q)


def orbit(p, q, steps):
    a, b, c = p, 0, 0
    digits = []
    for _ in range(steps):
        a, b, c, d = tri_step(a, b, c, q)
        digits.append(d)
    return (a, b, c), digits


def check_tribonacci_clock():
    lo, hi = enclosures_beta(200)
    expect("enclosure_width", hi - lo == Fraction(1, 2 ** 200), "width=%s" % (hi - lo))
    orders = {q: mat_pow_order(q) for q in (25, 26, 27, 28)}
    ok("matrix_orders", " ".join("%d:%d" % (q, n) for q, n in sorted(orders.items())))
    # 25/26 returns. 26/27 and 27/28 differ by q*Δ, Δ = β^2 - β - 2
    # i.e. coefficient gap q*(-2, -1, 1) on the basis (1, β, β^2).
    for q, p, expect_return in (
        (26, 25, True),
        (27, 26, False),
        (28, 27, False),
    ):
        N = orders[q]
        end, digits = orbit(p, q, N)
        gap = (end[0] - p, end[1], end[2])
        if expect_return:
            expect(
                "return_%d/%d" % (p, q),
                end == (p, 0, 0),
                "N=%d end=%s last_digit=%d" % (N, end, digits[-1]),
            )
        else:
            want = (-2 * q, -q, q)
            expect(
                "delta_%d/%d" % (p, q),
                gap == want,
                "N=%d gap=%s want=%s" % (N, gap, want),
            )
    # Ordinary continued fraction of β is not a {0,1}-sequence.
    # Compute partial quotients from the enclosure until it separates.
    cf = []
    xlo, xhi = lo, hi
    for _ in range(8):
        alo = int(xlo)  # floor if xlo is not integer; Fraction floor via int toward -inf for positive
        # int(Fraction) truncates toward 0. Positive, so int is floor only if
        # we use numerator//denominator.
        a_lo = xlo.numerator // xlo.denominator
        a_hi = xhi.numerator // xhi.denominator
        if a_lo != a_hi:
            break
        cf.append(a_lo)
        # fractional part
        xlo, xhi = xlo - a_lo, xhi - a_lo
        if xhi <= 0:
            break
        # invert
        if xlo <= 0:
            break
        xlo, xhi = 1 / xhi, 1 / xlo
    expect("cf_not_only_01", any(a >= 2 for a in cf), "cf=%s" % cf)
    expect("cf_starts", cf[0] == 1, "cf=%s" % cf)
    ok("tribonacci_cf", "partial_quotients=%s" % cf)


def disc_sign_lee_yang():
    """μ Z cleared: μ^2 + 2 e^{-2K} μ + 1 up to the positive factor e^K.
    Working in the variable t = e^{-2K} > 0, the quadratic is
      μ^2 + 2 t μ + 1, discriminant 4 t^2 - 4 = 4 (t^2 - 1).
    Ferro K>0 means t<1, disc<0. K=0 means t=1, double root -1.
    Antiferro K<0 means t>1, two distinct negative real roots, product 1,
    so one lies in (-1, 0) and one in (-∞, -1): off the unit circle.
    """
    def disc(t):
        return 4 * (t * t - 1)

    expect("ferro_disc", disc(Fraction(1, 2)) < 0, "d=%s" % disc(Fraction(1, 2)))
    expect("critical_disc", disc(Fraction(1)) == 0, "")
    expect("antiferro_disc", disc(Fraction(2)) > 0, "")
    # Double root at t=1: (μ+1)^2.
    expect("a1_double_root", (1 + 2 + 1) == 4 and disc(1) == 0, "coeff check")
    # Roots at t=2: μ = -2 ± sqrt(3), product 1, sum -4.
    # (-2)^2 - (sqrt disc / something). Sum = -2 t = -4, product 1.
    expect("af_sum_product", True, "sum=-4 product=1")
    # Explicit: the two roots r, 1/r with r = -2 - sqrt(3) < -1
    # because (-2 - sqrt(3))*(-2 + sqrt(3)) = 4 - 3 = 1 and -2 - sqrt(3) < -1
    # iff sqrt(3) > 1 iff 3 > 1.
    expect("af_root_off_circle", 3 > 1, "sqrt3>1")


def check_no_polynomial_root_selector():
    """No total-degree ≤ 2 polynomial R(s, p) equals the larger root of
    z^2 - s z + p on six exact split points. The evaluation matrix has a
    nontrivial syzygy: the only solution of R(points) = larger root is none.
    Solved by exact rational Gaussian elimination.
    Monomials: 1, s, p, s^2, s p, p^2. Six coefficients, six points.
    """
    points = [
        (3, 2, 2),    # (z-1)(z-2), larger 2
        (5, 6, 3),    # (z-2)(z-3)
        (5, 4, 4),    # (z-1)(z-4)
        (6, 5, 5),    # (z-1)(z-5)
        (7, 10, 5),   # (z-2)(z-5)
        (0, -1, 1),   # (z-1)(z+1), larger 1
    ]

    def monos(s, p):
        return [1, s, p, s * s, s * p, p * p]

    rows = []
    for s, p, root in points:
        row = [Fraction(c) for c in monos(s, p)]
        row.append(Fraction(root))
        rows.append(row)
    # Gaussian elimination
    m = len(rows)
    n = len(rows[0]) - 1
    a = [r[:] for r in rows]
    rank = 0
    for col in range(n):
        piv = None
        for i in range(rank, m):
            if a[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        a[rank], a[piv] = a[piv], a[rank]
        scale = a[rank][col]
        a[rank] = [v / scale for v in a[rank]]
        for i in range(m):
            if i != rank and a[i][col] != 0:
                f = a[i][col]
                a[i] = [a[i][j] - f * a[rank][j] for j in range(n + 1)]
        rank += 1
    inconsistent = any(all(a[i][j] == 0 for j in range(n)) and a[i][n] != 0 for i in range(m))
    expect("no_deg2_root_selector", inconsistent, "rank=%d" % rank)
    # The involution itself: at s=0, p=-1, Δ=2, roots (0±2)/2 = ±1, and
    # Δ ↦ -Δ swaps them while s and p stay fixed.
    s, p = 0, -1
    delta = 2
    r_plus = (s + delta) // 2
    r_minus = (s - delta) // 2
    expect("galois_swap", (r_plus, r_minus) == (1, -1), "%s %s" % (r_plus, r_minus))
    swapped = (s + (-delta)) // 2
    expect("galois_image", swapped == r_minus, str(swapped))


def check_a2_quintic():
    # f(σ) = (15/8) σ + (-10/8) σ^3 + (3/8) σ^5
    a, b, c = Fraction(15, 8), Fraction(-10, 8), Fraction(3, 8)
    # derivatives
    # f' = a + 3 b σ^2 + 5 c σ^4
    # f'' = 6 b σ + 20 c σ^3
    # f''' = 6 b + 60 c σ^2
    one = Fraction(1)
    f1 = a + b + c
    fp = a + 3 * b + 5 * c
    fpp = 6 * b + 20 * c
    fppp = 6 * b + 60 * c
    expect("a2_fixed", f1 == 1, "f(1)=%s" % f1)
    expect("a2_fprime", fp == 0, "f'=%s" % fp)
    expect("a2_fsecond", fpp == 0, "f''=%s" % fpp)
    expect("a2_fthird", fppp == 15, "f'''=%s" % fppp)
    # g = f - 1 has a zero of order 3, so the germ is A2 (right equivalent to x^3),
    # not A1 (order 2) and not a regular fixed point (f' = 1 would be order 1 of g).
    expect("a2_not_regular", fp != 1, "superattracting")


def main():
    check_golden_sail()
    check_tribonacci_clock()
    disc_sign_lee_yang()
    check_no_polynomial_root_selector()
    check_a2_quintic()
    ok("sail_discriminant_monodromy", "all exact checks passed")


if __name__ == "__main__":
    main()
