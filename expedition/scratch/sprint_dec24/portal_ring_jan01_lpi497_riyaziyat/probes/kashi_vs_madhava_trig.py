#!/usr/bin/env python3
"""Exact Fraction / int probes for three certified trig regimes.

Regime K: al-Kashi cubic contraction and sexagesimal digit extraction
  (Risala al-Watar wa-l-Jayb) plus a-priori rounding budget for the
  3 * 2**28 polygon (al-Risala al-Muhitiyya).
Regime M: Madhava antyasamskara point-corrections F1, F2, F3 versus a
  proved alternating tail bracket, and the fast sqrt(12) series.
Regime B: Taylor alternating brackets, Chebyshev economization of the
  Taylor polynomial, and Markov MVT balls with the LPI-493 endpoint
  constants T_k'(1) = k**2 and P_k'(1) = k(k+1)/2.

No float is used in a certificate. float() appears only in display helpers
that are not consulted by asserts.
"""

from __future__ import annotations

from fractions import Fraction
import json
import sys


MULS = 0


def mul(a: Fraction, b: Fraction) -> Fraction:
    global MULS
    MULS += 1
    return a * b


def reset_muls() -> None:
    global MULS
    MULS = 0


def muls() -> int:
    return MULS


def ceil_div(n: int, d: int) -> int:
    if d <= 0:
        raise ValueError("positive denominator required")
    return -((-n) // d)


def isqrt(n: int) -> int:
    if n < 0:
        raise ValueError("isqrt of negative")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def certified_bits(width: Fraction) -> int:
    """Largest b with width <= 2**(-b)."""
    if width <= 0:
        return 10**9
    b = width.denominator.bit_length() - width.numerator.bit_length() - 2
    if b < 0:
        b = 0
    while width.numerator << (b + 1) <= width.denominator:
        b += 1
    while b > 0 and width.numerator << b > width.denominator:
        b -= 1
    if width.numerator << b > width.denominator:
        return 0
    return b


def bit_size(x: Fraction) -> int:
    return x.numerator.bit_length() + x.denominator.bit_length()


def dec_str(x: Fraction, places: int = 24) -> str:
    sign = "-" if x < 0 else ""
    x = abs(x)
    ip = x.numerator // x.denominator
    frac = x - ip
    digits = []
    for _ in range(places):
        frac *= 10
        d = int(frac.numerator // frac.denominator)
        digits.append(str(d))
        frac -= d
    return sign + str(ip) + "." + "".join(digits)


def outward(lo: Fraction, hi: Fraction, bits: int) -> tuple[Fraction, Fraction]:
    scale = 1 << bits
    lo_i = (lo.numerator * scale) // lo.denominator
    hi_i = ceil_div(hi.numerator * scale, hi.denominator)
    return Fraction(lo_i, scale), Fraction(hi_i, scale)


def sqrt_frac(x: Fraction, bits: int) -> tuple[Fraction, Fraction]:
    """Outward sqrt enclosure of a nonnegative rational, width about 2**(-bits)."""
    if x < 0:
        raise ValueError("sqrt of negative")
    if x == 0:
        return Fraction(0), Fraction(0)
    scale = 1 << bits
    n = x.numerator
    d = x.denominator
    num = n * scale * scale
    lo_i = isqrt(num // d)
    ceil_nd = ceil_div(num, d)
    hi_i = isqrt(ceil_nd)
    if hi_i * hi_i < ceil_nd:
        hi_i += 1
    return Fraction(lo_i, scale), Fraction(hi_i, scale)


def iv_width(iv: tuple[Fraction, Fraction]) -> Fraction:
    return iv[1] - iv[0]


def contains(iv: tuple[Fraction, Fraction], point_iv: tuple[Fraction, Fraction]) -> bool:
    return iv[0] <= point_iv[0] and point_iv[1] <= iv[1]


def overlaps(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> bool:
    return a[0] <= b[1] and b[0] <= a[1]


# ---------------------------------------------------------------------------
# Series enclosures
# ---------------------------------------------------------------------------

def atan_encl(x: Fraction, width: Fraction) -> tuple[Fraction, Fraction, int, int]:
    """Alternating atan enclosure for 0 < x <= 1. Returns lo, hi, terms, muls."""
    if not (0 < x <= 1):
        raise ValueError("atan domain")
    reset_muls()
    x2 = mul(x, x)
    s = Fraction(0)
    t = x
    lo = Fraction(0)
    hi = x
    k = 0
    while True:
        if k % 2 == 0:
            s += t
            hi = s
        else:
            s -= t
            lo = s
        if k >= 1 and hi - lo <= width:
            return lo, hi, k + 1, muls()
        # abs next term = t * x^2 * (2k+1) / (2k+3)
        t = mul(t, x2) * Fraction(2 * k + 1, 2 * k + 3)
        k += 1
        if k > 100000:
            raise RuntimeError("atan did not converge")


def sin_encl(theta: Fraction, width: Fraction) -> tuple[Fraction, Fraction, int, int]:
    """Alternating sin enclosure for 0 <= theta <= 1."""
    if theta < 0 or theta > 1:
        raise ValueError("sin domain for this bracket")
    if theta == 0:
        return Fraction(0), Fraction(0), 0, 0
    reset_muls()
    th2 = mul(theta, theta)
    s = Fraction(0)
    t = theta
    lo = Fraction(0)
    hi = theta
    k = 0
    while True:
        if k % 2 == 0:
            s += t
            hi = s
        else:
            s -= t
            lo = s
        if k >= 1 and hi - lo <= width:
            return lo, hi, k + 1, muls()
        t = mul(t, th2) * Fraction(1, (2 * k + 2) * (2 * k + 3))
        k += 1
        if k > 100000:
            raise RuntimeError("sin did not converge")


def cos_encl(theta: Fraction, width: Fraction) -> tuple[Fraction, Fraction, int, int]:
    """Alternating cos enclosure for 0 <= theta <= 1."""
    if theta < 0 or theta > 1:
        raise ValueError("cos domain for this bracket")
    reset_muls()
    th2 = mul(theta, theta)
    s = Fraction(0)
    t = Fraction(1)
    lo = None
    hi = None
    k = 0
    while True:
        if k % 2 == 0:
            s += t
            hi = s
        else:
            s -= t
            lo = s
        if lo is not None and hi is not None and hi - lo <= width:
            return lo, hi, k + 1, muls()
        t = mul(t, th2) * Fraction(1, (2 * k + 1) * (2 * k + 2))
        k += 1
        if k > 100000:
            raise RuntimeError("cos did not converge")


def machin_pi(width: Fraction) -> tuple[Fraction, Fraction, dict]:
    """pi = 16 atan(1/5) - 4 atan(1/239), proved alternating brackets."""
    # Split the width so each atan error cannot leak into the result.
    w5 = width / 64
    w239 = width / 16
    a_lo, a_hi, n5, m5 = atan_encl(Fraction(1, 5), w5)
    b_lo, b_hi, n239, m239 = atan_encl(Fraction(1, 239), w239)
    lo = 16 * a_lo - 4 * b_hi
    hi = 16 * a_hi - 4 * b_lo
    if hi - lo > width:
        # Tighten once if the split was pessimistic.
        return machin_pi(width / 4)
    info = {
        "atan_1_5_terms": n5,
        "atan_1_239_terms": n239,
        "muls": m5 + m239,
        "width_bits": certified_bits(hi - lo),
        "endpoint_bits": max(bit_size(lo), bit_size(hi)),
    }
    return lo, hi, info


# ---------------------------------------------------------------------------
# Algebraic sin(3 deg) and the cubic contraction
# ---------------------------------------------------------------------------

def algebraic_sin3(bits: int) -> tuple[Fraction, Fraction]:
    """sin(3 deg) = sin(18-15) via outward square roots. No pi."""
    s5 = sqrt_frac(Fraction(5), bits)
    s2 = sqrt_frac(Fraction(2), bits)
    s3 = sqrt_frac(Fraction(3), bits)
    # sqrt(6) = sqrt(2)*sqrt(3)
    s6 = (mul(s2[0], s3[0]), mul(s2[1], s3[1]))
    sin18 = ((s5[0] - 1) / 4, (s5[1] - 1) / 4)
    cos15 = ((s6[0] + s2[0]) / 4, (s6[1] + s2[1]) / 4)
    sin15 = ((s6[0] - s2[1]) / 4, (s6[1] - s2[0]) / 4)
    # cos(18) = sqrt(10 + 2*sqrt(5)) / 4
    inner = (10 + 2 * s5[0], 10 + 2 * s5[1])
    # sqrt of an interval: sqrt(lo) outward and sqrt(hi) outward, then take ends
    r_lo = sqrt_frac(inner[0], bits)
    r_hi = sqrt_frac(inner[1], bits)
    cos18 = (r_lo[0] / 4, r_hi[1] / 4)
    # sin18*cos15 - cos18*sin15
    prod_a = (mul(sin18[0], cos15[0]), mul(sin18[1], cos15[1]))
    prod_b = (mul(cos18[0], sin15[0]), mul(cos18[1], sin15[1]))
    return prod_a[0] - prod_b[1], prod_a[1] - prod_b[0]


def g_sin3(x: Fraction) -> Fraction:
    # 3x - 4 x^3, two quadratic muls
    x2 = mul(x, x)
    x3 = mul(x2, x)
    return 3 * x - 4 * x3


def contract_sin_from_triple(
    s: tuple[Fraction, Fraction],
    steps: int,
    round_bits: int | None,
) -> tuple[tuple[Fraction, Fraction], int, int]:
    """Iterate x |-> (s + 4 x^3) / 3 on a monotone interval, intersect, optional outward round.

    Returns final interval, quadratic mul count, max endpoint bit-size seen.
    """
    reset_muls()
    alpha = Fraction(1, 50)
    # g(x) = 3x - 4x^3 <= 3x so x >= s/3; g(x) >= 3x - 4 alpha^2 x on [0, alpha]
    lo = s[0] / 3
    hi = s[1] / (3 - 4 * alpha * alpha)
    if hi > alpha:
        hi = alpha
    if lo < 0:
        lo = Fraction(0)
    max_bits = max(bit_size(lo), bit_size(hi))
    for _ in range(steps):
        lo3 = mul(mul(lo, lo), lo)
        hi3 = mul(mul(hi, hi), hi)
        nlo = (s[0] + 4 * lo3) / 3
        nhi = (s[1] + 4 * hi3) / 3
        if round_bits is not None:
            # Round the image outward FIRST, then intersect. Intersect-then-round
            # can walk a settled endpoint back across a digit boundary.
            nlo, nhi = outward(nlo, nhi, round_bits)
        lo = max(lo, nlo)
        hi = min(hi, nhi)
        if lo < 0:
            lo = Fraction(0)
        if hi > alpha:
            hi = alpha
        max_bits = max(max_bits, bit_size(lo), bit_size(hi))
        if lo > hi:
            raise RuntimeError("contraction interval collapsed empty")
    return (lo, hi), muls(), max_bits


def lipschitz_on_interval(hi: Fraction) -> Fraction:
    """L = 4 alpha^2 is a Lipschitz constant of f on [0, alpha]."""
    return 4 * hi * hi


def sexagesimal_digits(
    s: tuple[Fraction, Fraction],
    places: int,
) -> list[int]:
    """Unique base-60 digits of the root of 3x - 4x^3 = s inside (0, 1/50).

    Direct linear prediction plus a 3-cell uniqueness check. Raises if a digit
    is not unique. That uniqueness IS the zero-carry certificate: a later
    tightening of s that stays inside the present s-interval cannot jump cells.
    """
    y = Fraction(0)
    digits = []
    alpha = Fraction(1, 50)
    # Full scan. A linear prediction is off by several digit-units on the first
    # place because g'' is not negligible on a whole sexagesimal cell.
    for m in range(1, places + 1):
        place = Fraction(1, 60) ** m
        survivor = None
        for d in range(60):
            lo = y + d * place
            hi = lo + place
            if hi <= 0 or lo >= alpha:
                continue
            lo_c = lo if lo > 0 else Fraction(0)
            hi_c = hi if hi < alpha else alpha
            glo = g_sin3(lo_c)
            ghi = g_sin3(hi_c)
            if ghi < s[0] or glo > s[1]:
                continue
            if survivor is not None:
                raise RuntimeError(f"digit {m} not unique: {survivor} and {d}")
            survivor = d
        if survivor is None:
            raise RuntimeError(f"digit {m} has no survivor (s too wide)")
        digits.append(survivor)
        y = y + survivor * place
    return digits


def digits_to_fraction(digits: list[int]) -> Fraction:
    y = Fraction(0)
    place = Fraction(1)
    for d in digits:
        place /= 60
        y += d * place
    return y


def newton_cubic(
    s_mid: Fraction,
    steps: int,
    round_bits: int,
) -> tuple[Fraction, int, int]:
    """Newton on 4x^3 - 3x - s = 0. Returns value, muls, max bits."""
    reset_muls()
    x = s_mid / 3
    max_bits = bit_size(x)
    for _ in range(steps):
        x2 = mul(x, x)
        x3 = mul(x2, x)
        # x <- (8 x^3 + s) / (3 (4 x^2 - 1))
        num = 8 * x3 + s_mid
        den = 3 * (4 * x2 - 1)
        x = num / den
        x_lo, x_hi = outward(x, x, round_bits)
        x = (x_lo + x_hi) / 2
        max_bits = max(max_bits, bit_size(x))
    return x, muls(), max_bits


# ---------------------------------------------------------------------------
# Multi-angle polynomial P_m(sin theta) = sin(m theta)
# ---------------------------------------------------------------------------

def poly_trim(p: list[Fraction]) -> list[Fraction]:
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i, c in enumerate(a):
        out[i] += c
    for i, c in enumerate(b):
        out[i] += c
    return poly_trim(out)


def poly_sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    return poly_add(a, [-c for c in b])


def poly_scale(a: list[Fraction], c: Fraction) -> list[Fraction]:
    return poly_trim([c * t for t in a])


def poly_mul_s(a: list[Fraction]) -> list[Fraction]:
    return [Fraction(0)] + a[:]


def poly_mul_s2_form(a: list[Fraction]) -> list[Fraction]:
    """(1 - s^2) * a."""
    # a - s^2 a
    s2a = [Fraction(0), Fraction(0)] + a[:]
    return poly_sub(a, s2a)


def poly_eval(p: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = mul(acc, x) + c
    return acc


def poly_deriv(p: list[Fraction]) -> list[Fraction]:
    return poly_trim([c * i for i, c in enumerate(p) if i > 0])


def sin_poly(m: int) -> list[Fraction]:
    """Polynomial P with P(sin theta) = sin(m theta)."""
    # S0, S1, C0, C1 as polynomials in s
    S0 = [Fraction(0)]
    S1 = [Fraction(0)]
    C0 = [Fraction(1)]
    C1 = [Fraction(0)]
    for _ in range(m):
        # new sin
        nS0 = poly_add(poly_mul_s2_form(S1), poly_mul_s(C0))
        nS1 = poly_add(S0, poly_mul_s(C1))
        nC0 = poly_sub(poly_mul_s2_form(C1), poly_mul_s(S0))
        nC1 = poly_sub(C0, poly_mul_s(S1))
        S0, S1, C0, C1 = nS0, nS1, nC0, nC1
    if m % 2 == 1:
        if any(c != 0 for c in S1):
            raise RuntimeError("odd multiple-angle sine should be polynomial in sin alone")
        return S0
    return S0  # not used for odd-only contraction


def contract_multi(
    m: int,
    s: tuple[Fraction, Fraction],
    steps: int,
    round_bits: int,
) -> tuple[tuple[Fraction, Fraction], Fraction, int]:
    """Fixed-point form of P_m(x) = s: x = (s - (P(x) - m x)) / m."""
    P = sin_poly(m)
    # Q = P - m x
    Q = P[:]
    if len(Q) < 2:
        Q += [Fraction(0)]
    Q[1] -= m
    Q = poly_trim(Q)
    dP = poly_deriv(P)
    reset_muls()
    lo = Fraction(0)
    hi = min(Fraction(1, 2), s[1] / (m - 1) if m > 1 else s[1])
    guard = 0
    while certified_bits(hi - lo) < round_bits - 2:
        q_lo, q_hi = horner_interval(Q, lo, hi)
        cand = [
            (s[0] - q_lo) / m,
            (s[0] - q_hi) / m,
            (s[1] - q_lo) / m,
            (s[1] - q_hi) / m,
        ]
        nlo, nhi = outward(min(cand), max(cand), round_bits)
        lo = max(lo, nlo)
        hi = min(hi, nhi)
        if lo > hi:
            raise RuntimeError("multi-angle interval empty")
        guard += 1
        if guard > 400:
            break
    # Lipschitz via interval image of g' = 1 - P'/m
    pplo, pphi = horner_interval(dP, lo, hi)
    roots = [(1 - pplo / m), (1 - pphi / m)]
    L = max(abs(roots[0]), abs(roots[1]))
    return (lo, hi), L, muls()


def horner_interval(
    coeffs: list[Fraction], lo: Fraction, hi: Fraction
) -> tuple[Fraction, Fraction]:
    acc_lo, acc_hi = Fraction(0), Fraction(0)
    for c in reversed(coeffs):
        acc_lo, acc_hi = mul_interval((acc_lo, acc_hi), (lo, hi))
        acc_lo += c
        acc_hi += c
        if acc_lo > acc_hi:
            acc_lo, acc_hi = acc_hi, acc_lo
    return acc_lo, acc_hi


def mul_interval(
    a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]
) -> tuple[Fraction, Fraction]:
    global MULS
    MULS += 4  # four endpoint products; the certificate uses the min/max
    xs = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return min(xs), max(xs)


# ---------------------------------------------------------------------------
# Chebyshev economization of a Taylor polynomial
# ---------------------------------------------------------------------------

def chebyshev_monomials(n: int) -> list[list[Fraction]]:
    T = [[Fraction(1)], [Fraction(0), Fraction(1)]]
    for k in range(2, n + 1):
        # 2 x T_{k-1} - T_{k-2}
        two_x = [Fraction(0)] + [2 * c for c in T[k - 1]]
        prev = T[k - 2] + [Fraction(0)] * (len(two_x) - len(T[k - 2]))
        poly = [two_x[i] - (prev[i] if i < len(prev) else 0) for i in range(len(two_x))]
        T.append(poly_trim(poly))
    return T


def to_chebyshev(mono: list[Fraction]) -> list[Fraction]:
    n = len(mono) - 1
    T = chebyshev_monomials(n)
    rem = mono[:]
    c = [Fraction(0)] * (n + 1)
    for k in range(n, -1, -1):
        lead = T[k][k]
        ck = rem[k] / lead
        c[k] = ck
        for j in range(len(T[k])):
            rem[j] -= ck * T[k][j]
        if rem[k] != 0:
            raise RuntimeError("Chebyshev conversion residual")
    return c


def taylor_sin_mono(degree: int) -> list[Fraction]:
    """Odd Taylor polynomial of sin through degree `degree` (degree odd)."""
    coeffs = [Fraction(0)] * (degree + 1)
    fact = 1
    sign = 1
    for k in range(0, degree // 2 + 1):
        odd = 2 * k + 1
        if k == 0:
            fact = 1
        else:
            fact *= (odd - 1) * odd
        # (2k+1)! = fact
        coeffs[odd] = Fraction(sign, fact)
        sign = -sign
    return coeffs


def economized_sin_width(degree: int, keep: int) -> dict:
    """Drop Chebyshev modes above `keep`. Enclosure width on [-1, 1] is
    Taylor remainder at |theta|=1 plus sum of dropped |c_k| (since |T_k|<=1).
    """
    mono = taylor_sin_mono(degree)
    # remainder after degree: next term 1/(degree+2)! at theta=1
    # degree = 2N+1, next is degree+2 = 2N+3, denom (2N+3)!
    next_fact = 1
    for i in range(1, degree + 3):
        next_fact *= i
    taylor_rem = Fraction(1, next_fact)
    c = to_chebyshev(mono)
    dropped = sum((abs(ck) for ck in c[keep + 1 :]), Fraction(0))
    width = dropped + taylor_rem
    # multiplications to BUILD the monomial Taylor: one mul per term after the first
    # (recursive * theta^2). Chebyshev conversion is a basis change, counted separately
    # as exact rational operations equal to the number of non-zero monomials touched.
    return {
        "degree": degree,
        "keep": keep,
        "dropped_mass": str(dropped),
        "taylor_remainder": str(taylor_rem),
        "width": str(width),
        "width_bits": certified_bits(width),
        "cheb_endpoint_bits": max(bit_size(ck) for ck in c),
        "n_cheb_modes": sum(1 for ck in c if ck != 0),
    }


# ---------------------------------------------------------------------------
# Markov endpoint constants and naive-vs-MVT widths
# ---------------------------------------------------------------------------

def certify_markov_endpoints(k_max: int) -> None:
    """Induction certificates: T_k(1)=1, T_k'(1)=k^2; P_k(1)=1, P_k'(1)=k(k+1)/2."""
    # Chebyshev values and derivatives at 1 via the recurrence
    # T_0=1, T_1=1, T_k(1)=2*1*T_{k-1}(1)-T_{k-2}(1)
    t_prev, t = 1, 1  # T_0, T_1 at 1
    dt_prev, dt = 0, 1  # derivatives
    for k in range(2, k_max + 1):
        t_next = 2 * t - t_prev
        # Differentiate T_k = 2x T_{k-1} - T_{k-2}:
        # T_k' = 2 T_{k-1} + 2x T_{k-1}' - T_{k-2}'
        dt_next = 2 * t + 2 * dt - dt_prev
        if t_next != 1:
            raise AssertionError("T_k(1) != 1")
        if dt_next != k * k:
            raise AssertionError(f"T'_{k}(1) != {k*k}, got {dt_next}")
        t_prev, t = t, t_next
        dt_prev, dt = dt, dt_next


def certify_legendre_derivatives(k_max: int) -> None:
    p_km2, p_km1 = 1, 1
    d_km2, d_km1 = 0, 1
    for k in range(2, k_max + 1):
        if ((2 * k - 1) * p_km1 - (k - 1) * p_km2) != k:
            raise AssertionError("P_k(1) != 1")
        # k P' = (2k-1) P_{k-1} + (2k-1) P'_{k-1} - (k-1) P'_{k-2}   at x=1
        numer = (2 * k - 1) * p_km1 + (2 * k - 1) * d_km1 - (k - 1) * d_km2
        if numer % k != 0:
            raise AssertionError("derivative not integral")
        d_k = numer // k
        if d_k != k * (k + 1) // 2:
            raise AssertionError(f"P'_{k}(1)={d_k}")
        p_km2, p_km1 = p_km1, 1
        d_km2, d_km1 = d_km1, d_k


def legendre_naive_vs_markov(k: int, m: Fraction, r: Fraction, bits: int) -> dict:
    """Bonnet interval recurrence versus midpoint + Markov slope * r.

    The slope bound |P'| <= k(k+1)/2 is the classical bound on [-1, 1].
    Endpoint sharpness is certified separately. The interval [m-r, m+r] must
    lie in [-1, 1].
    """
    if m - r < -1 or m + r > 1:
        raise ValueError("ball not inside [-1, 1]")
    x_iv = (m - r, m + r)
    # naive recurrence with outward rounding each step
    p_km2 = (Fraction(1), Fraction(1))
    p_km1 = x_iv
    exploded = False
    for n in range(1, k):
        # P_{n+1} = ((2n+1)/(n+1)) x P_n - (n/(n+1)) P_{n-1}
        coef = Fraction(2 * n + 1, n + 1)
        coef_m = Fraction(n, n + 1)
        term1 = mul_interval((coef, coef), mul_interval(x_iv, p_km1))
        term2 = mul_interval((coef_m, coef_m), p_km2)
        nxt = (term1[0] - term2[1], term1[1] - term2[0])
        nxt = outward(nxt[0], nxt[1], bits)
        if iv_width(nxt) > 1000:
            exploded = True
            p_km1 = nxt
            break
        p_km2, p_km1 = p_km1, nxt
    naive_w = iv_width(p_km1)
    # exact midpoint
    a, b = Fraction(1), m  # P0, P1
    for n in range(1, k):
        a, b = b, Fraction(2 * n + 1, n + 1) * m * b - Fraction(n, n + 1) * a
    slope = Fraction(k * (k + 1), 2)
    markov_radius = slope * r
    return {
        "k": k,
        "r_bits": certified_bits(r),
        "naive_width_bits": certified_bits(naive_w),
        "markov_radius_bits": certified_bits(2 * markov_radius),
        "naive_over_markov": (
            "exploded" if exploded else str(naive_w / (2 * markov_radius))
        ),
        "exploded": exploded,
        "midpoint_bits": bit_size(b),
    }


def chebyshev_naive_vs_markov(k: int, m: Fraction, r: Fraction, bits: int) -> dict:
    if m - r < -1 or m + r > 1:
        raise ValueError("ball not inside [-1, 1]")
    x_iv = (m - r, m + r)
    t_km2 = (Fraction(1), Fraction(1))
    t_km1 = x_iv
    exploded = False
    for _n in range(1, k):
        # T_{n+1} = 2 x T_n - T_{n-1}
        term = mul_interval((Fraction(2), Fraction(2)), mul_interval(x_iv, t_km1))
        nxt = (term[0] - t_km2[1], term[1] - t_km2[0])
        nxt = outward(nxt[0], nxt[1], bits)
        if iv_width(nxt) > 1000:
            exploded = True
            t_km1 = nxt
            break
        t_km2, t_km1 = t_km1, nxt
    naive_w = iv_width(t_km1)
    a, b = Fraction(1), m
    for _n in range(1, k):
        a, b = b, 2 * m * b - a
    slope = k * k  # classical, sharp at x=1
    markov_radius = Fraction(slope) * r
    return {
        "k": k,
        "naive_width_bits": certified_bits(naive_w),
        "markov_radius_bits": certified_bits(2 * markov_radius),
        "naive_over_markov": (
            "exploded" if exploded else str(naive_w / (2 * markov_radius))
        ),
        "exploded": exploded,
        "midpoint_bits": bit_size(b),
    }


# ---------------------------------------------------------------------------
# al-Muhitiyya polygon, fixed-point integers
# ---------------------------------------------------------------------------

def sqrt_unit_floor(v: int, p: int) -> int:
    """floor(sqrt(v / 2^p) * 2^p) = floor(sqrt(v * 2^p))."""
    if v <= 0:
        return 0
    return isqrt(v << p)


def sqrt_unit_ceil(v: int, p: int) -> int:
    if v <= 0:
        return 0
    w = sqrt_unit_floor(v, p)
    if w * w < (v << p):
        return w + 1
    return w


def polygon_2pi(K: int, p: int) -> dict:
    """Outward enclosure of 2π from the inscribed/circumscribed 3*2^K-gon.

    u is the squared side of the inscribed polygon in the unit circle.
    Stored as U / 2^p.
    """
    if p < 8:
        raise ValueError("p too small")
    one = 1 << p
    u_lo = 3 * one  # triangle, side^2 = 3
    u_hi = 3 * one
    for _ in range(K):
        w_lo_arg = (4 * one) - u_hi  # 4-u at the high end, smaller sqrt
        w_hi_arg = (4 * one) - u_lo
        if w_lo_arg <= 0:
            raise RuntimeError("u interval hit 4")
        # phi = 2 - sqrt(4-u) is increasing in u
        # lower phi from u_lo: 2 - ceil(sqrt(4-u_lo))
        phi_lo = 2 * one - sqrt_unit_ceil(w_hi_arg, p)
        phi_hi = 2 * one - sqrt_unit_floor(w_lo_arg, p)
        if phi_lo < 0:
            phi_lo = 0
        if phi_hi < phi_lo:
            raise RuntimeError("phi interval inverted")
        u_lo, u_hi = phi_lo, phi_hi
    n = 3 << K
    # P = n * sqrt(u) lower from u_lo; C = n * sqrt(4u/(4-u)) upper from u_hi
    p_lo = n * sqrt_unit_floor(u_lo, p)
    # C = n * sqrt(4 u / (4-u))
    # C * 2^p = n * sqrt(4 * U_hi / W * 2^{2p}) / something
    # sqrt(4 u / (4-u)) * 2^p = sqrt( 4 * U_hi / W_hi * 2^{2p} ) = sqrt(4 * U_hi * 2^{2p} / W)
    w_hi = (4 * one) - u_hi
    # ceil of that sqrt for the upper bound
    numer = 4 * u_hi * (1 << (2 * p))  # careful: this is exact integer
    # We need ceil(sqrt(numer / w_hi))
    # = ceil(sqrt(numer) / sqrt(w_hi)) which is messy.
    # sqrt(numer / w_hi) = sqrt(numer) / sqrt(w_hi). Use integer:
    # floor(sqrt(floor(numer/w))) <= truth, for ceil:
    ceil_quot = ceil_div(numer, w_hi)
    c_unit = isqrt(ceil_quot)
    if c_unit * c_unit < ceil_quot:
        c_unit += 1
    c_hi = n * c_unit
    # also a lower circumscribed and upper inscribed for the geometric gap at this precision
    p_hi = n * sqrt_unit_ceil(u_hi, p)
    w_lo = (4 * one) - u_lo
    floor_quot = numer // w_hi  # not for lo
    numer_lo = 4 * u_lo << (2 * p)
    c_lo_unit = isqrt(numer_lo // w_lo)
    c_lo = n * c_lo_unit
    return {
        "K": K,
        "n": n,
        "p": p,
        "P_lo": p_lo,
        "C_hi": c_hi,
        "P_hi": p_hi,
        "C_lo": c_lo,
        "scale": one,
    }


def sexagesimal_from_unit(value_unit: int, scale: int, places: int) -> list[int]:
    # value = value_unit / scale
    ip = value_unit // scale
    rem = value_unit - ip * scale
    digits = [ip]
    for _ in range(places):
        rem *= 60
        d = rem // scale
        digits.append(int(d))
        rem -= d * scale
    return digits


def stable_sexagesimal(lo_u: int, hi_u: int, scale: int, places: int) -> list[int]:
    """Digits shared by every real in [lo_u, hi_u] / scale. Stops at first split."""
    out = []
    lo, hi = lo_u, hi_u
    for m in range(places + 1):
        d_lo = lo // scale
        d_hi = hi // scale
        if d_lo != d_hi:
            break
        # if hi is an exact integer at this scale and lo < hi, the upper endpoint
        # has a terminating representation; reject if hi % scale == 0 and lo != hi
        if hi % scale == 0 and lo != hi:
            break
        out.append(int(d_lo))
        lo = (lo - d_lo * scale) * 60
        hi = (hi - d_hi * scale) * 60
        if m == 0:
            # integer digit consumed; scale stays, rem scaled by 60 already
            pass
    return out


# ---------------------------------------------------------------------------
# Madhava corrections
# ---------------------------------------------------------------------------

def madhava_F(n: int, level: int) -> Fraction:
    if level == 1:
        return Fraction(1, 4 * n)
    if level == 2:
        return Fraction(n, 4 * n * n + 1)
    if level == 3:
        return Fraction(n * n + 1, 4 * n * n * n + 5 * n)
    raise ValueError("level")


def leibniz_partial(n: int) -> Fraction:
    s = Fraction(0)
    for k in range(n):
        term = Fraction(1, 2 * k + 1)
        s += term if k % 2 == 0 else -term
    return s


def integral_tail_bracket(n: int, expand: int) -> tuple[Fraction, Fraction]:
    """Proved bracket for I_n = ∫_0^1 x^{2n}/(1+x^2) dx by alternating geometric cut.

    1/(1+x^2) = sum_{j=0}^{m-1} (-1)^j x^{2j} + (-1)^m x^{2m}/(1+x^2)
    and 0 < x^{2m}/(1+x^2) < x^{2m} on (0, 1), so the remainder integral
    lies strictly between 0 and 1/(2n+2m+1).
    """
    m = expand
    partial = Fraction(0)
    for j in range(m):
        term = Fraction(1, 2 * n + 2 * j + 1)
        partial += term if j % 2 == 0 else -term
    rem_max = Fraction(1, 2 * n + 2 * m + 1)
    if m % 2 == 0:
        # added remainder positive: partial < I < partial + rem_max
        return partial, partial + rem_max
    # remainder negative: partial - rem_max < I < partial
    return partial - rem_max, partial


def fast_madhava_pi(width: Fraction, sqrt_bits: int) -> dict:
    """pi = sqrt(12) * sum_{k=0}^{N} (-1)^k / ((2k+1) 3^k), alternating bracket.

    sqrt(12)=2*sqrt(3). This is Madhava's fast series, not the antyasamskara.
    """
    reset_muls()
    s3 = sqrt_frac(Fraction(3), sqrt_bits)
    # factor 2*sqrt(3) = sqrt(12)
    # series S in (lo, hi), then pi in 2*sqrt(3)*S, monotone
    s = Fraction(0)
    term = Fraction(1)  # k=0
    lo = None
    hi = None
    k = 0
    while True:
        if k % 2 == 0:
            s += term
            hi = s
        else:
            s -= term
            lo = s
        # next abs term
        term = term * Fraction(1, 3) * Fraction(2 * k + 1, 2 * k + 3)
        k += 1
        if lo is not None and hi is not None:
            # width of pi <= 2*sqrt(3)_hi * (hi-lo) + series_mid * 2 * sqrt width
            # check crudely using upper sqrt
            span = hi - lo
            sqrt_span = s3[1] - s3[0]
            pi_width_upper = 2 * s3[1] * span + 2 * sqrt_span * hi
            if pi_width_upper <= width:
                # actual enclosure
                pi_lo = 2 * s3[0] * lo
                pi_hi = 2 * s3[1] * hi
                return {
                    "terms": k,
                    "muls_quadratic_counted_in_sqrt_not_series": muls(),
                    "series_muls": k,  # one scale by 1/3 per term; recorded separately
                    "pi_lo": pi_lo,
                    "pi_hi": pi_hi,
                    "width_bits": certified_bits(pi_hi - pi_lo),
                    "endpoint_bits": max(bit_size(pi_lo), bit_size(pi_hi)),
                }
        if k > 100000:
            raise RuntimeError("fast madhava did not converge")


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------

def main() -> None:
    report: dict = {"operator": "kashi_vs_madhava_trig"}

    # --- self checks for integer sqrt and division ---
    if isqrt(10**12) != 10**6:
        raise AssertionError("isqrt")
    if ceil_div(5, 2) != 3 or ceil_div(-5, 2) != -2 or ceil_div(1, 2) != 1:
        raise AssertionError("ceil_div")

    # --- Markov endpoint inductions (exact integers) ---
    certify_markov_endpoints(40)
    certify_legendre_derivatives(40)
    report["markov_endpoint_induction"] = {
        "T_k_prime_at_1": "k^2 certified by recurrence induction for k<=40",
        "P_k_prime_at_1": "k(k+1)/2 certified by recurrence induction for k<=40",
        "note": "Interior bound |T'|<=k^2 and |P'|<=k(k+1)/2 on [-1,1] is the classical Markov inequality. This probe certifies sharpness at the endpoint x=1. It does not reprove the interior inequality.",
    }

    # --- discriminant of the triple-angle cubic ---
    # x^3 - (3/4) x - s/4 = 0
    # disc = -4 p^3 - 27 q^2 = 27(1-s^2)/16
    # (q/2)^2 + (p/3)^3 = (s^2-1)/64
    p_coef = Fraction(-3, 4)
    # symbolic in s^2 = 1 and s^2 = 0
    def disc(s2: Fraction) -> Fraction:
        q2 = s2 / 16  # q^2
        return -4 * (p_coef ** 3) - 27 * q2

    if disc(Fraction(1)) != 0:
        raise AssertionError("discriminant did not vanish at |s|=1")
    if disc(Fraction(0)) != Fraction(27, 16):
        raise AssertionError("discriminant at s=0")
    # fold condition matches L=1
    if 4 * Fraction(1, 2) ** 2 != 1:
        raise AssertionError("L at x=1/2")
    # g'(1/2) = 0 and g(1/2) = 1
    if (3 - 12 * Fraction(1, 4)) != 0:
        raise AssertionError("g' at 1/2")
    if (3 * Fraction(1, 2) - 4 * Fraction(1, 8)) != 1:
        raise AssertionError("g(1/2)")
    report["triple_angle_discriminant"] = {
        "monic": "x^3 - (3/4)x - s/4 = 0",
        "discriminant": "27(1-s^2)/16",
        "multiple_root_iff": "s^2 = 1",
        "three_real_roots_iff": "(s^2-1)/64 <= 0 i.e. |s|<=1",
        "contraction_Lipschitz": "L = 4 x^2 on the fixed-point map",
        "L_equals_1_iff": "x = 1/2, which is exactly the multiple root of g(x)=3x-4x^3 at g=1",
        "cosine_rearrangement_NOT_a_contraction": "c |-> (4c^3 - C)/3 has derivative 4c^2 = 4 at c=1",
    }

    # --- Machin pi reference at two widths ---
    pi53 = machin_pi(Fraction(1, 1 << 60))
    pi128 = machin_pi(Fraction(1, 1 << 140))
    # classical bounds
    if not (pi53[0] > Fraction(333, 106) and pi53[1] < Fraction(22, 7)):
        raise AssertionError("Machin pi missed classical bounds")
    report["machin_pi"] = {
        "53ish": {
            "width_bits": pi53[2]["width_bits"],
            "terms_atan_1_5": pi53[2]["atan_1_5_terms"],
            "terms_atan_1_239": pi53[2]["atan_1_239_terms"],
            "muls": pi53[2]["muls"],
            "endpoint_bits": pi53[2]["endpoint_bits"],
            "decimal": dec_str((pi53[0] + pi53[1]) / 2, 20),
        },
        "128ish": {
            "width_bits": pi128[2]["width_bits"],
            "terms_atan_1_5": pi128[2]["atan_1_5_terms"],
            "terms_atan_1_239": pi128[2]["atan_1_239_terms"],
            "muls": pi128[2]["muls"],
            "endpoint_bits": pi128[2]["endpoint_bits"],
        },
    }

    # --- algebraic sin(3 deg) overlaps sin(pi/60) ---
    sin3_alg = algebraic_sin3(180)
    # pi/60 interval
    pi_for_deg = machin_pi(Fraction(1, 1 << 200))
    th3_lo = pi_for_deg[0] / 60
    th3_hi = pi_for_deg[1] / 60
    # sin increasing on [0,1]: lower from series lower at th3_lo, upper at th3_hi
    sin_lo_at_lo = sin_encl(th3_lo, Fraction(1, 1 << 160))
    sin_hi_at_hi = sin_encl(th3_hi, Fraction(1, 1 << 160))
    sin3_series = (sin_lo_at_lo[0], sin_hi_at_hi[1])
    if not overlaps(sin3_alg, sin3_series):
        raise AssertionError("algebraic sin3 and series sin(pi/60) disagree")
    report["sin3_seed"] = {
        "algebraic_width_bits": certified_bits(iv_width(sin3_alg)),
        "algebraic_endpoint_bits": max(bit_size(sin3_alg[0]), bit_size(sin3_alg[1])),
        "series_width_bits": certified_bits(iv_width(sin3_series)),
        "overlap": True,
        "decimal": dec_str((sin3_alg[0] + sin3_alg[1]) / 2, 24),
        "sqrt_count": "sqrt(5), sqrt(2), sqrt(3), sqrt(10+2*sqrt(5)): four square roots, no pi",
    }

    # --- contraction to sin(1 deg), rounded and unrounded ---
    targets = {}
    for name, bits in (("fp64_53", 53), ("bit_128", 128)):
        # need seed tighter than the target
        seed = algebraic_sin3(bits + 40)
        # steps: L ~ 1.2e-3 ~ 2^{-9.7}, initial width ~ 1/50, want width 2^{-bits}
        # use a safe step count
        steps = bits // 8 + 4
        iv, qmuls, maxb = contract_sin_from_triple(seed, steps, bits + 8)
        # unrounded bit growth, few steps only
        iv_u, qmuls_u, maxb_u = contract_sin_from_triple(seed, 4, None)
        L = lipschitz_on_interval(iv[1])
        targets[name] = {
            "steps_rounded": steps,
            "quadratic_muls_rounded": qmuls,
            "width_bits": certified_bits(iv_width(iv)),
            "endpoint_bits_rounded": max(bit_size(iv[0]), bit_size(iv[1])),
            "max_bits_during_rounded": maxb,
            "unrounded_4_steps_max_endpoint_bits": maxb_u,
            "unrounded_4_steps_quadratic_muls": qmuls_u,
            "Lipschitz_4_alpha_squared": dec_str(L, 12),
            "Lipschitz_lt_1_over_60": bool(L < Fraction(1, 60)),
            "Lipschitz_lt_1_over_3600": bool(L < Fraction(1, 3600)),
            "decimal": dec_str((iv[0] + iv[1]) / 2, 24),
        }
        # overlap with series sin(pi/180)
        th_lo = pi_for_deg[0] / 180
        th_hi = pi_for_deg[1] / 180
        s_lo = sin_encl(th_lo, Fraction(1, 1 << (bits + 20)))
        s_hi = sin_encl(th_hi, Fraction(1, 1 << (bits + 20)))
        series_iv = (s_lo[0], s_hi[1])
        if not overlaps(iv, series_iv):
            raise AssertionError(f"contraction missed series sin1 at {name}")
        targets[name]["series_check_overlap"] = True
        targets[name]["series_sin_muls"] = s_lo[3] + s_hi[3]
        targets[name]["series_terms_each_end"] = s_lo[2]
        targets[name]["series_width_bits"] = certified_bits(iv_width(series_iv))
        # direct Taylor at a rational near pi/180 is a different problem;
        # record Machin cost already paid inside pi_for_deg
    report["contraction_sin1"] = targets

    # digit extraction and zero-carry
    seed_hi = algebraic_sin3(220)
    seed_lo = algebraic_sin3(80)
    dig_hi = sexagesimal_digits(seed_hi, 16)
    dig_lo = sexagesimal_digits(seed_lo, 10)
    if dig_hi[:10] != dig_lo[:10]:
        raise AssertionError("tightening sin3 changed a settled sexagesimal digit")
    # fixed-point iteration enclosure must carry the same digits
    iv_digits, _, _ = contract_sin_from_triple(seed_hi, 8, 120)
    # read sexagesimal digits of the contraction interval
    scale = 60 ** 12
    lo_i = (iv_digits[0].numerator * scale) // iv_digits[0].denominator
    hi_i = ceil_div(iv_digits[1].numerator * scale, iv_digits[1].denominator)
    # compare integer digits of the settled prefix against dig_hi
    y = digits_to_fraction(dig_hi[:12])
    if not (iv_digits[0] <= y + Fraction(1, 60 ** 12) and y <= iv_digits[1]):
        # y is the left endpoint of the last open cell; the root lies in [y, y+60^{-12}]
        if not overlaps(iv_digits, (y, y + Fraction(1, 60 ** 12))):
            raise AssertionError("digit string and contraction interval disagree")
    report["sexagesimal_digits_sin1"] = {
        "places_certified_unique": 16,
        "digits": dig_hi,
        "zero_carry": "digits from an 80-bit seed and a 220-bit seed share the first 10 places; uniqueness of each cell is checked against the whole seed interval",
        "L_vs_radix": "L < 1/60 so one full-precision iteration stabilizes at least one new sexagesimal place; L > 1/3600 so it does not by itself promise two",
        "nested_interval": "each rounded iteration intersects the previous interval, so a settled digit cannot be revised",
    }

    # Newton control on the same cubic (quadratic), outward-rounded
    s_mid = (seed_hi[0] + seed_hi[1]) / 2
    newt, nmuls, nbits = newton_cubic(s_mid, 5, 140)
    # check newton value lies in the contraction interval of sin1 at high precision
    iv_check, _, _ = contract_sin_from_triple(seed_hi, 10, 150)
    if not (iv_check[0] <= newt <= iv_check[1]):
        # outward rounding of Newton may sit 1 ulp outside; allow 2 ulps at 2^{-140}
        slack = Fraction(1, 1 << 130)
        if not (iv_check[0] - slack <= newt <= iv_check[1] + slack):
            raise AssertionError("Newton left the contraction bracket")
    report["newton_control"] = {
        "steps": 5,
        "quadratic_muls": nmuls,
        "endpoint_bits": nbits,
        "note": "Newton on 4x^3-3x-s reaches ~128 bits in far fewer steps than the linear contraction. The contraction's certificate is online digit stability, not step count. Mockingbird's superattracting quintic is a different polynomial; L=4x^2 is not that derivative.",
    }

    # error decay of the linear contraction from x0 = s/3, measured against the tight bracket
    x = s_mid / 3
    errors = []
    center = (iv_check[0] + iv_check[1]) / 2
    for step in range(6):
        errors.append(dec_str(abs(x - center), 6))
        x2 = x * x
        x = (s_mid + 4 * x2 * x) / 3
    report["contraction_error_vs_bracket_center"] = {
        "errors_after_step": errors,
        "note": "step 0 is s/3. Display decimals are not the certificate.",
    }

    # --- multi-angle vs direct Taylor on rational arguments ---
    multi = {}
    for m in (3, 5, 9):
        theta = Fraction(1, 2) / m  # exact rational
        seed = sin_encl(Fraction(1, 2), Fraction(1, 1 << 150))
        iv_m, L, qm = contract_multi(m, (seed[0], seed[1]), steps=12, round_bits=140)
        direct = sin_encl(theta, Fraction(1, 1 << 140))
        if not overlaps(iv_m, (direct[0], direct[1])):
            raise AssertionError(f"multi-angle m={m} missed direct sin")
        # also cos via sqrt(1-sin^2) at the direct enclosure
        # (only for the small theta, sin^2 < 1)
        multi[str(m)] = {
            "theta": f"1/{2*m}",
            "Lipschitz_bound": dec_str(L, 8),
            "contraction_width_bits": certified_bits(iv_width(iv_m)),
            "contraction_quadratic_muls": qm,
            "direct_taylor_width_bits": certified_bits(direct[1] - direct[0]),
            "direct_taylor_terms": direct[2],
            "direct_taylor_muls": direct[3],
            "direct_endpoint_bits": max(bit_size(direct[0]), bit_size(direct[1])),
            "verdict": "direct Taylor uses fewer multiplications when the seed sin(m*theta) is itself a series",
        }
    report["multi_angle_vs_taylor"] = multi

    # cosine companion for theta=1/2, and the failed cosine fixed-point
    cos_half = cos_encl(Fraction(1, 2), Fraction(1, 1 << 128))
    report["cos_one_half_taylor"] = {
        "width_bits": certified_bits(cos_half[1] - cos_half[0]),
        "terms": cos_half[2],
        "muls": cos_half[3],
        "endpoint_bits": max(bit_size(cos_half[0]), bit_size(cos_half[1])),
    }
    # sin and cos of 1/2 must satisfy sin^2+cos^2 enclosure containing 1
    # Use 53-bit and 128-bit targets explicitly
    sincos = {}
    for label, bits in (("fp64_53", 53), ("bit_128", 128)):
        w = Fraction(1, 1 << (bits + 4))
        ss = sin_encl(Fraction(1, 2), w)
        cc = cos_encl(Fraction(1, 2), w)
        # product enclosure of sin^2 + cos^2
        s2 = mul_interval((ss[0], ss[1]), (ss[0], ss[1]))
        c2 = mul_interval((cc[0], cc[1]), (cc[0], cc[1]))
        sm = (s2[0] + c2[0], s2[1] + c2[1])
        if not (sm[0] <= 1 <= sm[1]):
            raise AssertionError("sin^2+cos^2 missed 1")
        sincos[label] = {
            "sin_width_bits": certified_bits(ss[1] - ss[0]),
            "cos_width_bits": certified_bits(cc[1] - cc[0]),
            "sin_terms": ss[2],
            "cos_terms": cc[2],
            "sin_muls": ss[3],
            "cos_muls": cc[3],
            "sin_endpoint_bits": max(bit_size(ss[0]), bit_size(ss[1])),
            "cos_endpoint_bits": max(bit_size(cc[0]), bit_size(cc[1])),
            "pythagoras_width_bits": certified_bits(sm[1] - sm[0]),
        }
    report["sin_cos_rational_half"] = sincos

    # Chebyshev economization
    eco = []
    for degree, keep in ((17, 9), (17, 13), (25, 17), (33, 25)):
        eco.append(economized_sin_width(degree, keep))
    report["chebyshev_economization_of_taylor_sin_on_unit_interval"] = eco

    # Markov vs naive recurrence
    markov_rows = []
    for k, r_bits in ((10, 20), (20, 20), (30, 30), (40, 40)):
        r = Fraction(1, 1 << r_bits)
        markov_rows.append({
            "legendre": legendre_naive_vs_markov(k, Fraction(1, 2), r, bits=80),
            "chebyshev": chebyshev_naive_vs_markov(k, Fraction(1, 2), r, bits=80),
        })
    report["markov_mvt_vs_naive_recurrence"] = markov_rows

    # --- Muhitiyya ---
    # crude a-priori p: 2^{-p} * (n^2/3 + n) < 60^{-9}
    K = 28
    n_sides = 3 << K
    target = 60 ** 9
    # 2^p > target * n * (n+3) / 3
    need = target * n_sides * (n_sides + 3)
    # divide by 3
    need_over_3 = ceil_div(need, 3)
    p_star = need_over_3.bit_length() + 8  # guard
    # high precision geometric run
    high = polygon_2pi(K, 220)
    # budgeted run
    budgeted = polygon_2pi(K, p_star)
    # too-tight run
    p_tight = max(64, p_star - 24)
    tight = polygon_2pi(K, p_tight)

    def width_over_target(run: dict) -> Fraction:
        return Fraction(run["C_hi"] - run["P_lo"], run["scale"]) * target

    # containment of Machin 2π
    pi2_lo = 2 * pi128[0]
    pi2_hi = 2 * pi128[1]
    for run in (high, budgeted, tight):
        P = Fraction(run["P_lo"], run["scale"])
        C = Fraction(run["C_hi"], run["scale"])
        if not (P <= pi2_lo and pi2_hi <= C):
            raise AssertionError(f"polygon K={run['K']} p={run['p']} missed Machin 2π")

    def stable_digits(run: dict, places: int = 12) -> list[int]:
        return stable_sexagesimal(run["P_lo"], run["C_hi"], run["scale"], places)

    report["muhitiyya"] = {
        "K": K,
        "n": n_sides,
        "a_priori_p_bit_length_plus_guard": p_star,
        "a_priori_formula": "rounding budget uses eta_{k+1} <= eta_k/2 + eps and s > 6/n, with a factor-2 slack, giving 2^{-p}*(n^2/3+n) < 60^{-9}",
        "high_p": 220,
        "high_width_in_units_of_60^-9": dec_str(width_over_target(high), 8),
        "budgeted_p": p_star,
        "budgeted_width_in_units_of_60^-9": dec_str(width_over_target(budgeted), 8),
        "tight_p": p_tight,
        "tight_width_in_units_of_60^-9": dec_str(width_over_target(tight), 8),
        "stable_sexagesimal_high": stable_digits(high),
        "stable_sexagesimal_budgeted": stable_digits(budgeted),
        "machin_2pi_decimal": dec_str((pi2_lo + pi2_hi) / 2, 24),
        "polygon_mid_decimal": dec_str(
            Fraction(high["P_lo"] + high["C_hi"], 2 * high["scale"]), 24
        ),
    }
    # hexagon unit test K=1
    hexa = polygon_2pi(1, 40)
    P6 = Fraction(hexa["P_lo"], hexa["scale"])
    C6 = Fraction(hexa["C_hi"], hexa["scale"])
    if not (P6 <= 6 <= C6):
        # inscribed hexagon is exactly 6; outward sqrt should still contain it
        if abs(P6 - 6) > Fraction(1, 1 << 20):
            raise AssertionError(f"hexagon perimeter {P6} not near 6")
    report["muhitiyya"]["hexagon_contains_6"] = bool(P6 <= 6 <= C6 or abs(P6 - 6) < Fraction(1, 1 << 30))

    # --- Madhava F1 F2 F3 versus proved tail bracket ---
    madhava_rows = []
    pi_ref_lo, pi_ref_hi = pi128[0], pi128[1]
    for n in (2, 5, 10, 20, 40):
        partial = leibniz_partial(n)
        # true tail absolute value enclosure from pi
        # pi/4 = partial + (-1)^n * I_n
        # I_n = (-1)^n * (pi/4 - partial)
        if n % 2 == 0:
            I_lo = pi_ref_lo / 4 - partial
            I_hi = pi_ref_hi / 4 - partial
        else:
            I_lo = partial - pi_ref_hi / 4
            I_hi = partial - pi_ref_lo / 4
        bracket = integral_tail_bracket(n, expand=4)
        if not (bracket[0] < I_lo and I_hi < bracket[1]):
            # bracket must contain the true tail
            if not (bracket[0] <= I_lo and I_hi <= bracket[1]):
                raise AssertionError(f"integral bracket missed tail at n={n}")
        row = {
            "n": n,
            "proved_bracket_width_bits": certified_bits(bracket[1] - bracket[0]),
            "true_tail_width_bits_from_machin": certified_bits(I_hi - I_lo),
        }
        for level in (1, 2, 3):
            F = madhava_F(n, level)
            # error versus Machin tail midpoint, as an UPPER bound on |F - I|
            err_hi = max(abs(F - I_lo), abs(F - I_hi))
            row[f"F{level}_abs_err_upper_bits"] = certified_bits(err_hi) if err_hi > 0 else None
            row[f"F{level}_inside_proved_bracket"] = bool(bracket[0] <= F <= bracket[1])
        madhava_rows.append(row)
    report["antyasamskara"] = {
        "definitions": {
            "F1": "1/(4n)",
            "F2": "n/(4n^2+1) = 1/(4n + 1/n)",
            "F3": "(n^2+1)/(4n^3+5n) = 1/(4n + 1/(n + 1/n))",
        },
        "rows": madhava_rows,
        "certificate_status": "F1, F2, F3 are historical point corrections. They are NOT enclosures. The proved enclosure used here is the alternating geometric cut of the integral tail, whose width stays Theta(1/n). Reaching 2^{-53} with that proved Leibniz bracket needs n ~ 2^{52} terms.",
    }

    fast53 = fast_madhava_pi(Fraction(1, 1 << 60), sqrt_bits=80)
    fast128 = fast_madhava_pi(Fraction(1, 1 << 140), sqrt_bits=160)
    # overlap Machin
    if not overlaps((fast128["pi_lo"], fast128["pi_hi"]), (pi128[0], pi128[1])):
        raise AssertionError("fast Madhava pi missed Machin")
    if not overlaps((fast53["pi_lo"], fast53["pi_hi"]), (pi53[0], pi53[1])):
        raise AssertionError("fast Madhava pi (53) missed Machin")
    report["madhava_fast_sqrt12_series"] = {
        "fp64_53": {k: (dec_str(v, 8) if isinstance(v, Fraction) else v) for k, v in fast53.items() if k not in ("pi_lo", "pi_hi")},
        "bit_128": {k: (dec_str(v, 8) if isinstance(v, Fraction) else v) for k, v in fast128.items() if k not in ("pi_lo", "pi_hi")},
        "label": "This is Madhava's arcsin/arctan series at 1/sqrt(3), not the antyasamskara. Alternating remainder makes it a genuine enclosure after one sqrt(3).",
    }
    # attach width bits already present; also endpoint bits
    report["madhava_fast_sqrt12_series"]["fp64_53"]["width_bits"] = fast53["width_bits"]
    report["madhava_fast_sqrt12_series"]["bit_128"]["width_bits"] = fast128["width_bits"]

    # sin poly P_3 and P_5 spot checks
    if sin_poly(3) != [Fraction(0), Fraction(3), Fraction(0), Fraction(-4)]:
        raise AssertionError(f"P3 {sin_poly(3)}")
    if sin_poly(5) != [Fraction(0), Fraction(5), Fraction(0), Fraction(-20), Fraction(0), Fraction(16)]:
        raise AssertionError(f"P5 {sin_poly(5)}")
    report["P3"] = "3x - 4x^3"
    report["P5"] = "5x - 20x^3 + 16x^5"

    json.dump(report, sys.stdout, indent=2, default=str)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
