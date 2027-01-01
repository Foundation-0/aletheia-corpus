#!/usr/bin/env python3
"""Independent audit of the static Buckmaster polar enclosure and the radial charts.

Pure stdlib. Does not import the U3 engine. Prints a receipt.
"""

from __future__ import annotations

import math
from fractions import Fraction

F = Fraction


def isqrt(n: int) -> int:
    return math.isqrt(n)


def sqrt_bounds(fr: Fraction, bits: int = 160) -> tuple[Fraction, Fraction]:
    """Rational bounds on sqrt(fr). Upper square is at least fr."""
    if fr < 0:
        raise ValueError("sqrt of negative")
    if fr == 0:
        return F(0), F(0)
    scale = 1 << (2 * bits)
    den = 1 << bits
    num = fr.numerator * scale
    d = fr.denominator
    q_lo = num // d
    a_lo = isqrt(q_lo)
    q_hi = (num + d - 1) // d
    a_hi = isqrt(q_hi)
    if a_hi * a_hi < q_hi:
        a_hi += 1
    return F(a_lo, den), F(a_hi, den)


def binom_half(k: int) -> Fraction:
    out = F(1)
    for j in range(k):
        out *= (F(1, 2) - F(j)) / F(j + 1)
    return out


def remainder_majorant(delta: Fraction, order_k: int) -> Fraction:
    """Upper bound on |u sqrt(2-u^2) - sqrt(2) P(u)| for u in [0, delta].

    P keeps binomial terms k=0..order_k of sqrt(1 - u^2/2), then multiplies by u.
    Tail of sqrt(1-t) is bounded by |C(1/2, K+1)| t^{K+1} / (1-t).
    """
    t = delta * delta / F(2)
    if not (F(0) <= t < 1):
        raise ValueError("t out of range")
    coeff = abs(binom_half(order_k + 1))
    geom = coeff * (t ** (order_k + 1)) / (F(1) - t)
    _lo, up = sqrt_bounds(F(2))
    return up * delta * geom


def spline_q_radius(h: Fraction) -> tuple[Fraction, Fraction]:
    """Degree-0 MidRad radius of Q=sqrt(1-x^2) on [1-h, 1].

    Endpoint union gives q in [0, 2h-h^2], so rad = sqrt(2h-h^2)/2.
    Matches bernstein.py SplineCells.Q when the cell touches x=1.
    """
    q_hi = F(2) * h - h * h
    lo, up = sqrt_bounds(q_hi)
    return lo / 2, up / 2


def cross_ratio(z1, z2, z3, z4) -> Fraction:
    return ((z3 - z1) / (z4 - z1)) / ((z3 - z2) / (z4 - z2))


def chebyshev_linf(fn, n: int, n_eval: int) -> float:
    """Degree-n Lobatto interpolant on [0, 1], max error on a uniform grid."""
    vals = [fn(0.5 * (1.0 + math.cos(math.pi * j / n))) for j in range(n + 1)]
    coeffs = []
    for k in range(n + 1):
        acc = 0.0
        for j in range(n + 1):
            w = 0.5 if (j == 0 or j == n) else 1.0
            acc += w * vals[j] * math.cos(math.pi * j * k / n)
        c = (2.0 / n) * acc
        if k == 0 or k == n:
            c *= 0.5
        coeffs.append(c)
    max_err = 0.0
    last = n_eval - 1
    for m in range(n_eval):
        u = m / last
        s = 2.0 * u - 1.0
        b1 = 0.0
        b2 = 0.0
        for k in range(n, 0, -1):
            b0 = 2.0 * s * b1 - b2 + coeffs[k]
            b2 = b1
            b1 = b0
        approx = s * b1 - b2 + coeffs[0]
        err = abs(approx - fn(u))
        if err > max_err:
            max_err = err
    return max_err


def pullback(chart: str, target: str, u: float) -> float:
    """Pulled-back profile on u in [0, 1]. Closed forms, endpoints finite."""
    if chart == "M":
        # r = t/(1-t), t=u. (1+r^2) = (t^2+(1-t)^2)/(1-t)^2
        t = u
        om = 1.0 - t
        denom = t * t + om * om
        if target == "ns":
            return om / math.sqrt(denom)
        if target == "clm":
            return -2.0 * t * om / denom
        if target == "half":
            return math.sqrt(om) / denom ** 0.25
    elif chart == "T":
        c = math.cos(0.5 * math.pi * u)
        if target == "ns":
            return c
        if target == "clm":
            return -math.sin(math.pi * u)
        if target == "half":
            return math.sqrt(max(c, 0.0))
    elif chart == "Q":
        # r = u/sqrt(1-u^2), direct quadratic compactification
        sq = math.sqrt(max(0.0, 1.0 - u * u))
        if target == "ns":
            return sq
        if target == "clm":
            return -2.0 * u * sq
        if target == "half":
            return math.sqrt(sq)
    elif chart == "MT":
        # 1-t = v^2, v=u, r = t/(1-t) = (1-v^2)/v^2
        v = u
        t = 1.0 - v * v
        om = v * v
        denom = t * t + om * om
        if target == "ns":
            return om / math.sqrt(denom)
        if target == "clm":
            return -2.0 * t * om / denom
        if target == "half":
            return v / denom ** 0.25
    elif chart == "TT":
        # 1-zeta = v^2. cos(pi(1-v^2)/2) = sin(pi v^2 / 2)
        v = u
        arg = 0.5 * math.pi * v * v
        c = math.sin(arg) if v != 0.0 else 0.0
        if target == "ns":
            return c
        if target == "clm":
            return -math.sin(math.pi * (1.0 - v * v))
        if target == "half":
            if v == 0.0:
                return 0.0
            # sqrt(sin(arg)) = v * sqrt((pi/2) * sinc(arg))
            return v * math.sqrt(0.5 * math.pi * math.sin(arg) / arg)
    raise RuntimeError(f"{chart} {target}")


def rho_from_vertex(vertex: float) -> float:
    """Bernstein ρ whose real vertex is `vertex` > 1, foci at ±1."""
    # (ρ + 1/ρ)/2 = vertex
    disc = (2 * vertex) ** 2 - 4
    return (2 * vertex + math.sqrt(disc)) / 2


def laplacian_check() -> bool:
    """∂x((1-x^2)∂x) under x=1-u^2, on (1-x)^k = u^{2k} and on P2."""
    for k in range(9):
        for num in (1, 2, 3, 5):
            u = F(num, 7)
            x = 1 - u * u
            if k == 0:
                lx = F(0)
                lu = F(0)
            else:
                lx = F(2 * k * k) * ((1 - x) ** (k - 1)) - F(k * (k + 1)) * ((1 - x) ** k)
                d1 = F(2 * k) * (u ** (2 * k - 1))
                d2 = F(2 * k * (2 * k - 1)) * (u ** (2 * k - 2))
                lu = (F(2) - u * u) / F(4) * (d2 + d1 / u) - (u / F(2)) * d1
            if lx != lu:
                return False
    for num in (1, 2, 3, 5):
        u = F(num, 7)
        p2 = 1 - F(3) * u ** 2 + F(3, 2) * u ** 4
        d1 = -F(6) * u + F(6) * u ** 3
        d2 = -F(6) + F(18) * u ** 2
        lu = (F(2) - u * u) / F(4) * (d2 + d1 / u) - (u / F(2)) * d1
        if lu != -F(6) * p2:
            return False
    return True


def main() -> None:
    h = F(1, 10_000)
    delta = F(1, 100)
    assert delta * delta == h
    rad_lo, rad_up = spline_q_radius(h)
    print(f"spline_rad_lo {float(rad_lo):.16e}")
    print(f"spline_rad_up {float(rad_up):.16e}")
    # code inflation: rad*(1+1e-12)+1e-15, using the geometric value
    geom = math.sqrt(2 * 1e-4 - 1e-8) / 2
    print(f"spline_rad_float {geom:.16e}")
    print(f"spline_rad_code {geom * (1 + 1e-12) + 1e-15:.16e}")

    rows = []
    for order, label in ((1, "deg3"), (3, "deg7"), (5, "deg11")):
        maj = remainder_majorant(delta, order)
        gain = rad_lo / maj
        rows.append((label, maj, gain))
        print(f"pole_{label} maj {float(maj):.16e} gain {float(gain):.16e}")
    q_maj = remainder_majorant(F(1, 4), 5)
    print(f"quarter_deg11 maj {float(q_maj):.16e}")
    full11 = remainder_majorant(F(1), 5)
    full21 = remainder_majorant(F(1), 10)
    print(f"full_deg11 {float(full11):.16e} full_deg21 {float(full21):.16e}")

    # first omitted term, no 1/(1-t), at the endpoint: sharpness of the majorant
    t = delta * delta / F(2)
    _slo, sup = sqrt_bounds(F(2))
    for order, label in ((1, "deg3"), (3, "deg7")):
        term = sup * delta * abs(binom_half(order + 1)) * (t ** (order + 1))
        print(f"pole_{label}_first_term {float(term):.16e}")

    pts = (F(0), F(1, 4), F(1, 2), F(1))
    cr_u = cross_ratio(*pts)
    img = tuple(1 - z * z for z in pts)
    cr_p = cross_ratio(*img)
    print(f"CR_u {cr_u} CR_phi {cr_p} defect {cr_p - cr_u}")

    # Schwarzian of 1-u^2: f'=-2u, f''=-2, f'''=0
    # S = 0 - (3/2) (f''/f')^2 = -(3/2)/u^2
    print("S_tupu -3/(2*u^2)")
    print("S_sinh 1-(3/2)*tanh^2  range (-1/2, 1]")
    print("S_tan_unit 2")

    # Bernstein vertices
    # Mobius poles at t=1/2±i/2 map to s=±i, imag vertex 1, ρ=1+sqrt(2)
    rho_m = 1 + math.sqrt(2)
    # Tupu branch at u=sqrt(2), s=2*sqrt(2)-1
    vert = 2 * math.sqrt(2) - 1
    rho_q = rho_from_vertex(vert)
    print(f"rho_mobius {rho_m:.16e}")
    print(f"rho_tupu_on_[0,1] {rho_q:.16e} vertex {vert:.16e}")

    ok = laplacian_check()
    print(f"laplacian_monomials_and_P2 {ok}")

    # derivative of Q at the pole in x is infinite; in u it is sqrt(2)
    print(f"Q_u_at_0 {math.sqrt(2):.16e}")

    targets = ("ns", "clm", "half")
    charts = ("M", "T", "Q", "MT", "TT")
    for n_eval in (257, 4001):
        print(f"=== grid {n_eval} ===")
        for target in targets:
            for n in (16, 32, 64):
                bits = []
                for chart in charts:
                    err = chebyshev_linf(lambda u, c=chart, t=target: pullback(c, t, u), n, n_eval)
                    bits.append(f"{chart}={err:.6e}")
                print(f"{target} N={n} " + " ".join(bits))


if __name__ == "__main__":
    main()
