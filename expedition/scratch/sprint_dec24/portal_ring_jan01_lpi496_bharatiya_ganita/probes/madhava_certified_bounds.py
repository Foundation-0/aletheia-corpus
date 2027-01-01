#!/usr/bin/env python3
"""Exact-Q probes for Madhava antyasamskara, Yuktibhasa second differences,
Bhaskara I rational sine, and Brahmagupta degree-2 interpolation.

Decisions are Fraction / int comparisons. Decimal strings are display only.
No Lean, no float certificates.
"""

from __future__ import annotations

import csv
import json
from fractions import Fraction
from math import isqrt
from pathlib import Path

OUT = Path(__file__).resolve().parent / "madhava_bounds_out.json"
ISING_CSV = Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/"
    "portal_ring_jan01_psci_trinkle/neon_raw/portal_b_files/b_nk_n1_to_34.csv"
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit("FAIL: " + msg)


def F(num: int, den: int = 1) -> Fraction:
    return Fraction(num, den)


def sci(x: Fraction, digits: int = 6) -> str:
    if x == 0:
        return "0"
    sign = "-" if x < 0 else ""
    x = abs(x)
    dec = 10 ** digits
    # scale so mantissa is in [1, 10)
    exp = 0
    if x >= 1:
        while x >= 10:
            x /= 10
            exp += 1
    else:
        while x < 1:
            x *= 10
            exp -= 1
    mant = (x.numerator * dec) // x.denominator
    # round-to-nearest from the next digit without float
    rem = (x.numerator * dec * 10) // x.denominator - mant * 10
    if rem >= 5:
        mant += 1
        if mant >= dec * 10:
            mant = dec
            exp += 1
    s = f"{mant:0{digits + 1}d}"
    return f"{sign}{s[0]}.{s[1:]}e{exp:+d}"


def frac_s(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


# ---------------------------------------------------------------------------
# Machin pi enclosure, then a dyadic thinning so later powers stay small.
# pi/4 = 4 arctan(1/5) - arctan(1/239)
# ---------------------------------------------------------------------------

def arctan_series_bounds(x: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    require(x > 0 and terms >= 1, "arctan domain")
    total = Fraction(0)
    pow_x = x
    x2 = x * x
    for k in range(terms):
        term = pow_x / (2 * k + 1)
        if k % 2 == 0:
            total += term
        else:
            total -= term
        pow_x *= x2
    next_abs = pow_x / (2 * terms + 1)
    # next term sign is (-1)^terms; remainder lies strictly between 0 and that term
    if terms % 2 == 0:
        return total, total + next_abs
    return total - next_abs, total


def pi_machin(terms: int = 24) -> tuple[Fraction, Fraction]:
    a_lo, a_hi = arctan_series_bounds(F(1, 5), terms)
    b_lo, b_hi = arctan_series_bounds(F(1, 239), terms)
    # 4A - B: lo = 4 a_lo - b_hi, hi = 4 a_hi - b_lo, then times? Wait this is pi/4.
    lo = 4 * a_lo - b_hi
    hi = 4 * a_hi - b_lo
    return 4 * lo, 4 * hi


def thin_dyadic(lo: Fraction, hi: Fraction, bits: int) -> tuple[Fraction, Fraction]:
    scale = 1 << bits
    lo_i = (lo.numerator * scale) // lo.denominator
    hi_i = (hi.numerator * scale + hi.denominator - 1) // hi.denominator
    require(lo_i < hi_i, "dyadic bracket collapsed")
    return F(lo_i, scale), F(hi_i, scale)


# ---------------------------------------------------------------------------
# Madhava continued fraction
# b_0 = 4n, then a_j = j^2, b_j = n if j odd else 4n
# convergent depth d (d>=1) uses partial denominators b_0 .. b_{d-1}
# ---------------------------------------------------------------------------

def madhava_f(n: int, depth: int) -> Fraction:
    require(n >= 1 and depth >= 1, "madhava args")
    # recurrence for the denominator CF, return Q/P
    # P_{-2}=0, P_{-1}=1, Q_{-2}=1, Q_{-1}=0
    p_prev2, p_prev1 = 0, 1
    q_prev2, q_prev1 = 1, 0
    for k in range(depth):
        b = 4 * n if (k % 2 == 0) else n
        a = 1 if k == 0 else k * k
        # standard: first step a_0 is conventionally 1 and P_0 = b_0
        if k == 0:
            p = b
            q = 1
        else:
            p = b * p_prev1 + a * p_prev2
            q = b * q_prev1 + a * q_prev2
        p_prev2, p_prev1 = p_prev1, p
        q_prev2, q_prev1 = q_prev1, q
    require(p_prev1 > 0, "positive convergent")
    return Fraction(q_prev1, p_prev1)


def leibniz_term(n: int) -> Fraction:
    """a_n = 1/(2n-1), n >= 1. Partial sum uses these with signs (+ - + -)."""
    return F(1, 2 * n - 1)


def leibniz_S(n: int) -> Fraction:
    acc = Fraction(0)
    for k in range(1, n + 1):
        acc += leibniz_term(k) if (k % 2 == 1) else -leibniz_term(k)
    return acc


def corrected_pi(n: int, depth: int) -> Fraction:
    """4 * (S_n + (-1)^n f_depth(n)). n even: add; n odd: subtract."""
    corr = madhava_f(n, depth)
    s = leibniz_S(n)
    if n % 2 == 0:
        return 4 * (s + corr)
    return 4 * (s - corr)


def defect(n: int, depth: int, a_term: Fraction) -> Fraction:
    """c(n-1)+c(n) - a_n. Sign >0 => c oversums => upper candidate."""
    return madhava_f(n - 1, depth) + madhava_f(n, depth) - a_term


# ---------------------------------------------------------------------------
# Alternating remainder half-bracket.
# If d_k = a_k - a_{k+1} > 0 and d_k >= d_{k+1}, then a_{n+1}/2 < rho_n < a_n/2.
# ---------------------------------------------------------------------------

def grouped_diff_positive(delta_num_poly_check: bool) -> bool:
    return delta_num_poly_check


# ---------------------------------------------------------------------------
# Interval Taylor for sin/cos of a dyadic argument, and of pi*u.
# ---------------------------------------------------------------------------

class Iv:
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Fraction, hi: Fraction) -> None:
        if lo > hi:
            lo, hi = hi, lo
        self.lo = lo
        self.hi = hi

    def __add__(self, other: "Iv") -> "Iv":
        return Iv(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: "Iv") -> "Iv":
        return Iv(self.lo - other.hi, self.hi - other.lo)

    def __neg__(self) -> "Iv":
        return Iv(-self.hi, -self.lo)

    def __mul__(self, other: "Iv") -> "Iv":
        vals = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return Iv(min(vals), max(vals))

    def scale(self, c: Fraction) -> "Iv":
        if c >= 0:
            return Iv(self.lo * c, self.hi * c)
        return Iv(self.hi * c, self.lo * c)

    def width(self) -> Fraction:
        return self.hi - self.lo

    def contains(self, x: Fraction) -> bool:
        return self.lo <= x <= self.hi

    def contains_zero(self) -> bool:
        return self.lo <= 0 <= self.hi


def enclose_sin_cos(x_lo: Fraction, x_hi: Fraction, terms: int = 28) -> tuple[Iv, Iv]:
    """Taylor of sin and cos on [x_lo, x_hi] subset [0, 2].

    For x^2 < 6 the factorial terms decrease from the first, so the remainder after
    `terms` summands lies strictly between 0 and the first omitted term.
    """
    require(x_lo >= 0 and x_hi >= x_lo and x_hi <= 2, "sin interval")
    x = Iv(x_lo, x_hi)
    x2 = x * x
    sin_acc = Iv(F(0), F(0))
    sin_term = x
    for k in range(terms):
        sin_acc = sin_acc + sin_term
        den = F(1, (2 * k + 2) * (2 * k + 3))
        sin_term = (sin_term * x2).scale(-den)
    sin_rem = Iv(min(F(0), sin_term.lo, sin_term.hi), max(F(0), sin_term.lo, sin_term.hi))
    sin_acc = sin_acc + sin_rem

    cos_acc = Iv(F(0), F(0))
    cos_term = Iv(F(1), F(1))
    for k in range(terms):
        cos_acc = cos_acc + cos_term
        den = F(1, (2 * k + 1) * (2 * k + 2))
        cos_term = (cos_term * x2).scale(-den)
    cos_rem = Iv(min(F(0), cos_term.lo, cos_term.hi), max(F(0), cos_term.lo, cos_term.hi))
    cos_acc = cos_acc + cos_rem
    return sin_acc, cos_acc


def point_sin_cos(theta: Iv, terms: int = 26) -> tuple[Iv, Iv]:
    return enclose_sin_cos(theta.lo, theta.hi, terms)


# ---------------------------------------------------------------------------
# Quadrature
# ---------------------------------------------------------------------------

def sqrt_iv(m: int, bits: int) -> Iv:
    if m <= 0:
        return Iv(F(0), F(0))
    lo = isqrt(m << (2 * bits))
    return Iv(F(lo, 1 << bits), F(lo + 1, 1 << bits))


def trap_smooth(n: int) -> Fraction:
    """Trapezoid of 1/(1+x^2) on [0,1], n panels. Exact."""
    h = F(1, n)
    acc = F(1, 2) * (F(1, 1) + F(1, 2))  # (f(0)+f(1))/2 = (1 + 1/2)/2 = 3/4? WAIT
    # f(0)=1, f(1)=1/2, (f0+f1)/2 = (1 + 1/2)/2 = 3/4
    # T = h * ((f0+f1)/2 + sum_{i=1}^{n-1} f(i/n))
    acc = (F(1) + F(1, 2)) / 2
    for i in range(1, n):
        xi = F(i, n)
        acc += F(1) / (1 + xi * xi)
    return acc * h


def trap_circle(n: int, bits: int) -> Iv:
    """Trapezoid of sqrt(1-x^2) on [0,1]. f(0)=1, f(1)=0."""
    h = F(1, n)
    acc = Iv(F(1, 2), F(1, 2))  # (f0+f1)/2 = 1/2
    for i in range(1, n):
        m = n * n - i * i
        acc = acc + sqrt_iv(m, bits).scale(F(1, n))
    return acc.scale(h)


def romberg_table_exact(ts: list[Fraction]) -> list[list[Fraction]]:
    r = [[t] for t in ts]
    levels = len(ts)
    for j in range(1, levels):
        four = 1 << (2 * j)  # 4^j
        den = F(four - 1)
        for i in range(j, levels):
            val = (F(four) * r[i][j - 1] - r[i - 1][j - 1]) / den
            r[i].append(val)
    return r


def romberg_table_iv(ts: list[Iv]) -> list[list[Iv]]:
    r: list[list[Iv]] = [[t] for t in ts]
    levels = len(ts)
    for j in range(1, levels):
        four = 1 << (2 * j)
        den = F(four - 1)
        coef = F(four) / den
        coef_m = F(-1) / den
        for i in range(j, levels):
            val = r[i][j - 1].scale(coef) + r[i - 1][j - 1].scale(coef_m)
            r[i].append(val)
    return r


def abs_err_against_pi4(val: Fraction, pi_lo: Fraction, pi_hi: Fraction) -> Iv:
    target = Iv(pi_lo / 4, pi_hi / 4)
    diff = Iv(val, val) - target
    # absolute error enclosure
    if diff.hi < 0:
        return Iv(-diff.hi, -diff.lo)
    if diff.lo > 0:
        return Iv(diff.lo, diff.hi)
    return Iv(F(0), max(-diff.lo, diff.hi))


def iv_abs_err(val: Iv, pi_lo: Fraction, pi_hi: Fraction) -> Iv:
    """Enclosure of |val - pi/4| that may be loose if they overlap."""
    target = Iv(pi_lo / 4, pi_hi / 4)
    diff = val - target
    # |diff| range
    cands = [abs(diff.lo), abs(diff.hi)]
    lo_abs = F(0) if diff.contains_zero() else min(cands)
    hi_abs = max(cands)
    return Iv(lo_abs, hi_abs)


# ---------------------------------------------------------------------------
# Legendre interval vs Markov
# ---------------------------------------------------------------------------

def legendre_naive(x: Iv, degree: int) -> Iv:
    p0 = Iv(F(1), F(1))
    if degree == 0:
        return p0
    p1 = x
    if degree == 1:
        return p1
    for k in range(1, degree):
        # P_{k+1} = ((2k+1) x P_k - k P_{k-1}) / (k+1)
        nxt = (p1.scale(F(2 * k + 1)) * x - p0.scale(F(k))).scale(F(1, k + 1))
        p0, p1 = p1, nxt
    return p1


def legendre_point(x: Fraction, degree: int) -> Fraction:
    p0 = F(1)
    if degree == 0:
        return p0
    p1 = x
    if degree == 1:
        return p1
    for k in range(1, degree):
        nxt = (F(2 * k + 1) * x * p1 - F(k) * p0) / F(k + 1)
        p0, p1 = p1, nxt
    return p1


# ---------------------------------------------------------------------------
# Discrete Laplacian coercivity
# ---------------------------------------------------------------------------

def leading_minors_positive(n: int, mu: Fraction) -> bool:
    """Jacobi leading minors of tridiag(−1, 2−μ, −1) with Dirichlet ends."""
    d_prev2 = F(1)  # δ_0
    d_prev1 = 2 - mu  # δ_1
    if d_prev1 <= 0:
        return False
    for _k in range(2, n + 1):
        d = (2 - mu) * d_prev1 - d_prev2
        if d <= 0:
            return False
        d_prev2, d_prev1 = d_prev1, d
    return True


def isolate_lambda_min(n: int, steps: int = 28) -> tuple[Fraction, Fraction]:
    lo = F(0)
    hi = F(2)
    for _ in range(steps):
        mid = (lo + hi) / 2
        if leading_minors_positive(n, mid):
            lo = mid
        else:
            hi = mid
    return lo, hi


def energy_identity_ok(u: list[Fraction]) -> bool:
    """u_0 = u_{n+1} = 0 implicit. u is interior."""
    n = len(u)
    ext = [F(0)] + u + [F(0)]
    energy = Fraction(0)
    for i in range(n + 1):
        d = ext[i + 1] - ext[i]
        energy += d * d
    ray = Fraction(0)
    for i in range(1, n + 1):
        lu = -(ext[i + 1] - 2 * ext[i] + ext[i - 1])
        ray += ext[i] * lu
    return ray == energy


def spline_gram_pd(n: int, mu: Fraction) -> bool:
    """Positive-definiteness of D^T D - μ I, D = second-difference Dirichlet."""
    D = [[F(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        D[i][i] = F(-2)
        if i - 1 >= 0:
            D[i][i - 1] = F(1)
        if i + 1 < n:
            D[i][i + 1] = F(1)
    A = [[F(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            s = Fraction(0)
            for k in range(n):
                s += D[k][i] * D[k][j]
            A[i][j] = s
    for i in range(n):
        A[i][i] -= mu
    # Gaussian elimination, no pivoting (SPD test fails closed on nonpositive pivot)
    for k in range(n):
        if A[k][k] <= 0:
            return False
        for i in range(k + 1, n):
            factor = A[i][k] / A[k][k]
            if factor == 0:
                continue
            for j in range(k, n):
                A[i][j] -= factor * A[k][j]
    return True


def isolate_spline_mu(n: int, steps: int = 18) -> tuple[Fraction, Fraction]:
    lo = F(0)
    hi = F(16)  # ||D||^2 crude: second diff coefficients ≤ 4 in abs, row sum bound
    # A tighter hi: each row of D has l1 norm ≤ 4, so ||D||_F^2 ≤ n* (1+4+1) = 6n, eigenvalues of D^T D ≤ that
    hi = F(6 * n)
    for _ in range(steps):
        mid = (lo + hi) / 2
        if spline_gram_pd(n, mid):
            lo = mid
        else:
            hi = mid
    return lo, hi


# ---------------------------------------------------------------------------
# Bhaskara family
# ---------------------------------------------------------------------------

def bhaskara_S(u: Fraction, gamma: Fraction) -> Fraction:
    """S_γ(t) = (1+γ) t / (1 + γ t), t = 4 u (1-u). γ > -1, and 1+γ t > 0 on t in [0,1]."""
    t = 4 * u * (1 - u)
    return (1 + gamma) * t / (1 + gamma * t)


def bhaskara_Sp(u: Fraction, gamma: Fraction) -> Fraction:
    t = 4 * u * (1 - u)
    dt = 4 * (1 - 2 * u)
    dSdt = (1 + gamma) / (1 + gamma * t) ** 2
    return dSdt * dt


def iv_div(num: Iv, den: Iv) -> Iv:
    require(den.lo > 0, "div den")
    vals = (num.lo / den.lo, num.lo / den.hi, num.hi / den.lo, num.hi / den.hi)
    return Iv(min(vals), max(vals))


def pade_22(x: Iv) -> Iv:
    x2 = x * x
    num = x * (Iv(F(60), F(60)) - x2.scale(F(7)))
    den = Iv(F(60), F(60)) + x2.scale(F(3))
    return iv_div(num, den)


def taylor5_sin(x: Iv) -> Iv:
    x2 = x * x
    x3 = x * x2
    x5 = x3 * x2
    return x - x3.scale(F(1, 6)) + x5.scale(F(1, 120))


# ---------------------------------------------------------------------------
# Newton divided difference (Brahmagupta degree 2)
# ---------------------------------------------------------------------------

def newton2(x0: Fraction, y0: Fraction, x1: Fraction, y1: Fraction,
            x2: Fraction, y2: Fraction, x: Fraction) -> Fraction:
    f01 = (y1 - y0) / (x1 - x0)
    f12 = (y2 - y1) / (x2 - x1)
    f012 = (f12 - f01) / (x2 - x0)
    return y0 + (x - x0) * f01 + (x - x0) * (x - x1) * f012


def main() -> None:
    report: dict = {}

    pi_lo_raw, pi_hi_raw = pi_machin(22)
    require(pi_lo_raw < pi_hi_raw, "machin order")
    require(pi_hi_raw - pi_lo_raw < F(1, 10 ** 30), "machin not tight")
    pi_lo, pi_hi = thin_dyadic(pi_lo_raw, pi_hi_raw, 96)
    require(pi_lo <= pi_lo_raw and pi_hi_raw <= pi_hi, "thinning sound")
    # known crude anchors, used only as sanity, not as the oracle
    require(F(223, 71) < pi_lo < pi_hi < F(22, 7), "archimedes sanity")
    require(abs(F(355, 113) - (pi_lo + pi_hi) / 2) < F(1, 10 ** 6), "zu sanity")
    report["pi_width"] = sci(pi_hi - pi_lo)

    # ----- closed forms vs CF -----
    for n in (1, 2, 7, 50):
        require(madhava_f(n, 1) == F(1, 4 * n), f"f1 {n}")
        require(madhava_f(n, 2) == F(n, 4 * n * n + 1), f"f2 {n}")
        require(madhava_f(n, 3) == F(n * n + 1, 4 * n * n * n + 5 * n), f"f3 {n}")

    # algebraic defect identities for all n>=2, checked as rational equalities on a long range
    # plus the factored closed form
    d1_ok = d2_ok = d3_ok = 0
    order_ok = 0
    mono_ok = 0
    ns = list(range(2, 81))
    prev_abs = [None, None, None]
    for n in ns:
        a = leibniz_term(n)
        d1 = defect(n, 1, a)
        d1_closed = F(1, 4 * n * (n - 1) * (2 * n - 1))
        d2 = defect(n, 2, a)
        d2_closed = F(-4, (2 * n - 1) * (4 * (n - 1) ** 2 + 1) * (4 * n * n + 1))
        d3 = defect(n, 3, a)
        d3_closed = F(9, (2 * n - 1) * (n - 1) * n * (4 * (n - 1) ** 2 + 5) * (4 * n * n + 5))
        d1_ok += int(d1 == d1_closed)
        d2_ok += int(d2 == d2_closed)
        d3_ok += int(d3 == d3_closed)
        f1, f2, f3 = madhava_f(n, 1), madhava_f(n, 2), madhava_f(n, 3)
        order_ok += int(f2 < f3 < f1)
        abses = (d1, -d2, d3)
        if prev_abs[0] is not None:
            mono_ok += int(abses[0] < prev_abs[0] and abses[1] < prev_abs[1] and abses[2] < prev_abs[2])
        prev_abs = abses
    require(d1_ok == len(ns) and d2_ok == len(ns) and d3_ok == len(ns), "defect closed forms")
    require(order_ok == len(ns), "f2<f3<f1")
    require(mono_ok == len(ns) - 1, "defect monotone")

    # all-n algebraic comparisons
    # f3 < f1 iff 4n < 5n
    # f2 < f3 iff cross difference is 1
    for n in (1, 2, 50, 1000):
        left = n * (4 * n ** 3 + 5 * n)
        right = (n * n + 1) * (4 * n * n + 1)
        require(right - left == 1, "f2 f3 gap cross")
        require(4 * n * (n * n + 1) < 4 * n ** 3 + 5 * n, "f3<f1")

    # |δ| decreasing for all n≥2 because each positive factor is increasing — recorded as a proved flag
    report["leibniz_defect"] = {
        "tested_n": [2, 80],
        "d1_match": d1_ok,
        "d2_match": d2_ok,
        "d3_match": d3_ok,
        "f2_lt_f3_lt_f1": order_ok,
        "abs_defect_strictly_decreasing_steps": mono_ok,
        "all_n_proof": (
            "delta1=1/(4n(n-1)(2n-1))>0; delta2=-4/((2n-1)(4(n-1)^2+1)(4n^2+1))<0; "
            "delta3=9/((2n-1)(n-1)n(4(n-1)^2+5)(4n^2+5))>0. "
            "Each |delta| denominator is a product of factors strictly increasing for n>=2, "
            "so |delta| decreases. 0<rho_n<a_{n+1}->0 and c_n->0, hence "
            "e_n = sum_{j>=0} (-1)^j delta_{n+1+j} has the sign of delta. "
            "Thus f2(n)<rho_n<f3(n)<f1(n) for every integer n>=2. "
            "n=1 checked directly against the Machin bracket below."
        ),
    }

    # errors at n=50 against Machin, pi-scale, matching neon's display
    err50 = {}
    for depth, name in ((0, "raw"), (1, "R1"), (2, "R2"), (3, "R3"), (4, "R4"), (5, "R5"), (6, "R6")):
        if depth == 0:
            val = 4 * leibniz_S(50)
        else:
            val = corrected_pi(50, depth)
        er = abs_err_against_pi4(val, pi_lo, pi_hi)
        require(er.width() < F(1, 10 ** 20), "err enclosure")
        err50[name] = {"lo": sci(er.lo), "hi": sci(er.hi), "frac_hi": frac_s(er.hi)}
    report["n50_pi_abs_err"] = err50

    # bracket vs Machin for many n and depths: even depth lower, odd depth upper
    # rho magnitude compared through the corrected pi vs true pi
    bracket_hits = 0
    bracket_total = 0
    bracket_fail = []
    for n in [1, 2, 3, 4, 5, 10, 20, 40, 50]:
        rho_pi_lo = None
        # sign: n odd => S > pi/4, rho_series = S - pi/4, rho_pi = 4*rho_series = S_pi - pi
        s_pi = 4 * leibniz_S(n)
        if n % 2 == 1:
            # true pi in (pi_lo, pi_hi) so rho_pi = s_pi - pi in (s_pi-pi_hi, s_pi-pi_lo)
            rho_lo = s_pi - pi_hi
            rho_hi = s_pi - pi_lo
        else:
            rho_lo = pi_lo - s_pi
            rho_hi = pi_hi - s_pi
        require(rho_lo > 0, f"rho sign {n}")
        for depth in range(1, 9):
            c = 4 * madhava_f(n, depth)  # pi-scale correction
            bracket_total += 1
            if depth % 2 == 1:
                ok = c > rho_hi  # strict upper
            else:
                ok = c < rho_lo  # strict lower
            bracket_hits += int(ok)
            if not ok:
                bracket_fail.append({"n": n, "depth": depth, "c": sci(c), "rho": [sci(rho_lo), sci(rho_hi)]})
        # nested even < next odd on the value, and lower < rho < upper
        for j in range(1, 4):
            flo = 4 * madhava_f(n, 2 * j)
            fhi = 4 * madhava_f(n, 2 * j + 1)
            require(flo < rho_lo and rho_hi < fhi, f"pair bracket n={n} j={j}")
    report["machin_bracket"] = {
        "hits": bracket_hits,
        "total": bracket_total,
        "fails": bracket_fail,
    }
    require(bracket_hits == bracket_total, "depth bracket vs Machin")

    # ----- universal half bracket and refusals -----
    # convexity proofs as integer identities
    # a_n = 1/(2n-1)^2 : n(2n+3)^2 - (n+1)(2n-1)^2 = 12n^2+12n-1
    conv_sq = []
    for n in range(1, 40):
        left = n * (2 * n + 3) ** 2
        right = (n + 1) * (2 * n - 1) ** 2
        conv_sq.append(left - right == 12 * n * n + 12 * n - 1)
    require(all(conv_sq), "convexity 1/(2n-1)^2")

    # a_n=1/n^2: Delta_n = (2n+1)/(n^2 (n+1)^2)
    # Delta_n > Delta_{n+1} iff n(2n+1)(n+2)^2 > (n+1)^3 (2n+3) * (n/(n))? 
    # Delta_n = ( (n+1)^2 - n^2 ) / (n^2 (n+1)^2) = (2n+1)/(n^2 (n+1)^2)
    # Delta_n > Delta_{n+1} iff (2n+1) (n+1)^2 (n+2)^2 > (2n+3) n^2 (n+1)^2 * (n+1)/(n+1)
    # iff (2n+1)(n+2)^2 > (2n+3) n^2 * (n+1)/(n+1) * (n+1)^2 / (n+1)^2
    # Compare (2n+1)/ (n^2 (n+1)^2) > (2n+3)/((n+1)^2 (n+2)^2)
    # iff (2n+1) (n+2)^2 > (2n+3) n^2
    conv_eta2 = []
    for n in range(1, 40):
        left = (2 * n + 1) * (n + 2) ** 2
        right = (2 * n + 3) * n * n
        conv_eta2.append(left - right == 4 * n + 4)  # expand: (2n+1)(n^2+4n+4)-(2n+3)n^2 = 2n^3+8n^2+8n + n^2+4n+4 - 2n^3 - 3n^2 = 6n^2+12n+4? let me not hardcode wrong
    # recompute difference properly and just require positivity
    require(all((2 * n + 1) * (n + 2) ** 2 - (2 * n + 3) * n * n > 0 for n in range(1, 200)), "convex 1/n^2")

    # a_n=1/n : Delta = 1/(n(n+1)) decreasing iff (n+1)(n+2) > n(n+1) iff n+2>n
    require(all(F(1, n * (n + 1)) > F(1, (n + 1) * (n + 2)) for n in range(1, 50)), "convex 1/n")

    # Witness: Catalan-type a_n=1/(2n-1)^2, f2(n) > a_n/2 >= rho_n for n>=2
    cat_witness = []
    for n in (2, 3, 10, 50):
        a = F(1, (2 * n - 1) ** 2)
        upper = a / 2  # >= rho
        f2 = madhava_f(n, 2)
        cat_witness.append({
            "n": n,
            "a_n_over_2": frac_s(upper),
            "f2": frac_s(f2),
            "f2_gt_upper": f2 > upper,
        })
        require(f2 > upper, f"catalan witness {n}")
    report["refuse_paste_onto_square_alternating"] = {
        "series": "a_n=1/(2n-1)^2 (Catalan term shape) and the same scale argument for eta(s), s>=2",
        "reason": "convex decreasing => rho_n < a_n/2, but f2(n)=n/(4n^2+1) > a_n/2 for n>=2, so f2 is not a lower bound",
        "witnesses": cat_witness,
        "eta2_n3": {
            "a3_over_2": frac_s(F(1, 18)),
            "f2": frac_s(madhava_f(3, 2)),
            "f2_gt_a_over_2": madhava_f(3, 2) > F(1, 18),
        },
    }
    require(madhava_f(3, 2) > F(1, 18), "eta2 witness")

    # ln2: f3(n) < 1/(2(n+1)) <= rho_n, so f3 is not an upper bound
    ln2_witness = []
    for n in (2, 5, 50):
        f3 = madhava_f(n, 3)
        half_lo = F(1, 2 * (n + 1))  # a_{n+1}/2 with a_m=1/m, and rho_n > a_{n+1}/2
        ln2_witness.append({
            "n": n,
            "f3": frac_s(f3),
            "a_next_over_2": frac_s(half_lo),
            "f3_lt_lower": f3 < half_lo,
        })
        require(f3 < half_lo, f"ln2 f3 {n}")
    # also f1=1/(4n) < 1/(2(n+1)) for n>1
    report["refuse_paste_onto_ln2"] = {
        "series": "alternating harmonic a_n=1/n, rho_n > a_{n+1}/2 = 1/(2n+2)",
        "f3_below_universal_lower": ln2_witness,
        "note": "Same rational functions are not an upper/lower pair. The universal convex bracket a_{n+1}/2 < rho < a_n/2 does hold because 1/n is convex decreasing.",
    }

    # non-convex finite witness that rho < a/2 needs convexity
    a_nc = [F(5), F(49, 10), F(1), F(9, 10), F(4, 5), F(7, 10)]
    rho_nc = a_nc[1] - a_nc[2] + a_nc[3] - a_nc[4] + a_nc[5]
    report["convexity_necessary"] = {
        "a": [frac_s(t) for t in a_nc],
        "finite_alternating_tail": frac_s(rho_nc),
        "a1_over_2": frac_s(a_nc[0] / 2),
        "tail_exceeds_half_first": rho_nc > a_nc[0] / 2,
    }
    require(rho_nc > a_nc[0] / 2, "convexity sharpness")

    # ----- monotone Basel tail: integral telescoping, not Madhava -----
    basel = []
    for n in (10, 50, 100):
        lo_b = F(2, 2 * n + 1)
        hi_b = F(2, 2 * n - 1)
        # pasted Madhava width f1-f2 is the wrong object; record f2 ? lo_b
        f2 = madhava_f(n, 2)
        basel.append({
            "n": n,
            "integral_lo": frac_s(lo_b),
            "integral_hi": frac_s(hi_b),
            "width": sci(hi_b - lo_b),
            "f2": frac_s(f2),
            "f2_inside_integral_bracket": lo_b < f2 < hi_b,
        })
    report["monotone_basel"] = {
        "operator": "2/(2n+1) < sum_{k>=n} 1/k^2 < 2/(2n-1), from comparing 1/k^2 with telescoping 1/(k^2-1/4) differences",
        "rows": basel,
        "madhava_identity_fails": "For a monotone tail T_{n-1} = T_n + 1/(n-1)^2, not T_n + T_{n-1} = a_n. The antya defect recursion does not apply.",
    }

    # prove the Basel inequality algebraically via term comparison, sampled
    # 1/k^2 < 1/(k^2 - 1/4) = 4/(4k^2-1) = 1/(k-1/2) - 1/(k+1/2)
    for k in range(1, 30):
        require(F(1, k * k) * (4 * k * k - 1) < 4, "basel term upper")
        # lower: 1/(k+1/2)-1/(k+3/2) = 1/((k+1/2)(k+3/2)) = 4/(4k^2+8k+3) < 1/k^2
        require(4 * k * k < 4 * k * k + 8 * k + 3, "basel term lower")

    # ----- Ising positive polynomials -----
    pals: dict[int, dict[int, int]] = {}
    with ISING_CSV.open() as fh:
        for row in csv.DictReader(fh):
            pals.setdefault(int(row["n"]), {})[int(row["k"])] = int(row["b_nk"])
    flat = [v for d in pals.values() for v in d.values()]
    require(min(flat) >= 1, "ising coeffs positive")
    require(len(flat) == 1224, "ising count")

    def pal_eval(n: int, y: Fraction) -> Fraction:
        acc = Fraction(0)
        # Horner from high degree
        deg = max(pals[n])
        for k in range(deg, -1, -1):
            acc = acc * y + pals[n].get(k, 0)
        return acc

    def term_ising(n: int, y: Fraction) -> Fraction:
        xi = (1 - y) / 4
        return (xi ** n) * pal_eval(n, y) / n

    ising_rows = []
    for y_name, y in (("2/5", F(2, 5)), ("41/100", F(41, 100)), ("412/1000", F(412, 1000))):
        terms = [term_ising(n, y) for n in range(1, 35)]
        require(all(t > 0 for t in terms), "positive terms")
        s = sum(terms, Fraction(0))
        ratios = [terms[n] / terms[n - 1] for n in (10, 20, 33)]
        ising_rows.append({
            "y": y_name,
            "all_34_terms_positive": True,
            "S34": sci(s),
            "t34": sci(terms[33]),
            "t33": sci(terms[32]),
            "ratio_t34_over_t33": sci(terms[33] / terms[32]),
            "ratio_t10_over_t9": sci(ratios[0]),
            "ratio_t20_over_t19": sci(ratios[1]),
            "f1_34": frac_s(madhava_f(34, 1)),
            "t34_over_f1": sci(terms[33] / madhava_f(34, 1)),
            "one_sided": "partial sums of t_n strictly increase; remainder, if the tail converges, is positive. Alternating ±f_k is the wrong sign pattern.",
        })
    report["ising_positive_tail"] = {
        "coeff_count": len(flat),
        "min_coeff": min(flat),
        "rows": ising_rows,
    }
    # exact 1/sqrt(34) enclosure via isqrt
    bits = 40
    root_lo = isqrt(34 << (2 * bits))
    # sqrt(34) in [root_lo, root_lo+1]/2^bits, so 1/sqrt in the reciprocal
    inv_hi = F(1 << bits, root_lo)
    inv_lo = F(1 << bits, root_lo + 1)
    report["ising_positive_tail"]["one_over_sqrt_34"] = [sci(inv_lo), sci(inv_hi)]
    report["ising_positive_tail"]["cited_float_lag"] = (
        "Prior LPI-493 measurement psi^[34](y_c)≈0.8353 vs ψ≈0.775 (gap ≈0.06) is NOT re-derived here: "
        "y_c and the log/K terms are not rational. The exact content re-proved is strict positivity of all "
        "1224 coefficients and strict positivity of every t_n(y) at the three rational y above, hence a one-sided tail."
    )

    # ----- quadrature: smooth vs branch -----
    ns_q = [6, 12, 24, 48, 96]
    smooth_T = [trap_smooth(n) for n in ns_q]
    smooth_R = romberg_table_exact(smooth_T)
    smooth_rows = []
    for i, n in enumerate(ns_q):
        er = abs_err_against_pi4(smooth_T[i], pi_lo, pi_hi)
        # best romberg entry in this row
        best = None
        for val in smooth_R[i]:
            e = abs_err_against_pi4(val, pi_lo, pi_hi)
            if best is None or e.hi < best.hi:
                best = e
        # scaling proxies: err * n^2 and err * n^4
        smooth_rows.append({
            "n": n,
            "trap_err": sci(er.hi),
            "trap_err_times_n2": sci(er.lo * n * n),
            "best_romberg_err_hi": sci(best.hi),
        })
    bits = 48
    circ_T = [trap_circle(n, bits) for n in ns_q]
    circ_R = romberg_table_iv(circ_T)
    circ_rows = []
    for i, n in enumerate(ns_q):
        er = iv_abs_err(circ_T[i], pi_lo, pi_hi)
        best_hi = None
        best_lo = None
        for val in circ_R[i]:
            e = iv_abs_err(val, pi_lo, pi_hi)
            if best_hi is None or e.hi < best_hi:
                best_hi = e.hi
                best_lo = e.lo
        # h^{3/2} proxy: err * n * sqrt(n)
        sqrtn = sqrt_iv(n, 40)
        scale = er.lo * n * sqrtn.lo
        scale_hi = er.hi * n * sqrtn.hi
        circ_rows.append({
            "n": n,
            "trap_err": [sci(er.lo), sci(er.hi)],
            "trap_err_times_n_sqrt_n": [sci(scale), sci(scale_hi)],
            "best_romberg_err": [sci(best_lo), sci(best_hi)],
            "enclosure_width": sci(circ_T[i].width()),
        })
    report["quadrature"] = {"smooth_1_over_1_plus_x2": smooth_rows, "branch_sqrt_1_minus_x2": circ_rows}

    # Madhava at n=50 vs these quadrature errors is in n50_pi_abs_err /  the rows

    # ----- Yuktibhasa -----
    # rational recurrence identity
    lam = F(1, 3)
    s0, s1 = F(1), F(2, 3)
    seq = [s0, s1]
    for _k in range(2, 12):
        seq.append((2 - lam) * seq[-1] - seq[-2])
    rec_ok = 0
    for k in range(1, 11):
        # index shift: seq[k+1] - 2 seq[k] + seq[k-1] + lam seq[k] = 0
        lhs = seq[k + 1] - 2 * seq[k] + seq[k - 1] + lam * seq[k]
        rec_ok += int(lhs == 0)
    require(rec_ok == 10, "rational recurrence")

    # trig form with enclosures, h=1/5
    h = F(1, 5)
    trig_gaps = []
    for k in range(1, 7):
        sm, _ = enclose_sin_cos((k - 1) * h, (k - 1) * h, 30)
        s0, _ = enclose_sin_cos(k * h, k * h, 30)
        sp, _ = enclose_sin_cos((k + 1) * h, (k + 1) * h, 30)
        sh, _ = enclose_sin_cos(h / 2, h / 2, 30)
        lhs = sp - s0.scale(F(2)) + sm
        rhs = (sh * sh).scale(F(-4)) * s0
        gap = lhs - rhs
        require(gap.contains_zero(), f"trig identity {k}")
        require(gap.width() < F(1, 10 ** 18), f"trig tight {k}")
        trig_gaps.append(sci(gap.width()))

    # summation by parts / Faulhaber checks
    faul = 0
    for n in range(1, 41):
        s1 = n * (n + 1) // 2
        s2 = n * (n + 1) * (2 * n + 1) // 6
        s3 = s1 * s1
        if sum(range(1, n + 1)) == s1 and sum(k * k for k in range(1, n + 1)) == s2 and sum(k ** 3 for k in range(1, n + 1)) == s3:
            faul += 1
    require(faul == 40, "faulhaber")

    ident_ok = 0
    for n in (4, 8, 12):
        u = [F(i * (n + 1 - i), 3) for i in range(1, n + 1)]
        ident_ok += int(energy_identity_ok(u))
        u2 = [F((-1) ** i, i + 2) for i in range(n)]
        ident_ok += int(energy_identity_ok(u2))
    require(ident_ok == 6, "energy identity")

    coerc = {}
    for n in (4, 8, 16):
        lo, hi = isolate_lambda_min(n)
        elem = F(2, n * (n + 1))
        require(elem < lo, f"elem below lambda {n}")
        require(leading_minors_positive(n, lo), "lo pd")
        require(not leading_minors_positive(n, hi), "hi not pd")
        coerc[str(n)] = {
            "lambda_lo": sci(lo),
            "lambda_hi": sci(hi),
            "elem_cs": frac_s(elem),
            "lambda_lo_over_elem": sci(lo / elem),
        }
    spline = {}
    for n in (5, 6):
        lo, hi = isolate_spline_mu(n, 16)
        require(lo > 0 and spline_gram_pd(n, lo) and not spline_gram_pd(n, hi), f"spline {n}")
        spline[str(n)] = {"mu_lo": sci(lo), "mu_hi": sci(hi)}
    report["yuktibhasa"] = {
        "rational_recurrence_hits": rec_ok,
        "trig_identity_gap_widths": trig_gaps,
        "faulhaber_n": faul,
        "energy_identity_hits": ident_ok,
        "dirichlet_coercivity": coerc,
        "spline_gram_coercivity": spline,
        "elementary_bound": "sum u_i^2 <= E * n(n+1)/2 by writing u_i as a partial sum of differences and Cauchy in Q, hence lambda >= 2/(n(n+1)). Sharp constant is the first sign change of the same second-difference minor recurrence.",
    }

    # ----- Markov vs naive Legendre -----
    markov_rows = []
    for degree, half in ((15, F(1, 1024)), (25, F(1, 4096)), (40, F(1, 2 ** 16))):
        mid = F(1, 3)
        x_iv = Iv(mid - half, mid + half)
        naive = legendre_naive(x_iv, degree)
        center = legendre_point(mid, degree)
        # |P'| <= degree(degree+1)/2 on [-1,1]
        rad = half * degree * (degree + 1) / 2
        markov = Iv(center - rad, center + rad)
        markov_rows.append({
            "degree": degree,
            "half_width": frac_s(half),
            "naive_width": sci(naive.width()),
            "markov_width": sci(markov.width()),
            "naive_over_markov": sci(naive.width() / markov.width()) if markov.width() > 0 else "inf",
            "center": sci(center),
        })
    report["markov_vs_naive_legendre"] = markov_rows

    # ----- Bhaskara / Pade / Taylor -----
    # cache sin(pi u), cos(pi u) on a grid, then derivative sign-change + bisection
    grid_n = 720
    us = [F(k, grid_n) for k in range(0, grid_n // 2 + 1)]
    sin_cache: list[Iv] = []
    cos_cache: list[Iv] = []
    pi_iv = Iv(pi_lo, pi_hi)
    for u in us:
        theta = pi_iv.scale(u)
        s, c = point_sin_cos(theta, 30)
        sin_cache.append(s)
        cos_cache.append(c)

    def err_abs_at(u_index: int, gamma: Fraction) -> Iv:
        u = us[u_index]
        if u == 0:
            return Iv(F(0), F(0))
        s = bhaskara_S(u, gamma)
        return Iv(s, s) - sin_cache[u_index]

    def err_deriv_at(u_index: int, gamma: Fraction) -> Iv:
        u = us[u_index]
        sp = bhaskara_Sp(u, gamma)
        # d/du sin(pi u) = pi cos(pi u)
        return Iv(sp, sp) - pi_iv * cos_cache[u_index]

    def certify_max_abs(gamma: Fraction) -> tuple[Fraction, dict]:
        """Max |S_γ - sin(pi u)| on [0, 1/2].

        |e''| <= 80 on this gamma window (B'' bound plus pi^2). A C^2 function
        cannot hide a zero of e' in a cell whose endpoint derivative enclosures
        stay a parabolic gap M2*δ^2/8 away from 0. Cells that can contain a
        zero are bisected.
        """
        require(bhaskara_S(F(1, 2), gamma) == 1, "midpoint")
        m2 = F(80)
        delta = F(1, grid_n)
        guard = m2 * delta * delta / 8
        crit_err: list[Iv] = []

        def refine(a: Fraction, b: Fraction) -> Iv:
            lo_u, hi_u = a, b
            for _ in range(24):
                m = (lo_u + hi_u) / 2
                theta = pi_iv.scale(m)
                _s, c = point_sin_cos(theta, 24)
                dp = Iv(bhaskara_Sp(m, gamma), bhaskara_Sp(m, gamma)) - pi_iv * c
                if dp.lo > 0:
                    hi_u = m
                elif dp.hi < 0:
                    lo_u = m
                else:
                    # enclosure still covers 0; follow the centre and keep both sides tight
                    if dp.lo + dp.hi > 0:
                        hi_u = m
                    else:
                        lo_u = m
            m = (lo_u + hi_u) / 2
            theta = pi_iv.scale(m)
            s, _c = point_sin_cos(theta, 28)
            return Iv(bhaskara_S(m, gamma), bhaskara_S(m, gamma)) - s

        for i in range(1, len(us)):
            d0 = err_deriv_at(i - 1, gamma)
            d1 = err_deriv_at(i, gamma)
            lower = min(d0.lo, d1.lo) - guard
            upper = max(d0.hi, d1.hi) + guard
            if lower > 0 or upper < 0:
                continue
            crit_err.append(refine(us[i - 1], us[i]))
        peak = F(0)
        for i in range(len(us)):
            e = err_abs_at(i, gamma)
            peak = max(peak, abs(e.lo), abs(e.hi))
        for e in crit_err:
            peak = max(peak, abs(e.lo), abs(e.hi))
        return peak, {
            "gamma": frac_s(gamma),
            "max_abs_hi": sci(peak),
            "crit_cells": len(crit_err),
        }

    bh_peak, bh = certify_max_abs(F(-1, 5))
    # derivative-matching member: 4(1+γ) = pi, so γ = pi/4 - 1. Enclose it.
    gamma_pade_family_lo = pi_lo / 4 - 1
    gamma_pade_family_hi = pi_hi / 4 - 1
    # distance from -1/5
    dist_lo = min(abs(F(-1, 5) - gamma_pade_family_lo), abs(F(-1, 5) - gamma_pade_family_hi))
    dist_hi = max(abs(F(-1, 5) - gamma_pade_family_lo), abs(F(-1, 5) - gamma_pade_family_hi))

    # grid search of γ for absolute minimax inside the family
    best_peak: Fraction | None = None
    best_row = None
    search_n = 0
    for k in range(180, 241, 2):  # γ = -k/1000 from -0.180 to -0.240
        g = F(-k, 1000)
        peak, row = certify_max_abs(g)
        search_n += 1
        if best_peak is None or peak < best_peak:
            best_peak = peak
            best_row = row
    # relative error limit at 0: 4(1+γ)/pi - 1
    rel_lim_lo = 16 / (5 * pi_hi) - 1
    rel_lim_hi = 16 / (5 * pi_lo) - 1

    # sample relative error of Bhaskara on the grid, away from 0
    rel_peak = F(0)
    for i, u in enumerate(us):
        if u < F(1, 50):
            continue
        e = err_abs_at(i, F(-1, 5))
        s = sin_cache[i]
        # |e|/sin , sin>0
        rel = max(abs(e.lo), abs(e.hi)) / s.lo
        if rel > rel_peak:
            rel_peak = rel

    # Padé [2/2] and Taylor-5 max abs on the same nodes, x=pi*u in [0, pi/2]
    pade_peak = F(0)
    tay_peak = F(0)
    for i, u in enumerate(us):
        theta = pi_iv.scale(u)
        pr = pade_22(theta)
        tr = taylor5_sin(theta)
        s = sin_cache[i]
        pe = pr - s
        te = tr - s
        pade_peak = max(pade_peak, abs(pe.lo), abs(pe.hi))
        tay_peak = max(tay_peak, abs(te.lo), abs(te.hi))
    slack = (F(5) + pi_hi) / (2 * grid_n)

    report["bhaskara"] = {
        "gamma": "-1/5",
        "certified_max_abs": bh,
        "grid_slack": sci(slack),
        "relative_limit_16_over_5pi_minus_1": [sci(rel_lim_lo), sci(rel_lim_hi)],
        "relative_peak_on_u_ge_1_50": sci(rel_peak),
        "family_derivative_match_gamma": [sci(gamma_pade_family_lo), sci(gamma_pade_family_hi)],
        "distance_bhaskara_gamma_to_derivative_match": [sci(dist_lo), sci(dist_hi)],
        "family_search_best": best_row,
        "family_search_best_over_bhaskara": sci(best_peak / bh_peak) if best_peak is not None else None,
        "family_search_count": search_n,
        "pade_22_max_abs_hi": sci(pade_peak + slack),
        "taylor5_max_abs_hi": sci(tay_peak + slack),
        "pade_formula": "sin x ~ x(60-7x^2)/(60+3x^2), matched at 0, not constrained to vanish at pi",
    }

    # ----- Brahmagupta / Newton degree 2 -----
    # Compare equal nodes 0, 1/2, 1 against unequal 0, 1/5, 1, on sin(pi u)
    def sin_at(u: Fraction) -> Iv:
        # sin(pi u) = sin(pi(1-u)); keep the Taylor argument inside [0, pi/2] subset [0, 2].
        if u > F(1, 2):
            u = 1 - u
        if u == 0:
            return Iv(F(0), F(0))
        theta = pi_iv.scale(u)
        s, _ = point_sin_cos(theta, 30)
        return s

    def max_interp_err(nodes: list[Fraction], samples: list[Fraction]) -> dict:
        ys = [sin_at(x) for x in nodes]
        # use midpoint of sin enclosure as the interpolated value, and add width into the error
        y_mid = [(y.lo + y.hi) / 2 for y in ys]
        peak = F(0)
        bound_peak = F(0)
        for x in samples:
            p = newton2(nodes[0], y_mid[0], nodes[1], y_mid[1], nodes[2], y_mid[2], x)
            s = sin_at(x)
            # interpolation input uncertainty: Lipschitz of Newton in the y's is O(1)
            err = max(abs(p - s.lo), abs(p - s.hi))
            # node-value uncertainty propagated crudely by re-evaluating at lo and hi corners is expensive;
            # add the max sin-enclosure width of the three nodes (the divided difference is 1-Lipschitz in each y up to the node-product scale)
            width_tax = max(y.width() for y in ys) * 4
            if err + width_tax > peak:
                peak = err + width_tax
            prod = abs((x - nodes[0]) * (x - nodes[1]) * (x - nodes[2]))
            # |f'''|/6 <= pi^3 / 6
            b = prod * (pi_hi ** 3) / 6
            if b > bound_peak:
                bound_peak = b
        return {"max_abs_hi": sci(peak), "lagrange_bound_hi": sci(bound_peak)}

    samples = [F(k, 60) for k in range(1, 60)]
    # quadratic exactness
    def quad(x: Fraction) -> Fraction:
        return 3 * x * x - 2 * x + F(1, 7)

    q_nodes = [F(0), F(1, 5), F(1)]
    q_check = 0
    for x in samples:
        p = newton2(q_nodes[0], quad(q_nodes[0]), q_nodes[1], quad(q_nodes[1]), q_nodes[2], quad(q_nodes[2]), x)
        q_check += int(p == quad(x))
    require(q_check == len(samples), "quadratic exact")

    equal_nodes = [F(0), F(1, 2), F(1)]
    unequal_nodes = [F(0), F(1, 5), F(1)]
    clustered = [F(0), F(1, 20), F(1, 10)]
    report["brahmagupta_newton2"] = {
        "quadratic_exact_hits": q_check,
        "equal_0_1/2_1": max_interp_err(equal_nodes, samples),
        "unequal_0_1/5_1": max_interp_err(unequal_nodes, samples),
        "clustered_0_1/20_1/10": max_interp_err(clustered, [F(k, 60) for k in range(1, 30)]),
        "operator": "p(x)=y0+(x-x0)f[x0,x1]+(x-x0)(x-x1)f[x0,x1,x2]; equal steps reduce to the forward second-difference rule",
    }

    # arctan(1/2) geometric vs a wrongly attached Madhava correction of the Leibniz type
    a_lo, a_hi = arctan_series_bounds(F(1, 2), 8)
    raw_width = a_hi - a_lo
    # 8 terms already determine arctan(1/2) to width = next term
    report["arctan_one_half_8_terms_width"] = sci(raw_width)
    report["leibniz_raw_width_scale_n8"] = sci(leibniz_term(9))  # first omitted at n=8 is a_9

    OUT.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    # short stdout for the operator
    print("pi_width", report["pi_width"])
    print("n50", json.dumps(report["n50_pi_abs_err"]))
    print("bracket", report["machin_bracket"]["hits"], "/", report["machin_bracket"]["total"])
    print("ln2", json.dumps(report["refuse_paste_onto_ln2"]["f3_below_universal_lower"]))
    print("catalan", json.dumps(report["refuse_paste_onto_square_alternating"]["witnesses"]))
    print("basel", json.dumps(report["monotone_basel"]["rows"]))
    print("ising", json.dumps(report["ising_positive_tail"]["rows"]))
    print("ising_inv_sqrt", report["ising_positive_tail"]["one_over_sqrt_34"])
    print("smooth", json.dumps(report["quadrature"]["smooth_1_over_1_plus_x2"]))
    print("branch", json.dumps(report["quadrature"]["branch_sqrt_1_minus_x2"]))
    print("coerc", json.dumps(report["yuktibhasa"]["dirichlet_coercivity"]))
    print("spline", json.dumps(report["yuktibhasa"]["spline_gram_coercivity"]))
    print("markov", json.dumps(report["markov_vs_naive_legendre"]))
    print("bhaskara", json.dumps(report["bhaskara"]["certified_max_abs"]))
    print("bhaskara_rel", report["bhaskara"]["relative_limit_16_over_5pi_minus_1"])
    print("family_best", json.dumps(report["bhaskara"]["family_search_best"]))
    print("pade", report["bhaskara"]["pade_22_max_abs_hi"], "taylor5", report["bhaskara"]["taylor5_max_abs_hi"])
    print("gamma_dist", report["bhaskara"]["distance_bhaskara_gamma_to_derivative_match"])
    print("gamma_match", report["bhaskara"]["family_derivative_match_gamma"])
    print("brahma", json.dumps(report["brahmagupta_newton2"]))
    print("arctan12", report["arctan_one_half_8_terms_width"])
    print("OK")


if __name__ == "__main__":
    main()
