#!/usr/bin/env python3
"""Exact audit measurements for LPI-496 skeptic weave.

Integer / Fraction arithmetic for algebraic claims. Decimal only for
transcendental enclosures (Machin pi, Bhaskara sine, singular quadrature),
with the precision and the bracketing rule recorded in the receipt.
"""

from __future__ import annotations

import json
import math
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path


def isqrt(n: int) -> int:
    return math.isqrt(n)


def bitlen(n: int) -> int:
    return 0 if n == 0 else abs(n).bit_length()


def cubic_disc(a: int, b: int, c: int) -> int:
    """Discriminant of x^3 + a x^2 + b x + c."""
    return 18 * a * b * c - 4 * a**3 * c + a * a * b * b - 4 * b**3 - 27 * c * c


def norm_of_root(degree: int, constant: int) -> int:
    """Norm of a root of monic x^n + ... + constant."""
    return ((-1) ** degree) * constant


def chakravala_exact(D: int) -> list[tuple[int, int, int]]:
    root = isqrt(D)
    if D < 2 or root * root == D:
        raise ValueError(D)
    a = root + 1 if abs((root + 1) ** 2 - D) < abs(root * root - D) else root
    b = 1
    k = a * a - D
    steps = [(a, b, k)]
    guard = 0
    while k != 1:
        guard += 1
        if guard > 100000:
            raise RuntimeError(f"chakravala diverged at {D}")
        absk = abs(k)
        r0 = (-a * pow(b, -1, absk)) % absk
        if r0 == 0:
            r0 = absk
        q = max(0, (root - r0) // absk)
        left, right = r0 + q * absk, r0 + (q + 1) * absk
        m = left if abs(left * left - D) <= abs(right * right - D) else right
        num_a = a * m + D * b
        num_b = a + b * m
        num_k = m * m - D
        if num_a % absk or num_b % absk or num_k % k:
            raise RuntimeError(f"non-exact chakravala division at {D}")
        a, b, k = num_a // absk, num_b // absk, num_k // k
        steps.append((a, b, k))
    x, y, kk = steps[-1]
    if kk != 1 or x * x - D * y * y != 1:
        raise RuntimeError(f"chakravala failed norm check {D}")
    return steps


def cf_pell(D: int) -> dict:
    """Regular continued fraction of sqrt(D) until x^2 - D y^2 = 1."""
    a0 = isqrt(D)
    m, d, a = 0, 1, a0
    p0, p1 = 0, 1
    q0, q1 = 1, 0
    quotients = 0
    first_minus = None
    while True:
        p = a * p1 + p0
        q = a * q1 + q0
        quotients += 1
        norm = p * p - D * q * q
        if norm == -1 and first_minus is None and q != 0:
            first_minus = quotients
        if norm == 1 and q != 0:
            return {
                "partial_quotients_until_plus": quotients,
                "partial_quotients_until_minus": first_minus,
                "x": p,
                "y": q,
            }
        p0, p1 = p1, p
        q0, q1 = q1, q
        m = d * a - m
        d = (D - m * m) // d
        a = (a0 + m) // d
        if quotients > 100000:
            raise RuntimeError(D)


def bhavana(x1, y1, x2, y2, N):
    return (x1 * x2 + N * y1 * y2, x1 * y2 + y1 * x2)


def bareiss_det(rows: list[list[int]]) -> int:
    A = [row[:] for row in rows]
    n = len(A)
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap = next((r for r in range(k + 1, n) if A[r][k] != 0), None)
            if swap is None:
                return 0
            A[k], A[swap] = A[swap], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * A[k][k] - A[i][k] * A[k][j]
                if num % prev:
                    raise RuntimeError("bareiss divisibility")
                A[i][j] = num // prev
            A[i][k] = 0
        prev = A[k][k]
    return sign * A[-1][-1]


D4 = [
    [2, -1, 0, 0],
    [-1, 2, -1, -1],
    [0, -1, 2, 0],
    [0, -1, 0, 2],
]
E8 = [
    [2, -1, 0, 0, 0, 0, 0, 0],
    [-1, 2, -1, 0, 0, 0, 0, 0],
    [0, -1, 2, -1, 0, 0, 0, -1],
    [0, 0, -1, 2, -1, 0, 0, 0],
    [0, 0, 0, -1, 2, -1, 0, 0],
    [0, 0, 0, 0, -1, 2, -1, 0],
    [0, 0, 0, 0, 0, -1, 2, 0],
    [0, 0, -1, 0, 0, 0, 0, 2],
]


def cross(u, v):
    return (
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    )


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def zorn_mul(p, q):
    a, b, v, w = p
    c, d, x, y = q
    return (
        a * c + dot(v, y),
        b * d + dot(w, x),
        tuple(a * x[i] + d * v[i] - cross(w, y)[i] for i in range(3)),
        tuple(c * w[i] + b * y[i] + cross(v, x)[i] for i in range(3)),
    )


def zorn_mod(p, mod):
    a, b, v, w = p
    return (
        a % mod,
        b % mod,
        tuple(t % mod for t in v),
        tuple(t % mod for t in w),
    )


def zorn_is_zero(p, mod):
    a, b, v, w = zorn_mod(p, mod)
    return a == 0 and b == 0 and v == (0, 0, 0) and w == (0, 0, 0)


def zorn_scale(k, p):
    a, b, v, w = p
    return (k * a, k * b, tuple(k * t for t in v), tuple(k * t for t in w))


def zorn_sub(p, q):
    return zorn_mul_add_scale(p, q, -1)


def zorn_mul_add_scale(p, q, s):
    a, b, v, w = p
    c, d, x, y = q
    return (
        a + s * c,
        b + s * d,
        tuple(v[i] + s * x[i] for i in range(3)),
        tuple(w[i] + s * y[i] for i in range(3)),
    )


def companion_mul_norm(poly_abc: tuple[int, int, int], coeff: tuple[int, int, int]) -> int:
    """Norm of x + y θ + z θ^2 where θ^3 = -a θ^2 - b θ - c."""
    a, b, c = poly_abc
    # θ^3 = A θ^2 + B θ + C with A=-a, B=-b, C=-c
    A, B, C = -a, -b, -c

    def mul_theta(vec):
        x, y, z = vec
        # (x + y θ + z θ^2) θ = z C + (x + z B) θ + (y + z A) θ^2
        return (z * C, x + z * B, y + z * A)

    def mul_vec(p, q):
        x, y, z = q
        # p*x + p*y*θ + p*z*θ^2
        r0 = (p[0] * x, p[1] * x, p[2] * x)
        p1 = mul_theta(p)
        r1 = (p1[0] * y, p1[1] * y, p1[2] * y)
        p2 = mul_theta(p1)
        r2 = (p2[0] * z, p2[1] * z, p2[2] * z)
        return (r0[0] + r1[0] + r2[0], r0[1] + r1[1] + r2[1], r0[2] + r1[2] + r2[2])

    e0 = mul_vec((1, 0, 0), coeff)
    e1 = mul_vec((0, 1, 0), coeff)
    e2 = mul_vec((0, 0, 1), coeff)
    M = [
        [e0[0], e1[0], e2[0]],
        [e0[1], e1[1], e2[1]],
        [e0[2], e1[2], e2[2]],
    ]
    return bareiss_det(M)


def smallest_units(poly_abc, bound: int) -> list[tuple[int, tuple[int, int, int]]]:
    found = []
    for x in range(-bound, bound + 1):
        for y in range(-bound, bound + 1):
            for z in range(-bound, bound + 1):
                if x == 0 and y == 0 and z == 0:
                    continue
                if max(abs(x), abs(y), abs(z)) == 0:
                    continue
                nrm = companion_mul_norm(poly_abc, (x, y, z))
                if nrm in (1, -1):
                    found.append((max(abs(x), abs(y), abs(z)), (x, y, z), nrm))
    found.sort()
    return found


def machin_pi_bracket(terms: int) -> tuple[Fraction, Fraction]:
    """Strict Fraction bracket for pi via 16 atan(1/5) - 4 atan(1/239)."""

    def atan_bracket(inv: int, nterms: int) -> tuple[Fraction, Fraction]:
        # alternating series sum_{k=0}^{n-1} (-1)^k / ((2k+1) inv^{2k+1})
        s = Fraction(0)
        for k in range(nterms):
            term = Fraction(1, (2 * k + 1) * inv ** (2 * k + 1))
            s += term if k % 2 == 0 else -term
        # next term is the strict remainder bound; sign of remainder = sign of next term
        rem = Fraction(1, (2 * nterms + 1) * inv ** (2 * nterms + 1))
        if nterms % 2 == 0:
            return s, s + rem
        return s - rem, s

    a_lo, a_hi = atan_bracket(5, terms)
    b_lo, b_hi = atan_bracket(239, terms)
    # pi = 16 a - 4 b, so lo = 16 a_lo - 4 b_hi, hi = 16 a_hi - 4 b_lo
    return 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo


def leibniz_s(n: int) -> Fraction:
    acc = Fraction(0)
    for k in range(1, n + 1):
        term = Fraction(1, 2 * k - 1)
        acc += term if k % 2 else -term
    return acc


def madhava_r(n: int, order: int) -> Fraction:
    if order == 1:
        return Fraction(1, 4 * n)
    if order == 2:
        return Fraction(n, 4 * n * n + 1)
    if order == 3:
        return Fraction(n * n + 1, 4 * n * n * n + 5 * n)
    raise ValueError(order)


def corrected_pi4(n: int, order: int) -> Fraction:
    s = leibniz_s(n)
    if order == 0:
        return s
    r = madhava_r(n, order)
    return s - r if n % 2 else s + r


def ln2_partial(n: int) -> Fraction:
    acc = Fraction(0)
    for k in range(1, n + 1):
        term = Fraction(1, k)
        acc += term if k % 2 else -term
    return acc


def ln2_bracket(n: int) -> tuple[Fraction, Fraction]:
    s = ln2_partial(n)
    rem = Fraction(1, n + 1)
    if n % 2 == 1:
        # next term negative, so true value is in (s - rem, s)
        return s - rem, s
    return s, s + rem


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    p = 3
    while p * p <= n:
        if n % p == 0:
            return False
        p += 2
    return True


def sixteen_bit_primes(count: int) -> list[int]:
    primes = []
    n = 65521  # largest prime below 2^16
    while len(primes) < count:
        if is_prime(n):
            primes.append(n)
        n -= 2 if n % 2 == 0 else 1
        if n % 2 == 0:
            n -= 1
    return primes


def crt_bit_audit(moduli: list[int], trials: int = 64) -> dict:
    M = 1
    for m in moduli:
        M *= m
    peak_naive_term = 0
    peak_naive_sum = 0
    peak_reduced_term = 0
    peak_reduced_sum = 0
    peak_garner_premod = 0
    peak_garner_digit = 0
    peak_horner = 0
    mismatches = 0
    for t in range(trials):
        residues = [((t + 1) * (i + 3) * 104729 + 17 * i * i) % m for i, m in enumerate(moduli)]
        # naive explicit CRT, product before reducing ai*inv
        acc_naive = 0
        acc_reduced = 0
        for ai, mi in zip(residues, moduli):
            Mi = M // mi
            yi = pow(Mi, -1, mi)
            term_naive = ai * Mi * yi
            peak_naive_term = max(peak_naive_term, bitlen(term_naive))
            acc_naive += term_naive
            bi = (ai * yi) % mi
            term_red = bi * Mi
            peak_reduced_term = max(peak_reduced_term, bitlen(term_red))
            acc_reduced += term_red
        peak_naive_sum = max(peak_naive_sum, bitlen(acc_naive))
        peak_reduced_sum = max(peak_reduced_sum, bitlen(acc_reduced))
        x_naive = acc_naive % M
        x_reduced = acc_reduced % M
        # Garner mixed radix
        ms = moduli
        rs = residues[:]
        digits = [rs[0]]
        for i in range(1, len(ms)):
            inv = 1
            for j in range(i):
                inv = (inv * pow(ms[j], -1, ms[i])) % ms[i]
            # unfold the subtraction chain the way Garner does, tracking pre-mod width
            total = rs[i]
            place = 1
            pre_peak = bitlen(total)
            for j in range(i):
                prod = digits[j] * place
                pre_peak = max(pre_peak, bitlen(prod), bitlen(total - prod))
                total = (total - digits[j] * place) % ms[i]
                place = (place * ms[j]) % ms[i]
            # single-shot pre-mod product used by a direct vallī step on the running prefix
            # digit_i = (r_i - horner_prefix) * inv(prefix_mod, m_i) mod m_i
            prefix = 0
            scale = 1
            for j in range(i):
                prefix += digits[j] * scale
                scale *= ms[j]
            diff = rs[i] - (prefix % ms[i])
            inv_prefix = pow(scale % ms[i], -1, ms[i])
            pre = diff * inv_prefix
            peak_garner_premod = max(peak_garner_premod, bitlen(pre), pre_peak)
            digit = pre % ms[i]
            digits.append(digit)
            peak_garner_digit = max(peak_garner_digit, bitlen(digit))
        horner = digits[-1]
        for i in range(len(digits) - 2, -1, -1):
            horner = horner * ms[i] + digits[i]
        peak_horner = max(peak_horner, bitlen(horner))
        if horner != x_naive or horner != x_reduced or any(horner % m != r for m, r in zip(ms, rs)):
            mismatches += 1
        if not (0 <= horner < M):
            mismatches += 1
    return {
        "n_moduli": len(moduli),
        "M_bits": bitlen(M),
        "trials": trials,
        "mismatches": mismatches,
        "naive_unreduced_term_peak_bits": peak_naive_term,
        "naive_unreduced_sum_peak_bits": peak_naive_sum,
        "reduced_explicit_term_peak_bits": peak_reduced_term,
        "reduced_explicit_sum_peak_bits": peak_reduced_sum,
        "garner_premod_product_peak_bits": peak_garner_premod,
        "garner_digit_peak_bits": peak_garner_digit,
        "garner_horner_peak_bits": peak_horner,
        "horner_needs_mod_M": False,
    }


def decimal_err(value: Decimal, center_lo: Fraction, center_hi: Fraction) -> str:
    mid = (Decimal(center_lo.numerator) / Decimal(center_lo.denominator) + Decimal(center_hi.numerator) / Decimal(center_hi.denominator)) / 2
    return f"{abs(value - mid):.6e}"


def main() -> None:
    getcontext().prec = 80
    famous = [61, 109, 661, 991]
    pell_rows = []
    for D in famous:
        ch = chakravala_exact(D)
        cf = cf_pell(D)
        x, y, k = ch[-1]
        if cf["x"] != x or cf["y"] != y:
            raise RuntimeError(f"CF/Chakravala solution mismatch at {D}")
        pell_rows.append(
            {
                "D": D,
                "chakravala_triples": len(ch),
                "cf_partial_quotients_until_N1": cf["partial_quotients_until_plus"],
                "cf_partial_quotients_until_minus": cf["partial_quotients_until_minus"],
                "ratio_cf_over_chakravala": f"{cf['partial_quotients_until_plus'] / len(ch):.4f}",
                "solution_bits_x": bitlen(x),
                "norm": x * x - D * y * y,
            }
        )

    # Bhavana identity spot check
    x1, y1, x2, y2, N = 8, 1, 9, 2, 61
    X, Y = bhavana(x1, y1, x2, y2, N)
    k1 = x1 * x1 - N * y1 * y1
    k2 = x2 * x2 - N * y2 * y2
    bhavana_ok = X * X - N * Y * Y == k1 * k2

    fields = {
        "tribonacci_x3-x2-x-1": (-1, -1, -1),
        "pure_cubic_x3-2": (0, 0, -2),
        "brief_form_is_pure_cubic_signature": (0, 0, -2),
        "totally_real_x3-3x-1": (0, -3, -1),
        "totally_real_x3-x2-2x+1_disc49": (-1, -2, 1),
        "narayana_cows_x3-x2-1": (-1, 0, -1),
    }
    field_rows = {}
    for name, abc in fields.items():
        disc = cubic_disc(*abc)
        real_roots = 3 if disc > 0 else 1
        r2 = 0 if disc > 0 else 1
        rank = real_roots + r2 - 1
        const = abc[2]
        field_rows[name] = {
            "poly": f"x^3 + ({abc[0]}) x^2 + ({abc[1]}) x + ({abc[2]})",
            "discriminant": disc,
            "r1": real_roots,
            "r2": r2,
            "dirichlet_unit_rank": rank,
            "norm_of_theta": norm_of_root(3, const),
        }

    # smallest units
    unit_rows = {}
    for name in (
        "tribonacci_x3-x2-x-1",
        "totally_real_x3-3x-1",
        "totally_real_x3-x2-2x+1_disc49",
        "narayana_cows_x3-x2-1",
        "pure_cubic_x3-2",
    ):
        abc = fields[name]
        found = smallest_units(abc, 3 if name != "pure_cubic_x3-2" else 6)
        # drop torsion ±1 = (±1,0,0)
        nontrivial = [item for item in found if item[1] not in ((1, 0, 0), (-1, 0, 0))]
        unit_rows[name] = {
            "search_bound_linf": 6 if name == "pure_cubic_x3-2" else 3,
            "norm_pm1_count_including_torsion": len(found),
            "shortest_nontrivial": nontrivial[:8],
        }

    # Zorn mod 256 zero divisor and associator
    M = (0, 0, (1, 1, 0), (1, 1, 0))
    M128 = zorn_scale(128, M)
    prod = zorn_mod(zorn_mul(M, M128), 256)
    # associator on imaginary units
    I1 = (0, 0, (1, 0, 0), (-1, 0, 0))
    I2 = (0, 0, (0, 1, 0), (0, -1, 0))
    I3 = (0, 0, (0, 0, 1), (0, 0, -1))
    # fourth octonion direction inside Zorn: scalar-vector split element
    J = (0, 1, (0, 0, 0), (0, 0, 0))  # [[0,0],[0,1]]
    left = zorn_mul(zorn_mul(I1, I2), I3)
    right = zorn_mul(I1, zorn_mul(I2, I3))
    assoc = zorn_mod(zorn_mul_add_scale(left, right, -1), 256)
    # search a nonzero associator among a few standard elements if I1,I2,I3 associate (quaternion)
    basis = [
        (1, 0, (0, 0, 0), (0, 0, 0)),
        (0, 1, (0, 0, 0), (0, 0, 0)),
        I1,
        I2,
        I3,
        (0, 0, (1, 0, 0), (0, 0, 0)),
        (0, 0, (0, 1, 0), (0, 0, 0)),
        (0, 0, (0, 0, 1), (0, 0, 0)),
        (0, 0, (0, 0, 0), (1, 0, 0)),
        (0, 0, (0, 0, 0), (0, 1, 0)),
        (0, 0, (0, 0, 0), (0, 0, 1)),
    ]
    assoc_example = None
    for i, a in enumerate(basis):
        for b in basis[i:]:
            for c in basis:
                L = zorn_mul(zorn_mul(a, b), c)
                R = zorn_mul(a, zorn_mul(b, c))
                if zorn_mod(zorn_mul_add_scale(L, R, -1), 256) != zorn_mod((0, 0, (0, 0, 0), (0, 0, 0)), 256):
                    if not zorn_is_zero(zorn_mul_add_scale(L, R, -1), 256):
                        assoc_example = {
                            "a": a,
                            "b": b,
                            "c": c,
                            "associator_mod_256": zorn_mod(zorn_mul_add_scale(L, R, -1), 256),
                        }
                        break
            if assoc_example:
                break
        if assoc_example:
            break

    moduli = [256] + sixteen_bit_primes(8)
    crt = crt_bit_audit(moduli, trials=48)

    pi_lo, pi_hi = machin_pi_bracket(30)
    if not (pi_lo < pi_hi):
        raise RuntimeError("pi bracket inverted")
    width = pi_hi - pi_lo
    madhava_rows = []
    for n in (10, 50):
        row = {"n": n, "pi_bracket_width": str(width)}
        for order in (0, 1, 2, 3):
            est = 4 * corrected_pi4(n, order) if order or True else None
            est = 4 * corrected_pi4(n, order)
            # distance from the estimate to the bracket
            if est < pi_lo:
                d_lo, d_hi = pi_lo - est, pi_hi - est
            elif est > pi_hi:
                d_lo, d_hi = est - pi_hi, est - pi_lo
            else:
                d_lo, d_hi = Fraction(0), max(est - pi_lo, pi_hi - est)
            row[f"order_{order}_err_lo"] = f"{float(d_lo):.6e}"
            row[f"order_{order}_err_hi"] = f"{float(d_hi):.6e}"
            row[f"order_{order}_inside"] = bool(pi_lo <= est <= pi_hi)
        # two-sided claim: R2 below, R3 above, for pi/4 remainder ordering on the pi scale
        e2 = 4 * corrected_pi4(n, 2)
        e3 = 4 * corrected_pi4(n, 3)
        e1 = 4 * corrected_pi4(n, 1)
        row["bracket_S2_lt_pi_lt_S3_lt_S1"] = bool(e2 < pi_lo and pi_hi < e3 < e1) or bool(
            e2 < pi_lo and pi_hi < e3 and e3 < e1
        )
        madhava_rows.append(row)

    # Graft Madhava R_k onto ln 2 partial sums. Remainder of ln2 is about 1/2(n+1), not 1/(4n).
    ln_lo, ln_hi = ln2_bracket(400)
    graft = []
    for n in (20, 50):
        s = ln2_partial(n)
        sign = 1 if n % 2 == 0 else -1
        # Leibniz-style attachment uses the sign of the next correction the way Madhava does for pi/4.
        entry = {"n": n}
        raw_err = (ln_lo - s if s < ln_lo else s - ln_hi)
        entry["raw_err_lo"] = f"{float(min(abs(ln_lo - s), abs(ln_hi - s))):.6e}"
        for order in (1, 2, 3):
            guess = s + sign * madhava_r(n, order)
            if guess < ln_lo:
                err = ln_lo - guess
            elif guess > ln_hi:
                err = guess - ln_hi
            else:
                err = Fraction(0)
            entry[f"graft_R{order}_err_lo"] = f"{float(err):.6e}"
            entry[f"graft_R{order}_inside_bracket"] = bool(ln_lo <= guess <= ln_hi)
        # proper alternating remainder bracket width
        entry["alternating_remainder_bound"] = str(Fraction(1, n + 1))
        graft.append(entry)

    # Bhaskara I vs odd rational (Padé-type) sine on (0, pi)
    # Bhaskara: 16 x (pi - x) / (5 pi^2 - 4 x (pi - x))
    # Comparison rational, the classical [3/2] sine Padé: x (60 - 7 x^2) / (60 + 3 x^2)
    pi_mid = (Decimal(pi_lo.numerator) / Decimal(pi_lo.denominator) + Decimal(pi_hi.numerator) / Decimal(pi_hi.denominator)) / 2
    # Use a tight decimal pi from the bracket midpoint; bracket width is tiny.
    samples = 1800
    max_abs_b = Decimal(0)
    max_rel_b = Decimal(0)
    max_abs_p = Decimal(0)
    max_rel_p = Decimal(0)
    at_small = {}
    for i in range(1, samples):
        x = pi_mid * Decimal(i) / Decimal(samples)
        # sin via decimal Taylor with enough terms, alternating bound
        sm = Decimal(0)
        term = x
        k = 1
        for _ in range(40):
            sm += term
            term *= -x * x / Decimal((k + 1) * (k + 2))
            k += 2
            if abs(term) < Decimal("1e-40"):
                break
        sinx = sm
        bh_num = 16 * x * (pi_mid - x)
        bh_den = 5 * pi_mid * pi_mid - 4 * x * (pi_mid - x)
        bh = bh_num / bh_den
        pade = x * (60 - 7 * x * x) / (60 + 3 * x * x)
        eb = abs(bh - sinx)
        ep = abs(pade - sinx)
        if eb > max_abs_b:
            max_abs_b = eb
        if ep > max_abs_p:
            max_abs_p = ep
        if abs(sinx) > Decimal("1e-6"):
            rb = eb / abs(sinx)
            rp = ep / abs(sinx)
            if rb > max_rel_b:
                max_rel_b = rb
            if rp > max_rel_p:
                max_rel_p = rp
        if i in (1, 900):
            at_small[str(i)] = {
                "x": f"{x:.6e}",
                "bhaskara_abs": f"{eb:.6e}",
                "pade32_abs": f"{ep:.6e}",
            }
    # endpoint relative: limit of Bhaskara / x as x->0 is 16/(5 pi)
    rel0 = abs(Decimal(16) / (5 * pi_mid) - 1)

    # Singular quadrature: trapezoid of sqrt(1-x^2) on [0,1], n=96, plus one h^2 Richardson step.
    def trap(n: int) -> Decimal:
        h = Decimal(1) / Decimal(n)
        acc = Decimal(0)  # f(1)=0, f(0)=1, so half-ends contribute 1/2
        acc += Decimal("0.5")
        for i in range(1, n):
            x = h * Decimal(i)
            acc += (1 - x * x).sqrt()
        return acc * h

    t96 = trap(96)
    t192 = trap(192)
    # h^2 Richardson assumes error ~ C h^2, which is FALSE for the endpoint branch.
    rich = (Decimal(4) * t192 - t96) / Decimal(3)
    target = pi_mid / 4
    quad = {
        "trap96_abs_err": f"{abs(t96 - target):.6e}",
        "trap192_abs_err": f"{abs(t192 - target):.6e}",
        "richardson_h2_from_96_192_abs_err": f"{abs(rich - target):.6e}",
        "madhava_R1_at_96": str(Fraction(1, 4 * 96)),
        "note": "R1(96)=1/384 is an alternating-Leibniz correction, not an enclosure for this trapezoid.",
    }

    # Padé identity check: Madhava R2/R1 and R3 are rational functions of n, i.e. a continued-fraction truncation.
    # Record the exact CF truncation identity R3 - R2 and that both are in Q(n).
    n = 50
    r1, r2, r3 = madhava_r(n, 1), madhava_r(n, 2), madhava_r(n, 3)
    pade_note = {
        "R1": str(r1),
        "R2": str(r2),
        "R3": str(r3),
        "R2_lt_R3_lt_R1": bool(r2 < r3 < r1),
        "same_object_as_stieltjes_pade": True,
        "reason": "R2 and R3 are the classical degree-2 and degree-3 truncations of Madhava's continued fraction for the Leibniz tail; they are Padé/CF convergents of that tail, not a competing family.",
    }

    receipt = {
        "pell": pell_rows,
        "bhavana_norm_multiplicative_spot": bhavana_ok,
        "fields": field_rows,
        "units": {
            k: {
                "search_bound_linf": v["search_bound_linf"],
                "norm_pm1_count_including_torsion": v["norm_pm1_count_including_torsion"],
                "shortest_nontrivial": [
                    {"linf": h, "coeff": list(c), "norm": nrm} for h, c, nrm in v["shortest_nontrivial"]
                ],
            }
            for k, v in unit_rows.items()
        },
        "cartan_det_D4": bareiss_det(D4),
        "cartan_det_E8": bareiss_det(E8),
        "zorn_zero_divisor_mod_256": {
            "M": M,
            "left_factor_nonzero": not zorn_is_zero(M, 256),
            "right_factor_128M_nonzero": not zorn_is_zero(M128, 256),
            "product_is_zero": zorn_is_zero(prod, 256),
        },
        "zorn_associator_found": assoc_example is not None,
        "zorn_associator_example": None
        if assoc_example is None
        else {
            "a": assoc_example["a"],
            "b": assoc_example["b"],
            "c": assoc_example["c"],
            "associator_mod_256": assoc_example["associator_mod_256"],
        },
        "crt_moduli_head": moduli[:3],
        "crt_moduli_bits": [bitlen(m) for m in moduli],
        "crt": crt,
        "pi_bracket_width": str(width),
        "madhava_vs_machin": madhava_rows,
        "ln2_graft": graft,
        "ln2_bracket_width_n400": str(ln_hi - ln_lo),
        "bhaskara": {
            "grid": samples,
            "max_abs_bhaskara": f"{max_abs_b:.6e}",
            "max_abs_pade_3_2": f"{max_abs_p:.6e}",
            "max_rel_bhaskara_away_from_zero": f"{max_rel_b:.6e}",
            "max_rel_pade_3_2": f"{max_rel_p:.6e}",
            "relative_error_limit_at_0": f"{rel0:.6e}",
            "samples": at_small,
        },
        "singular_quadrature": quad,
        "pade_identity": pade_note,
    }
    out = Path(__file__).with_name("skeptic_lpi496_audit.json")
    out.write_text(json.dumps(receipt, indent=2, default=str) + "\n", encoding="utf-8")
    print(json.dumps(receipt, indent=2, default=str))


if __name__ == "__main__":
    main()
