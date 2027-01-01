#!/usr/bin/env python3
"""Exact int/Fraction discovery & falsification probe for #74 Quadrivium & #68 Riyaziyat."""
from __future__ import annotations
from fractions import Fraction
import math


def factorize(n: int) -> dict[int, int]:
    out: dict[int, int] = {}
    d = 2
    x = abs(n)
    while d * d <= x:
        while x % d == 0:
            out[d] = out.get(d, 0) + 1
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        out[x] = out.get(x, 0) + 1
    return out


def is_smooth(n: int, primes: set[int]) -> bool:
    if n == 0:
        return False
    x = abs(n)
    for p in primes:
        while x % p == 0:
            x //= p
    return x == 1


def probe_circle_and_mersenne() -> dict[str, object]:
    triples_3smooth = []
    triples_5smooth = []
    plimpton_total = 0
    plimpton_step1 = []

    for p in range(2, 200):
        for q in range(1, p):
            if math.gcd(p, q) != 1 or (p - q) % 2 == 0:
                continue
            a, b, c = p * p - q * q, 2 * p * q, p * p + q * q
            if is_smooth(c, {2, 3}):
                triples_3smooth.append((p, q, a, b, c))
            if is_smooth(c, {2, 3, 5}):
                triples_5smooth.append((p, q, a, b, c))
            if is_smooth(p, {2, 3, 5}) and is_smooth(q, {2, 3, 5}):
                plimpton_total += 1
                g = math.gcd(2 * p * q, p * p - q * q)
                nd, dd = (2 * p * q) // g, (p * p - q * q) // g
                if is_smooth(nd, {2, 3, 5}) and is_smooth(dd, {2, 3, 5}):
                    plimpton_step1.append((p, q, nd, dd))

    re, im = Fraction(3, 5), Fraction(4, 5)
    cr, ci = Fraction(1, 1), Fraction(0, 1)
    pow_set = set()
    for _ in range(1, 10):
        cr, ci = cr * re - ci * im, cr * im + ci * re
        den = cr.denominator
        pow_set.add((min(abs(cr.numerator), abs(ci.numerator)), max(abs(cr.numerator), abs(ci.numerator)), den))
    all_cyclic = all((min(a, b), max(a, b), c) in pow_set for (_, _, a, b, c) in triples_5smooth)

    step2_all_div7 = True
    step2_rows = []
    for p, q, nd, dd in plimpton_step1:
        p1, q1 = max(nd, dd), min(nd, dd)
        g2 = math.gcd(2 * p1 * q1, p1 * p1 - q1 * q1)
        a2, b2 = (2 * p1 * q1) // g2, (p1 * p1 - q1 * q1) // g2
        step2_rows.append((p, q, p1, q1, a2, b2, b2 % 7 == 0))
        if b2 % 7 != 0:
            step2_all_div7 = False

    mersenne_results = {}
    for r, ell in ((2, 3), (3, 7), (5, 31)):
        total = 0
        all_hit = True
        max_step = 0
        for p in range(1, ell):
            for q in range(1, ell):
                x, y = p % ell, q % ell
                hit = None
                for k in range(1, r):
                    x, y = (x * x - y * y) % ell, (2 * x * y) % ell
                    if x == 0 and y != 0:
                        hit = k
                        break
                total += 1
                if hit is None:
                    all_hit = False
                elif hit > max_step:
                    max_step = hit
        mersenne_results[ell] = {"r": r, "pairs": total, "all_hit_no_cancel": all_hit, "max_step": max_step}

    return {
        "base2_12_rank0_count": len(triples_3smooth),
        "base10_60_rank1_count": len(triples_5smooth),
        "all_5smooth_hyp_on_cyclic_gen": all_cyclic,
        "plimpton_pairs_lt200": plimpton_total,
        "plimpton_step1_survivors": len(plimpton_step1),
        "plimpton_step2_all_div7": step2_all_div7,
        "plimpton_step2_rows": step2_rows,
        "mersenne_exhaustive": mersenne_results,
    }


def probe_khayyam_pencil() -> dict[str, object]:
    def det2M(a: int, b: int, c: int, lam: int) -> int:
        m00, m01, m02 = -2 * lam, a, c
        m10, m11, m12 = a, 2, b + lam
        m20, m21, m22 = c, b + lam, 0
        return (
            m00 * (m11 * m22 - m12 * m21)
            - m01 * (m10 * m22 - m12 * m20)
            + m02 * (m10 * m21 - m11 * m20)
        )

    def cubic_disc(A: int, B: int, C: int) -> int:
        return A * A * B * B - 4 * B * B * B - 4 * A * A * A * C - 27 * C * C + 18 * A * B * C

    mismatches = 0
    tested = 0
    for a in range(-3, 4):
        for b in range(-3, 4):
            for c in (-3, -2, -1, 1, 2, 3):
                tested += 1
                for lam in (-2, 0, 1, 3):
                    rhs = 2 * (lam**3 + 2 * b * lam**2 + (b * b + a * c) * lam + (a * b * c - c * c))
                    if det2M(a, b, c, lam) != rhs:
                        mismatches += 1
                df = cubic_disc(a, b, c)
                dr = cubic_disc(2 * b, b * b + a * c, a * b * c - c * c)
                if dr != c * c * df:
                    mismatches += 1

    # Khayyam missed 3-positive-root quadrinomial: x^3 + 11x = 6x^2 + 6
    a, b, c = -6, 11, -6
    roots = [r for r in range(1, 10) if r**3 + a * r**2 + b * r + c == 0]
    res_roots = sorted([r1 * r2 - b for i, r1 in enumerate(roots) for r2 in roots[i + 1 :]])
    res_vals = [lam**3 + 2 * b * lam**2 + (b * b + a * c) * lam + (a * b * c - c * c) for lam in res_roots]
    return {
        "cubics_tested": tested,
        "mismatches": mismatches,
        "quadrinomial_pos_roots": roots,
        "quadrinomial_disc": cubic_disc(a, b, c),
        "quadrinomial_resolvent_roots": res_roots,
        "quadrinomial_resolvent_eval": res_vals,
    }


def probe_thabit_haytham_duality() -> dict[str, object]:
    duality_ok = True
    m2_exact = True
    m3_exact = True
    m4_exact = True
    rich_m2_ok = True
    rich_m3_ok = True

    for m in range(1, 7):
        for n in range(1, 25):
            L_th = sum(Fraction(k**m - (k - 1) ** m, n**m) * Fraction(k - 1, n) for k in range(1, n + 1))
            U_th = sum(Fraction(k**m - (k - 1) ** m, n**m) * Fraction(k, n) for k in range(1, n + 1))
            L_ha = Fraction(sum(k**m for k in range(0, n)), n ** (m + 1))
            U_ha = Fraction(sum(k**m for k in range(1, n + 1)), n ** (m + 1))
            if L_th + U_ha != 1 or U_th + L_ha != 1 or U_th - L_th != Fraction(1, n):
                duality_ok = False
            M = (L_th + U_th) / 2
            if m == 2 and M != Fraction(2, 3) - Fraction(1, 6 * n * n):
                m2_exact = False
            if m == 3 and M != Fraction(3, 4) - Fraction(1, 4 * n * n):
                m3_exact = False
            if m == 4 and M != Fraction(4, 5) - Fraction(1, 3 * n * n) + Fraction(1, 30 * n**4):
                m4_exact = False

    def mid_th(m_val: int, n_val: int) -> Fraction:
        L = sum(Fraction(k**m_val - (k - 1) ** m_val, n_val**m_val) * Fraction(k - 1, n_val) for k in range(1, n_val + 1))
        U = sum(Fraction(k**m_val - (k - 1) ** m_val, n_val**m_val) * Fraction(k, n_val) for k in range(1, n_val + 1))
        return (L + U) / 2

    for n in range(1, 15):
        if (4 * mid_th(2, 2 * n) - mid_th(2, n)) / 3 != Fraction(2, 3):
            rich_m2_ok = False
        if (4 * mid_th(3, 2 * n) - mid_th(3, n)) / 3 != Fraction(3, 4):
            rich_m3_ok = False

    return {
        "young_legendre_duality_m1_to_6_n1_to_24": duality_ok,
        "m2_exact_2_3_minus_1_6n2": m2_exact,
        "m3_exact_3_4_minus_1_4n2": m3_exact,
        "m4_exact_bernoulli_B4": m4_exact,
        "richardson_1step_exact_m2": rich_m2_ok,
        "richardson_1step_exact_m3": rich_m3_ok,
    }


def probe_archimedes_diophantus() -> dict[str, object]:
    W, B, Y, D = 10366482, 7460514, 4149387, 7358060
    w, b, d, y = 7206360, 4893246, 3515820, 5439213
    lin_ok = all([
        W == Fraction(5, 6) * B + Y,
        B == Fraction(9, 20) * D + Y,
        D == Fraction(13, 42) * W + Y,
        w == Fraction(7, 12) * (B + b),
        b == Fraction(9, 20) * (D + d),
        d == Fraction(11, 30) * (Y + y),
        y == Fraction(13, 42) * (W + w),
        math.gcd(W, B, Y, D, w, b, d, y) == 1,
    ])
    WB, YD = W + B, Y + D
    prod_val = 8 * (3 * 11 * 29 * 4657) * YD
    f_prod = factorize(prod_val)
    D_pell, sq_part = 1, 1
    for p, e in f_prod.items():
        sq_part *= p ** (e // 2)
        if e % 2 == 1:
            D_pell *= p

    x0, y0 = Fraction(-1, 1), Fraction(1, 1)
    m = Fraction(3 * x0 * x0, 2 * y0)
    x1 = m * m - 2 * x0
    y1 = m * (x0 - x1) - y0

    return {
        "cattle_linear_system_ok": lin_ok,
        "WB_factors": factorize(WB),
        "YD_factors": factorize(YD),
        "shared_prime_4657": (WB % 4657 == 0 and YD % 4657 == 0),
        "pell_D": D_pell,
        "pell_divisibility_u": sq_part,
        "diophantus_mordell_double": [str(x1), str(y1)],
        "diophantus_on_curve": (y1 * y1 == x1**3 + 2),
        "pythagorean_comma": str(Fraction(3, 2) ** 12 / 2**7),
        "syntonic_comma": str(Fraction(3**4, 2**4 * 5)),
        "schisma": str(Fraction(3**8 * 5, 2**15)),
    }


def main() -> None:
    import json
    payload = {
        "probe1_circle_mersenne": probe_circle_and_mersenne(),
        "probe2_khayyam_pencil": probe_khayyam_pencil(),
        "probe3_thabit_haytham": probe_thabit_haytham_duality(),
        "probe4_archimedes_diophantus": probe_archimedes_diophantus(),
    }
    print(json.dumps(payload, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
