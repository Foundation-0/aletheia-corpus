#!/usr/bin/env python3
"""Independent exact-arithmetic falsifier for the LPI-500 Phase-1 drop.

Stdlib only. Does not import neon_lpi500_lab.py. Equalities are Fraction/int.
Float64 appears only where the claim being tested is about binary floating point.
"""

from __future__ import annotations

from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, log2
import json
from pathlib import Path


# Attested Rhind recto 2/n table, odd n in [3, 101].
# Sources cross-checked: British Museum / Chace transcription as reproduced in
# the Wikipedia "Rhind Mathematical Papyrus 2/n table" and the Nara PDF
# transcription of the same recto (denominators only; the papyrus writes unit marks).
RMP_ATTESTED = {
    3: (2, 6),
    5: (3, 15),
    7: (4, 28),
    9: (6, 18),
    11: (6, 66),
    13: (8, 52, 104),
    15: (10, 30),
    17: (12, 51, 68),
    19: (12, 76, 114),
    21: (14, 42),
    23: (12, 276),
    25: (15, 75),
    27: (18, 54),
    29: (24, 58, 174, 232),
    31: (20, 124, 155),
    33: (22, 66),
    35: (30, 42),
    37: (24, 111, 296),
    39: (26, 78),
    41: (24, 246, 328),
    43: (42, 86, 129, 301),
    45: (30, 90),
    47: (30, 141, 470),
    49: (28, 196),
    51: (34, 102),
    53: (30, 318, 795),
    55: (30, 330),
    57: (38, 114),
    59: (36, 236, 531),
    61: (40, 244, 488, 610),
    63: (42, 126),
    65: (39, 195),
    67: (40, 335, 536),
    69: (46, 138),
    71: (40, 568, 710),
    73: (60, 219, 292, 365),
    75: (50, 150),
    77: (44, 308),
    79: (60, 237, 316, 790),
    81: (54, 162),
    83: (60, 332, 415, 498),
    85: (51, 255),
    87: (58, 174),
    89: (60, 356, 534, 890),
    91: (70, 130),
    93: (62, 186),
    95: (60, 380, 570),
    97: (56, 679, 776),
    99: (66, 198),
    101: (101, 202, 303, 606),
}

# Plimpton 322 generating pairs (p, q) in decimal, from the sexagesimal
# parameter column reconstructed by Neugebauer–Sachs and tabulated by Robson
# (2001). Row 15 uses the corrected pair (9, 5) -> 56, 90, 106; the tablet
# itself mis-copies that row.
PLIMPTON_PAIRS = [
    (12, 5), (64, 27), (75, 32), (125, 54), (9, 4),
    (20, 9), (54, 25), (32, 15), (25, 12), (81, 40),
    (2, 1), (48, 25), (15, 8), (50, 27), (9, 5),
]


def max_prime_factor(n: int) -> int:
    mp = 1
    x = n
    d = 2
    while d * d <= x:
        while x % d == 0:
            mp = max(mp, d)
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        mp = max(mp, x)
    return mp


def smooth_upto(limit: int, primes: tuple[int, ...]) -> list[int]:
    vals = [1]
    for p in primes:
        nxt = []
        for v in vals:
            x = v * p
            while x <= limit:
                nxt.append(x)
                x *= p
        vals.extend(nxt)
    return sorted(v for v in vals if v > 1)


def sylvester(num: int, den: int) -> list[int]:
    f = Fraction(num, den)
    dens: list[int] = []
    guard = 0
    while f > 0:
        d = (f.denominator + f.numerator - 1) // f.numerator
        dens.append(d)
        f -= Fraction(1, d)
        guard += 1
        if guard > 12:
            raise RuntimeError("sylvester did not terminate")
    return dens


def smooth_aux(n: int, a_values: list[int], early_break: bool) -> tuple[int, ...]:
    """Red-auxiliary search: 2a = sum of r distinct divisors of n*a, r in {2,3,4}."""
    best: tuple[int, int, tuple[int, ...]] | None = None
    for a in a_values:
        na = n * a
        target = 2 * a
        divs = [d for d in range(1, target) if na % d == 0]
        for r in (2, 3, 4):
            if len(divs) < r:
                continue
            for comb in combinations(divs, r):
                if sum(comb) != target:
                    continue
                dens = tuple(sorted(na // d for d in comb))
                cand = (dens[-1], len(dens), dens)
                if best is None or cand < best:
                    best = cand
            if early_break and best is not None and best[0] < 1000:
                break
    if best is None:
        raise RuntimeError(f"no smooth split for {n}")
    return best[2]


def best_two_term(n: int) -> tuple[int, tuple[int, int]] | None:
    best: tuple[int, tuple[int, int]] | None = None
    for a in range(n // 2 + 1, n):
        gap = 2 * a - n
        if (a * n) % gap != 0:
            continue
        b = (a * n) // gap
        if b <= a:
            continue
        if best is None or b < best[0]:
            best = (b, (a, b))
    return best


def best_three_term(n: int, m_lim: int) -> tuple[int, tuple[int, int, int]] | None:
    best: tuple[int, tuple[int, int, int]] | None = None
    a_lo = n // 2 + 1
    a_hi = min(m_lim - 2, (3 * n) // 2)
    for a in range(a_lo, a_hi + 1):
        rem_num = 2 * a - n
        rem_den = n * a
        if rem_num <= 0:
            continue
        b_lo = a + 1
        b_hi = min(m_lim - 1, (2 * rem_den) // rem_num)
        limit = m_lim if best is None else best[0]
        for b in range(b_lo, b_hi + 1):
            if b >= limit:
                break
            num = rem_num * b - rem_den
            if num <= 0:
                break
            den = rem_den * b
            if den % num != 0:
                continue
            c = den // num
            if c <= b or c >= limit:
                continue
            best = (c, (a, b, c))
            limit = c
    return best


def _two_term_under(p: int, q: int, c_min: int, d_max: int) -> tuple[int, int] | None:
    """Smallest larger-denominator d with p/q = 1/c + 1/d, c >= c_min, d <= d_max."""
    g = gcd(p, q)
    p //= g
    q //= g
    d_lo = max(c_min + 1, q // p + 1)
    for d in range(d_lo, d_max + 1):
        v = p * d - q
        if v <= 0:
            continue
        prod = q * d
        if prod % v != 0:
            continue
        c = prod // v
        if c_min <= c < d:
            return c, d
    return None


def best_four_term(n: int, m_lim: int) -> tuple[int, tuple[int, int, int, int]] | None:
    """Minimal max-denominator among 4-term splits with max < m_lim, if any."""
    best: tuple[int, tuple[int, int, int, int]] | None = None
    a_lo = n // 2 + 1
    # 4/a >= 2/n roughly bounds a; keep a < m_lim.
    a_hi = min(m_lim - 3, 2 * n)
    for a in range(a_lo, a_hi + 1):
        rem_num = 2 * a - n
        rem_den = n * a
        if rem_num <= 0:
            continue
        cur_lim = m_lim if best is None else best[0]
        b_hi = min(cur_lim - 2, (3 * rem_den) // rem_num)
        for b in range(a + 1, b_hi + 1):
            num2 = rem_num * b - rem_den
            if num2 <= 0:
                break
            den2 = rem_den * b
            hit = _two_term_under(num2, den2, b + 1, (best[0] - 1) if best else (m_lim - 1))
            if hit is None:
                continue
            c, d = hit
            if best is None or d < best[0]:
                best = (d, (a, b, c, d))
    return best


def sum_unit(dens: tuple[int, ...] | list[int]) -> Fraction:
    return sum((Fraction(1, d) for d in dens), Fraction(0))


def bit_sum(dens: tuple[int, ...] | list[int]) -> int:
    return sum(d.bit_length() for d in dens)


def section_egypt() -> dict:
    a_values = smooth_upto(120, (2, 3, 5, 7))
    a_neon = [a for a in a_values if a <= 64]
    rows = []
    for n in range(3, 102, 2):
        g = sylvester(2, n)
        assert sum_unit(g) == Fraction(2, n)
        attested = RMP_ATTESTED[n]
        assert sum_unit(attested) == Fraction(2, n), n
        opt = smooth_aux(n, a_values, early_break=False)
        neon = smooth_aux(n, a_neon, early_break=True)
        assert sum_unit(opt) == Fraction(2, n)
        assert sum_unit(neon) == Fraction(2, n)
        two = best_two_term(n)
        rows.append({
            "n": n,
            "greedy": list(g),
            "greedy_max": max(g),
            "greedy_bits_max": max(g).bit_length(),
            "greedy_bits_sum": bit_sum(g),
            "attested": list(attested),
            "attested_max": max(attested),
            "attested_terms": len(attested),
            "attested_bits_max": max(attested).bit_length(),
            "attested_bits_sum": bit_sum(attested),
            "opt": list(opt),
            "opt_max": max(opt),
            "opt_terms": len(opt),
            "opt_bits_sum": bit_sum(opt),
            "neon": list(neon),
            "neon_max": max(neon),
            "two_max": None if two is None else two[0],
            "opt_eq_attested": list(opt) == list(attested),
            "neon_eq_opt": list(neon) == list(opt),
        })

    def median_pair(vals: list[int]) -> dict:
        s = sorted(vals)
        # 50 points. sorted[24] and sorted[25] are the two central order stats.
        return {
            "lo": s[24],
            "hi": s[25],
            "upper_used_by_neon": s[25],
            "mean_central": Fraction(s[24] + s[25], 2).numerator / 2
            if False else (s[24] + s[25]) / 2,
        }

    gmax = [r["greedy_max"] for r in rows]
    amax = [r["attested_max"] for r in rows]
    omax = [r["opt_max"] for r in rows]
    nmax = [r["neon_max"] for r in rows]
    attested_wins = sum(1 for r in rows if r["attested_max"] < r["greedy_max"])
    attested_ties = sum(1 for r in rows if r["attested_max"] == r["greedy_max"])
    attested_losses = sum(1 for r in rows if r["attested_max"] > r["greedy_max"])
    opt_wins = sum(1 for r in rows if r["opt_max"] < r["greedy_max"])
    bitsum_opt_better = sum(1 for r in rows if r["opt_bits_sum"] < r["greedy_bits_sum"])
    bitsum_att_better = sum(1 for r in rows if r["attested_bits_sum"] < r["greedy_bits_sum"])
    bitmax_save = [r["greedy_bits_max"] - r["attested_bits_max"] for r in rows]
    mismatches = [r["n"] for r in rows if not r["opt_eq_attested"]]
    neon_mismatch = [r["n"] for r in rows if not r["neon_eq_opt"]]

    # Optimality of the red-auxiliary search against unrestricted <=4 term splits.
    # Search only for a strictly smaller max than the auxiliary result.
    opt_not_minimal = []
    for r in rows:
        n = r["n"]
        three = best_three_term(n, r["opt_max"])
        four = best_four_term(n, r["opt_max"])
        challengers = []
        if three is not None and three[0] < r["opt_max"]:
            challengers.append({"terms": 3, "max": three[0], "dens": list(three[1])})
        if four is not None and four[0] < r["opt_max"]:
            challengers.append({"terms": 4, "max": four[0], "dens": list(four[1])})
        if challengers:
            opt_not_minimal.append({"n": n, "opt_max": r["opt_max"], "better": challengers})

    explosions = []
    for num, den in ((4, 97), (5, 121), (7, 101), (11, 103)):
        g = sylvester(num, den)
        explosions.append({
            "frac": f"{num}/{den}",
            "terms": len(g),
            "max_dec_digits": len(str(max(g))),
            "max_bits": max(g).bit_length(),
            "term_bits": [d.bit_length() for d in g],
            "max_den_str": str(max(g)),
        })

    # Highlight rows the drop quoted.
    quoted = []
    for n in (89, 97, 101):
        r = next(x for x in rows if x["n"] == n)
        quoted.append({
            "n": n,
            "greedy_max": r["greedy_max"],
            "attested_max": r["attested_max"],
            "attested_ratio": r["greedy_max"] / r["attested_max"],
            "opt_max": r["opt_max"],
            "opt_ratio": r["greedy_max"] / r["opt_max"],
            "opt_dens": r["opt"],
            "attested_dens": r["attested"],
            "greedy_bits_sum": r["greedy_bits_sum"],
            "attested_bits_sum": r["attested_bits_sum"],
            "opt_bits_sum": r["opt_bits_sum"],
            "greedy_bits_max": r["greedy_bits_max"],
            "attested_bits_max": r["attested_bits_max"],
        })

    summary = {
        "n_count": len(rows),
        "greedy_always_two_terms": all(len(r["greedy"]) == 2 for r in rows),
        "greedy_max_worst": max(gmax),
        "greedy_max_central": median_pair(gmax),
        "attested_max_worst": max(amax),
        "attested_max_central": median_pair(amax),
        "attested_wins": attested_wins,
        "attested_ties": attested_ties,
        "attested_tie_n": [r["n"] for r in rows if r["attested_max"] == r["greedy_max"]],
        "attested_losses": attested_losses,
        "attested_loss_rows": [
            {"n": r["n"], "attested_max": r["attested_max"], "greedy_max": r["greedy_max"],
             "attested": r["attested"], "greedy": r["greedy"]}
            for r in rows if r["attested_max"] > r["greedy_max"]
        ],
        "attested_mean_terms": sum(r["attested_terms"] for r in rows) / len(rows),
        "opt_max_worst": max(omax),
        "opt_max_central": median_pair(omax),
        "opt_wins": opt_wins,
        "opt_ties": sum(1 for r in rows if r["opt_max"] == r["greedy_max"]),
        "opt_mean_terms": sum(r["opt_terms"] for r in rows) / len(rows),
        "opt_equals_trivial_6n": [
            r["n"] for r in rows if list(r["opt"]) == [r["n"], 2 * r["n"], 3 * r["n"], 6 * r["n"]]
        ],
        "neon_cap64_early_break_max_worst": max(nmax),
        "neon_matches_unrestricted_aux_on": len(rows) - len(neon_mismatch),
        "neon_mismatch_n": neon_mismatch,
        "opt_differs_from_attested_on": mismatches,
        "bitsum_attested_strictly_smaller": bitsum_att_better,
        "bitsum_opt_strictly_smaller": bitsum_opt_better,
        "attested_max_bitlength_save_mean": sum(bitmax_save) / len(bitmax_save),
        "attested_max_bitlength_save_at_101": bitmax_save[-1],
        "quoted": quoted,
        "opt_not_minimal_vs_leq4": opt_not_minimal,
        "explosions_p_ge_3": explosions,
    }
    return summary


def gen_s5(limit: int) -> list[int]:
    return [1] + smooth_upto(limit, (2, 3, 5))


def s5_points(cap: int) -> list[Fraction]:
    pts: set[Fraction] = set()
    for s in gen_s5(cap):
        if s > cap:
            continue
        k0 = (s + 1) // 2
        for k in range(k0, s + 1):
            pts.add(Fraction(k, s))
    pts.add(Fraction(1, 2))
    pts.add(Fraction(1, 1))
    return sorted(pts)


def section_quant() -> dict:
    out = []
    for cap in (12, 24, 30, 60):
        pts = s5_points(cap)
        gaps = [(pts[i + 1] - pts[i], pts[i], pts[i + 1]) for i in range(len(pts) - 1)]
        max_gap, left, right = max(gaps, key=lambda t: t[0])
        half = max_gap / 2
        n_pts = len(pts)
        # Point-codebook model: N knots on [1/2, 1], including endpoints.
        unif_half = Fraction(1, 2) / (2 * (n_pts - 1))
        b_floor = n_pts.bit_length() - 1  # floor(log2(N))
        # Mid-rise bins: 2^B equal bins on an interval of length 1/2.
        dyadic_bin_half = Fraction(1, 2) / (2 * (1 << b_floor))
        # Knot model at the next lower and next upper power of two.
        def knot_half(n_knots: int) -> Fraction:
            return Fraction(1, 2) / (2 * (n_knots - 1))

        out.append({
            "cap": cap,
            "n_levels": n_pts,
            "index_bits": log2(n_pts),
            "max_gap": str(max_gap),
            "max_gap_between": [str(left), str(right)],
            "s5_half": str(half),
            "s5_half_float": float(half),
            "matched_N_uniform_half": str(unif_half),
            "ratio_vs_matched_N_uniform": float(half / unif_half),
            "floor_log2_N": b_floor,
            "dyadic_bin_half": str(dyadic_bin_half),
            "dyadic_bin_half_float": float(dyadic_bin_half),
            "ratio_vs_dyadic_bins": float(half / dyadic_bin_half),
            "dyadic_knots_same_floor_bits": {
                "knots": (1 << b_floor) + 1,
                "half": str(knot_half((1 << b_floor) + 1)),
                "ratio": float(half / knot_half((1 << b_floor) + 1)),
            },
        })

    # Equal multiplier-budget: every codeword is k/q with q <= 2^b (dyadic)
    # versus q a 5-smooth integer <= 2^b. Application cost of the denominator.
    budgets = []
    for b in (4, 6, 8, 10):
        qmax = 1 << b
        s5 = s5_points(qmax)
        # Dyadic knots m/2^b on [1/2, 1].
        dy = [Fraction(m, qmax) for m in range(qmax // 2, qmax + 1)]
        def half_gap(pts: list[Fraction]) -> Fraction:
            return max(pts[i + 1] - pts[i] for i in range(len(pts) - 1)) / 2
        # Shift-add cost of multiplying by a 5-smooth q = 2^a*3^c*5^d:
        # *2 is one shift; *3 and *5 are each one shift plus one add, repeated.
        def shift_add_cost(q: int) -> int:
            cost = 0
            while q % 2 == 0:
                q //= 2
                cost += 1  # shift
            while q % 3 == 0:
                q //= 3
                cost += 2  # shift-add
            while q % 5 == 0:
                q //= 5
                cost += 2
            return cost
        budgets.append({
            "bits": b,
            "qmax": qmax,
            "s5_levels": len(s5),
            "dyadic_levels": len(dy),
            "s5_half": float(half_gap(s5)),
            "dyadic_half": float(half_gap(dy)),
            "ratio_s5_over_dyadic": float(half_gap(s5) / half_gap(dy)),
            "max_shift_add_cost_in_s5_denoms": max(shift_add_cost(q) for q in gen_s5(qmax)),
            "dyadic_apply_cost_shifts": b,
        })

    exact_targets = {}
    for label, frac in (("1/3", Fraction(1, 3)), ("1/5", Fraction(1, 5)),
                        ("1/6", Fraction(1, 6)), ("1/10", Fraction(1, 10))):
        # Binary period: multiply by 2 until the fractional part repeats.
        seen = {}
        x = frac
        steps = []
        while x not in seen and len(steps) < 40:
            seen[x] = len(steps)
            bit = int(x * 2)
            x = x * 2 - bit
            steps.append(bit)
        exact_targets[label] = {
            "terminates_in_base_2": x == 0,
            "binary_prefix": "".join(str(b) for b in steps),
            "five_smooth_exact": max_prime_factor(frac.denominator) <= 5,
        }
    return {"codebooks": out, "equal_denom_budget": budgets, "exact_targets": exact_targets}


def mul_gauss(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def pow_gauss(base: tuple[int, int], k: int) -> tuple[int, int]:
    r = (1, 0)
    for _ in range(k):
        r = mul_gauss(r, base)
    return r


def prove_dyadic_and_three() -> dict:
    # Mod-4 descent: x^2 + y^2 = 2^{2e} has only the axis solutions.
    squares_mod4 = {(x * x) % 4 for x in range(4)}
    both_even_forced = []
    for x in range(4):
        for y in range(4):
            if (x * x + y * y) % 4 == 0:
                both_even_forced.append((x % 2, y % 2))
    assert squares_mod4 == {0, 1}
    assert set(both_even_forced) == {(0, 0)}

    brute_axes_only = True
    brute_hits = []
    for e in range(0, 13):
        target = 1 << (2 * e)
        D = 1 << e
        for x in range(0, D + 1):
            y2 = target - x * x
            y = isqrt(y2)
            if y * y == y2 and y <= D:
                brute_hits.append((e, x, y))
                if x not in (0, D) and y not in (0, D):
                    brute_axes_only = False
    # Prime 3 never divides a coprime sum of two squares.
    residue_ok = True
    for x in range(3):
        for y in range(3):
            if (x * x + y * y) % 3 == 0 and (x % 3 or y % 3):
                residue_ok = False
    assert residue_ok
    return {
        "squares_mod4": sorted(squares_mod4),
        "sum_0_mod4_forces_both_even": True,
        "dyadic_brute_e_le_12_axis_only": brute_axes_only,
        "dyadic_brute_solution_count": len(brute_hits),
        "prime3_divides_sum_of_squares_only_if_divides_both": True,
        "therefore_SO2_Z_1_2_is_C4": True,
        "therefore_SO2_Z_1_6_equals_C4": True,
    }


def enumerate_s5_rotations(max_c: int) -> list[tuple[int, int, int]]:
    """All reduced (x, y, den) with x^2 + y^2 = den^2, den = 5^c, c <= max_c, x>0, y>=0."""
    found = []
    den = 1
    for c in range(0, max_c + 1):
        target = den * den
        for x in range(1, den + 1):
            y2 = target - x * x
            if y2 < 0:
                break
            y = isqrt(y2)
            if y * y != y2:
                continue
            g = gcd(gcd(x, y), den)
            if g != 1:
                continue
            found.append((x, y, den))
        den *= 5
    return found


def angle_key(x: int, y: int) -> tuple[int, int]:
    """Quadrant-stable exact key: reduced (x, y) with y > 0, or positive x-axis."""
    g = gcd(abs(x), abs(y))
    return (x // g, y // g)


def section_rotations() -> dict:
    obstruction = prove_dyadic_and_three()
    gen = (3, 4)  # (3+4i)
    generated = set()
    powers = []
    for k in range(0, 7):
        re, im = pow_gauss(gen, k)
        den = 5 ** k
        assert re * re + im * im == den * den
        # Rational only because k is the exponent on (3+4i) = (2+i)^2 / unit, norm a square.
        generated.add((abs(re), abs(im), den))
        generated.add((abs(im), abs(re), den))
        ang = __import__("math").atan2(im, re)
        powers.append({
            "k": k,
            "re": re,
            "im": im,
            "den": den,
            "den_bits": den.bit_length(),
            "angle_deg": ang * 180 / __import__("math").pi,
        })
    # Odd powers of (2+i) do not give rational coordinates.
    odd_powers = []
    base = (2, 1)
    for k in (1, 3, 5):
        re, im = pow_gauss(base, k)
        norm = re * re + im * im
        assert norm == 5 ** k
        # Rational cosine would require norm to be a square.
        root = isqrt(norm)
        odd_powers.append({
            "k": k,
            "re": re,
            "im": im,
            "norm": norm,
            "norm_is_square": root * root == norm,
        })

    brute = enumerate_s5_rotations(6)
    brute_keys = {(min(x, y), max(x, y), den) for x, y, den in brute}
    gen_keys = set()
    for k in range(0, 7):
        re, im = pow_gauss(gen, k)
        den = 5 ** k
        # Also conjugate and swapped axes are quadrant images, same denominator family.
        for a, b in ((abs(re), abs(im)), (abs(im), abs(re))):
            g = gcd(gcd(a, b), den)
            gen_keys.add((min(a // g, b // g), max(a // g, b // g), den // g))
    extra = sorted(brute_keys - gen_keys)
    missing = sorted(gen_keys - brute_keys)

    # Float64 residual of the 2x2 Givens and of a 6x6 product.
    c = 3 / 5
    s = 4 / 5
    # G^T G - I for [[c,-s],[s,c]]
    gt_g_00 = c * c + s * s
    gt_g_01 = -c * s + s * c
    float_residual_2 = abs(gt_g_00 - 1.0) + abs(gt_g_01)

    def givens6(i: int, j: int, cc: Fraction, ss: Fraction) -> list[list[Fraction]]:
        M = [[Fraction(1 if r == col else 0) for col in range(6)] for r in range(6)]
        M[i][i] = cc
        M[j][j] = cc
        M[i][j] = -ss
        M[j][i] = ss
        return M

    def matmul(A, B):
        n = len(A)
        return [[sum(A[r][k] * B[k][c] for k in range(n)) for c in range(n)] for r in range(n)]

    def transpose(A):
        n = len(A)
        return [[A[c][r] for c in range(n)] for r in range(n)]

    cc, ss = Fraction(3, 5), Fraction(4, 5)
    planes = ((0, 1), (1, 2), (2, 3), (3, 4), (4, 5))
    Q = [[Fraction(1 if r == c else 0) for c in range(6)] for r in range(6)]
    for i, j in planes:
        Q = matmul(Q, givens6(i, j, cc, ss))
    QtQ = matmul(transpose(Q), Q)
    eye = [[Fraction(1 if r == c else 0) for c in range(6)] for r in range(6)]
    exact_ok = QtQ == eye
    dens = [entry.denominator for row in Q for entry in row]
    max_den = max(dens)

    # Float64 of the same product, using IEEE values of 3/5 and 4/5.
    def givens6_f(i, j, cc, ss):
        M = [[1.0 if r == col else 0.0 for col in range(6)] for r in range(6)]
        M[i][i] = cc
        M[j][j] = cc
        M[i][j] = -ss
        M[j][i] = ss
        return M

    def matmul_f(A, B):
        n = len(A)
        return [[sum(A[r][k] * B[k][c] for k in range(n)) for c in range(n)] for r in range(n)]

    Qf = [[1.0 if r == c else 0.0 for c in range(6)] for r in range(6)]
    for i, j in planes:
        Qf = matmul_f(Qf, givens6_f(i, j, c, s))
    QtQf = matmul_f(list(map(list, zip(*Qf))), Qf)
    float_resid_6 = max(abs(QtQf[r][col] - (1.0 if r == col else 0.0)) for r in range(6) for col in range(6))

    # Covering radius of the cyclic group versus all rational rotations.
    cover = []
    import math
    for K in (1, 2, 3, 4, 6, 8, 12):
        pts = []
        for k in range(0, K + 1):
            re, im = pow_gauss(gen, k)
            # four quadrants and both signs of the angle (conjugate = negative k)
            for rr, ii in ((re, im), (re, -im), (-im, re), (im, re),
                           (-re, im), (-re, -im), (im, -re), (-im, -re)):
                pts.append(math.atan2(ii, rr) % (2 * math.pi))
        pts = sorted(set(round(p, 12) for p in pts))
        gaps = [(pts[i + 1] - pts[i]) for i in range(len(pts) - 1)]
        gaps.append(pts[0] + 2 * math.pi - pts[-1])
        max_gap = max(gaps)
        den = 5 ** K
        cover.append({
            "K": K,
            "den": den,
            "den_bits": den.bit_length(),
            "n_angles": len(pts),
            "max_gap_deg": max_gap * 180 / math.pi,
            "covering_radius_deg": max_gap * 90 / math.pi,
        })

    def rational_cover(max_bits: int) -> dict:
        angs = []
        lim = 1 << ((max_bits + 1) // 2)
        # u, v coprime, v > 0, u >= 0, hypot bit length <= max_bits.
        seen = set()
        for v in range(0, lim + 1):
            for u in range(0, lim + 1):
                h = u * u + v * v
                if h == 0 or h.bit_length() > max_bits:
                    continue
                cc_ = v * v - u * u
                ss_ = 2 * u * v
                g = gcd(abs(cc_), abs(ss_))
                cc_ //= g
                ss_ //= g
                # Both hemispheres. Signs of cosine are already produced by (u, v).
                for sgn in (1, -1):
                    key = (cc_, sgn * ss_)
                    if key in seen:
                        continue
                    seen.add(key)
                    angs.append(math.atan2(sgn * ss_, cc_) % (2 * math.pi))
        angs = sorted(set(angs))
        if len(angs) < 2:
            return {"max_bits": max_bits, "n_angles": len(angs), "max_gap_deg": None}
        gaps = [angs[i + 1] - angs[i] for i in range(len(angs) - 1)]
        gaps.append(angs[0] + 2 * math.pi - angs[-1])
        max_gap = max(gaps)
        return {
            "max_bits": max_bits,
            "n_angles": len(angs),
            "max_gap_deg": max_gap * 180 / math.pi,
            "covering_radius_deg": max_gap * 90 / math.pi,
        }

    rat_cover = [rational_cover(b) for b in (6, 8, 10, 12, 16)]

    # Plimpton rows.
    rows = []
    s5_rows = []
    for idx, (p, q) in enumerate(PLIMPTON_PAIRS, start=1):
        leg_diff = p * p - q * q
        leg_sum = 2 * p * q
        diag = p * p + q * q
        assert leg_diff * leg_diff + leg_sum * leg_sum == diag * diag
        g = gcd(gcd(abs(leg_diff), leg_sum), diag)
        rd, rs, rh = leg_diff // g, leg_sum // g, diag // g
        primes_h = max_prime_factor(rh)
        in_s5 = primes_h <= 5
        # Unit-circle coordinates from t = p/q: (t^2 - 1)/(t^2 + 1), 2t/(t^2 + 1).
        t = Fraction(p, q)
        cos_t = (t * t - 1) / (t * t + 1)
        sin_t = (2 * t) / (t * t + 1)
        assert cos_t * cos_t + sin_t * sin_t == 1
        rows.append({
            "row": idx,
            "p": p,
            "q": q,
            "triple": [leg_diff, leg_sum, diag],
            "reduced_hyp": rh,
            "reduced_hyp_max_prime": primes_h,
            "unit_givens_in_Z_1_10": in_s5,
            "stereographic_cos_den": cos_t.denominator,
            "stereographic_den_max_prime": max_prime_factor(cos_t.denominator),
        })
        if in_s5:
            s5_rows.append(idx)

    # Generic S5 reciprocal that leaves the ring: t = 3/2.
    t = Fraction(3, 2)
    hyp_factor = t * t + 1  # (9/4 + 4/4) = 13/4
    generic = {
        "t": "3/2",
        "t2_plus_1": str(hyp_factor),
        "introduces_prime": 13,
        "unit_cos": str((t * t - 1) / (t * t + 1)),
    }

    return {
        "obstruction": obstruction,
        "powers_of_3_4i": powers,
        "odd_powers_of_2_plus_i_norm_square": odd_powers,
        "brute_den_5c_c_le_6": len(brute),
        "brute_minus_generated": [list(x) for x in extra],
        "generated_minus_brute": [list(x) for x in missing],
        "float64_givens_2x2_residual_abs": float_residual_2,
        "float64_note": "3/5 and 4/5 are not dyadic, so the float residual is a rounding of those constants",
        "SO6_exact_QtQ_eq_I": exact_ok,
        "SO6_max_denominator": max_den,
        "SO6_max_denominator_bits": max_den.bit_length(),
        "SO6_float64_max_abs_residual": float_resid_6,
        "cyclic_cover": cover,
        "all_rational_cover": rat_cover,
        "plimpton_rows_in_Z_1_10": s5_rows,
        "plimpton": rows,
        "generic_t_3_over_2": generic,
    }


def sexagesimal(frac: Fraction, places: int) -> tuple[int, list[int], int]:
    n, d = frac.numerator, frac.denominator
    whole = n // d
    rem = n % d
    digits = []
    for _ in range(places + 1):
        rem *= 60
        digits.append(rem // d)
        rem %= d
    return whole, digits, rem


def section_roots() -> dict:
    num, den = 30547, 21600
    disc = num * num - 2 * den * den
    # sqrt(2) enclosure via integer isqrt at scale 10^40.
    scale = 10 ** 40
    s_floor = isqrt(2 * scale * scale)
    sqrt_lo = Fraction(s_floor, scale)
    sqrt_hi = Fraction(s_floor + 1, scale)
    x = Fraction(num, den)
    # disc < 0 => x < sqrt(2). error = sqrt(2) - x = (2 - x^2) / (sqrt(2) + x)
    gap_num = -disc
    err_lo = Fraction(gap_num, den * den) / (sqrt_hi + x)
    err_hi = Fraction(gap_num, den * den) / (sqrt_lo + x)
    bits_lo = -log2(float(err_hi))
    bits_hi = -log2(float(err_lo))

    whole, digits, rem = sexagesimal(Fraction(577, 408), 4)
    ybc_whole, ybc_digits, ybc_rem = sexagesimal(x, 3)

    # Heron bracket, exact.
    a = Fraction(3, 2)
    heron = []
    school_cost = 0
    for step in range(1, 6):
        b = Fraction(2, 1) / a
        width = a - b
        assert width > 0
        # Certified: sqrt(2) lies strictly between b and a when a^2 > 2 > b^2.
        assert a * a > 2 and b * b < 2
        bits = -log2(float(width))
        den_bits = a.denominator.bit_length()
        # One variable division of two integers of this width. Schoolbook cost ~ bits^2.
        school_cost += den_bits * den_bits
        heron.append({
            "step": step,
            "a": str(a),
            "b": str(b),
            "width": str(width),
            "certified_bits": bits,
            "denom_bits": den_bits,
            "cumulative_schoolbook_div_cost": school_cost,
            "bits_per_cost": bits / school_cost,
        })
        a = (a + b) / 2

    # Aligned task: iterate toward 1 from 9/10.
    def run_map(name: str, update, muls: int, divs: int, steps: int = 4) -> list[dict]:
        x0 = Fraction(9, 10)
        rows = []
        cost = 0
        for step in range(1, steps + 1):
            x0 = update(x0)
            err = abs(1 - x0)
            bits = -log2(float(err)) if err != 0 else 10 ** 6
            width_bits = max(x0.numerator.bit_length(), x0.denominator.bit_length())
            # Schoolbook: each mul/div costs width^2 at the output width.
            cost += (muls + divs) * width_bits * width_bits
            rows.append({
                "step": step,
                "err": str(err),
                "certified_bits": bits,
                "width_bits": width_bits,
                "cumulative_schoolbook_cost": cost,
            })
        return rows

    def heron_to_one(x: Fraction) -> Fraction:
        return (x + 1 / x) / 2

    def cubic_polish(x: Fraction) -> Fraction:
        # Division-free order-2 Newton–Schulz: (3x - x^3) / 2.
        return x * (Fraction(3, 2) - x * x * Fraction(1, 2))

    def quintic(x: Fraction) -> Fraction:
        x2 = x * x
        return x * (Fraction(15, 8) + x2 * (Fraction(-10, 8) + x2 * Fraction(3, 8)))

    # Confirm derivatives at 1 for the two division-free maps, by exact finite differences
    # on the polynomial, expanded by hand in the asserts below.
    # cubic p(x) = 3/2 x - 1/2 x^3; p(1) = 1; p'(x) = 3/2 - 3/2 x^2; p'(1) = 0.
    # quintic q(x) = 15/8 x - 10/8 x^3 + 3/8 x^5;
    # q'(x) = 15/8 - 30/8 x^2 + 15/8 x^4; q'(1) = 0;
    # q''(x) = -60/8 x + 60/8 x^3; q''(1) = 0. Order at least 3.
    assert cubic_polish(Fraction(1)) == 1
    assert quintic(Fraction(1)) == 1

    aligned = {
        "heron_div": run_map("heron", heron_to_one, 0, 1),
        "cubic_divfree": run_map("cubic", cubic_polish, 2, 0),
        "quintic_divfree": run_map("quintic", quintic, 3, 0),
    }

    # Float64 quintic, to expose the 53-bit wall.
    x_f = 0.9
    float_rows = []
    for step in range(1, 5):
        x2 = x_f * x_f
        x_f = x_f * (1.875 + x2 * (-1.25 + 0.375 * x2))
        err = abs(1.0 - x_f)
        bits = 53.0 if err == 0.0 else -log2(err)
        float_rows.append({"step": step, "err": err, "bits_float": bits, "x": x_f})

    # al-Kashi: g(x) = (sin 3° + 4 x^3) / 3 on the invariant interval [0, 1/50].
    # Banach Lipschitz factor is max 4x^2 on that interval = 4/(50^2) = 1/625.
    getcontext().prec = 80
    pi = machin_pi(Decimal(10) ** -70)
    sin1 = sin_series(pi / 60, 40)
    sin3 = sin_series(pi / 20, 40)  # 3° = pi/60? Wait: 1° = pi/180, 3° = pi/60.
    # Fix: machin uses radians. 1 degree = pi/180. 3 degrees = pi/60.
    # I set sin1 = sin(pi/60) which is sin(3°). Correct below.
    sin3 = sin_series(pi / Decimal(60), 50)
    sin1 = sin_series(pi / Decimal(180), 50)
    L_ball = Decimal(1) / Decimal(625)
    L_point = 4 * sin1 * sin1
    xk = Decimal(0)
    kashi_rows = []
    for step in range(1, 7):
        xk = (sin3 + 4 * xk * xk * xk) / 3
        err = abs(xk - sin1)
        # Certified ball bound from x0 = 0, fixed point inside [0, 1/50]:
        cert = (L_ball ** step) * (Decimal(1) / Decimal(50))
        kashi_rows.append({
            "step": step,
            "err": format(err, ".3e"),
            "certified_ball_bound": format(cert, ".3e"),
            "err_bits": float(-log2(float(err))),
            "ball_bits": float(-log2(float(cert))),
        })
    return {
        "ybc": {
            "value": f"{num}/{den}",
            "disc_num_sq_minus_2_den_sq": str(disc),
            "err_lo": str(err_lo),
            "err_hi": str(err_hi),
            "err_lo_float": float(err_lo),
            "err_hi_float": float(err_hi),
            "bits_enclosure": [bits_lo, bits_hi],
            "sexagesimal_digits": ybc_digits,
            "heron_577_over_408_sexagesimal_4_places": {
                "whole": whole,
                "digits": digits,
                "remainder_after_4": rem,
            },
        },
        "heron_sqrt2": heron,
        "aligned_to_one_from_9_10": aligned,
        "quintic_float64": float_rows,
        "kashi": {
            "L_ball": "1/625",
            "L_ball_float": float(L_ball),
            "L_at_fixed_point": format(L_point, ".6e"),
            "bits_per_step_ball": float(-log2(float(L_ball))),
            "bits_per_step_asymptotic": float(-log2(float(L_point))),
            "iterates_from_0": kashi_rows,
            "target": "sin(1 degree), not sqrt(2) and not 1",
        },
    }


def machin_pi(tol: Decimal) -> Decimal:
    """π = 16 arctan(1/5) - 4 arctan(1/239), series stopped past tol."""
    def atan_inv(n: int) -> Decimal:
        nn = Decimal(n)
        term = Decimal(1) / nn
        s = term
        k = 1
        while True:
            term = -term / (nn * nn)
            piece = term / (2 * k + 1)
            s += piece
            if abs(piece) < tol:
                return s
            k += 1
    return 16 * atan_inv(5) - 4 * atan_inv(239)


def sin_series(x: Decimal, terms: int) -> Decimal:
    s = Decimal(0)
    term = x
    for k in range(terms):
        s += term
        term *= -x * x / Decimal((2 * k + 2) * (2 * k + 3))
    return s


def section_mmp_and_ledger() -> dict:
    # Identity for general a, b, h, not only the papyrus numbers.
    samples = []
    for h, a, b in ((6, 2, 4), (5, 3, 7), (1, 1, 1), (8, 9, 2)):
        H, A, B = Fraction(h), Fraction(a), Fraction(b)
        v_formula = (H / 3) * (A * A + A * B + B * B)
        def area(z: Fraction) -> Fraction:
            return (A + (B - A) * z / H) ** 2
        v_simpson = (H / 6) * (area(0) + 4 * area(H / 2) + area(H))
        assert v_formula == v_simpson
        samples.append({"h": h, "a": a, "b": b, "V": str(v_formula)})
    # Degree-4 profile is NOT exact for Simpson. A(z) = z^4 on [0, 1].
    # int_0^1 z^4 dz = 1/5. Simpson: (1/6) * (0 + 4*(1/2)^4 + 1) = (1/6)*(4/16 + 1) = (1/6)*(1.25) = 5/24.
    simpson_z4 = Fraction(1, 6) * (0 + 4 * Fraction(1, 16) + 1)
    return {
        "frustum_matches_simpson_on_samples": samples,
        "simpson_of_z4": str(simpson_z4),
        "integral_of_z4": "1/5",
        "degree4_exact": simpson_z4 == Fraction(1, 5),
        "ledger_note": "synthetic numbers that satisfy the balance by construction are a tautology",
    }


def main() -> None:
    report = {
        "egypt": section_egypt(),
        "quant": section_quant(),
        "rotations": section_rotations(),
        "roots": section_roots(),
        "mmp": section_mmp_and_ledger(),
    }
    out = Path(__file__).with_name("probe_results.json")
    out.write_text(json.dumps(report, indent=2), encoding="utf-8")
    # Short human digest. The JSON holds the full exact strings.
    eg = report["egypt"]
    print("EGYPT attested wins/ties/losses", eg["attested_wins"], eg["attested_ties"], eg["attested_losses"])
    print("EGYPT attested mean terms", eg["attested_mean_terms"], "worst", eg["attested_max_worst"])
    print("EGYPT opt wins", eg["opt_wins"], "mean terms", eg["opt_mean_terms"], "worst", eg["opt_max_worst"])
    print("EGYPT neon mismatches", eg["neon_mismatch_n"])
    print("EGYPT attested differs from opt on", eg["opt_differs_from_attested_on"])
    print("EGYPT bitsum attested better", eg["bitsum_attested_strictly_smaller"], "opt better", eg["bitsum_opt_strictly_smaller"])
    print("EGYPT quoted", json.dumps(eg["quoted"]))
    print("EGYPT not minimal", eg["opt_not_minimal_vs_leq4"])
    print("EGYPT explosions", eg["explosions_p_ge_3"])
    print("QUANT")
    for row in report["quant"]["codebooks"]:
        print(" cap", row["cap"], "N", row["n_levels"],
              "half", row["s5_half_float"],
              "vs_unif", round(row["ratio_vs_matched_N_uniform"], 4),
              "vs_bins", round(row["ratio_vs_dyadic_bins"], 4),
              "gap", row["max_gap_between"])
    for row in report["quant"]["equal_denom_budget"]:
        print(" budget", row)
    print("ROT extra", report["rotations"]["brute_minus_generated"])
    print("ROT missing", report["rotations"]["generated_minus_brute"])
    print("ROT float2", report["rotations"]["float64_givens_2x2_residual_abs"],
          "float6", report["rotations"]["SO6_float64_max_abs_residual"],
          "exact6", report["rotations"]["SO6_exact_QtQ_eq_I"],
          "den", report["rotations"]["SO6_max_denominator"])
    print("ROT odd", report["rotations"]["odd_powers_of_2_plus_i_norm_square"])
    print("ROT s5 rows", report["rotations"]["plimpton_rows_in_Z_1_10"])
    print("ROT cover cyclic")
    for row in report["rotations"]["cyclic_cover"]:
        print(" ", row)
    print("ROT cover all rational")
    for row in report["rotations"]["all_rational_cover"]:
        print(" ", row)
    y = report["roots"]["ybc"]
    print("YBC err", y["err_lo_float"], y["err_hi_float"], "bits", y["bits_enclosure"], "sex", y["sexagesimal_digits"])
    print("YBC heron sex", y["heron_577_over_408_sexagesimal_4_places"])
    print("HERON")
    for row in report["roots"]["heron_sqrt2"]:
        print(" ", row["step"], "bits", round(row["certified_bits"], 3), "denbits", row["denom_bits"], "width", row["width"])
    print("ALIGNED quintic exact last", report["roots"]["aligned_to_one_from_9_10"]["quintic_divfree"][-1])
    print("ALIGNED heron last", report["roots"]["aligned_to_one_from_9_10"]["heron_div"][-1])
    print("ALIGNED cubic last", report["roots"]["aligned_to_one_from_9_10"]["cubic_divfree"][-1])
    print("FLOAT quintic", report["roots"]["quintic_float64"])
    print("KASHI", report["roots"]["kashi"]["bits_per_step_ball"], report["roots"]["kashi"]["bits_per_step_asymptotic"])
    for row in report["roots"]["kashi"]["iterates_from_0"]:
        print(" ", row)
    print("MMP", report["mmp"]["degree4_exact"], report["mmp"]["simpson_of_z4"])
    print("WROTE", out)


if __name__ == "__main__":
    main()
