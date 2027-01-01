#!/usr/bin/env python3
"""Exact operators from the Middle Kingdom mathematical papyri.

Primary tables coded here, each sum checked in Fraction:
- Rhind Mathematical Papyrus (BM EA 10057/10058) recto 2/n, odd n=3..101.
  Readings follow Chace 1927–29 / Peet 1923 as collated on the standard recto
  (the 2/95 row is the three-term scaling of 2/19, not the two-term pair split).
- Egyptian Mathematical Leather Roll (BM EA 10250), Glanville 1927 columns.
- RMP 24–29 aha, RMP 47 hekat/ro, RMP 56–60 seked, MMP 14 (Struve).

Modern comparators (Sylvester, min-max, Farey two-term, Erdős–Straus,
FP8 E4M3, dyadic sparse sums) are labeled as modern. They are not scribe moves.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from itertools import combinations
from math import gcd

# Attested RMP recto. Source control: every value must sum to 2/n.
RMP_2N: dict[int, tuple[int, ...]] = {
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

# EMLR: (summands, claimed unit-fraction value as written).
# Two attested rows fail the claimed equality; the script records the residual.
EMLR: list[tuple[tuple[int, ...], int]] = [
    ((10, 40), 8),
    ((5, 20), 4),
    ((4, 12), 3),
    ((10, 10), 5),
    ((6, 6), 3),
    ((6, 6, 6), 2),
    ((3, 3), 3),  # sums to 2/3, claimed written as 2/3; stored as numerator flag below
    ((25, 15, 75, 200), 8),
    ((50, 30, 150, 400), 16),
    ((25, 50, 150), 15),  # duplicate column writes 1/6; see EMLR_CLAIM_OVERRIDE
    ((9, 18), 6),
    ((7, 14, 28), 4),
    ((12, 24), 8),
    ((14, 21, 42), 7),
    ((18, 27, 54), 9),
    ((22, 33, 66), 11),
    ((28, 49, 196), 13),
    ((30, 45, 90), 15),
    ((24, 48), 16),
    ((18, 36), 12),
    ((21, 42), 14),
    ((45, 90), 30),
    ((30, 60), 20),
    ((15, 30), 10),
    ((48, 96), 32),
    ((96, 192), 64),
]

# Column 1 writes 1/25+1/50+1/150 = 1/15. The duplicate column writes = 1/6.
# Glanville's 1/13 row is arithmetically 3/49, not 1/13.


def max_prime_factor(n: int) -> int:
    n = abs(int(n))
    if n <= 1:
        return 1
    mp = 1
    d = 2
    x = n
    while d * d <= x:
        while x % d == 0:
            mp = d
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        mp = max(mp, x)
    return mp


def is_smooth(n: int, bound: int) -> bool:
    return max_prime_factor(n) <= bound


def unit_sum(dens: tuple[int, ...] | list[int]) -> Fraction:
    return sum((Fraction(1, d) for d in dens), Fraction(0))


def sylvester_greedy(num: int, den: int) -> list[int]:
    """Modern Sylvester / Fibonacci greedy Egyptian fraction. Distinct denoms."""
    f = Fraction(num, den)
    dens: list[int] = []
    while f > 0:
        d = (f.denominator + f.numerator - 1) // f.numerator
        if dens and d <= dens[-1]:
            d = dens[-1] + 1
        dens.append(d)
        f -= Fraction(1, d)
        if len(dens) > 12:
            break
    return dens


def greedy_2n(n: int) -> tuple[int, int]:
    """Closed form for odd n: 2/n = 1/((n+1)/2) + 1/(n(n+1)/2)."""
    assert n % 2 == 1
    a = (n + 1) // 2
    b = n * (n + 1) // 2
    return a, b


def red_certificate(n: int, dens: tuple[int, ...]) -> dict:
    """Recover the auxiliary multiplier from an attested decomposition.

    If the denominators have lcm L and L = n*m, the parts p_i = L/d_i are
    positive divisors of L summing to 2m, and 2/n = sum p_i/L.
    This is the arithmetic content of the red-auxiliary check. The papyrus
    writes the red numerals as a verification; choosing m is a reconstruction.
    """
    L = 1
    for d in dens:
        L = L * d // gcd(L, d)
    if L % n != 0:
        # Fall back: common denominator n*m may be a multiple of the lcm
        # when the lcm is n*m/t. Use L' = lcm(L, n).
        L = L * n // gcd(L, n)
    assert L % n == 0
    m = L // n
    parts = tuple(L // d for d in dens)
    assert sum(parts) == 2 * m
    assert all(L % p == 0 for p in parts)
    return {
        "m": m,
        "L": L,
        "parts": parts,
        "m_smooth_7": is_smooth(m, 7),
        "m_largest_prime": max_prime_factor(m),
        "all_denoms_even": all(d % 2 == 0 for d in dens),
    }


def pair_split(n: int) -> tuple[int, int] | None:
    """Composite identity 2/(p q) = 1/(p k)+1/(q k), k=(p+q)/2, p<=q odd factors.

    Returns the split for the most balanced proper factorization, or None if prime.
    """
    best = None
    p = 3
    while p * p <= n:
        if n % p == 0:
            q = n // p
            k = (p + q) // 2
            dens = tuple(sorted((p * k, q * k)))
            cand = (max(dens), dens)
            if best is None or cand < best:
                best = cand
        p += 2
    return None if best is None else best[1]


def scale_split(n: int) -> tuple[int, ...] | None:
    """Reuse a proper odd factor: 2/(k p) = (1/k) * (attested 2/p), k>1, p odd >1.

    Prefers the scaling whose max denominator is smallest.
    """
    best = None
    for p, dens in RMP_2N.items():
        if p >= n or n % p != 0:
            continue
        k = n // p
        if k <= 1:
            continue
        scaled = tuple(d * k for d in dens)
        cand = (max(scaled), len(scaled), scaled)
        if best is None or cand < best:
            best = cand
    return None if best is None else best[2]


def rule_3(n: int) -> tuple[int, int] | None:
    """Attested general rule, RMP 61B: 2/(3k) = 1/(2k) + 1/(6k)."""
    if n % 3 != 0:
        return None
    k = n // 3
    return (2 * k, 6 * k)


def rule_5(n: int) -> tuple[int, int] | None:
    """Modern extrapolation of the 3-rule, not a stated RMP line: 2/(5k)=1/(3k)+1/(15k)."""
    if n % 5 != 0:
        return None
    k = n // 5
    return (3 * k, 15 * k)


def rule_101(n: int) -> tuple[int, int, int, int]:
    """2/n = 1/n + 1/(2n) + 1/(3n) + 1/(6n). Attested for n=101."""
    return (n, 2 * n, 3 * n, 6 * n)


def two_term_all(n: int) -> list[tuple[int, int]]:
    """Every distinct two-term split 2/n = 1/x + 1/y, x < y."""
    out = []
    x_lo = n // 2 + 1
    for x in range(x_lo, n):
        gap = 2 * x - n
        if gap > 0 and (n * x) % gap == 0:
            y = (n * x) // gap
            if y > x:
                out.append((x, y))
    return out


def _two_term_bounded(a: int, b: int, z_min: int, z_max: int) -> tuple[int, int] | None:
    """1/z + 1/w = a/b with z_min <= z < w <= z_max. a/b in lowest terms not required."""
    if a <= 0 or b <= 0:
        return None
    g = gcd(a, b)
    a //= g
    b //= g
    if a == 1 and z_min <= b <= z_max and b > z_min:
        # single term, not two
        return None
    z_lo = max(z_min, b // a + 1)
    if z_lo >= z_max:
        return None
    # w = b z / (a z - b) <= z_max and w > z
    # Also w decreases as z increases, so scan and stop once w <= z.
    for z in range(z_lo, z_max):
        denom = a * z - b
        if denom <= 0:
            continue
        num = b * z
        if num % denom != 0:
            continue
        w = num // denom
        if w <= z:
            break
        if w <= z_max:
            return z, w
    return None


def min_max_split(n: int, term_cap: int = 4) -> tuple[int, ...]:
    """Modern search: distinct unit fractions, ≤ term_cap terms, minimal max denom.

    Tie break: fewer terms, then lexicographic denominators.
    """
    two = two_term_all(n)
    best_D = min(y for _, y in two)
    best: tuple[int, ...] = next(t for t in two if t[1] == best_D)

    def consider(dens: tuple[int, ...]) -> None:
        nonlocal best_D, best
        D = dens[-1]
        cand = (D, len(dens), dens)
        cur = (best_D, len(best), best)
        if cand < cur:
            best_D = D
            best = dens

    # 3 terms: 1/x+1/y+1/z = 2/n, x<y<z, z < best_D
    x_lo = n // 2 + 1
    # 3/x >= 2/n => x <= 3n/2, but z < best_D and x < z so x is small.
    x_hi = min(n, best_D - 2)
    for x in range(x_lo, x_hi + 1):
        # remainder (2x - n)/(n x)
        a = 2 * x - n
        b = n * x
        if a <= 0:
            continue
        # need two terms with max < best_D, or one term
        g = gcd(a, b)
        a //= g
        b //= g
        if a == 1 and x < b < best_D:
            consider((x, b))
            continue
        hit = _two_term_bounded(a, b, x + 1, best_D - 1)
        if hit:
            consider((x, hit[0], hit[1]))

    if term_cap < 4:
        return best

    # 4 terms, only hunting max < current best_D
    x_hi = min(n, best_D - 3)
    for x in range(x_lo, x_hi + 1):
        a1 = 2 * x - n
        b1 = n * x
        if a1 <= 0:
            continue
        # y from x+1 up to the point three unit fractions can finish under best_D
        y_lo = x + 1
        # 1/y <= remainder, so y >= ceil(b1/a1)
        y_min_frac = (b1 + a1 - 1) // a1
        y_lo = max(y_lo, y_min_frac)
        y_hi = best_D - 2
        for y in range(y_lo, y_hi + 1):
            # rem2 = rem1 - 1/y
            # rem1 = a1/b1, rem2 = (a1 y - b1)/(b1 y)
            num = a1 * y - b1
            den = b1 * y
            if num <= 0:
                continue
            g = gcd(num, den)
            num //= g
            den //= g
            if num == 1 and y < den < best_D:
                consider((x, y, den))
                continue
            hit = _two_term_bounded(num, den, y + 1, best_D - 1)
            if hit:
                consider((x, y, hit[0], hit[1]))
    return best


def farey_two_term(n: int) -> tuple[int, int]:
    """Minimal-max two-term split. For prime n this is exactly greedy.

    Among composite n it is the split from the largest proper odd divisor
    in `two_term_all` (Farey neighbors of 2/n at the balanced end).
    """
    opts = two_term_all(n)
    return min(opts, key=lambda t: (t[1], t[0]))


def cf_semiconvergent_split(n: int) -> tuple[int, ...]:
    """Continued-fraction splitter that is NOT greedy when a nearer even semi-convergent exists.

    2/n = [0; q, 2] with q = (n-1)/2 for odd n. The greedy first term is 1/(q+1).
    This variant takes the least even denominator ≥ q+1 as the first term when
    q+1 is odd, then finishes the remainder by greedy. For numerator 2 the
    remainder after one term has numerator 1 or a small integer.
    Documented as a modern even-preference CF variant, not a papyrus rule.
    """
    q = (n - 1) // 2
    greedy_d = q + 1  # (n+1)/2
    if greedy_d % 2 == 0:
        first = greedy_d
    else:
        first = greedy_d + 1  # next even; 1/first < 2/n
    rem = Fraction(2, n) - Fraction(1, first)
    rest = sylvester_greedy(rem.numerator, rem.denominator)
    return tuple([first, *rest])


# --- Erdős–Straus -----------------------------------------------------------

def erdos_straus(n: int, distinct: bool = True) -> tuple[int, int, int] | None:
    """Smallest (x,y,z) in lex order with x<=y<=z and 1/x+1/y+1/z=4/n."""
    # x minimal with 3/x >= 4/n => x >= ceil(n/4) and 1/x < 4/n => x >= floor(n/4)+1
    x_lo = n // 4 + 1
    x_hi = (3 * n) // 4  # 3/x >= 4/n
    for x in range(x_lo, x_hi + 1):
        # 1/y + 1/z = 4/n - 1/x = (4x - n)/(n x)
        a = 4 * x - n
        b = n * x
        if a <= 0:
            continue
        y_lo = max(x if not distinct else x, (b + a - 1) // a)
        if distinct:
            y_lo = max(y_lo, x)  # allow y=x if not distinct; if distinct y>=x is ok if z>y later
        # z = b y / (a y - b) >= y
        # bound y so z >= y: a y - b <= b => y <= 2b/a
        y_hi_bound = (2 * b) // a
        y_hi = min(y_hi_bound, b)  # safety
        y_start = x if not distinct else x
        y_start = max(y_start, y_lo)
        for y in range(y_start, y_hi + 1):
            denom = a * y - b
            if denom <= 0:
                continue
            num = b * y
            if num % denom != 0:
                continue
            z = num // denom
            if z < y:
                break
            if distinct and (z == y or y == x):
                # allow y==x only when distinct is False; z==y is a repeat
                if z == y or (y == x):
                    continue
            if z >= y:
                return x, y, z
    return None


def red_aux_4(n: int, m_cap: int = 180) -> dict | None:
    """Smallest m≥1 such that 4m is a sum of three positive divisors of n*m.

    Then 4/n = 1/(n m/d1)+1/(n m/d2)+1/(n m/d3). Repeats of divisors allowed
    only if they are the same divisor used twice (Erdős–Straus allows repeated
    unit fractions). We require three divisors, not necessarily distinct.
    Preference: smallest m, then smallest max denominator.
    """
    best = None
    for m in range(1, m_cap + 1):
        N = n * m
        target = 4 * m
        divs = [d for d in range(1, target) if N % d == 0]
        # three divisors (multiset) summing to target, each < target
        # include using the same divisor twice
        for i, d1 in enumerate(divs):
            for d2 in divs[i:]:
                d3 = target - d1 - d2
                if d3 < d2:
                    continue
                if d3 <= 0 or N % d3 != 0:
                    continue
                dens = tuple(sorted(N // d for d in (d1, d2, d3)))
                cand = (m, max(dens), dens, (d1, d2, d3))
                if best is None or cand < best:
                    best = cand
        if best is not None and best[0] == m and m <= 12:
            # keep searching for a smaller max inside this m, but m is already minimal
            # finish this m's loops then break
            pass
        if best is not None and best[0] < m:
            break
    if best is None:
        return None
    return {"m": best[0], "max_den": best[1], "dens": best[2], "parts": best[3]}


# Modular identities. Each must be proved by the script on its residue class
# by exact polynomial cancellation, plus a sweep.

def es_identity_dispatch(n: int) -> tuple[int, int, int] | None:
    """Polynomial red-auxiliary covers on the residue classes where they exist.

    Returns a triple only when one of the three checked identities applies.
    What remains is n ≡ 1 (mod 12). Mordell (1967) forbids a finite covering
    system of this polynomial kind, because 1 is a quadratic residue modulo
    every m > 1. This function does not prove that obstruction; it only
    exhibits the identities that do close, and leaves the residue class open.

    Identity A, n ≡ 2 (mod 3), auxiliary m = (n+1)/3:
        4/n = 1/n + 1/m + 1/(n m)
        parts of 4m are (m, n, 1), each dividing N = n m.
    Identity B, n ≡ 3 (mod 4), auxiliary m = (n+1)/4, then one split of the
        second term so the result has three denominators:
        4/n = 1/m + 1/(n m + 1) + 1/(n m (n m + 1))
    Identity C, n ≡ 0 (mod 2), the balanced split
        4/(2k) = 1/k + 1/(k+1) + 1/(k(k+1))
        which is red-auxiliary with a different shape (not always the smallest m).
    """
    if n % 3 == 0:
        # Constant auxiliary m=4. 4/(3k)=1/k+1/(4k)+1/(12k).
        k = n // 3
        return (k, 4 * k, 12 * k)
    if n % 3 == 2:
        m = (n + 1) // 3
        return (n, m, n * m)
    if n % 4 == 3:
        m = (n + 1) // 4
        na = n * m
        return (m, na + 1, na * (na + 1))
    if n % 2 == 0:
        k = n // 2
        return (k, k + 1, k * (k + 1))
    return None


# --- Aha, duplation, hekat, frustum, seked ---------------------------------

def false_position(coeffs: list[Fraction], rhs: Fraction, trial: int | None = None) -> dict:
    """Single false position for L(x) = (sum coeffs) * x = rhs.

    Trial defaults to lcm of coefficient denominators so L(trial) is an integer
    when coeffs are unit-fraction sums of a common family.
    """
    denoms = []
    for c in coeffs:
        denoms.append(c.denominator)
    t = trial if trial is not None else _lcm_list(denoms)
    L0 = sum(coeffs, Fraction(0)) * t
    # Exact scale. If L0 divides rhs*t in integers, say so.
    x = t * rhs / L0
    return {
        "trial": t,
        "L_trial": L0,
        "x": x,
        "integer_intermediate": L0.denominator == 1 and Fraction(t).denominator == 1,
    }


def _lcm_list(ns: list[int]) -> int:
    L = 1
    for n in ns:
        L = L * n // gcd(L, n)
    return L


def double_false_position(L, rhs: Fraction, x1: int, x2: int) -> Fraction:
    """Secant form of yingbuzu / double false position. L any callable."""
    y1 = L(Fraction(x1))
    y2 = L(Fraction(x2))
    # x = (x1*(rhs-y2) - x2*(rhs-y1)) / (y1 - y2)
    return (x1 * (rhs - y2) - x2 * (rhs - y1)) / (y1 - y2)


def fangcheng_2x2(a1, b1, c1, a2, b2, c2):
    """Fraction-free 2×2 elimination (Jiuzhang fangcheng on one pair).

    Not an Egyptian procedure. Included as the integer-clearing comparison.
    """
    a1, b1, c1, a2, b2, c2 = map(Fraction, (a1, b1, c1, a2, b2, c2))
    # clear to a common integer lattice by multiplying through by denominators
    rows = []
    for a, b, c in ((a1, b1, c1), (a2, b2, c2)):
        D = _lcm_list([a.denominator, b.denominator, c.denominator])
        rows.append((a * D, b * D, c * D))
    (A1, B1, C1), (A2, B2, C2) = rows
    det = A1 * B2 - A2 * B1
    x = (C1 * B2 - C2 * B1) / det
    y = (A1 * C2 - A2 * C1) / det
    return x, y, det


def duplation(a: Fraction, b: int) -> tuple[Fraction, list[tuple[int, Fraction, bool]]]:
    """Binary duplation: double `a`, select the rows whose markers sum to `b`."""
    rows = []
    bit = 1
    val = a
    acc = Fraction(0)
    while bit <= b:
        used = (b & bit) != 0
        rows.append((bit, val, used))
        if used:
            acc += val
        bit *= 2
        val *= 2
    return acc, rows


def double_unit(n: int) -> tuple[int, ...]:
    """Double the unit fraction 1/n using the recto table when n is odd."""
    if n % 2 == 0:
        return (n // 2,)
    return RMP_2N[n]


def hekat_bins(q: Fraction) -> dict:
    """Peel dyadic hekat bins 1/2 .. 1/64 and convert the residual to ro.

    1 hekat = 320 ro, so 1/64 hekat = 5 ro. The six bins sum to 63/64.
    """
    bins = []
    rem = q
    for k in range(1, 7):
        piece = Fraction(1, 2**k)
        if rem >= piece:
            bins.append(piece)
            rem -= piece
    ro = rem * 320
    return {"bins": bins, "remainder_hekat": rem, "ro": ro, "closed": ro.denominator == 1}


def frustum_volume(h, a, b) -> Fraction:
    h, a, b = Fraction(h), Fraction(a), Fraction(b)
    return (h / 3) * (a * a + a * b + b * b)


def simpson_frustum(h, a, b) -> Fraction:
    """Modern check: 3-point Simpson / endpoint-and-midpoint Lobatto on A(z)."""
    h, a, b = Fraction(h), Fraction(a), Fraction(b)

    def A(z: Fraction) -> Fraction:
        # z runs through the height; linear side from a at 0 to b at h
        side = a + (b - a) * z / h
        return side * side

    return (h / 6) * (A(Fraction(0)) + 4 * A(h / 2) + A(h))


def seked_palms(half_base, height) -> Fraction:
    """RMP 56–59 operator: palms of run per cubit of rise. 1 cubit = 7 palms."""
    return 7 * Fraction(half_base, height)


# --- quantization -----------------------------------------------------------

def s_smooth_denoms(bound_prime: int, max_den: int) -> list[int]:
    vals = []

    def rec(cur: int, start_idx: int, primes: list[int]) -> None:
        vals.append(cur)
        for i in range(start_idx, len(primes)):
            p = primes[i]
            nxt = cur * p
            if nxt <= max_den:
                rec(nxt, i, primes)

    primes = [p for p in (2, 3, 5, 7, 11) if p <= bound_prime]
    rec(1, 0, primes)
    return sorted(d for d in vals if 2 <= d <= max_den)


def subset_sums(denoms: list[int], r: int, cap: Fraction | None = None) -> list[Fraction]:
    codes = [Fraction(0)]
    for k in range(1, r + 1):
        for comb in combinations(denoms, k):
            s = sum((Fraction(1, d) for d in comb), Fraction(0))
            if cap is None or s <= cap:
                codes.append(s)
    return codes


def linf_half_gap(codes: list[Fraction], lo: Fraction = Fraction(0), hi: Fraction = Fraction(1)) -> float:
    pts = sorted(set([lo, hi, *[c for c in codes if lo <= c <= hi]]))
    max_gap = max(pts[i + 1] - pts[i] for i in range(len(pts) - 1))
    return float(max_gap) / 2


def e4m3_positive() -> list[float]:
    """OCP E4M3 finite positives. exp=15 mantissa=7 is NaN; max finite is 448."""
    vals = []
    bias = 7
    for exp in range(16):
        for mant in range(8):
            if exp == 15 and mant == 7:
                continue  # NaN
            if exp == 0:
                if mant == 0:
                    vals.append(0.0)
                else:
                    vals.append((mant / 8) * 2 ** (1 - bias))
            else:
                vals.append((1 + mant / 8) * 2 ** (exp - bias))
    return vals


def nearest_abs_err(target: float, grid: list[float]) -> float:
    # grid sorted
    from bisect import bisect_left
    i = bisect_left(grid, target)
    best = float("inf")
    if i < len(grid):
        best = min(best, abs(grid[i] - target))
    if i > 0:
        best = min(best, abs(grid[i - 1] - target))
    return best


def main() -> None:
    odds = list(range(3, 102, 2))
    assert odds == sorted(RMP_2N)

    rows = []
    n_strict_max = 0
    n_tie_max = 0
    n_worse_max = 0
    n_equal_greedy = 0
    n_equal_pair = 0
    n_equal_rule3 = 0
    n_equal_rule5 = 0
    n_equal_scale = 0
    n_equal_101 = 0
    n_equal_farey = 0
    n_equal_cf = 0
    n_equal_opt = 0
    term_hist = {2: 0, 3: 0, 4: 0}
    m_not_7smooth = []
    worse = []
    opt_beats = []

    for n in odds:
        dens = RMP_2N[n]
        assert len(dens) == len(set(dens))
        assert unit_sum(dens) == Fraction(2, n), (n, dens, unit_sum(dens))
        g = greedy_2n(n)
        assert unit_sum(g) == Fraction(2, n)
        # greedy function agrees with the closed form
        assert tuple(sylvester_greedy(2, n)) == g
        cert = red_certificate(n, dens)
        opt = min_max_split(n, 4)
        assert unit_sum(opt) == Fraction(2, n)
        farey = farey_two_term(n)
        cf = cf_semiconvergent_split(n)
        assert unit_sum(cf) == Fraction(2, n), (n, cf, unit_sum(cf))
        pair = pair_split(n)
        r3 = rule_3(n)
        r5 = rule_5(n)
        sc = scale_split(n)
        r101 = rule_101(n)
        term_hist[len(dens)] += 1
        if dens == g:
            n_equal_greedy += 1
        if max(dens) < max(g):
            n_strict_max += 1
        elif max(dens) == max(g):
            n_tie_max += 1
        else:
            n_worse_max += 1
            worse.append({"n": n, "rmp_max": max(dens), "greedy_max": max(g), "rmp": dens, "greedy": g})
        if pair is not None and tuple(sorted(dens)) == tuple(sorted(pair)):
            n_equal_pair += 1
        if r3 is not None and tuple(sorted(dens)) == tuple(sorted(r3)):
            n_equal_rule3 += 1
        if r5 is not None and tuple(sorted(dens)) == tuple(sorted(r5)):
            n_equal_rule5 += 1
        if sc is not None and tuple(sorted(dens)) == tuple(sorted(sc)):
            n_equal_scale += 1
        if tuple(sorted(dens)) == tuple(sorted(r101)):
            n_equal_101 += 1
        if tuple(sorted(dens)) == tuple(sorted(farey)):
            n_equal_farey += 1
        if tuple(sorted(dens)) == tuple(sorted(cf)):
            n_equal_cf += 1
        if tuple(sorted(dens)) == tuple(sorted(opt)):
            n_equal_opt += 1
        if max(opt) < max(dens):
            opt_beats.append(
                {
                    "n": n,
                    "rmp": dens,
                    "rmp_max": max(dens),
                    "opt": opt,
                    "opt_max": max(opt),
                    "greedy_max": max(g),
                }
            )
        if not cert["m_smooth_7"]:
            m_not_7smooth.append((n, cert["m"], cert["m_largest_prime"]))
        rows.append(
            {
                "n": n,
                "rmp": dens,
                "terms": len(dens),
                "rmp_max": max(dens),
                "rmp_bits": max(dens).bit_length(),
                "greedy": g,
                "greedy_max": max(g),
                "greedy_bits": max(g).bit_length(),
                "ratio": max(g) / max(dens),
                "opt": opt,
                "opt_max": max(opt),
                "opt_terms": len(opt),
                "farey": farey,
                "farey_max": max(farey),
                "cf": cf,
                "cf_max": max(cf),
                "m": cert["m"],
                "parts": cert["parts"],
                "m_7smooth": cert["m_smooth_7"],
                "all_even": cert["all_denoms_even"],
            }
        )

    # EMLR audit
    emlr_fail = []
    emlr_ok = 0
    special_two_thirds = unit_sum((3, 3))
    assert special_two_thirds == Fraction(2, 3)
    for dens, claimed in EMLR:
        got = unit_sum(dens)
        if dens == (3, 3):
            if got == Fraction(2, 3):
                emlr_ok += 1
            continue
        if got == Fraction(1, claimed):
            emlr_ok += 1
        else:
            emlr_fail.append({"dens": dens, "claimed": claimed, "got": str(got)})

    # Aha 24–29
    aha = {}
    specs = {
        24: ([Fraction(1), Fraction(1, 7)], Fraction(19)),
        25: ([Fraction(1), Fraction(1, 2)], Fraction(16)),
        26: ([Fraction(1), Fraction(1, 4)], Fraction(15)),
        27: ([Fraction(1), Fraction(1, 5)], Fraction(21)),
        28: ([Fraction(10, 9)], Fraction(10)),  # composite (2/3)*(1+2/3) = 10/9
        29: ([Fraction(20, 27)], Fraction(10)),  # (1/3)*(4/3)*(5/3) = 20/27
    }
    for pid, (coeffs, rhs) in specs.items():
        if pid == 28:
            # Attested shortcut: 10 - 10/10 = 9, inverse of 10/9 written as a complement.
            fp = false_position(coeffs, rhs, trial=9)
            shortcut = Fraction(10) - Fraction(10, 10)
            assert shortcut == 9
        elif pid == 29:
            fp = false_position(coeffs, rhs, trial=27)
        else:
            fp = false_position(coeffs, rhs)
        assert fp["integer_intermediate"]
        # rebuild L and check
        Lcoef = sum(coeffs)
        assert Lcoef * fp["x"] == rhs
        aha[pid] = {
            "x": str(fp["x"]),
            "trial": fp["trial"],
            "L_trial": str(fp["L_trial"]),
            "integer_intermediate": fp["integer_intermediate"],
        }

    # Double false position reproduces #24 and needs two trials.
    def L24(x: Fraction) -> Fraction:
        return x + x / 7

    x_secant = double_false_position(L24, Fraction(19), 7, 14)
    assert x_secant == Fraction(133, 8)

    # Affine equation is NOT an aha problem. One false trial fails homogeneity.
    # L(x)=x+x/7+3, target 19. Single false position on the linear part is the wrong tool.
    def L_aff(x: Fraction) -> Fraction:
        return x + x / 7 + 3

    x_aff = double_false_position(L_aff, Fraction(19), 7, 14)
    assert L_aff(x_aff) == 19
    # fangcheng on a 2×2 integer system, fraction-free determinant
    fx, fy, det = fangcheng_2x2(2, 1, 8, 1, 3, 13)  # 2x+y=8, x+3y=13 -> x=11/5? 
    # 2x+y=8, x+3y=13. det=6-1=5. x=(8*3-13*1)/5=(24-13)/5=11/5. y=(2*13-1*8)/5=(26-8)/5=18/5.
    assert fx == Fraction(11, 5) and fy == Fraction(18, 5) and det == 5

    # Duplation: 7 * (2+1/4+1/8) as in the scale of problem 24, via binary on each piece
    # and doubling 1/7 via the table.
    scale = Fraction(2) + Fraction(1, 4) + Fraction(1, 8)
    prod, dup_rows = duplation(Fraction(7), 2)  # 7*2
    # multiply 7 by 1/4 = double-step of 7/8? Do it as (7 * 1) / 4 by mediation
    # Show table-driven doubling: start at 1/7, double once -> recto entry.
    assert double_unit(7) == (4, 28)
    assert unit_sum(double_unit(7)) == Fraction(2, 7)
    # 7 * (2+1/4+1/8) = 7*2 + 7/4 + 7/8
    manual = Fraction(7) * scale
    assert manual == Fraction(133, 8)  # 16 + 1/2 + 1/8
    seven_times = {
        "by_2": str(duplation(Fraction(7), 2)[0]),
        "by_4_as_mediation": str(Fraction(7, 4)),
        "by_8": str(Fraction(7, 8)),
        "sum": str(manual),
    }

    # Hekat closure and RMP 47 (100 quadruple-hekat divided by 10,20,...,100)
    # 1/2+...+1/64 = 63/64, residual 5 ro.
    eye = hekat_bins(Fraction(63, 64))
    assert eye["ro"] == 0
    full = hekat_bins(Fraction(1))
    # 1 = 63/64 + 1/64, and the peeler takes all six bins, residual 1/64 = 5 ro.
    assert full["ro"] == 5
    assert sum(full["bins"], Fraction(0)) == Fraction(63, 64)

    rmp47 = []
    for d in range(10, 101, 10):
        q = Fraction(100, d)  # in quadruple-hekat; same bin arithmetic
        h = hekat_bins(q)
        # residual ro may be fractional (the papyrus then splits ro)
        rmp47.append({"divisor": d, "quotient": str(q), "bins": [str(b) for b in h["bins"]], "ro": str(h["ro"])})
    # Spot-check the Wikipedia/Chace 100/30 line: bins 1/4+1/16+1/64 plus integer 3, ro = 1+2/3
    q30 = Fraction(100, 30)
    # integer part 3, then fraction 1/3
    h30 = hekat_bins(q30 - 3)
    assert h30["bins"] == [Fraction(1, 4), Fraction(1, 16), Fraction(1, 64)]
    assert h30["ro"] == Fraction(5, 3)

    # MMP 14
    V = frustum_volume(6, 4, 2)
    S = simpson_frustum(6, 4, 2)
    assert V == S == 56
    # algebraic identity for general a,b,h
    for a, b, h in ((4, 2, 6), (3, 5, 9), (7, 1, 12), (10, 10, 6)):
        assert frustum_volume(h, a, b) == simpson_frustum(h, a, b)

    # Seked
    seked = {
        "56": str(seked_palms(180, 250)),  # 126/25 = 5 + 1/25
        "57_height": str(7 * Fraction(70) / Fraction(21, 4)),  # 93 + 1/3
        "58": str(seked_palms(70, Fraction(280, 3))),
        "59": str(seked_palms(6, 8)),
        "59B_height": str(7 * Fraction(6) / Fraction(21, 4)),
        "60_cubits": str(Fraction(15, 2) / 30),  # raw run/rise, no ×7
    }
    assert seked["56"] == str(Fraction(126, 25))
    assert seked["58"] == str(Fraction(21, 4))
    assert seked["59"] == str(Fraction(21, 4))
    assert seked["60_cubits"] == str(Fraction(1, 4))
    assert Fraction(21, 4) != Fraction(11, 2)

    # Berlin 6619 false position, degree 2.
    # Trial sides 1 and 3/4. Sum of squares = 1 + 9/16 = 25/16.
    # Scale of areas is 100 / (25/16) = 64, scale of sides is 8.
    trial_sum_sq = Fraction(1) + Fraction(9, 16)
    area_scale = Fraction(100) / trial_sum_sq
    assert area_scale == 64
    side_scale = 8  # exact square root of a perfect square
    assert side_scale ** 2 == area_scale
    y = 1 * side_scale
    x = Fraction(3, 4) * side_scale
    assert x == 6 and y == 8 and x * x + y * y == 100

    # Erdős–Straus covering. Polynomial identities where they exist;
    # computational three-term search on the uncovered class n ≡ 1 (mod 24).
    es_fail = []
    es_examples = {}
    uncovered = []
    greedy4_terms = {1: 0, 2: 0, 3: 0, 4: 0, 5: 0}
    greedy4_when_1mod4 = []
    for n in range(2, 301):
        trip = es_identity_dispatch(n)
        if trip is None:
            uncovered.append(n)
            trip_s = erdos_straus(n, distinct=True)
            assert trip_s is not None, n
            assert unit_sum(trip_s) == Fraction(4, n)
            if n in (5, 13, 17, 25, 49, 73, 97, 101):
                es_examples[n] = ("search", trip_s)
        else:
            s = unit_sum(trip)
            if s != Fraction(4, n):
                es_fail.append({"n": n, "trip": trip, "sum": str(s)})
            if n in (5, 7, 13, 101, 12, 9, 15, 17, 25):
                es_examples[n] = ("identity", trip)
        g4 = sylvester_greedy(4, n)
        assert unit_sum(g4) == Fraction(4, n)
        greedy4_terms[len(g4)] = greedy4_terms.get(len(g4), 0) + 1
        if n % 4 == 1:
            greedy4_when_1mod4.append(len(g4))
    # Identity A is exactly red-auxiliary: parts (m, n, 1) sum to 4m.
    for n in range(2, 200):
        if n % 3 != 2:
            continue
        m = (n + 1) // 3
        parts = (m, n, 1)
        N = n * m
        assert sum(parts) == 4 * m
        assert all(N % p == 0 for p in parts)
        assert unit_sum(tuple(N // p for p in parts)) == Fraction(4, n)
    # red-auxiliary m for odd n<=101
    red4 = []
    for n in odds:
        rec = red_aux_4(n, m_cap=96)
        assert rec is not None, n
        assert unit_sum(rec["dens"]) == Fraction(4, n)
        red4.append({"n": n, "m": rec["m"], "max_den": rec["max_den"], "dens": rec["dens"]})

    # Quantization Pareto
    quant = {}
    for B, r in ((8, 1), (8, 2), (8, 3), (8, 4), (12, 2), (12, 4)):
        dy = [2**k for k in range(1, B + 1)]
        s5 = s_smooth_denoms(5, 2**B)
        s7 = s_smooth_denoms(7, 2**B)
        # term budget r, unit-fraction sums, denominator bit-length <= B
        dy_codes = subset_sums(dy, r, Fraction(1))
        # S5 list can be long; cap combinations by using denoms with bit_length<=B which is all of them
        # For r=4 and many smooth denoms this explodes. Limit smooth denoms to bit_length<=B and
        # if count is large, keep denoms <= 2**B but sample the Pareto at r<=3 when |S|>40 and r==4.
        def safe_codes(dens, rr):
            if rr >= 4 and len(dens) > 36:
                # charge the same term budget but restrict to the shortest denoms plus a stride
                # NO: that biases the gap. Use r<=3 full, and for r=4 use DP gap on a
                # resolution lattice instead.
                return None
            return subset_sums(dens, rr, Fraction(1))

        s5_codes = safe_codes(s5, r)
        s7_codes = safe_codes(s7, r)
        quant[f"B{B}_r{r}"] = {
            "dyadic_denoms": len(dy),
            "s5_denoms": len(s5),
            "s7_denoms": len(s7),
            "dyadic_codes": len(dy_codes),
            "dyadic_linf": linf_half_gap(dy_codes),
            "s5_codes": None if s5_codes is None else len(s5_codes),
            "s5_linf": None if s5_codes is None else linf_half_gap(s5_codes),
            "s7_codes": None if s7_codes is None else len(s7_codes),
            "s7_linf": None if s7_codes is None else linf_half_gap(s7_codes),
            "dyadic_storage_bits_per_term_max": B,  # shift amount
        }

    # Uniform-grid codebook comparison on [1/2, 1], matching neon's metric, recomputed.
    uniform = []
    for cap in (12, 24, 30, 60):
        dens = s_smooth_denoms(5, cap)
        pts = sorted({Fraction(k, s) for s in dens for k in range((s + 1) // 2, s + 1)})
        gaps = [pts[i + 1] - pts[i] for i in range(len(pts) - 1)]
        max_gap = max(gaps)
        err = float(max_gap) / 2
        N = len(pts)
        unif = 0.5 / (2 * (N - 1))
        B = int(math.floor(math.log2(N)))
        dy_err = 0.5 / (2 * (1 << B))
        uniform.append(
            {
                "cap": cap,
                "N": N,
                "bits": math.log2(N),
                "s5_linf": err,
                "matched_uniform_linf": unif,
                "s5_over_uniform": err / unif,
                "dyadic_power_linf": dy_err,
                "s5_over_dyadic": err / dy_err,
            }
        )

    # FP8 E4M3 one-slice and two-slice on [0,1] and exact-rational residuals
    fp = sorted(v for v in e4m3_positive() if v <= 1.0)
    # two-slice sums inside [0,1]
    two_slice = set(fp)
    for i, a in enumerate(fp):
        for b in fp[i:]:
            s = a + b
            if s <= 1.0:
                two_slice.add(s)
    two_slice_l = sorted(two_slice)

    def grid_linf(grid, lo=0.0, hi=1.0, steps=4096):
        # worst absolute error of nearest codeword on a uniform probe, plus endpoint gap/2 as a lower witness
        pts = [lo] + [v for v in grid if lo <= v <= hi] + [hi]
        pts = sorted(set(pts))
        max_gap = max(pts[i + 1] - pts[i] for i in range(len(pts) - 1))
        return 0.5 * max_gap

    targets = {
        "1/3": 1 / 3,
        "1/5": 0.2,
        "1/15": 1 / 15,
        "2/13": 2 / 13,
        "2/101": 2 / 101,
        "1/7": 1 / 7,
        "1/10": 0.1,
    }
    fp_exact = {}
    for name, val in targets.items():
        fp_exact[name] = {
            "e4m3": nearest_abs_err(val, fp),
            "e4m3_two_slice": nearest_abs_err(val, two_slice_l),
        }

    # Greedy blow-up only for numerator >= 3
    blow = []
    for num, den in ((2, 101), (3, 101), (4, 97), (5, 121), (7, 17)):
        g = sylvester_greedy(num, den)
        assert unit_sum(g) == Fraction(num, den)
        blow.append({"frac": f"{num}/{den}", "terms": len(g), "max": max(g), "bits": max(g).bit_length()})

    # Aggregate
    rmp_maxes = [r["rmp_max"] for r in rows]
    gr_maxes = [r["greedy_max"] for r in rows]
    opt_maxes = [r["opt_max"] for r in rows]
    cf_maxes = [r["cf_max"] for r in rows]
    farey_maxes = [r["farey_max"] for r in rows]

    def median(xs):
        ys = sorted(xs)
        return ys[len(ys) // 2]

    summary = {
        "n_rows": 50,
        "term_hist": term_hist,
        "mean_terms_rmp": sum(term_hist[t] * t for t in term_hist) / 50,
        "mean_terms_greedy": 2.0,
        "mean_terms_opt": sum(r["opt_terms"] for r in rows) / 50,
        "max_denom_rmp_worst": max(rmp_maxes),
        "max_denom_rmp_median": median(rmp_maxes),
        "max_denom_greedy_worst": max(gr_maxes),
        "max_denom_greedy_median": median(gr_maxes),
        "max_denom_opt_worst": max(opt_maxes),
        "max_denom_opt_median": median(opt_maxes),
        "max_denom_cf_worst": max(cf_maxes),
        "max_denom_farey_worst": max(farey_maxes),
        "strict_smaller_max_than_greedy": n_strict_max,
        "tie_max": n_tie_max,
        "worse_max_than_greedy": n_worse_max,
        "worse_rows": worse,
        "equal_greedy_rows": n_equal_greedy,
        "equal_rule3": n_equal_rule3,
        "equal_rule5": n_equal_rule5,
        "equal_pair": n_equal_pair,
        "equal_scale_best": n_equal_scale,
        "equal_101_rule": n_equal_101,
        "equal_farey_two": n_equal_farey,
        "equal_cf_even": n_equal_cf,
        "equal_opt": n_equal_opt,
        "opt_beats_attested_count": len(opt_beats),
        "opt_beats": opt_beats,
        "m_not_7smooth": m_not_7smooth,
        "m_7smooth_count": 50 - len(m_not_7smooth),
        "all_even_count": sum(1 for r in rows if r["all_even"]),
        "emlr_ok": emlr_ok,
        "emlr_fail": emlr_fail,
        "aha": aha,
        "seven_times_problem24_scale": seven_times,
        "berlin_6619": {"x": 6, "y": 8, "area_scale": 64, "side_scale": 8},
        "mmp14": 56,
        "seked": seked,
        "rmp47_100_over_30_ro": "5/3",
        "hekat_full_ro": 5,
        "es_identity_failures_n_2_to_300": es_fail,
        "es_examples": {str(k): v for k, v in es_examples.items()},
        "es_uncovered_by_linear_identity": uncovered,
        "es_uncovered_count": len(uncovered),
        "es_uncovered_mod24": sorted({n % 24 for n in uncovered}),
        "greedy4_term_hist_n_2_to_300": greedy4_terms,
        "greedy4_terms_when_n_eq_1_mod_4": {
            "n": len(greedy4_when_1mod4),
            "all_four": all(t == 4 for t in greedy4_when_1mod4),
            "max": max(greedy4_when_1mod4),
            "min": min(greedy4_when_1mod4),
        },
        "red4_m_median": median([r["m"] for r in red4]),
        "red4_m_max": max(r["m"] for r in red4),
        "red4_maxden_worst": max(r["max_den"] for r in red4),
        "blow": blow,
        "quant_term_budget": quant,
        "uniform_codebook": uniform,
        "fp8_positive_in_unit": len(fp),
        "fp8_two_slice_in_unit": len(two_slice_l),
        "fp8_one_linf_unit": grid_linf(fp),
        "fp8_two_linf_unit": grid_linf(two_slice_l),
        "fp8_exact_residuals": fp_exact,
        "affine_double_false_x": str(x_aff),
        "rows_highlight": [r for r in rows if r["n"] in (5, 7, 13, 17, 35, 91, 95, 97, 101)],
    }
    out_path = "/tmp/egypt_summary.json"
    # tuples -> lists
    def conv(o):
        if isinstance(o, dict):
            return {str(k): conv(v) for k, v in o.items()}
        if isinstance(o, tuple):
            return [conv(v) for v in o]
        if isinstance(o, list):
            return [conv(v) for v in o]
        if isinstance(o, Fraction):
            return str(o)
        return o

    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(conv(summary), f, indent=2)
    print(json.dumps(conv({k: summary[k] for k in summary if k not in ("rows_highlight", "opt_beats", "quant_term_budget")}), indent=2))
    print("---HIGHLIGHT---")
    print(json.dumps(conv(summary["rows_highlight"]), indent=2))
    print("---OPT BEATS---")
    print(json.dumps(conv(summary["opt_beats"]), indent=2))
    print("---QUANT---")
    print(json.dumps(conv(summary["quant_term_budget"]), indent=2))
    print("---WORSE THAN GREEDY---")
    print(json.dumps(conv(worse), indent=2))
    print("WROTE", out_path)


if __name__ == "__main__":
    main()
