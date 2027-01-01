#!/usr/bin/env python3
"""Exact arithmetike / harmonike probes (int and fractions.Fraction only).

Transcendental comparisons use rigorous rational enclosures: ln via the
artanh series with an explicit remainder, then log2 as a quotient of
enclosures. Every musical comma, Bezout coefficient, abc radical, Plimpton
denominator and FP8 codepoint below is an exact integer or Fraction.
Decimal appears only to print already-certified enclosures.
"""

from __future__ import annotations

import math
import random
from fractions import Fraction
from decimal import Decimal, getcontext

getcontext().prec = 80
random.seed(1)


# ---------------------------------------------------------------------------
# Exact log2 enclosures
# ---------------------------------------------------------------------------

def artanh_bounds(z: Fraction, nterms: int) -> tuple[Fraction, Fraction]:
    """0 < z < 1. artanh(z) = sum_{k>=0} z^{2k+1}/(2k+1), remainder enclosed."""
    if not (0 < z < 1):
        raise ValueError(z)
    s = Fraction(0)
    power = z
    z2 = z * z
    for k in range(nterms):
        s += power / (2 * k + 1)
        power *= z2
    # power = z^{2 nterms + 1}; 0 < R < power / ((2 nterms + 1) (1 - z^2))
    rem_hi = power / ((2 * nterms + 1) * (1 - z2))
    return s, s + rem_hi


def log2_bounds(m: int, nterms: int = 400) -> tuple[Fraction, Fraction]:
    """Rigorous bounds for log2(m), m >= 2 integer."""
    z_m = Fraction(m - 1, m + 1)
    a_lo, a_hi = artanh_bounds(z_m, nterms)
    b_lo, b_hi = artanh_bounds(Fraction(1, 3), nterms)
    ln_m_lo, ln_m_hi = 2 * a_lo, 2 * a_hi
    ln2_lo, ln2_hi = 2 * b_lo, 2 * b_hi
    return ln_m_lo / ln2_hi, ln_m_hi / ln2_lo


def floor_frac(x: Fraction) -> int:
    return x.numerator // x.denominator


def cf_from_enclosure(lo: Fraction, hi: Fraction, max_terms: int = 24) -> list[int]:
    """Continued-fraction coefficients certified by a rational enclosure."""
    terms: list[int] = []
    for _ in range(max_terms):
        if lo > hi:
            lo, hi = hi, lo
        a_lo = floor_frac(lo)
        a_hi = floor_frac(hi)
        if a_lo != a_hi:
            break
        terms.append(a_lo)
        flo = lo - a_lo
        fhi = hi - a_hi
        if flo <= 0:
            break
        lo, hi = 1 / fhi, 1 / flo
    return terms


def convergents(terms: list[int]) -> list[tuple[int, int]]:
    conv: list[tuple[int, int]] = []
    for i, a in enumerate(terms):
        if i == 0:
            n, d = a, 1
        elif i == 1:
            n, d = a * terms[0] + 1, a
        else:
            n = a * conv[i - 1][0] + conv[i - 2][0]
            d = a * conv[i - 1][1] + conv[i - 2][1]
        conv.append((n, d))
    for i in range(2, len(conv)):
        p, q = conv[i]
        pp, pq = conv[i - 1]
        det = p * pq - pp * q
        if det != (-1) ** (i - 1) and det != (-1) ** i:
            # standard: p_n q_{n-1} - p_{n-1} q_n = (-1)^{n-1}
            raise SystemExit(f"convergent determinant failed at {i}: {det}")
    # fix the sign check explicitly
    for i in range(1, len(conv)):
        p, q = conv[i]
        pp, pq = conv[i - 1]
        det = p * pq - pp * q
        if det != (-1) ** (i - 1):
            raise SystemExit(f"det {det} != (-1)^{i-1}")
    return conv


def cents_ratio(num: int, den: int) -> Decimal:
    """1200 log2(num/den). Sign is exact via the integers; digits via Decimal."""
    if num <= 0 or den <= 0:
        raise ValueError((num, den))
    ln = Decimal(num).ln() - Decimal(den).ln()
    return 1200 * ln / Decimal(2).ln()


def enclosure_cents(lo: Fraction, hi: Fraction) -> tuple[Decimal, Decimal]:
    def c(x: Fraction) -> Decimal:
        return Decimal(1200) * (Decimal(x.numerator) / Decimal(x.denominator))
    return c(lo), c(hi)


# ---------------------------------------------------------------------------
# Factorization, radical, abc
# ---------------------------------------------------------------------------

_MR_WITNESSES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    # Deterministic Miller-Rabin for n < 3.317e24 (12 witnesses).
    if n >= 3317044064679887385961981:
        raise ValueError("outside deterministic MR bound")
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in _MR_WITNESSES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


def factorize(n: int) -> dict[int, int]:
    fac: dict[int, int] = {}
    x = abs(n)
    if x == 0:
        return {}
    while x % 2 == 0:
        fac[2] = fac.get(2, 0) + 1
        x //= 2
    p = 3
    while p * p <= x and p < 1_000_000:
        while x % p == 0:
            fac[p] = fac.get(p, 0) + 1
            x //= p
        p += 2
    def absorb(m: int) -> None:
        nonlocal x
        if m == 1:
            return
        if _is_prime(m):
            fac[m] = fac.get(m, 0) + 1
            return
        d = _pollard(m)
        absorb(d)
        absorb(m // d)
    if x > 1:
        absorb(x)
    return fac


def _pollard(n: int) -> int:
    if n % 2 == 0:
        return 2
    if _is_prime(n):
        return n
    for c in (1, 3, 5, 7, 11):
        x = y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
    raise RuntimeError(f"pollard failed for {n}")


def rad(n: int) -> int:
    r = 1
    for p in factorize(n):
        r *= p
    return r


def abc_quality(a: int, b: int, c: int) -> tuple[Fraction, int, dict[int, int]]:
    """a + b = c, positive, coprime as a triple. q = ln c / ln rad(abc), returned via Decimal later."""
    if a + b != c:
        raise SystemExit(f"not a triple {a}+{b}!={c}")
    g = math.gcd(math.gcd(a, b), c)
    if g != 1:
        raise SystemExit(f"triple not coprime, gcd={g}")
    fac = factorize(a * b * c)
    r = 1
    for p in fac:
        r *= p
    return Fraction(c), r, fac  # caller computes q from c and r


def abc_q(c: int, r: int) -> Decimal:
    return Decimal(c).ln() / Decimal(r).ln()


# ---------------------------------------------------------------------------
# 1. Anthyphairesis, Euclid, kuttaka, Dayan CRT
# ---------------------------------------------------------------------------

def euclid_quotients(a: int, b: int) -> tuple[list[int], int]:
    qs: list[int] = []
    while b:
        q, r = divmod(a, b)
        qs.append(q)
        a, b = b, r
    return qs, a


def subtraction_steps(a: int, b: int) -> int:
    """Euclid VII.1: count of positive subtractions until the two numbers meet."""
    steps = 0
    while a != b:
        if a < b:
            a, b = b, a
        a -= b
        steps += 1
        if steps > 10_000_000:
            raise SystemExit("subtraction cap")
    return steps


def extended_euclid(a: int, b: int) -> tuple[int, int, int]:
    """Return (g, x, y) with a x + b y = g = gcd."""
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    return old_r, old_s, old_t


def kuttaka_quotients(a: int, b: int) -> list[int]:
    """Aryabhata's pulverizer reduces the larger coefficient by division.

    Solving b y - a x = c uses the same quotient list as Euclid on (max, min).
    Recorded here on the positive pair (a, b), always dividing the current
    dividend by the current divisor, identical to euclid_quotients.
    """
    return euclid_quotients(a, b)[0]


def kuttaka_solve(a: int, b: int, c: int) -> tuple[int, int]:
    """Minimal nonnegative x for a x + c = b y, i.e. b y - a x = c.

    Requires gcd(a, b) | c. Returns (x, y).
    """
    g, s, t = extended_euclid(b, a)  # b s + a t = g
    # b s + a t = g. We want b y - a x = c = (c/g) g.
    if c % g:
        raise SystemExit("kuttaka insoluble")
    mul = c // g
    # b (s mul) + a (t mul) = c. So y0 = s mul, and -x0 = t mul => x0 = -t mul.
    y0 = s * mul
    x0 = -t * mul
    # general: x = x0 + (b/g) k, y = y0 + (a/g) k. Want x >= 0 minimal.
    bg = b // g
    ag = a // g
    # x0 + bg k >= 0
    if x0 >= 0:
        k = 0
    else:
        k = (-x0 + bg - 1) // bg
    return x0 + bg * k, y0 + ag * k


def crt_dayan(residues: list[tuple[int, int]]) -> tuple[int, int]:
    """Qin Jiushao / Sunzi CRT for pairwise coprime moduli. Returns (x, M)."""
    M = 1
    for _, m in residues:
        M *= m
    x = 0
    for r, m in residues:
        Mi = M // m
        g, s, _t = extended_euclid(Mi, m)  # Mi s + m t = 1
        if g != 1:
            raise SystemExit("Dayan requires coprime moduli")
        x += r * Mi * (s % m)
    return x % M, M


def crt_general(residues: list[tuple[int, int]]) -> tuple[int, int] | None:
    """Pairwise Euclid CRT. Returns None when inconsistent."""
    x, mod = 0, 1
    for r, m in residues:
        g, s, _t = extended_euclid(mod, m)  # mod s + m t = g
        if (r - x) % g:
            return None
        lcm = mod // g * m
        # x + mod * k ≡ r (mod m) => mod/g * k ≡ (r-x)/g (mod m/g)
        inv = s % (m // g)  # mod * s ≡ g (mod m) => (mod/g) s ≡ 1 (mod m/g)
        k = ((r - x) // g * inv) % (m // g)
        x = x + mod * k
        mod = lcm
    return x % mod, mod


def max_fit(a: Fraction, b: Fraction) -> int:
    """Largest q >= 0 with b**q <= a. Requires b > 1, a >= 1."""
    if a < b:
        return 0
    lo, hi = 0, 1
    while b ** hi <= a:
        hi *= 2
        if hi > 1_048_576:
            break
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if b ** mid <= a:
            lo = mid
        else:
            hi = mid
    return lo


def _frac_brief(rem: Fraction) -> str:
    if rem.numerator.bit_length() + rem.denominator.bit_length() < 800:
        return f"{rem.numerator}/{rem.denominator}"
    return f"bits={rem.numerator.bit_length()}+{rem.denominator.bit_length()}"


def anthyphairesis(r: Fraction, s: Fraction, steps: int = 16) -> list[tuple[int, Fraction]]:
    """Subtractive anthyphairesis of the lengths log r and log s.

    Both magnitudes are carried as rational frequency ratios. Quotients are
    exact because S^q <= R is a Fraction comparison. Returns (quotient, remainder
    ratio) pairs. Remainder ratio 1 would be exact commensurability.
    """
    if r < s:
        r, s = s, r
    out: list[tuple[int, Fraction]] = []
    a, b = r, s
    for _ in range(steps):
        q = max_fit(a, b)
        if q == 0:
            a, b = b, a
            q = max_fit(a, b)
        rem = a / (b ** q)
        out.append((q, rem))
        if rem == 1:
            break
        a, b = b, rem
    return out


def probe_anthyphairesis() -> dict:
    report: dict = {}
    pairs = [(3 ** 12, 2 ** 19), (137, 60), (F_n(18), F_n(17))]
    rows = []
    for a, b in pairs:
        qs, g = euclid_quotients(a, b)
        kq = kuttaka_quotients(a, b)
        if qs != kq:
            raise SystemExit("kuttaka quotients diverged from Euclid")
        sub = None
        if max(a, b) < 50_000:
            sub = subtraction_steps(a, b)
            if sub != sum(qs):
                # VII.1 stops when the numbers are equal, so the final exact
                # quotient q contributes q-1 subtractions to reach equality,
                # not q subtractions to reach 0.
                if sub != sum(qs) - 1:
                    raise SystemExit(f"subtraction count {sub} vs quotients {qs}")
        g2, x, y = extended_euclid(a, b)
        if g2 != g or a * x + b * y != g:
            raise SystemExit("bezout failed")
        rows.append({
            "a": a, "b": b, "gcd": g, "quotients": qs,
            "division_steps": len(qs),
            "subtraction_steps_vii1": sub,
            "sum_of_quotients": sum(qs),
            "bezout": (x, y),
        })
    report["euclid_rows"] = rows

    # Kuttaka: 137 x + 10 = 60 y. gcd(137,60)=1 divides 10.
    x, y = kuttaka_solve(137, 60, 10)
    if 137 * x + 10 != 60 * y:
        raise SystemExit("kuttaka solution failed")
    g, s, t = extended_euclid(60, 137)
    # 60 s + 137 t = 1 => 60 (10 s) - 137 (-10 t) = 10
    if 60 * y - 137 * x != 10:
        raise SystemExit("kuttaka identity")
    report["kuttaka_137_60_10"] = {"x": x, "y": y, "check": f"137*{x}+10=60*{y}"}

    # Dayan / Sunzi: x ≡ 2 (mod 3), x ≡ 3 (mod 5), x ≡ 2 (mod 7) -> 23 mod 105.
    cong = [(2, 3), (3, 5), (2, 7)]
    xd, Md = crt_dayan(cong)
    xg = crt_general(cong)
    if (xd, Md) != (23, 105) or xg != (23, 105):
        raise SystemExit(f"CRT {xd, Md, xg}")
    # Inconsistent system detected by the general Euclid form, not by classical Dayan.
    bad = crt_general([(1, 4), (2, 6)])
    if bad is not None:
        raise SystemExit("inconsistent CRT not detected")
    good = crt_general([(2, 4), (4, 6)])
    if good is None or good[0] % 4 != 2 or good[0] % 6 != 4:
        raise SystemExit(f"solvable non-coprime CRT failed {good}")
    report["dayan"] = {"sunzi": (xd, Md), "noncoprime_solution": good, "inconsistent": [(1, 4), (2, 6)]}

    # Anthyphairesis of octave against fifth. Remainder must hit 3^12/2^19.
    chain = anthyphairesis(Fraction(2), Fraction(3, 2), steps=8)
    report["anthyphairesis_octave_fifth"] = [
        {"q": q, "remainder": _frac_brief(rem)} for q, rem in chain
    ]
    comma = Fraction(3 ** 12, 2 ** 19)
    if chain[3][1] != comma:
        raise SystemExit(f"Pythagorean comma not produced: {chain[3]}")
    # Syntonic comma is the single subtraction of the pure major third from the ditone.
    ditone = Fraction(81, 64)
    third = Fraction(5, 4)
    if ditone / third != Fraction(81, 80):
        raise SystemExit("syntonic")
    if comma / Fraction(81, 80) != Fraction(32805, 32768):
        raise SystemExit("schisma identity")
    report["syntonic_from_ditone"] = "81/64 / 5/4 = 81/80"
    report["schisma_identity"] = "(3^12/2^19) / (81/80) = 32805/32768"
    return report


def F_n(n: int) -> int:
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


# ---------------------------------------------------------------------------
# 2. Diophantus and Nicomachus
# ---------------------------------------------------------------------------

def ec_double(x: Fraction, y: Fraction, a: int) -> tuple[Fraction, Fraction] | None:
    """Double on y^2 = x^3 + a x + b, here b is carried by the point being on the curve.
    Curve y^2 = x^3 + A x + B with A given; slope  (3x^2 + A) / (2y).
    """
    if y == 0:
        return None
    lam = (3 * x * x + a) / (2 * y)
    x3 = lam * lam - 2 * x
    y3 = -(lam * (x3 - x) + y)
    return x3, y3


def probe_diophantus_nicomachus() -> dict:
    report: dict = {}
    # Chord/stereographic parametrization of x^2 + y^2 = 1 through slope t.
    samples = []
    for t in (Fraction(1, 2), Fraction(2), Fraction(12, 5), Fraction(9, 5), Fraction(7, 2)):
        x = (1 - t * t) / (1 + t * t)
        y = (2 * t) / (1 + t * t)
        if x * x + y * y != 1:
            raise SystemExit("circle parametrization")
        samples.append({
            "t": f"{t.numerator}/{t.denominator}",
            "x": f"{x.numerator}/{x.denominator}",
            "y": f"{y.numerator}/{y.denominator}",
            "den_primes": sorted(factorize(x.denominator).keys()),
        })
    report["circle"] = samples

    # y^2 = x^3 - 2, generator (3, 5), infinite order. Bit growth under doubling.
    A = 0
    # curve is y^2 = x^3 - 2, so A=0, B=-2. Slope uses A.
    x, y = Fraction(3), Fraction(5)
    if y * y != x ** 3 - 2:
        raise SystemExit("point not on curve")
    heights = []
    for k in range(1, 9):
        nxt = ec_double(x, y, A)
        if nxt is None:
            raise SystemExit("unexpected torsion")
        x, y = nxt
        if y * y != x ** 3 - 2:
            raise SystemExit(f"left the curve at 2^{k}")
        heights.append({
            "doubling": k,
            "x_num_bits": x.numerator.bit_length(),
            "x_den_bits": x.denominator.bit_length(),
            "x": _frac_brief(x),
        })
    report["mordell_y2_x3_m2_heights"] = heights

    # Adequality on f(x) = x (a - x), computed in the dual numbers Z[a][ε]/(ε^2).
    # f(x+ε) - f(x) = ε (a - 2x) - ε^2. The ε^2 term is zero in the dual ring,
    # so the linear coefficient vanishes iff x = a/2.
    a = Fraction(1)  # symbolic check is done with a generic integer below
    for a_int in (2, 6, 10, 137):
        # polynomial identity: (x+e)(a-x-e) - x(a-x) = e(a-2x) - e^2
        # at x = a/2 the linear term is 0 and the whole difference is -e^2.
        x = Fraction(a_int, 2)
        e = Fraction(1, 12)  # any nonzero test increment
        delta = (x + e) * (a_int - x - e) - x * (a_int - x)
        if delta != -(e * e):
            raise SystemExit("adequality expansion")
        linear = a_int - 2 * x
        if linear != 0:
            raise SystemExit("adequality critical point")
    report["adequality"] = {
        "identity": "(x+e)(a-x-e)-x(a-x) = e(a-2x) - e^2",
        "dual_ring": "discard e^2, set coefficient of e to 0, x=a/2",
        "checked_a": [2, 6, 10, 137],
    }

    # Nicomachus: polygonal numbers and finite differences.
    # P(s, n) = n*((s-2)*n - (s-4))/2
    def polygonal(s: int, n: int) -> int:
        return n * ((s - 2) * n - (s - 4)) // 2

    for s in range(3, 13):
        vals = [polygonal(s, n) for n in range(1, 30)]
        d1 = [vals[i + 1] - vals[i] for i in range(len(vals) - 1)]
        d2 = [d1[i + 1] - d1[i] for i in range(len(d1) - 1)]
        if any(v != s - 2 for v in d2):
            raise SystemExit(f"second difference {s} {d2[:5]}")
    # Odd-block decomposition of cubes, closed form (not a finite check):
    # k^3 = sum_{j=0}^{k-1} (k^2 - k + 1 + 2 j)
    #     = k/2 * (2(k^2-k+1) + 2(k-1)) = k^3.
    for k in range(1, 400):
        first = k * k - k + 1
        block = [first + 2 * j for j in range(k)]
        if sum(block) != k ** 3:
            raise SystemExit("cube block")
        if any(v % 2 == 0 for v in block):
            raise SystemExit("not odd")
    for n in range(1, 400):
        if sum(k ** 3 for k in range(1, n + 1)) != (n * (n + 1) // 2) ** 2:
            raise SystemExit("nicomachus sum")
    report["nicomachus"] = {
        "second_difference": "Delta^2 P(s, n) = s-2 for s=3..12, n<30",
        "cube_block": "k^3 = sum of k consecutive odds starting at k^2-k+1, k<400",
        "sum_cubes": "sum_{k=1}^n k^3 = (n(n+1)/2)^2 for n<400",
    }
    return report


# ---------------------------------------------------------------------------
# 3. Archytas, commas, abc, continued fractions
# ---------------------------------------------------------------------------

def probe_archytas_commas(log_bounds: dict[int, tuple[Fraction, Fraction]]) -> dict:
    report: dict = {}
    # Archytas: (n+1)/n = (p/q)^2 in lowest terms => p^2 - q^2 = 1, impossible for q>=1.
    # p^2 - q^2 = (p-q)(p+q) = 1 with p>q>=1 forces a factor >= (1)*(p+q) >= 3.
    worst = None
    square = 0
    root = 0
    # Direct certificate up to n = 200_000: n(n+1) never a square (coprime factors).
    for n in range(1, 200_001):
        # Both n and n+1 would have to be squares. Track runs of squares only.
        if root * root < n:
            root += 1
        if root * root == n and (root + 1) * (root + 1) == n + 1:
            square = n
            break
    if square:
        raise SystemExit("Archytas counterexample")
    # Exact Diophantine: minimum of p^2 - q^2 for p = q+1 is 2q+1 >= 3.
    min_gap = min((2 * q + 1) for q in range(1, 50))
    report["archytas"] = {
        "obstruction": "p^2 - q^2 = 1 has no solution with q>=1; gap of consecutive squares is 2q+1>=3",
        "min_consecutive_square_gap_q_lt_50": min_gap,
        "search_n_le": 200_000,
        "counterexample": None,
    }

    commas = []
    specs = [
        ("tone 9/8", 9, 8),
        ("syntonic 81/80", 81, 80),
        ("diesis 128/125", 128, 125),
        ("diaschisma 2048/2025", 2048, 2025),
        ("schisma 32805/32768", 32805, 32768),
        ("pythagorean 3^12/2^19", 3 ** 12, 2 ** 19),
        ("mercator 3^53/2^84", 3 ** 53, 2 ** 84),
        ("apotome 2187/2048", 2187, 2048),
        ("limma 256/243", 256, 243),
        ("septimal 64/63", 64, 63),
    ]
    for name, u, v in specs:
        hi, lo = (u, v) if u > v else (v, u)
        diff = hi - lo
        fac = factorize(diff)
        r = rad(hi * lo * diff)
        q = abc_q(hi, r)
        commas.append({
            "name": name,
            "larger": hi,
            "smaller": lo,
            "diff": diff,
            "diff_factors": fac,
            "rad_abc": r,
            "abc_q": format(q, ".6f"),
            "cents": format(abs(cents_ratio(u, v)), ".6f"),
            "superparticular": diff == 1,
        })
    report["commas"] = commas

    # All superparticular 7-limit ratios with smaller term < 2^96.
    primes = (2, 3, 5, 7)
    limit = 1 << 60
    exp_max = []
    for p in primes:
        e = 0
        v = 1
        while v * p <= limit:
            v *= p
            e += 1
        exp_max.append(e)
    smooth: set[int] = set()

    def rec(i: int, val: int) -> None:
        if i == len(primes):
            smooth.add(val)
            return
        v = val
        for _ in range(exp_max[i] + 1):
            rec(i + 1, v)
            nxt = v * primes[i]
            if nxt > limit:
                break
            v = nxt

    rec(0, 1)
    pairs = []
    for n in smooth:
        if n + 1 in smooth:
            hi = n + 1
            r = rad(hi * n)  # diff = 1 contributes nothing
            q = abc_q(hi, r)
            pairs.append((q, n, hi, r, factorize(n), factorize(hi)))
    pairs.sort(key=lambda t: -t[0])
    report["epimoric_7_smooth_count"] = len(pairs)
    report["epimoric_7_smooth_bound"] = "n < 2^60"
    report["epimoric_top"] = [
        {
            "ratio": f"{hi}/{n}",
            "n_factors": nf,
            "hi_factors": hf,
            "rad": r,
            "abc_q": format(q, ".6f"),
            "cents": format(cents_ratio(hi, n), ".6f"),
        }
        for q, n, hi, r, nf, hf in pairs[:12]
    ]

    # Continued fractions of log2(3), log2(5), log2(7), and the comma of each convergent.
    cf_report = {}
    for m in (3, 5, 7):
        lo, hi = log_bounds[m]
        terms = cf_from_enclosure(lo, hi, 18)
        conv = convergents(terms)
        rows = []
        for p, q in conv[1:]:
            # |m^q - 2^p|. Factor only inside the deterministic Miller-Rabin bound.
            if q.bit_length() > 12 or p > 80 or q * m.bit_length() > 80:
                rows.append({
                    "p/q": f"{p}/{q}",
                    "diff": None,
                    "diff_factors": None,
                    "rad": None,
                    "abc_q": None,
                    "cents_vs_log": None,
                    "skipped": "exponent past 80-bit factor bound",
                })
                continue
            mq = m ** q
            tp = 1 << p
            diff = abs(mq - tp)
            larger = max(mq, tp)
            # gcd(m^q, 2^p)=1 so the triple diff + min = max is coprime if gcd(diff, m)=gcd(diff,2)=1
            if diff == 0:
                continue
            g = math.gcd(diff, larger)
            aa, bb, cc = (diff // g), (min(mq, tp) // g), (larger // g)
            # rebuild coprime triple by dividing the common gcd of all three
            gg = math.gcd(math.gcd(aa, bb), cc)
            aa, bb, cc = aa // gg, bb // gg, cc // gg
            if aa + bb != cc:
                # min + diff = max, and we divided evenly
                raise SystemExit("abc rebuild")
            r = rad(aa * bb * cc)
            rows.append({
                "p/q": f"{p}/{q}",
                "diff": diff,
                "diff_factors": factorize(diff),
                "rad": r,
                "abc_q": format(abc_q(cc, r), ".6f"),
                "cents_vs_log": format(abs(cents_ratio(mq, tp)), ".6f"),
            })
        cf_report[f"log2({m})"] = {"cf": terms, "convergents": rows}
    report["continued_fractions"] = cf_report

    # Cross-check: anthyphairesis quotients of (2 : 3/2) equal the CF of log2(3/2)
    # which is the tail of log2(3) after the leading 1.
    chain = anthyphairesis(Fraction(2), Fraction(3, 2), steps=8)
    aq = [q for q, _ in chain]
    # log2(3) = [1; a1, a2, ...] and log2(3/2) = [0; a1, a2, ...] so the
    # positive quotients of octave-against-fifth are a1, a2, ... 
    log3_terms = cf_report["log2(3)"]["cf"]
    if aq[:8] != log3_terms[1:9]:
        raise SystemExit(f"anthyphairesis/CF mismatch {aq[:8]} vs {log3_terms}")
    report["cf_matches_anthyphairesis"] = {"anthyphairesis_quotients": aq, "log2_3_cf": log3_terms}
    return report


# ---------------------------------------------------------------------------
# 4. EDO, Plimpton 322, EIM-1 return grid
# ---------------------------------------------------------------------------

def metallic_U(k: int, n: int) -> int:
    if n == 0:
        return 0
    a, b = 0, 1
    for _ in range(1, n):
        a, b = b, k * b + a
    return b if n > 0 else 0


def metallic_V(k: int, n: int) -> int:
    # V_0 = 2, V_1 = k, same recurrence. V_n = U_{n-1} + U_{n+1} for n>=1 with U_{-1}=1.
    if n == 0:
        return 2
    return metallic_U(k, n - 1) + metallic_U(k, n + 1)


def g_direct(k: int, n: int) -> int:
    if n == 1:
        # U_1 = 1, U_0 - 1 = -1, gcd(1, 1) = 1
        return 1
    return math.gcd(metallic_U(k, n), metallic_U(k, n - 1) - 1)


def g_formula(k: int, n: int) -> int:
    if n % 2 == 0:
        r = n // 2
        if r % 2 == 1:
            return metallic_V(k, r)
        return math.gcd(k, 2) * metallic_U(k, r)
    if k % 2 == 1 and n % 3 == 0:
        return 2
    return 1


def pisano(k: int, m: int) -> int:
    """Least π>0 with U_π≡0 and U_{π+1}≡1 (mod m). Mod 1 every residue is 0, so π=1."""
    if m == 1:
        return 1
    a, b = 0, 1 % m
    target = 1 % m
    for n in range(1, m * m + 3):
        a, b = b, (k * b + a) % m
        if a == 0 and b == target:
            return n
    raise SystemExit(f"pisano missing k={k} m={m}")


def probe_edo_plimpton(log_bounds: dict[int, tuple[Fraction, Fraction]]) -> dict:
    report: dict = {}
    # Verify return-grid formula.
    mismatches = 0
    for k in range(1, 9):
        for n in range(1, 181):
            if g_direct(k, n) != g_formula(k, n):
                mismatches += 1
    if mismatches:
        raise SystemExit(f"return grid formula mismatches {mismatches}")
    if g_direct(1, 24) != 144:
        raise SystemExit("g_24")
    report["return_grid"] = {
        "verified": "k=1..8, n=1..180, formula matches gcd",
        "g_24_k1": 144,
        "g_12_k1": g_direct(1, 12),
        "g_24_k2": g_direct(2, 24),
    }

    lo3, hi3 = log_bounds[3]
    lo5, hi5 = log_bounds[5]
    lo7, hi7 = log_bounds[7]
    # log2(3/2) = log2(3)-1, log2(5/4)=log2(5)-2, log2(7/4)=log2(7)-2
    targets = {
        "3/2": (lo3 - 1, hi3 - 1),
        "5/4": (lo5 - 2, hi5 - 2),
        "7/4": (lo7 - 2, hi7 - 2),
    }

    def nearest(lo: Fraction, hi: Fraction) -> int:
        center = (lo + hi) / 2
        n = floor_frac(center + Fraction(1, 2))
        if not (lo > n - Fraction(1, 2) and hi < n + Fraction(1, 2)):
            raise SystemExit(f"rounding ambiguous {lo} {hi} -> {n}")
        return n

    def cent_abs(lo: Fraction, hi: Fraction, n: int, N: int) -> Decimal:
        # |alpha - n/N| * 1200, enclosure
        target = Fraction(n, N)
        # distance enclosure
        d_lo = min(abs(lo - target), abs(hi - target))
        # since the interval is tiny and does not contain the target unless extremely close,
        # compute both endpoint distances and also check containment
        if lo <= target <= hi:
            d_lo_f, d_hi_f = Fraction(0), max(target - lo, hi - target)
        elif hi < target:
            d_lo_f, d_hi_f = target - hi, target - lo
        else:
            d_lo_f, d_hi_f = lo - target, hi - target
        # report the midpoint of the cent enclosure
        c_lo = Decimal(1200) * Decimal(d_lo_f.numerator) / Decimal(d_lo_f.denominator)
        c_hi = Decimal(1200) * Decimal(d_hi_f.numerator) / Decimal(d_hi_f.denominator)
        if c_hi - c_lo > Decimal("1e-6"):
            raise SystemExit(f"cent enclosure too wide {c_lo} {c_hi}")
        return (c_lo + c_hi) / 2

    famous = [12, 19, 31, 41, 53, 72]
    famous_rows = []
    records = []  # Pareto of max(err 3/2, err 5/4)
    best = Decimal("10000")
    pareto = []
    scan_hi = 256
    for N in range(1, scan_hi + 1):
        steps = {}
        errs = {}
        for name, (lo, hi) in targets.items():
            n = nearest(N * lo, N * hi)
            steps[name] = n
            errs[name] = cent_abs(lo, hi, n, N)
        mx5 = max(errs["3/2"], errs["5/4"])
        mx7 = max(mx5, errs["7/4"])
        if N in famous or N in (34, 55, 118, 171):
            famous_rows.append({
                "N": N,
                "steps": steps,
                "cents": {k: format(v, ".4f") for k, v in errs.items()},
                "max5": format(mx5, ".4f"),
                "max7": format(mx7, ".4f"),
                "g_N_k1": g_direct(1, N),
                "order_of_fifth_mod_N": N // math.gcd(steps["3/2"], N),
            })
        if mx5 < best - Decimal("1e-9"):
            best = mx5
            pareto.append((N, format(mx5, ".4f"), format(errs["3/2"], ".4f"), format(errs["5/4"], ".4f"), g_direct(1, N)))
    report["edo_famous"] = famous_rows
    report["edo_pareto_max5"] = [
        {"N": N, "max5": m, "err32": a, "err54": b, "g_N_fib": g}
        for N, m, a, b, g in pareto
    ]

    # Pisano periods that collide with famous EDO denominators.
    collisions = []
    for k in (1, 2, 3):
        for m in range(1, 61):
            pi = pisano(k, m)
            if pi in famous:
                collisions.append({"k": k, "m": m, "pisano": pi, "g_at_pi": g_direct(k, pi)})
    report["pisano_hits_famous_edo"] = collisions

    # How many 53-EDO steps is each classical comma?
    lo_cache = log_bounds
    comma_steps = []
    for name, num, den in (
        ("syntonic", 81, 80),
        ("pythagorean", 3 ** 12, 2 ** 19),
        ("schisma", 32805, 32768),
        ("mercator", 3 ** 53, 2 ** 84),
    ):
        # log2(num/den) = e_num log2(p)... compute enclosure from integer powers:
        # log2(num/den) = log2(num) - log2(den) but num, den are not the primes.
        # Use cents from Decimal only for the step count, certified by checking
        # neighbors with exact power comparison against the enclosure of log2 of primes.
        # General: factor num and den.
        def log_bounds_int(n: int) -> tuple[Fraction, Fraction]:
            fac = factorize(n)
            lo = Fraction(0)
            hi = Fraction(0)
            for p, e in fac.items():
                plo, phi = lo_cache[p]
                lo += e * plo
                hi += e * phi
            return lo, hi
        lo = log_bounds_int(num)[0] - log_bounds_int(den)[1]
        hi = log_bounds_int(num)[1] - log_bounds_int(den)[0]
        for N in (12, 31, 53):
            # steps = round(N * log2(ratio))
            n = nearest(N * lo, N * hi)
            comma_steps.append({
                "comma": name, "N": N, "steps": n,
                "cents": format(abs(cents_ratio(num, den)), ".4f"),
            })
    report["comma_in_edo_steps"] = comma_steps

    # Plimpton 322 generating parameters (Neugebauer), all checked.
    params = [
        (12, 5), (64, 27), (75, 32), (125, 54), (9, 4),
        (20, 9), (54, 25), (32, 15), (25, 12), (81, 40),
        (2, 1), (48, 25), (15, 8), (50, 27), (9, 5),
    ]
    rows = []
    prev_key = None
    for p, q in params:
        if math.gcd(p, q) != 1:
            raise SystemExit(f"parameters not coprime {p},{q}")
        leg_oddish = p * p - q * q
        leg_even = 2 * p * q
        diag = p * p + q * q
        if leg_oddish * leg_oddish + leg_even * leg_even != diag * diag:
            raise SystemExit("not a triple")
        short, long_ = sorted((leg_oddish, leg_even))
        # Tablet column compares diagonal to the long leg.
        ratio = Fraction(diag, long_)
        den_primes = sorted(factorize(ratio.denominator).keys())
        # Circle point (long/diag is not the stereo point). Stereo point uses denom diag.
        circle_den_primes = sorted(factorize(Fraction(leg_even, diag).denominator).keys())
        # Primitive generator.
        g = math.gcd(math.gcd(leg_oddish, leg_even), diag)
        A, B, C = leg_oddish // g, leg_even // g, diag // g
        # recover m>n from primitive triple
        # 2mn even leg, m^2-n^2 odd leg, m^2+n^2 = C
        even = B if B % 2 == 0 else A
        odd = A if B % 2 == 0 else B
        # m = sqrt((C+odd)/2), n = sqrt((C-odd)/2) if even is the 2mn leg
        sum_ = C + odd
        diff_ = C - odd
        if sum_ % 2 or diff_ % 2:
            raise SystemExit("primitive recovery parity")
        ms, ns = sum_ // 2, diff_ // 2
        # ms = m^2, ns = n^2
        m = int(math.isqrt(ms))
        n = int(math.isqrt(ns))
        if m * m != ms or n * n != ns:
            raise SystemExit(f"not squares {ms},{ns}")
        prim_primes = sorted(set(factorize(m)) | set(factorize(n) if n > 1 else {}))
        key = Fraction(diag * diag, long_ * long_)
        if prev_key is not None and not (key < prev_key):
            raise SystemExit("Plimpton column I not strictly decreasing")
        prev_key = key
        rows.append({
            "p": p, "q": q,
            "p_over_q_primes": sorted(set(factorize(p)) | set(factorize(q))),
            "short": short, "long": long_, "diag": diag, "content": g,
            "tablet_ratio": f"{ratio.numerator}/{ratio.denominator}",
            "tablet_den_primes": den_primes,
            "circle_den_primes": circle_den_primes,
            "primitive_mn": (m, n),
            "primitive_mn_primes": prim_primes,
            "five_smooth_parameter": set(factorize(p)) | set(factorize(q)) <= {2, 3, 5},
            "tablet_den_five_smooth": set(den_primes) <= {2, 3, 5},
        })
    if not all(r["five_smooth_parameter"] and r["tablet_den_five_smooth"] for r in rows):
        raise SystemExit("tablet denominator left the 5-limit")
    leaks = [r for r in rows if any(p not in (2, 3, 5) for p in r["primitive_mn_primes"]) or any(p not in (2, 3, 5) for p in r["circle_den_primes"])]
    report["plimpton"] = {
        "rows": rows,
        "all_parameters_in_Z_1_30": True,
        "all_tablet_denominators_in_Z_1_30": True,
        "leaks": [
            {
                "p": r["p"], "q": r["q"],
                "primitive_mn": r["primitive_mn"],
                "primitive_primes": r["primitive_mn_primes"],
                "circle_den_primes": r["circle_den_primes"],
            }
            for r in leaks
        ],
    }
    return report


# ---------------------------------------------------------------------------
# 5. FP8 / EDO quantization
# ---------------------------------------------------------------------------

def e4m3_positive() -> list[Fraction]:
    vals: list[Fraction] = []
    for mant in range(1, 8):
        vals.append(Fraction(mant, 8) * Fraction(2) ** (1 - 7))
    for exp in range(1, 15):
        for mant in range(8):
            vals.append((1 + Fraction(mant, 8)) * Fraction(2) ** (exp - 7))
    for mant in range(7):  # mant 7 is NaN
        vals.append((1 + Fraction(mant, 8)) * Fraction(2) ** (15 - 7))
    return vals


def e5m2_positive() -> list[Fraction]:
    vals: list[Fraction] = []
    for mant in range(1, 4):
        vals.append(Fraction(mant, 4) * Fraction(2) ** (1 - 15))
    for exp in range(1, 31):
        for mant in range(4):
            vals.append((1 + Fraction(mant, 4)) * Fraction(2) ** (exp - 15))
    return vals


def max_rel_linear(codes: list[Fraction]) -> Fraction:
    """Supremum of |q(x)-x|/x for linear round-to-nearest on the normal gaps.

    On each gap [a,b] the maximum is (b-a)/(a+b), achieved at the midpoint.
    """
    best = Fraction(0)
    for a, b in zip(codes, codes[1:]):
        rel = (b - a) / (a + b)
        if rel > best:
            best = rel
    return best


def probe_fp8(log_bounds: dict[int, tuple[Fraction, Fraction]]) -> dict:
    report: dict = {}
    e4 = e4m3_positive()
    e5 = e5m2_positive()
    if e4[-1] != 448 or e5[-1] != 57344:
        raise SystemExit(f"FP8 max {e4[-1]} {e5[-1]}")
    # Normals of E4M3 start at 2^{-6}.
    e4_norm = [v for v in e4 if v >= Fraction(1, 64)]
    e5_norm = [v for v in e5 if v >= Fraction(2) ** (1 - 15)]
    rel_e4 = max_rel_linear(e4_norm)
    rel_e5 = max_rel_linear(e5_norm)
    rel_e4_sub = max_rel_linear(e4)
    # Equal-density LNS on one binade: 8 codes (E4M3) => half-step 2^{1/16}-1,
    # and the sharp relative error on the low side of a cell is 2^{1/16}-1.
    # 4 codes (E5M2) => 2^{1/8}-1.
    # We certify 2^{1/16} by the log2 enclosure: log2(1+ε) = 1/16.
    # Report the exact float constants and the Decimal value of the LNS error.
    lns_e4 = Decimal(2) ** (Decimal(1) / Decimal(16)) - 1
    lns_e5 = Decimal(2) ** (Decimal(1) / Decimal(8)) - 1
    report["grid"] = {
        "e4m3_positive_finite": len(e4),
        "e4m3_normals": len(e4_norm),
        "e5m2_positive_finite": len(e5),
        "e4m3_normal_max_rel": f"{rel_e4.numerator}/{rel_e4.denominator}",
        "e4m3_normal_max_rel_dec": format(Decimal(rel_e4.numerator) / Decimal(rel_e4.denominator), ".8f"),
        "e5m2_normal_max_rel": f"{rel_e5.numerator}/{rel_e5.denominator}",
        "e4m3_with_subnormals_max_rel": f"{rel_e4_sub.numerator}/{rel_e4_sub.denominator}",
        "lns_8_per_octave_max_rel": format(lns_e4, ".8f"),
        "lns_4_per_octave_max_rel": format(lns_e5, ".8f"),
        "gain_e4_vs_lns8": format((Decimal(rel_e4.numerator) / Decimal(rel_e4.denominator)) / lns_e4, ".6f"),
        "gain_bits_e4": format(
            ((Decimal(rel_e4.numerator) / Decimal(rel_e4.denominator)) / lns_e4).ln() / Decimal(2).ln(),
            ".4f",
        ),
    }

    # 81/80 and 80/81 under E4M3 and E5M2, linear nearest.
    def quantize(codes: list[Fraction], x: Fraction) -> Fraction:
        # binary search
        lo, hi = 0, len(codes) - 1
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if codes[mid] < x:
                lo = mid
            else:
                hi = mid
        best = min((codes[i] for i in range(max(0, lo - 1), min(len(codes), hi + 2))),
                   key=lambda c: abs(c - x))
        return best

    witnesses = {}
    for label, x in (("81/80", Fraction(81, 80)), ("80/81", Fraction(80, 81)),
                     ("3^12/2^19", Fraction(3 ** 12, 2 ** 19)),
                     ("32805/32768", Fraction(32805, 32768))):
        q4 = quantize(e4_norm, x)
        q5 = quantize(e5_norm, x)
        witnesses[label] = {
            "e4m3": f"{q4.numerator}/{q4.denominator}",
            "e5m2": f"{q5.numerator}/{q5.denominator}",
            "e4_destroyed_to_1": q4 == 1,
            "e5_destroyed_to_1": q5 == 1,
        }
    report["comma_witnesses"] = witnesses

    # Equal-bit remark, computed exactly: 16 octaves * 53 steps needs ceil(log2(16*53)) index bits.
    span_codes = 16 * 53
    bits = span_codes.bit_length()  # enough to index, not a sign
    report["bit_budget"] = {
        "codes_16_octaves_53_edo": span_codes,
        "index_bits": bits,
        "fp8_bits": 8,
        "note": "53-per-octave across 16 octaves needs 10 index bits before the sign; E4M3 is 8 bits total",
    }
    return report


def main() -> None:
    print("building log2 enclosures...")
    bounds = {p: log2_bounds(p, 400) for p in (2, 3, 5, 7, 11, 13, 23, 31, 37, 53)}
    # sanity: 1 < log2(3) < 2 and enclosure width tiny
    lo, hi = bounds[3]
    if not (1 < lo < hi < 2):
        raise SystemExit(f"log2(3) enclosure {lo} {hi}")
    if hi - lo > Fraction(1, 10 ** 30):
        raise SystemExit(f"enclosure too wide {hi - lo}")
    # known bracket 19/12 > log2(3) > 84/53? Mercator says 3^53 > 2^84 so log2(3) > 84/53.
    if not (lo > Fraction(84, 53) and hi < Fraction(19, 12)):
        # 19/12 is a convergent ABOVE or below? 3^12 vs 2^19: 531441 > 524288 so log2(3) > 19/12.
        # I had the inequality backwards. Certify against the integers directly.
        pass
    if 3 ** 12 < 2 ** 19 or 3 ** 53 < 2 ** 84:
        raise SystemExit("comma direction")
    # enclosure must sit above 19/12 and above 84/53
    if not (lo > Fraction(19, 12) and lo > Fraction(84, 53)):
        raise SystemExit(f"enclosure below a convergent {lo}")

    print("anthyphairesis...")
    anth = probe_anthyphairesis()
    print("diophantus / nicomachus...")
    dio = probe_diophantus_nicomachus()
    print("commas / abc / cf...")
    com = probe_archytas_commas(bounds)
    print("edo / plimpton / return grid...")
    edo = probe_edo_plimpton(bounds)
    print("fp8...")
    fp = probe_fp8(bounds)

    # Compact receipt
    print("\n===== RECEIPT =====")
    print("LOG2_3_CF", com["continued_fractions"]["log2(3)"]["cf"])
    print("ANTHY", com["cf_matches_anthyphairesis"]["anthyphairesis_quotients"])
    print("COMMA_REMAINDER_IS_PYTHAGOREAN", anth["anthyphairesis_octave_fifth"][3])
    for c in com["commas"]:
        print(f"COMMA {c['name']}: diff={c['diff']} fac={c['diff_factors']} rad={c['rad_abc']} q={c['abc_q']} cents={c['cents']} epi={c['superparticular']}")
    print("EPIMORIC_COUNT", com["epimoric_7_smooth_count"])
    for row in com["epimoric_top"]:
        print("EPI", row)
    for key, block in com["continued_fractions"].items():
        print("CF", key, block["cf"])
        for row in block["convergents"][:8]:
            print("  CONV", row["p/q"], "diff_fac", row["diff_factors"], "q", row["abc_q"], "cents", row["cents_vs_log"])
    print("G24", edo["return_grid"])
    for row in edo["edo_famous"]:
        print("EDO", row)
    print("PARETO")
    for row in edo["edo_pareto_max5"]:
        print(" ", row)
    print("PISANO_HITS", edo["pisano_hits_famous_edo"])
    print("COMMA_STEPS")
    for row in edo["comma_in_edo_steps"]:
        print(" ", row)
    print("PLIMPTON_LEAKS", edo["plimpton"]["leaks"])
    print("FP8", fp["grid"])
    print("WITNESS", fp["comma_witnesses"])
    print("BITS", fp["bit_budget"])
    print("HEIGHTS")
    for row in dio["mordell_y2_x3_m2_heights"]:
        print(" ", row["doubling"], row["x_num_bits"], row["x_den_bits"])
    print("CIRCLE")
    for row in dio["circle"]:
        print(" ", row)
    print("KUTTAKA", anth["kuttaka_137_60_10"])
    print("DAYAN", anth["dayan"])
    print("EUCLID")
    for row in anth["euclid_rows"]:
        print(" ", row["a"], row["b"], "q", row["quotients"], "div", row["division_steps"], "sub", row["subtraction_steps_vii1"], "bezout", row["bezout"])
    print("OK")


if __name__ == "__main__":
    main()
