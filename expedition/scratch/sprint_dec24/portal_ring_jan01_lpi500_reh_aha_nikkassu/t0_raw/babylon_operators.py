#!/usr/bin/env python3
"""Exact-rational probes for Old Babylonian igi / Plimpton / YBC / BM / nikkassu.

Modern group language (SO(d), Niven, Gaussian factorization) is labeled as such.
Tablet identities are checked with Fraction only. No float is used inside an
exact claim; float appears only as a hardware-rounding witness.
"""

from __future__ import annotations

import math
from fractions import Fraction
from math import gcd


# Standard Neugebauer–Sachs / Robson generators (p, q) for the 15 rows.
# Integer triple is (p^2 - q^2, 2pq, p^2 + q^2), up to the tablet's own scale.
# Row 11 is scaled by 15 on the tablet (45, 60, 75); the generator is (2, 1).
PLIMPTON_PQ = (
    (12, 5),
    (64, 27),
    (75, 32),
    (125, 54),
    (9, 4),
    (20, 9),
    (54, 25),
    (32, 15),
    (25, 12),
    (81, 40),
    (2, 1),
    (48, 25),
    (15, 8),
    (50, 27),
    (9, 5),
)


def valuation(n: int, p: int) -> int:
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def is_s5(n: int) -> bool:
    if n <= 0:
        return False
    for p in (2, 3, 5):
        v = valuation(n, p)
        n //= p ** v
    return n == 1


def factor_s5(n: int) -> tuple[int, int, int] | None:
    if n <= 0:
        return None
    a, b, c = valuation(n, 2), valuation(n, 3), valuation(n, 5)
    if n // (2 ** a * 3 ** b * 5 ** c) != 1:
        return None
    return a, b, c


def prime_factors(n: int) -> list[int]:
    n = abs(n)
    out = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        out.append(n)
    return out


def minimal_igi(n: int) -> tuple[int, int]:
    """Minimal (rho, k) with n * rho == 60**k. n must lie in S_5."""
    fac = factor_s5(n)
    if fac is None:
        raise ValueError(f"not regular: {n}")
    a, b, c = fac
    # 60^k = 2^(2k) * 3^k * 5^k covers 2^a * 3^b * 5^c.
    k = max((a + 1) // 2, b, c, 0)
    return 60 ** k // n, k


def factor_peel_igi(n: int) -> tuple[int, int, int]:
    """Iterative smooth-factor peel: replace 2,3,5 by table entries 30,20,12.

    Returns (rho, k, peels) with n * rho == 60**k after cancelling trailing
    sexagesimal zeros. This is the factorization method, not a line-by-line
    reading of one clay tablet.
    """
    fac = factor_s5(n)
    if fac is None:
        raise ValueError(f"not regular: {n}")
    rho, k, peels = 1, 0, 0
    while n % 2 == 0:
        n //= 2
        rho *= 30
        k += 1
        peels += 1
    while n % 3 == 0:
        n //= 3
        rho *= 20
        k += 1
        peels += 1
    while n % 5 == 0:
        n //= 5
        rho *= 12
        k += 1
        peels += 1
    if n != 1:
        raise AssertionError(n)
    while k > 0 and rho % 60 == 0:
        rho //= 60
        k -= 1
    return rho, k, peels


def tail_invert(n: int) -> tuple[Fraction, int, int]:
    """Head/tail reciprocal recurrence plus prime peel when the tail is unusable.

    If n = 60*h + t with t in 1..59 regular and t dividing n, look up
    t * rho == 60**a and recurse on the cofactor c = h*rho + 60**(a-1),
    using 1/n = rho / (60 * c). Otherwise peel one factor 2, 3 or 5
    (the doubling step run backwards: igi(n) = 2*igi(n/2), etc.).

    Returns (1/n, tail_splits, prime_peels).
    """
    if n <= 0 or factor_s5(n) is None:
        raise ValueError(n)

    def rec(m: int) -> tuple[Fraction, int, int]:
        if m < 60:
            return Fraction(1, m), 0, 0
        h, t = divmod(m, 60)
        if t != 0 and factor_s5(t) is not None and m % t == 0:
            rho, a = minimal_igi(t)
            c = h * rho + (60 ** (a - 1) if a >= 1 else 0)
            # m * rho == 60 * c
            if m * rho != 60 * c:
                raise AssertionError((m, t, rho, a, c))
            inv_c, ts, ps = rec(c)
            return Fraction(rho, 1) * inv_c / 60, ts + 1, ps
        if m % 2 == 0:
            inv, ts, ps = rec(m // 2)
            return inv / 2, ts, ps + 1
        if m % 3 == 0:
            inv, ts, ps = rec(m // 3)
            return inv / 3, ts, ps + 1
        if m % 5 == 0:
            inv, ts, ps = rec(m // 5)
            return inv / 5, ts, ps + 1
        raise AssertionError(m)

    return rec(n)


def sexagesimal_digits(x: Fraction, places: int) -> tuple[int, ...]:
    """Digits of a nonnegative rational after the sexagesimal point, truncated."""
    if x < 0:
        raise ValueError(x)
    whole = int(x)
    frac = x - whole
    digits = [whole]
    for _ in range(places):
        frac *= 60
        digit = int(frac)
        digits.append(digit)
        frac -= digit
    return tuple(digits)


def matmul(A, B):
    n, p, m = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(m)] for i in range(n)]


def transpose(A):
    return [list(row) for row in zip(*A)]


def eye(n: int):
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def givens(n: int, p: int, q: int, c: Fraction, s: Fraction):
    M = eye(n)
    M[p][p] = c
    M[q][q] = c
    M[p][q] = -s
    M[q][p] = s
    return M


def frobenius_sq(A) -> Fraction:
    return sum(x * x for row in A for x in row)


def max_denom_bits(M) -> int:
    bits = 1
    for row in M:
        for x in row:
            bits = max(bits, x.denominator.bit_length())
    return bits


def sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def pow_34(k: int) -> tuple[int, int]:
    """(3+4i)^k as Gaussian integer. Norm is 5**(2k)."""
    a, b = 1, 0
    for _ in range(k):
        a, b = 3 * a - 4 * b, 4 * a + 3 * b
    return a, b


def ns_quintic(X):
    """One degree-5 odd Newton–Schulz polar step. Scalar check: p(1)=1, p'(1)=p''(1)=0.

    X_new = X @ ((15/8) I - (10/8) G + (3/8) G@G), G = X.T @ X.
    """
    n = len(X[0])
    G = matmul(transpose(X), X)
    G2 = matmul(G, G)
    I = eye(n)
    poly = [
        [
            Fraction(15, 8) * I[i][j] - Fraction(10, 8) * G[i][j] + Fraction(3, 8) * G2[i][j]
            for j in range(n)
        ]
        for i in range(n)
    ]
    return matmul(X, poly)


def float_orth_residual(M) -> float:
    n = len(M)
    Mf = [[float(x) for x in row] for row in M]
    acc = 0.0
    for i in range(n):
        for j in range(n):
            dot = sum(Mf[k][i] * Mf[k][j] for k in range(n))
            acc = max(acc, abs(dot - (1.0 if i == j else 0.0)))
    return acc


def gram(A):
    return matmul(transpose(A), A)


def floor_bits(err: Fraction) -> int:
    """Largest integer b with err <= 2^{-b}. Exact, including when err's numerator is not 1."""
    if err < 0:
        err = -err
    if err == 0:
        raise ValueError("zero error")
    n, d = err.numerator, err.denominator
    b = d.bit_length() - n.bit_length()
    if b < 0:
        return 0
    if (n << b) <= d:
        while (n << (b + 1)) <= d:
            b += 1
    else:
        while b > 0 and (n << b) > d:
            b -= 1
    return b


def section(title: str) -> None:
    print("\n" + "=" * 78)
    print(title)
    print("=" * 78)


def probe_igi() -> None:
    section("1. S_5 reciprocal: minimal igi, factor peel, tail inversion")
    regulars = [n for n in range(1, 60 ** 2 + 1) if is_s5(n)]
    mismatches = 0
    tail_splits = prime_peels = 0
    for n in regulars:
        rho, k = minimal_igi(n)
        assert n * rho == 60 ** k
        rho2, k2, _ = factor_peel_igi(n)
        assert (rho2, k2) == (rho, k)
        inv, ts, ps = tail_invert(n)
        tail_splits += ts
        prime_peels += ps
        if inv != Fraction(1, n):
            mismatches += 1
    print(f"regular n in 1..3600: {len(regulars)}")
    print(f"minimal igi == factor-peel after cancelling trailing ;00 : all {len(regulars)}")
    print(f"tail-invert == 1/n : mismatches {mismatches}; tail splits {tail_splits}, prime peels {prime_peels}")
    # Classical one-place table checks (product is 60, one sexagesimal place).
    # The school reciprocal table pairs each regular argument with a finite
    # sexagesimal reciprocal. Several reciprocals need more than one place
    # (8 -> 0;07,30, 27 -> 0;02,13,20, 32 -> 0;01,52,30).
    school = [2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 25, 27, 30, 32, 36, 40, 45, 48, 50, 54]
    print("school table n -> minimal sexagesimal reciprocal:")
    for n in school:
        rho, k = minimal_igi(n)
        assert n * rho == 60 ** k
        print(f"  {n:3d} -> {sexagesimal_digits(Fraction(rho, 60 ** k), k)}  (k={k})")
    print(f"  {len(school)} arguments, all finite")
    # Attested shape of igi(8) = 0;07,30.
    rho, k = minimal_igi(8)
    assert (rho, k) == (450, 2)
    assert sexagesimal_digits(Fraction(rho, 60 ** k), 2) == (0, 7, 30)
    print(f"igi(8) = {rho}/{60**k} digits {sexagesimal_digits(Fraction(1, 8), 4)} (attested 0;07,30)")
    # 3 is useful here: igi(3)=0;20, and 1/3 is NOT a finite binary.
    print(f"igi(3)={minimal_igi(3)} finite sexagesimal; 3-adic valuation of denom of 1/3 in lowest terms is 1")


def probe_plimpton() -> None:
    section("2. Plimpton 322: terminating (s,1,d) vs unit SO(2) denominators")
    unit_s5_rows = []
    print(f"{'row':>3} {'p':>4} {'q':>3} {'short':>6} {'long':>6} {'diag':>6}  unit_denom_primes   s,d in Z[1/60]")
    for i, (p, q) in enumerate(PLIMPTON_PQ, start=1):
        assert is_s5(p) and is_s5(q) and gcd(p, q) == 1
        short, long_, diag = p * p - q * q, 2 * p * q, p * p + q * q
        assert short * short + long_ * long_ == diag * diag
        # Robson half-difference / half-sum, with the other leg normalized to 1.
        x = Fraction(p, q)
        s = (x - 1 / x) / 2
        d = (x + 1 / x) / 2
        assert d * d - s * s == 1
        assert s.denominator == 1 or is_s5(s.denominator)
        assert is_s5(d.denominator)
        # Unit coordinates. Denominator after reduction divides diag.
        cs = Fraction(long_, diag)
        ss = Fraction(short, diag)
        assert cs * cs + ss * ss == 1
        den_primes = prime_factors(cs.denominator)
        # ss.denominator matches because the two fractions share the reduced hyp.
        unit_ok = is_s5(cs.denominator) and is_s5(ss.denominator)
        if unit_ok:
            unit_s5_rows.append(i)
        print(
            f"{i:3d} {p:4d} {q:3d} {short:6d} {long_:6d} {diag:6d}  "
            f"{den_primes!s:<18}  den(s)={s.denominator} den(d)={d.denominator}"
        )
    print(f"rows whose UNIT (cos,sin) lie in Z[1/60]: {unit_s5_rows} (count {len(unit_s5_rows)})")
    print("all 15 unnormalized (s, 1, d) lie in Z[1/60] x {{1}} x Z[1/60], identity d^2 - s^2 = 1")
    # Row 11 is the 3-4-5 triangle. Tablet scale 15 does not change the unit point.
    c = Fraction(3, 5)
    s = Fraction(4, 5)
    assert c * c + s * s == 1
    print(f"row 11 reduced unit point ({c}, {s}), arctan(4/3) degrees = {math.degrees(math.atan2(4, 3)):.10f}")


def probe_group() -> None:
    section("3. Which primes actually enlarge SO(2) inside the igi ring?")
    # Descent witness: every rational point with reduced denominator in S_5
    # must be k*arctan(4/3) + r*90 degrees. Enumerate the Gaussian family
    # generated by (2+i) and compare to a direct search on small exponents.
    found = []
    for y in range(0, 5):
        for z in range(0, 8):
            for x in range(0, 12):
                D = 2 ** x * 3 ** y * 5 ** z
                if D > 5000:
                    continue
                # A^2 + B^2 = D^2, A,B > 0, gcd(A,B,D)=1.
                B = 1
                while B < D:
                    A2 = D * D - B * B
                    A = int(math.isqrt(A2))
                    if A * A == A2 and A > 0 and gcd(gcd(A, B), D) == 1:
                        g = gcd(A, B)
                        found.append((A // g, B // g, D // g))
                    B += 1
    pts = {tuple(sorted((A, B))) for A, B, _D in found}
    print(f"nontrivial coprime first-quadrant points with hyp | 2^x 3^y 5^z, hyp<=5000: {len(pts)} distinct leg-pairs")
    predicted_legs = set()
    for k in range(1, 9):
        a, b = pow_34(k)
        den = 5 ** k
        g = gcd(gcd(abs(a), abs(b)), den)
        aa, bb, dd = abs(a) // g, abs(b) // g, den // g
        assert aa * aa + bb * bb == dd * dd
        if aa and bb:
            predicted_legs.add(tuple(sorted((aa, bb))))
    extra = pts - predicted_legs
    missing_small = []
    for k in range(1, 9):
        a, b = pow_34(k)
        den = 5 ** k
        if den <= 5000 and tuple(sorted((abs(a), abs(b)))) not in pts:
            missing_small.append(k)
    print(f"extra points outside <(3+4i)> family: {sorted(extra)[:12]} (count {len(extra)})")
    print(f"family members with hyp=5^k<=5000 missing from the search: k={missing_small}")
    hyps = []
    for A, B, D in found:
        g = gcd(gcd(A, B), D)
        hyps.append(D // g)
    print(f"  unique reduced hyps: {sorted(set(hyps))}")
    print(f"  any reduced hyp divisible by 3? {any(h % 3 == 0 for h in hyps)}")
    # Infinite order: (3+4i)^k is never real or imaginary for k>0 (checked),
    # and Niven applies because cos = 3/5 is rational but not in {-1,-1/2,0,1/2,1}.
    real_or_imag = []
    for k in range(1, 30):
        a, b = pow_34(k)
        if a == 0 or b == 0:
            real_or_imag.append(k)
    print(f"(3+4i)^k hits an axis for k=1..29? {real_or_imag or 'no'}")
    niven_exceptional = {Fraction(v) for v in (-1, Fraction(-1, 2), 0, Fraction(1, 2), 1)}
    print(f"cos=3/5 in Niven's rational-cosine list? {Fraction(3, 5) in niven_exceptional}")


def circle_gaps(points: list[tuple[int, int]]) -> tuple[int, float]:
    """Max consecutive gap in degrees for distinct directions (x,y) ≠ (0,0) on a circle.

    Points need not share a denominator. Gap uses atan2 of an exact integer
    cross/dot, then float only to turn that angle into degrees.
    """
    uniq = []
    seen = set()
    for x, y in points:
        g = gcd(abs(x), abs(y))
        if g == 0:
            continue
        key = (x // g, y // g)
        if key not in seen and (key[0] or key[1]):
            seen.add(key)
            uniq.append(key)
    def key_angle(p):
        x, y = p
        # Quadrant order, then cross against +x inside the half.
        if x > 0 and y >= 0:
            q = 0
        elif y > 0 and x <= 0:
            q = 1
        elif x < 0 and y <= 0:
            q = 2
        else:
            q = 3
        return (q, y, -x)  # refined below by true sort

    # Sort by atan2 via cross products (python sort is not given a comparator).
    # Use a high-precision float of atan2 on the reduced integers. Coordinates
    # at our budgets fit well below 2^53 after the gcd reduction for the
    # cyclic family; Gaussian hyps at bit budget 24 are <= 2^24, and atan2
    # of those ints is stable enough that a nonzero integer cross cannot
    # collapse two distinct points (we dedupe exactly above).
    uniq.sort(key=lambda p: math.atan2(p[1], p[0]) % (2 * math.pi))
    if len(uniq) < 2:
        return len(uniq), 360.0
    max_gap = 0.0
    for i in range(len(uniq)):
        x1, y1 = uniq[i]
        x2, y2 = uniq[(i + 1) % len(uniq)]
        cross = x1 * y2 - y1 * x2
        dot = x1 * x2 + y1 * y2
        gap = math.atan2(float(cross), float(dot))
        if gap < 0:
            gap += 2 * math.pi
        max_gap = max(max_gap, gap)
    return len(uniq), max_gap * 180.0 / math.pi


def gaussian_points(bit_budget: int) -> list[tuple[int, int]]:
    pts = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    # m > n > 0, opposite parity, gcd 1, hyp bit length <= budget.
    m = 2
    # hyp = m^2+n^2 >= m^2, so m <= 2^((B)/2) roughly. bit_length(m^2) ~ B.
    m_max = 1 << ((bit_budget + 1) // 2)
    while m <= m_max:
        n_parity = 1 - (m & 1)  # opposite parity: if m odd, n even, and vice versa
        n = n_parity if n_parity > 0 else 2
        # n starts at the least positive opposite-parity integer
        n = 1 if m % 2 == 0 else 2
        while n < m:
            if gcd(m, n) == 1:
                hyp = m * m + n * n
                if hyp.bit_length() <= bit_budget:
                    a = m * m - n * n
                    b = 2 * m * n
                    for sa in (a, -a):
                        for sb in (b, -b):
                            pts.append((sa, sb))
                            pts.append((sb, sa))
                elif m * m + 1 > (1 << bit_budget):
                    break
            n += 2
        m += 1
    return pts


def cyclic_points(bit_budget: int) -> list[tuple[int, int]]:
    """Full group of SO(2, Z[1/5]): k*arctan(4/3) plus quarter-turns."""
    pts = []
    k = 0
    while True:
        den = 5 ** k
        if den.bit_length() > bit_budget:
            break
        a, b = pow_34(k)
        # four quarter-turns and both orientations (k and -k). -k is conjugate.
        for x, y in ((a, b), (a, -b), (-a, b), (-a, -b), (b, a), (b, -a), (-b, a), (-b, -a)):
            pts.append((x, y))
        k += 1
    # Also the pure axes, which are k=0 already included: (1,0) and rotations.
    return pts


def probe_density() -> None:
    section("4. Angular covering vs denominator bit budget")
    print(f"{'B':>4} {'dy_n':>5} {'dy_gap':>8} {'s5_n':>6} {'s5_gap':>10} {'s5_bits/deg':>12} "
          f"{'gz_n':>8} {'gz_gap':>10} {'gz/s5 gap':>10}")
    for B in (4, 8, 12, 16, 20, 24):
        dy = [(1, 0), (0, 1), (-1, 0), (0, -1)]
        n_dy, g_dy = circle_gaps(dy)
        n_s5, g_s5 = circle_gaps(cyclic_points(B))
        n_gz, g_gz = circle_gaps(gaussian_points(B))
        ratio = g_s5 / g_gz if g_gz else float("inf")
        print(
            f"{B:4d} {n_dy:5d} {g_dy:8.3f} {n_s5:6d} {g_s5:10.4f} {B / g_s5:12.3f} "
            f"{n_gz:8d} {g_gz:10.5f} {ratio:10.1f}"
        )
    print("gaps are max consecutive separation in degrees on S^1")
    print("dyadic column is exactly the four axial points at every budget (theorem, not a cutoff)")
    # Hardware: 3/5 is not a binary float.
    c, s = Fraction(3, 5), Fraction(4, 5)
    cf, sf = float(c), float(s)
    print(f"float64 (3/5)^2+(4/5)^2 - 1 = {cf*cf + sf*sf - 1:.3e}")
    print(f"exact (3/5)^2+(4/5)^2 - 1 = {c*c + s*s - 1}")
    axial = 0.0 * 0.0 + 1.0 * 1.0 - 1.0
    print(f"float64 axial 0^2+1^2-1 = {axial}")


def probe_so() -> None:
    section("5. Exact SO(3) and SO(6) frames, Gram probe, float residual")
    c, s = Fraction(3, 5), Fraction(4, 5)
    a2, b2 = pow_34(2)
    c2, s2 = Fraction(a2, 25), Fraction(b2, 25)
    assert c2 * c2 + s2 * s2 == 1
    R3 = matmul(givens(3, 0, 1, c, s), givens(3, 1, 2, c2, s2))
    I3 = eye(3)
    assert matmul(transpose(R3), R3) == I3
    print(f"SO(3) product in planes 01 by (3/5,4/5) and 12 by ({c2},{s2})")
    print(f"  denom bits {max_denom_bits(R3)}; R^T R = I exactly; float64 max |R^T R - I| = {float_orth_residual(R3):.3e}")
    # SO(6): three disjoint plane rotations, then one coupling plane.
    planes = ((0, 1, c, s), (2, 3, c2, s2), (4, 5, c, s), (1, 2, c, s))
    R6 = eye(6)
    for p, q, cc, ss in planes:
        R6 = matmul(R6, givens(6, p, q, cc, ss))
    assert matmul(transpose(R6), R6) == eye(6)
    print(f"SO(6) four-Givens product: denom bits {max_denom_bits(R6)}; exact R^T R = I; "
          f"float64 residual {float_orth_residual(R6):.3e}")
    # 6x3 integer frame. Rational rotation preserves the Gram; float64 does not.
    A = [
        [1, 0, 1],
        [2, 1, 0],
        [0, 2, 1],
        [1, 1, 2],
        [2, 0, 1],
        [1, 2, 2],
    ]
    G = gram(A)
    GA = gram(matmul(R6, A))
    assert GA == G
    Af = [[float(x) for x in row] for row in A]
    R6f = [[float(x) for x in row] for row in R6]
    Gf = matmul(transpose(Af), Af) if False else None
    # float gram residual
    def fgram(M, X):
        MX = [[sum(M[i][k] * X[k][j] for k in range(len(X))) for j in range(len(X[0]))] for i in range(len(M))]
        return [[sum(MX[k][i] * MX[k][j] for k in range(len(MX))) for j in range(len(MX[0]))] for i in range(len(MX[0]))]

    G_exact_f = [[float(x) for x in row] for row in G]
    G_float = fgram(R6f, Af)
    resid = max(abs(G_float[i][j] - G_exact_f[i][j]) for i in range(3) for j in range(3))
    print(f"Gram of integer 6x3 frame: Q A has the same Gram exactly; float64 Gram residual {resid:.3e}")
    # Sign of a Gram invariant cannot flip under this Q.
    # Use det of the 3x3 Gram as a concrete invariant.
    def det3(M):
        return (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )
    print(f"det Gram before = after = {det3(G)} (sign preserved; a real-side sign is not moved)")
    # Repeated multiplication by (3+4i)/5. float64 norm defect stays ~1 ulp; the exact
    # denominator bit-length grows as k*log2(5). Point error is measured against the exact power.
    cf, sf = float(c), float(s)
    fa, fb = 1.0, 0.0
    ea, eb = 1, 0
    print("float64 chain of (3/5, 4/5) versus exact (3+4i)^k / 5^k:")
    for k in range(1, 41):
        fa, fb = fa * cf - fb * sf, fa * sf + fb * cf
        ea, eb = 3 * ea - 4 * eb, 4 * ea + 3 * eb
        if k in (1, 10, 20, 40):
            den = 5 ** k
            point_err = math.hypot(fa - float(Fraction(ea, den)), fb - float(Fraction(eb, den)))
            print(
                f"  k={k:2d}: float |norm^2-1|={fa*fa + fb*fb - 1:.3e}  "
                f"point_err={point_err:.3e}  exact denom bits={den.bit_length()}"
            )


def probe_polar() -> None:
    section("6. Newton–Schulz quintic inside Z[1/10], and where the polar factor leaves it")
    c, s = Fraction(3, 5), Fraction(4, 5)
    Q = [[c, -s], [s, c]]
    assert matmul(transpose(Q), Q) == eye(2)
    Q2 = ns_quintic(Q)
    assert Q2 == Q
    print("exact 5-smooth rotation is a fixed point of the quintic polar step")
    # Scaled seed: singular value 4/5, polar factor is the same rotation, still in the ring.
    X = [[Fraction(4, 5) * c, Fraction(4, 5) * (-s)], [Fraction(4, 5) * s, Fraction(4, 5) * c]]
    print("scaled seed (4/5)*Q, defect = ||X^T X - I||_F^2 and denom bits:")
    for step in range(0, 5):
        G = matmul(transpose(X), X)
        defect = frobenius_sq(sub(G, eye(2)))
        shown = str(defect) if defect.denominator.bit_length() < 20 else f"num/den bits {defect.numerator.bit_length()}/{defect.denominator.bit_length()}"
        print(f"  step {step}: defect={shown}  float={float(defect):.3e}  denom_bits={max_denom_bits(X)}")
        X = ns_quintic(X)
    # Generic seed whose polar factor needs sqrt(101).
    Y = [[Fraction(1), Fraction(1, 5)], [Fraction(0), Fraction(1)]]
    print("generic seed [[1,1/5],[0,1]], det=1, Gram discriminant 101/625:")
    G0 = matmul(transpose(Y), Y)
    # characteristic polynomial λ^2 - tr λ + det. Disc = tr^2 - 4 det.
    tr = G0[0][0] + G0[1][1]
    det = G0[0][0] * G0[1][1] - G0[0][1] * G0[1][0]
    disc = tr * tr - 4 * det
    print(f"  Gram trace {tr}, det {det}, discriminant {disc}")
    assert disc == Fraction(101, 625)
    for step in range(0, 4):
        G = matmul(transpose(Y), Y)
        defect = frobenius_sq(sub(G, eye(2)))
        primes = sorted({p for row in Y for x in row for p in prime_factors(x.denominator)})
        shown = str(defect) if defect.denominator.bit_length() < 20 else f"num/den bits {defect.numerator.bit_length()}/{defect.denominator.bit_length()}"
        print(
            f"  step {step}: defect={shown} float={float(defect):.3e} "
            f"denom_bits={max_denom_bits(Y)} denom_primes={primes}"
        )
        Y = ns_quintic(Y)
    print("finite steps stay in Z[1/2,1/5]; the limit needs sqrt(101), which is not in that ring")


def probe_sqrt() -> None:
    section("7. YBC 7289 numeral vs two-sided bracket vs linear al-Kashi model vs NS")
    ybc = Fraction(1) + Fraction(24, 60) + Fraction(51, 3600) + Fraction(10, 216000)
    assert ybc == Fraction(30547, 21600)
    # Second Heron iterate from 3/2.
    x = Fraction(3, 2)
    x = (x + Fraction(2) / x) / 2  # 17/12
    assert x == Fraction(17, 12)
    x = (x + Fraction(2) / x) / 2
    assert x == Fraction(577, 408)
    digits = sexagesimal_digits(x, 6)
    print(f"YBC attested 1;24,51,10 = {ybc}")
    print(f"Heron_2(3/2) = 577/408 = {x}, sexagesimal digits {digits}")
    print(f"three-place truncation equals the tablet? {digits[:4] == (1, 24, 51, 10)}")
    err_ybc = ybc - Fraction(577, 408)  # not the comparison to sqrt
    # Compare both to a tight bracket instead of float sqrt.
    # High Heron iterate as a stand-in upper/lower certificate.
    hi = Fraction(577, 408)
    lo = Fraction(2) / hi
    assert lo < ybc < hi or ybc < lo
    # ybc is the truncation, so it sits slightly below 577/408 and we test against sqrt by the bracket (lo, hi).
    print(f"bracket around Heron_2: [{lo}, {hi}], width {hi - lo}")
    print(f"tablet vs 577/408: tablet - heron = {ybc - Fraction(577, 408)}")
    print(f"tablet is below the Heron upper bound 577/408? {ybc < Fraction(577, 408)}")
    print(f"tablet is above the companion lower bound 2/(577/408)? {ybc > lo}")
    # If the tablet falls inside (lo, hi) it is a truncation of a value already inside a certified bracket.
    print(f"tablet lies inside the Heron_2 bracket? {lo < ybc < hi}")

    print("two-sided bracket b<-(a+b)/2, a<-2/b, start a=4/3, b=3/2:")
    a, b = Fraction(4, 3), Fraction(3, 2)
    assert a * b == 2 and a < b
    print(f"  step 0: width={b - a} certified_bits={floor_bits(b - a)} (this is the 2.58-bit seed)")
    prev_bits = floor_bits(b - a)
    for step in range(1, 7):
        b = (a + b) / 2
        a = Fraction(2) / b
        width = b - a
        assert a * a < 2 < b * b and width.numerator == 1
        bits = floor_bits(width)
        print(
            f"  step {step}: width={width} certified_bits={bits}  "
            f"denom_bits(b)={b.denominator.bit_length():4d}  bit ratio {bits / prev_bits:.3f}"
        )
        prev_bits = bits

    print("float64 bracket from the same seed (rounding witness, not a certificate):")
    af, bf = 4.0 / 3.0, 1.5
    for step in range(1, 8):
        bf = (af + bf) / 2.0
        af = 2.0 / bf
        width = bf - af
        product = af * bf
        print(f"  step {step}: width={width:.3e}  a*b-2={product - 2:.3e}")

    # Halley, labeled as a later order-3 method, not as an OB procedure and not as al-Kashi.
    print("Halley order-3 on sqrt(2), exact Fraction, from 3/2 (comparison method, not a tablet):")
    h = Fraction(3, 2)
    prev = None
    for step in range(1, 5):
        h2 = h * h
        h = h * (h2 + 6) / (3 * h2 + 2)  # N=2
        resid = abs(h * h - 2)
        bits = floor_bits(resid)
        ratio = (bits / prev) if prev else float("nan")
        print(f"  step {step}: |h^2-2| bits={bits}  ratio {ratio:.3f}  denom_bits={h.denominator.bit_length()}")
        prev = bits

    # al-Kashi model: fixed-point iteration for the triple-angle shape, rational root.
    # Historical sin(1°) map is g(x)=(sin3° + 4 x^3)/3, and g'(sin1°)=4 sin^2(1°)≈2^{-9.68}.
    # Here the fixed point is the rational 1/57, and g'(1/57)=4/3249 exactly.
    r_star = Fraction(1, 57)
    s_coef = 3 * r_star - 4 * r_star ** 3
    gprime = 4 * r_star * r_star
    print(f"al-Kashi-shaped map g(x)=(s+4x^3)/3 with exact fixed point {r_star}")
    print(f"  g'={gprime} = 4/3249, -log2(g')≈{-math.log2(float(gprime)):.4f} bits/step (linear; the cubic is the equation)")
    xk = Fraction(1, 50)
    prev_err = floor_bits(abs(xk - r_star))
    print(f"  step 0: certified_bits={prev_err} from seed 1/50")
    for step in range(1, 6):
        xk = (s_coef + 4 * xk * xk * xk) / 3
        err = abs(xk - r_star)
        bits = floor_bits(err)
        print(
            f"  step {step}: certified_bits={bits}  gain {bits - prev_err}  "
            f"denom_bits={xk.denominator.bit_length()}  (exact fraction, no truncation)"
        )
        prev_err = bits
    # Fixed working precision: truncate to a growing dyadic grid. This is the
    # cost model of a sexagesimal scribe, or of a fixed-width register.
    xk = Fraction(1, 50)
    prec = 16
    print("same map, truncated to a dyadic grid that grows by 12 bits each step:")
    for step in range(1, 6):
        xk = (s_coef + 4 * xk * xk * xk) / 3
        prec += 12
        scale = 1 << prec
        xk = Fraction(round(xk * scale), scale)
        bits = floor_bits(abs(xk - r_star))
        print(f"  step {step}: certified_bits={bits}  work_bits={prec}  denom_bits={xk.denominator.bit_length()}")

    print("quintic NS toward 1 from 9/10 (0 variable divisions; polynomial degree 5, convergence order 3):")
    y = Fraction(9, 10)
    prev = None
    for step in range(1, 5):
        y2 = y * y
        y = y * (Fraction(15, 8) + y2 * (Fraction(-10, 8) + Fraction(3, 8) * y2))
        err = abs(1 - y)
        bits = floor_bits(err)
        ratio = (bits / prev) if prev else float("nan")
        print(f"  step {step}: certified_bits={bits}  ratio {ratio:.3f}  denom_bits={y.denominator.bit_length()}")
        prev = bits
    yf = 0.9
    print("same map in float64 (stalls at the 53-bit mantissa):")
    for step in range(1, 5):
        y2 = yf * yf
        yf = yf * (1.875 + y2 * (-1.25 + 0.375 * y2))
        err = abs(1.0 - yf)
        print(f"  step {step}: err={err:.3e} bits={-math.log2(err):.2f}")


def probe_cut_paste() -> None:
    section("8. BM 13901 cut-and-paste, cubic normal form, nikkassu balance")
    # BM 13901 #1: area plus side equals 0;45, side 0;30.
    # x^2 + x = 3/4. Complete the square. Geometric reading: split the added
    # rectangle x by 1 into two strips x by 1/2 and fill a 1/2 by 1/2 corner.
    target = Fraction(45, 60)
    half = Fraction(1, 2)
    completed = target + half * half
    assert completed == 1
    side = 1 - half  # positive root of (x+1/2)^2 = 1
    assert side == Fraction(1, 2)
    assert side * side + side == target
    print(f"BM 13901 #1: x^2 + x = {target}, (x+1/2)^2 = {completed}, x = {side}")
    # BM 13901 #2: area minus side equals 14,30 sexagesimal = 870, side 30.
    target2 = 14 * 60 + 30
    # (x - 1/2)^2 = target + 1/4
    completed2 = Fraction(target2) + Fraction(1, 4)
    # 870 + 1/4 = 3481/4, sqrt is 59/2, x = 59/2 + 1/2 = 30.
    assert completed2 == Fraction(3481, 4)
    side2 = Fraction(59, 2) + Fraction(1, 2)
    assert side2 == 30
    assert side2 * side2 - side2 == target2
    print(f"BM 13901 #2: x^2 - x = {target2}, (x-1/2)^2 = {completed2}, x = {side2}")

    # General reduction ax^3 + bx^2 = c  ->  y^3 + y^2 = c a^2 / b^3, y = (a/b) x.
    # Concrete hit on the n^3+n^2 table: 2 x^3 + x^2 = 9, y=2x, y^3+y^2=36=3^3+3^2.
    a_coef, b_coef, c_coef = 2, 1, 9
    d = Fraction(c_coef * a_coef * a_coef, b_coef ** 3)
    table = {n: n ** 3 + n ** 2 for n in range(1, 31)}
    hits = [n for n, val in table.items() if val == d]
    assert hits == [3]
    y = hits[0]
    x = Fraction(y * b_coef, a_coef)
    assert a_coef * x ** 3 + b_coef * x ** 2 == c_coef
    print(f"cubic {a_coef}x^3 + {b_coef}x^2 = {c_coef} -> y^3+y^2 = {d}, table hit y={y}, x={x}")
    print(f"n^3+n^2 table checked for n=1..30; identity is 1-parameter and exact")

    # Ur III balance STRUCTURE, schematic integers, not a claimed museum transliteration.
    # sag-nig-ga = zi-ga + la2-ia3.  diri would be the opposite sign.
    sag = 150  # capital charge: opening 100 plus receipt 50
    zi_rations, zi_seed = 30, 40
    zi = zi_rations + zi_seed
    la = 80
    assert sag - zi - la == 0
    # Audit invariance: a matched receipt and expenditure of q cancels in the balance.
    q = 10
    assert (sag + q) - (zi + q) - la == 0
    # A one-sided fake expenditure is detected.
    assert sag - (zi + q) - la == -q
    # Hypergraph incidence: store --30--> rations, store --40--> seed,
    # and the closing stock is the remaining boundary leaf.
    # Signed divergence at the store, with opening capital as a boundary source:
    # source +150, edge to rations -30, edge to seed -40, closing leaf -80.
    divergence_store = 150 - 30 - 40 - 80
    divergence_rations = 30
    divergence_seed = 40
    divergence_closing = 80
    # Internal cancellation once every head and tail is counted: sources sum to sinks.
    assert divergence_store == 0
    assert divergence_rations + divergence_seed + divergence_closing == sag
    print(f"nikkassu identity sag {sag} - zi {zi} - la {la} = 0; matched q={q} leaves it 0; one-sided q leaves {-q}")
    print("two commodities do not cancel each other: barley residual and silver residual are separate coordinates")
    barley_res = sag - zi - la
    silver_sag, silver_zi, silver_la = 20, 12, 8
    silver_res = silver_sag - silver_zi - silver_la
    assert (barley_res, silver_res) == (0, 0)


def probe_rns() -> None:
    section("9. RNS channel vs exact Z[1/5] (kernels-style modular exactness)")
    moduli = [7, 11, 13, 17, 19, 23, 29, 31]
    P = 1
    for m in moduli:
        P *= m
    print(f"moduli {moduli}, product P={P} ({P.bit_length()} bits)")
    # Integer components of (3+4i)^k fit in (-P/2, P/2) only while 5^k is smaller than that.
    max_k = 0
    for k in range(0, 40):
        a, b = pow_34(k)
        if max(abs(a), abs(b)) < P // 2:
            max_k = k
        else:
            break
    print(f"(3+4i)^k components reconstruct in this RNS for k<= {max_k}; 5^{max_k}.bit_length={ (5**max_k).bit_length() }")
    # Past that, the residue is not the integer.
    k_fail = max_k + 1
    a, b = pow_34(k_fail)
    a_res = a % P
    if a_res > P // 2:
        a_res -= P
    print(f"k={k_fail}: true a={a}, RNS signed residue={a_res}, equal? {a_res == a}")
    # Modular inverse of the denominator gives a residue, not the rational 3/5.
    inv5 = pow(5, -1, P)
    fake = (3 * inv5) % P
    print(f"(3 * inv(5)) mod P = {fake}, which is not the rational 3/5")
    print(f"distance from fake*{1} to nearest integer multiple: 3/5 = {(Fraction(3, 5))}, residue/P = {Fraction(fake, P)}")
    # Mixed exponent note: storing (a,b) in RNS plus a separate power k recovers the rational
    # exactly for k<=max_k, and the bit cost of the residues is fixed while k is an extra log counter.
    print(f"hybrid (RNS mantissa + exponent k) exact on this modulus set only for k<= {max_k}")


def main() -> None:
    probe_igi()
    probe_plimpton()
    probe_group()
    probe_density()
    probe_so()
    probe_polar()
    probe_sqrt()
    probe_cut_paste()
    probe_rns()
    print("\nALL ASSERTIONS PASSED")


if __name__ == "__main__":
    main()
