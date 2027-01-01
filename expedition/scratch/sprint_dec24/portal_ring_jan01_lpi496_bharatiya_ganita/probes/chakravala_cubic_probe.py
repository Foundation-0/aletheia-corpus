#!/usr/bin/env python3
"""Exact integer probes for LPI-496 ganita-number-algebra.

Classical operators, in their own terms, then typed collisions.

Bhāvanā: Brahmagupta, Brāhmasphuṭasiddhānta (628 CE), ch. 18, varga-prakṛti,
samāsa and antara. If x_i^2 - N y_i^2 = k_i then
  (x1 x2 ± N y1 y2)^2 - N (x1 y2 ± y1 x2)^2 = k1 k2.

Cakravāla: Jayadeva, quoted by Udayadivākara, Sundarī (1073 CE); Bhāskara II,
Bījagaṇita (ca. 1150 CE). From x^2 - N y^2 = k choose positive m ≡ class
(mod |k|/gcd) minimising |m^2 - N|, then
  x' = (x m + N y) / |k|,  y' = (x + y m) / |k|,  k' = (m^2 - N) / k.
This is not an expansion of the regular continued fraction. Selenius (1975)
identified it with a semi-regular continued fraction; that identification is
modern and is not claimed as a 12th-century statement.

There is no attested cubic cakravāla. The cubic routines below are modern
typed analogues and are labelled as such.

Kuṭṭaka: Āryabhaṭa, Āryabhaṭīya (499 CE), Gaṇitapāda 32–33; Bhāskara I,
Āryabhaṭīya-bhāṣya (629 CE), the vallī column. Successive vallī on
simultaneous congruences is mixed-radix reconstruction, the same shape as
Garner, not the explicit sum x = Σ r_i M_i y_i.

All arithmetic is Python int or fractions.Fraction. No floats.
"""

from __future__ import annotations

import json
from fractions import Fraction
from math import gcd, isqrt


# ---------------------------------------------------------------------------
# Quadratic bhāvanā and cakravāla
# ---------------------------------------------------------------------------

def bhavana(x1: int, y1: int, x2: int, y2: int, N: int, sign: int = 1) -> tuple[int, int]:
    """samāsa (sign=+1) or antara (sign=-1)."""
    if sign not in (1, -1):
        raise ValueError("sign")
    return (x1 * x2 + sign * N * y1 * y2, x1 * y2 + sign * y1 * x2)


def bhavana_norm(x: int, y: int, N: int) -> int:
    return x * x - N * y * y


def chakravala_rows(N: int, limit: int = 10000) -> list[tuple[int, int, int, int]]:
    """Rows (x, y, k, m) through the first |k|=1.

    m is 0 on the seed row. m on later rows is the multiplier just used.
    Raises ValueError if a step fails to divide or the norm identity breaks.
    """
    if N < 2 or isqrt(N) * isqrt(N) == N:
        raise ValueError("N must be positive and nonsquare")
    root = isqrt(N)
    x = root + 1 if abs((root + 1) ** 2 - N) < abs(root * root - N) else root
    y = 1
    k = x * x - N * y * y
    rows: list[tuple[int, int, int, int]] = [(x, y, k, 0)]
    seen = {(x, y, k)}
    for _ in range(limit):
        if k in (1, -1):
            return rows
        absk = abs(k)
        g = gcd(y, absk)
        if (-x) % g != 0:
            raise ValueError(f"congruence insoluble N={N} g={g}")
        step = absk // g
        y1 = (y // g) % step
        rhs = ((-x) // g) % step
        inv = pow(y1, -1, step)
        m0 = (rhs * inv) % step
        t = (root - m0) // step
        cands = []
        for dt in range(-3, 7):
            m = m0 + (t + dt) * step
            if m > 0:
                cands.append(m)
        if not cands:
            cands = [m0 + step if m0 == 0 else m0]
        m = min(cands, key=lambda m: (abs(m * m - N), abs(m - root), -m))
        if (x + y * m) % absk != 0 or (x * m + N * y) % absk != 0:
            raise ValueError(f"division failed N={N}")
        x2 = (x * m + N * y) // absk
        y2 = (x + y * m) // absk
        k2 = (m * m - N) // k
        if x2 * x2 - N * y2 * y2 != k2:
            raise ValueError(f"norm broke N={N}")
        x, y, k = x2, y2, k2
        key = (x, y, k)
        if key in seen:
            raise ValueError(f"cycle N={N}")
        seen.add(key)
        rows.append((x, y, k, m))
    raise ValueError(f"limit N={N}")


def chakravala_plus(N: int) -> dict:
    """Composition count to x^2 - N y^2 = +1.

    If the first |k|=1 row has k=-1, one samāsa self-composition
    (x^2 + N y^2, 2 x y) produces norm +1. The seed row is not a step.
    """
    rows = chakravala_rows(N)
    x, y, k, _m = rows[-1]
    comps = len(rows) - 1
    ms = [r[3] for r in rows[1:]]
    peak = max(abs(r[0]).bit_length() for r in rows)
    if k == -1:
        comps += 1
        x, y = x * x + N * y * y, 2 * x * y
        k = x * x - N * y * y
        peak = max(peak, abs(x).bit_length())
    if k != 1:
        raise ValueError(f"failed to reach +1 N={N} k={k}")
    return {
        "x": x,
        "y": y,
        "compositions": comps,
        "rows_to_pm1": len(rows),
        "sum_bitlen_m": sum(abs(m).bit_length() for m in ms),
        "sum_m": sum(ms),
        "peak_bits": peak,
        "final_bits": abs(x).bit_length(),
    }


def cf_plus(N: int, limit: int = 20000) -> dict:
    """Regular continued fraction of sqrt(N) until the first convergent of norm +1.

    `index` is the 0-based convergent index (a_0 is index 0).
    `quotients` is index+1, the number of partial quotients issued.
    """
    root = isqrt(N)
    s, t = 0, 1
    h0, h1 = 0, 1
    k0, k1 = 1, 0
    sum_bit_a = 0
    sum_a = 0
    first_pm = None
    for i in range(limit):
        a = (root + s) // t
        h = a * h1 + h0
        k = a * k1 + k0
        norm = h * h - N * k * k
        sum_bit_a += abs(a).bit_length()
        sum_a += a
        if first_pm is None and norm in (1, -1):
            first_pm = i
        if norm == 1:
            return {
                "x": h,
                "y": k,
                "index": i,
                "quotients": i + 1,
                "index_first_pm1": first_pm,
                "sum_bitlen_a": sum_bit_a,
                "sum_a": sum_a,
                "final_bits": h.bit_length(),
            }
        h0, h1 = h1, h
        k0, k1 = k1, k
        s = a * t - s
        t = (N - s * s) // t
        if t == 0:
            break
    raise ValueError(f"CF failed N={N}")


def sweep_quadratic(lo: int = 2, hi: int = 1000) -> dict:
    ratios_index = []
    ratios_quot = []
    bitwork_pairs = []
    slower = []
    seed_already = []
    famous = {}
    disagree = []
    nonsquare = 0
    sum_ch = 0
    sum_cf_index = 0
    sum_cf_quot = 0
    height_mismatch = 0
    for N in range(lo, hi + 1):
        if isqrt(N) * isqrt(N) == N:
            continue
        nonsquare += 1
        ch = chakravala_plus(N)
        cf = cf_plus(N)
        if ch["x"] != cf["x"] or ch["y"] != cf["y"]:
            disagree.append(N)
        if ch["final_bits"] != cf["final_bits"]:
            height_mismatch += 1
        if ch["compositions"] == 0:
            seed_already.append(N)
        else:
            bitwork_pairs.append((ch["sum_bitlen_m"], cf["sum_bitlen_a"], N))
            ratio_i = Fraction(cf["index"], ch["compositions"])
            ratio_q = Fraction(cf["quotients"], ch["compositions"])
            ratios_index.append((ratio_i, N))
            ratios_quot.append((ratio_q, N))
            if ch["compositions"] > cf["index"]:
                slower.append(N)
            sum_ch += ch["compositions"]
            sum_cf_index += cf["index"]
            sum_cf_quot += cf["quotients"]
        if N in (61, 109, 661, 991):
            famous[str(N)] = {
                "ch_compositions_to_plus": ch["compositions"],
                "cf_index_of_plus": cf["index"],
                "cf_quotients": cf["quotients"],
                "cf_index_first_pm1": cf["index_first_pm1"],
                "ratio_index_over_ch": str(ratio_i),
                "ratio_quot_over_ch": str(ratio_q),
                "final_bits_agree": ch["final_bits"],
                "ch_peak_bits": ch["peak_bits"],
                "ch_sum_bitlen_m": ch["sum_bitlen_m"],
                "cf_sum_bitlen_a": cf["sum_bitlen_a"],
                "x_bits": ch["final_bits"],
                "y": str(ch["y"]),
                "x": str(ch["x"]),
                "norm_ok": ch["x"] * ch["x"] - N * ch["y"] * ch["y"] == 1,
            }
    ratios_index.sort()
    ratios_quot.sort()
    mid = len(ratios_index) // 2
    def median(xs):
        return xs[mid][0]
    bit_ch = sum(p[0] for p in bitwork_pairs)
    bit_cf = sum(p[1] for p in bitwork_pairs)
    return {
        "nonsquare_count": nonsquare,
        "solution_disagreements": disagree,
        "height_mismatches": height_mismatch,
        "ch_slower_than_cf_index": slower,
        "seed_already_plus_one": seed_already,
        "sum_ch_compositions": sum_ch,
        "sum_cf_index": sum_cf_index,
        "sum_cf_quotients": sum_cf_quot,
        "mean_ratio_index_over_ch": str(Fraction(sum_cf_index, sum_ch)),
        "mean_ratio_quot_over_ch": str(Fraction(sum_cf_quot, sum_ch)),
        "median_ratio_index": str(median(ratios_index)),
        "median_ratio_quot": str(median(ratios_quot)),
        "min_ratio_index": {"ratio": str(ratios_index[0][0]), "N": ratios_index[0][1]},
        "max_ratio_index": {"ratio": str(ratios_index[-1][0]), "N": ratios_index[-1][1]},
        "sum_bitlen_m": bit_ch,
        "sum_bitlen_a": bit_cf,
        "bitwork_ratio_cf_over_ch": str(Fraction(bit_cf, bit_ch)),
        "famous": famous,
    }


# ---------------------------------------------------------------------------
# Cubic orders. Modern analogues, not attested cakravāla.
# θ^3 = A θ^2 + B θ + C.  Minimal polynomial t^3 - A t^2 - B t - C.
# ---------------------------------------------------------------------------

def disc_cubic(A: int, B: int, C: int) -> int:
    """Discriminant of t^3 + a t^2 + b t + c with a=-A, b=-B, c=-C."""
    a, b, c = -A, -B, -C
    return 18 * a * b * c - 4 * a ** 3 * c + a * a * b * b - 4 * b ** 3 - 27 * c * c


def mul_cubic(p, q, A: int, B: int, C: int):
    x1, y1, z1 = p
    x2, y2, z2 = q
    c3 = y1 * z2 + z1 * y2
    c4 = z1 * z2
    x = x1 * x2 + c3 * C + c4 * (A * C)
    y = x1 * y2 + y1 * x2 + c3 * B + c4 * (C + A * B)
    z = x1 * z2 + y1 * y2 + z1 * x2 + c3 * A + c4 * (B + A * A)
    return (x, y, z)


def norm_cubic(p, A: int, B: int, C: int) -> int:
    """Determinant of multiplication by p. Equals the field norm."""
    cols = [
        mul_cubic(p, (1, 0, 0), A, B, C),
        mul_cubic(p, (0, 1, 0), A, B, C),
        mul_cubic(p, (0, 0, 1), A, B, C),
    ]
    a11, a21, a31 = cols[0]
    a12, a22, a32 = cols[1]
    a13, a23, a33 = cols[2]
    return (
        a11 * (a22 * a33 - a23 * a32)
        - a12 * (a21 * a33 - a23 * a31)
        + a13 * (a21 * a32 - a22 * a31)
    )


def trace_cubic(p, A: int, B: int, C: int) -> int:
    cols = [
        mul_cubic(p, (1, 0, 0), A, B, C),
        mul_cubic(p, (0, 1, 0), A, B, C),
        mul_cubic(p, (0, 0, 1), A, B, C),
    ]
    return cols[0][0] + cols[1][1] + cols[2][2]


def content3(p) -> int:
    return gcd(gcd(abs(p[0]), abs(p[1])), abs(p[2]))


def height3(p) -> int:
    return max(abs(p[0]), abs(p[1]), abs(p[2]))


def bits3(p) -> int:
    return max(abs(v).bit_length() for v in p)


def sturm_real_roots(A: int, B: int, C: int) -> int:
    """Number of distinct real roots of t^3 - A t^2 - B t - C via Sturm."""
    # Integer Sturm chain using pseudo-remainders, signs only.
    # f0 = (1, -A, -B, -C) highest degree first
    # f1 = (3, -2A, -B)
    def neg_rem(f, g):
        # return -remainder of f divided by g, as coefficient tuples, trimmed
        f = list(f)
        g = list(g)
        while f and f[0] == 0:
            f.pop(0)
        while g and g[0] == 0:
            g.pop(0)
        if not g:
            return (0,)
        while len(f) >= len(g):
            # leading cancellation over Z: scale f by lead(g), g-shift by lead(f)
            lf, lg = f[0], g[0]
            shift = len(f) - len(g)
            # f := lg*f - lf * g * t^shift
            nf = [lg * c for c in f]
            for i, c in enumerate(g):
                nf[i + shift] -= lf * c
            f = nf
            while f and f[0] == 0:
                f.pop(0)
            if not f:
                return (0,)
        # remainder is f; Sturm wants -remainder
        return tuple(-c for c in f)

    f0 = (1, -A, -B, -C)
    f1 = (3, -2 * A, -B)
    chain = [f0, f1]
    for _ in range(4):
        nxt = neg_rem(chain[-2], chain[-1])
        if nxt == (0,) or all(c == 0 for c in nxt):
            break
        chain.append(nxt)

    def lead_sign_at(poly, at_pos_inf: bool) -> int:
        p = list(poly)
        while p and p[0] == 0:
            p.pop(0)
        if not p:
            return 0
        sgn = 1 if p[0] > 0 else -1
        if not at_pos_inf and (len(p) - 1) % 2 == 1:
            sgn = -sgn
        return sgn

    def variations(at_pos_inf: bool) -> int:
        signs = [lead_sign_at(p, at_pos_inf) for p in chain]
        signs = [s for s in signs if s != 0]
        return sum(1 for i in range(len(signs) - 1) if signs[i] * signs[i + 1] < 0)

    # roots = V(-inf) - V(+inf)
    return variations(False) - variations(True)


def irreducible(A: int, B: int, C: int) -> bool:
    if C == 0:
        return False
    # rational root theorem: integer root divides C
    divs = []
    c = abs(C)
    d = 1
    while d * d <= c:
        if c % d == 0:
            divs.append(d)
            if d * d != c:
                divs.append(c // d)
        d += 1
    for r in divs:
        for s in (r, -r):
            if s ** 3 - A * s * s - B * s - C == 0:
                return False
    return True


def unit_rank(real_roots: int) -> int:
    """Dirichlet: rank = r1 + r2 - 1. For a cubic, r2 = (3-r1)/2."""
    if real_roots not in (1, 3):
        raise ValueError(real_roots)
    r2 = (3 - real_roots) // 2
    return real_roots + r2 - 1


def enum_units(A, B, C, H: int) -> list[tuple[int, int, int]]:
    """All (x,y,z) with height ≤ H, content 1, norm ±1, lexicographically > 0.

    ±1 themselves are excluded. Both an element and its inverse may appear.
    """
    found = []
    for x in range(-H, H + 1):
        for y in range(-H, H + 1):
            for z in range(-H, H + 1):
                if x == 0 and y == 0 and z == 0:
                    continue
                if max(abs(x), abs(y), abs(z)) == 0:
                    continue
                if content3((x, y, z)) != 1:
                    continue
                # skip the torsion units ±1
                if y == 0 and z == 0 and abs(x) == 1:
                    continue
                nrm = norm_cubic((x, y, z), A, B, C)
                if nrm in (1, -1):
                    found.append((x, y, z))
    found.sort(key=lambda p: (height3(p), bits3(p), p))
    return found


def pow_unit(p, exp: int, A, B, C):
    if exp == 0:
        return (1, 0, 0)
    base = p
    if exp < 0:
        # inverse = adjoint / norm, and norm is ±1 so inverse = ±adjoint
        base = adjoint(p, A, B, C)
        if norm_cubic(p, A, B, C) == -1 and ((-exp) % 2 == 0):
            # adjoint = p^{-1} * norm; if norm=-1 and exp even, (-1)^{|exp|}=1
            pass
        # p * adjoint = (norm, 0, 0), so p^{-1} = adjoint / norm = norm * adjoint
        # since norm=±1 and 1/norm = norm.
        nrm = norm_cubic(p, A, B, C)
        base = scale3(adjoint(p, A, B, C), nrm)
        exp = -exp
    out = (1, 0, 0)
    while exp:
        if exp & 1:
            out = mul_cubic(out, base, A, B, C)
        base = mul_cubic(base, base, A, B, C)
        exp >>= 1
    return out


def scale3(p, s: int):
    return (p[0] * s, p[1] * s, p[2] * s)


def adjoint(p, A, B, C):
    """Integer q with p*q = (norm(p), 0, 0)."""
    nrm = norm_cubic(p, A, B, C)
    # Cramer's rule on multiplication matrix, solved by explicit inverse of 3x3 over Z
    # using that q = (norm) * p^{-1} and the classical adjoint of the matrix.
    cols = [
        mul_cubic(p, (1, 0, 0), A, B, C),
        mul_cubic(p, (0, 1, 0), A, B, C),
        mul_cubic(p, (0, 0, 1), A, B, C),
    ]
    # matrix M with columns cols, we want M q = (nrm, 0, 0)
    M = [
        [cols[0][0], cols[1][0], cols[2][0]],
        [cols[0][1], cols[1][1], cols[2][1]],
        [cols[0][2], cols[1][2], cols[2][2]],
    ]
    q = solve3(M, (nrm, 0, 0))
    if mul_cubic(p, q, A, B, C) != (nrm, 0, 0):
        raise ValueError("adjoint")
    return q


def solve3(M, target) -> tuple[int, int, int]:
    """Solve M q = target over Z. M is integer, det = ±norm ≠ 0. Exact Fraction."""
    A = [[Fraction(M[i][j]) for j in range(3)] for i in range(3)]
    b = [Fraction(t) for t in target]
    n = 3
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        if A[piv][col] == 0:
            raise ValueError("singular")
        A[col], A[piv] = A[piv], A[col]
        b[col], b[piv] = b[piv], b[col]
        div = A[col][col]
        for j in range(col, n):
            A[col][j] /= div
        b[col] /= div
        for r in range(n):
            if r == col:
                continue
            factor = A[r][col]
            if factor == 0:
                continue
            for j in range(col, n):
                A[r][j] -= factor * A[col][j]
            b[r] -= factor * b[col]
    if any(v.denominator != 1 for v in b):
        raise ValueError("non-integral adjoint")
    return (int(b[0]), int(b[1]), int(b[2]))


def dependent(p, q, A, B, C, exp_cap: int = 12) -> bool:
    """True if p^a = q^b for some (a,b) ≠ (0,0) inside the cap, or either is torsion."""
    if height3(p) == 0 or height3(q) == 0:
        return True
    # Build small balls of powers.
    p_pows = {}
    cur = (1, 0, 0)
    p_pows[cur] = 0
    acc = (1, 0, 0)
    for e in range(1, exp_cap + 1):
        acc = mul_cubic(acc, p, A, B, C)
        p_pows[acc] = e
        p_pows[scale3(acc, -1)] = e  # -p^e is not a power, store separately? no
    # Also negative exponents
    inv = scale3(adjoint(p, A, B, C), norm_cubic(p, A, B, C))
    acc = (1, 0, 0)
    for e in range(1, exp_cap + 1):
        acc = mul_cubic(acc, inv, A, B, C)
        p_pows[acc] = -e
    acc = (1, 0, 0)
    if acc == q or scale3(q, -1) == (1, 0, 0):
        return True
    curq = (1, 0, 0)
    invq = scale3(adjoint(q, A, B, C), norm_cubic(q, A, B, C))
    for e in range(0, exp_cap + 1):
        if curq in p_pows or scale3(curq, -1) in p_pows:
            if curq != (1, 0, 0) or e == 0:
                if not (curq == (1, 0, 0) and e == 0):
                    return True
        curq = mul_cubic(curq, q, A, B, C)
    curq = (1, 0, 0)
    for e in range(1, exp_cap + 1):
        curq = mul_cubic(curq, invq, A, B, C)
        if curq in p_pows or scale3(curq, -1) in p_pows:
            return True
    return False


def rank_of_units(units, A, B, C, exp_cap: int = 8) -> int:
    """Greedy multiplicative rank under the exponent cap. Torsion {±1} ignored."""
    basis = []
    for u in units:
        if all(not dependent(u, b, A, B, C, exp_cap=exp_cap) for b in basis):
            # also reject if u is a product of two basis elements inside the cap
            if len(basis) >= 2 and _in_group(u, basis, A, B, C, exp_cap):
                continue
            basis.append(u)
            if len(basis) >= 3:
                break
    return len(basis)


def _in_group(u, basis, A, B, C, exp_cap: int) -> bool:
    if len(basis) != 2:
        return False
    b0, b1 = basis
    # exhaustive a,b in [-cap, cap], only for small cap
    cap = min(exp_cap, 4)
    p0 = {}
    acc = (1, 0, 0)
    p0[0] = acc
    inv0 = scale3(adjoint(b0, A, B, C), norm_cubic(b0, A, B, C))
    pos, neg = (1, 0, 0), (1, 0, 0)
    for e in range(1, cap + 1):
        pos = mul_cubic(pos, b0, A, B, C)
        neg = mul_cubic(neg, inv0, A, B, C)
        p0[e] = pos
        p0[-e] = neg
    acc1_pos, acc1_neg = (1, 0, 0), (1, 0, 0)
    inv1 = scale3(adjoint(b1, A, B, C), norm_cubic(b1, A, B, C))
    powers1 = {0: (1, 0, 0)}
    for e in range(1, cap + 1):
        acc1_pos = mul_cubic(acc1_pos, b1, A, B, C)
        acc1_neg = mul_cubic(acc1_neg, inv1, A, B, C)
        powers1[e] = acc1_pos
        powers1[-e] = acc1_neg
    for i, pi in p0.items():
        for j, pj in powers1.items():
            prod = mul_cubic(pi, pj, A, B, C)
            if prod == u or scale3(prod, -1) == u:
                return True
    return False


def minimal_rank2_height(A, B, C, Hmax: int = 6) -> dict:
    """Smallest H at which the enumerated norm-±1 elements reach the stated rank."""
    target = unit_rank(sturm_real_roots(A, B, C))
    best = None
    units_at = []
    evals = 0
    for H in range(1, Hmax + 1):
        # count new shell only for evals
        shell = 0
        for x in range(-H, H + 1):
            for y in range(-H, H + 1):
                for z in range(-H, H + 1):
                    if height3((x, y, z)) != H:
                        continue
                    shell += 1
                    if content3((x, y, z)) != 1:
                        continue
                    if y == 0 and z == 0:
                        continue
                    nrm = norm_cubic((x, y, z), A, B, C)
                    if nrm in (1, -1):
                        units_at.append((x, y, z))
        evals += shell
        r = rank_of_units(units_at, A, B, C, exp_cap=6)
        if r >= target and best is None:
            best = H
            break
    return {
        "target_rank": target,
        "height_reaching_rank": best,
        "units_found": len(units_at),
        "norm_evaluations_in_shells": evals,
        "sample_units": [list(u) for u in units_at[:8]],
    }


def congruent_cubic_steps(A, B, C, root_approx: Fraction, steps: int = 12) -> dict:
    """Modern copy of the cakravāla congruence step on the cubic order.

    Start at ξ = θ. If N(θ)=±1 the seed is already a unit (rank-1 direction).
    Otherwise try to find m with |k| dividing every coefficient of ξ*(m-θ),
    m in the resulting arithmetic progression nearest to the real root, and
    |new norm| < |old norm| after dividing by k.
    """
    xi = (0, 1, 0)
    trace = []
    nontrivial = 0
    failed_congruence = 0
    for _ in range(steps):
        k = norm_cubic(xi, A, B, C)
        trace.append({"xi": list(xi), "norm": k, "bits": bits3(xi)})
        if k in (1, -1):
            break
        # ξ*(m - θ) = m*ξ - ξ*θ
        theta = (0, 1, 0)
        xi_theta = mul_cubic(xi, theta, A, B, C)
        # coeffs = m * xi - xi_theta
        absk = abs(k)
        # Solve xi_i * m ≡ xi_theta_i  (mod absk) for all i
        mods = []
        ok = True
        for i in range(3):
            g = gcd(xi[i], absk)
            if xi_theta[i] % g != 0:
                ok = False
                break
            mods.append((xi[i], xi_theta[i], absk))
        if not ok:
            failed_congruence += 1
            break
        m = _solve_system(mods)
        if m is None:
            failed_congruence += 1
            break
        # m is a particular solution modulo modulus L
        # _solve_system returns (m0, modulus)
        m0, modulus = m
        # nearest positive to root_approx
        # root_approx may be fractional
        target = int(root_approx)  # nearest integer below; we search a window
        window = []
        # pick t so m0 + t*modulus is within a few moduli of target
        if modulus == 0:
            failed_congruence += 1
            break
        t = (target - m0) // modulus
        for dt in range(-2, 4):
            cand = m0 + (t + dt) * modulus
            window.append(cand)
        def new_norm(m):
            prod = (
                m * xi[0] - xi_theta[0],
                m * xi[1] - xi_theta[1],
                m * xi[2] - xi_theta[2],
            )
            if any(c % k != 0 for c in prod):
                return None
            eta = (prod[0] // k, prod[1] // k, prod[2] // k)
            return eta, norm_cubic(eta, A, B, C)
        best = None
        for cand in window:
            got = new_norm(cand)
            if got is None:
                continue
            eta, nk = got
            if best is None or abs(nk) < abs(best[2]):
                best = (cand, eta, nk)
        if best is None or abs(best[2]) >= abs(k):
            failed_congruence += 1
            break
        nontrivial += 1
        xi = best[1]
        g = content3(xi)
        if g > 1:
            xi = (xi[0] // g, xi[1] // g, xi[2] // g)
    final_k = norm_cubic(xi, A, B, C)
    return {
        "steps_recorded": len(trace),
        "nontrivial_reductions": nontrivial,
        "stopped_on_failed_congruence_or_no_descent": failed_congruence,
        "final_norm": final_k,
        "final": list(xi),
        "trace_norms": [t["norm"] for t in trace],
    }


def _solve_system(mods):
    """Solve a_i m ≡ b_i (mod n) simultaneously. Return (m0, modulus) or None.

    All rows share the same modulus n = absk.
    """
    # iterative CRT-like intersection of congruence classes, moduli are equal
    # but after dividing by gcd the step shrinks per equation, then intersect.
    m0, step = 0, 1
    # start with modulus 1, then intersect each condition's solution set
    first = True
    for a, b, n in mods:
        g = gcd(a, n)
        if b % g != 0:
            return None
        a1, b1, n1 = a // g, b // g, n // g
        inv = pow(a1 % n1, -1, n1)
        sol = (b1 * inv) % n1
        # m ≡ sol (mod n1), and m ≡ m0 (mod step)
        if first and step == 1 and m0 == 0:
            m0, step = sol, n1
            first = False
            continue
        # solve m0 + step * t ≡ sol (mod n1)
        g2 = gcd(step, n1)
        if (sol - m0) % g2 != 0:
            return None
        step_g = step // g2
        n1_g = n1 // g2
        rhs = ((sol - m0) // g2) % n1_g
        inv2 = pow(step_g % n1_g, -1, n1_g)
        t = (rhs * inv2) % n1_g
        m0 = m0 + step * t
        step = step // g2 * n1
        m0 %= step
    return m0, step


def nearest_recurrence_powers(A, B, C, root: Fraction, steps: int = 8) -> dict:
    """Multiply by (m - θ) with m = round(root), divide out content.

    On a Pisot unit θ this is the linear recurrence, up to sign, and stays
    inside the cyclic group generated by θ.
    """
    # nearest integer
    m = int(root + Fraction(1, 2))
    mu = (m, -1, 0)  # m - θ
    xi = (1, 0, 0)
    norms = []
    independent_of_theta = 0
    theta = (0, 1, 0)
    produced = []
    for _ in range(steps):
        xi = mul_cubic(xi, mu, A, B, C)
        g = content3(xi)
        if g:
            xi = (xi[0] // g, xi[1] // g, xi[2] // g)
        nk = norm_cubic(xi, A, B, C)
        norms.append(nk)
        produced.append(list(xi))
        if nk in (1, -1) and not dependent(xi, theta, A, B, C, exp_cap=steps + 2):
            independent_of_theta += 1
    return {
        "multiplier_m": m,
        "norms": norms,
        "units_independent_of_theta": independent_of_theta,
        "last": produced[-1] if produced else None,
    }


# --- exact interval arithmetic for one real root, floors, CF, JPA quotients ---

class Iv:
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Fraction, hi: Fraction):
        if lo > hi:
            lo, hi = hi, lo
        self.lo = lo
        self.hi = hi

    def __add__(self, other):
        other = _as_iv(other)
        return Iv(self.lo + other.lo, self.hi + other.hi)

    def __radd__(self, other):
        return self + other

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-_as_iv(other))

    def __mul__(self, other):
        other = _as_iv(other)
        cs = (self.lo * other.lo, self.lo * other.hi, self.hi * other.lo, self.hi * other.hi)
        return Iv(min(cs), max(cs))

    def __truediv__(self, other):
        other = _as_iv(other)
        if other.lo <= 0 <= other.hi:
            raise ZeroDivisionError("interval straddle 0")
        inv = Iv(1 / other.hi, 1 / other.lo)
        return self * inv


def _as_iv(other) -> Iv:
    if isinstance(other, Iv):
        return other
    if isinstance(other, (int, Fraction)):
        return Iv(Fraction(other), Fraction(other))
    raise TypeError(type(other))


def isolate_roots(A, B, C, bits: int = 96) -> list[Iv]:
    """Isolate every real root in a Fraction interval of width < 2^-bits."""
    # Cauchy bound
    bound = 1 + max(abs(A), abs(B), abs(C), 1)
    # derivative 3t^2 - 2A t - B, discriminant 4A^2 + 12 B
    disc_d = 4 * A * A + 12 * B
    crit = []
    if disc_d > 0:
        # critical points (-(-2A) ± sqrt)/6 = (2A ± sqrt)/6
        s = isqrt(disc_d)
        # rational bounds around the square root
        # use integer isolation by scanning a coarse grid then bisection on sign changes
    # coarse sign-change scan on integers, then bisection
    def f(t: Fraction) -> Fraction:
        return t ** 3 - A * t * t - B * t - C

    roots = []
    # scan half-integers from -bound to bound
    prev_x = Fraction(-bound)
    prev_s = f(prev_x)
    x = Fraction(-bound)
    step = Fraction(1, 2)
    while x < bound:
        x += step
        s = f(x)
        if prev_s == 0:
            roots.append(Iv(prev_x, prev_x))
        elif prev_s * s < 0:
            lo, hi = prev_x, x
            for _ in range(bits + 8):
                mid = (lo + hi) / 2
                sm = f(mid)
                if sm == 0:
                    lo = hi = mid
                    break
                if prev_s * sm < 0:
                    hi = mid
                else:
                    lo = mid
                    prev_s = sm
            roots.append(Iv(lo, hi))
            prev_s = f(hi) if hi != lo else s
        prev_x, prev_s = x, s
    # dedupe nearly equal
    uniq = []
    for r in roots:
        if uniq and r.lo <= uniq[-1].hi:
            continue
        uniq.append(r)
    return uniq


def refine_root(A, B, C, iv: Iv, bits: int) -> Iv:
    def f(t: Fraction) -> Fraction:
        return t ** 3 - A * t * t - B * t - C
    lo, hi = iv.lo, iv.hi
    flo, fhi = f(lo), f(hi)
    target = Fraction(1, 1 << bits)
    while hi - lo > target:
        mid = (lo + hi) / 2
        fm = f(mid)
        if fm == 0:
            return Iv(mid, mid)
        # keep the sign change
        if flo == 0:
            return Iv(lo, lo)
        if flo * fm <= 0:
            hi, fhi = mid, fm
        else:
            lo, flo = mid, fm
    return Iv(lo, hi)


def floor_iv(iv: Iv) -> int | None:
    """Return floor if the interval lies inside a single integer bin."""
    n = iv.lo.numerator // iv.lo.denominator
    # Python // floors. Check hi < n+1 and lo >= n. lo >= n holds by construction
    # of floor, unless lo is negative and we need care: floor(lo)=n means n <= lo < n+1
    # is NOT true; floor is n <= lo? For positive yes n <= lo < n+1.
    # Actually floor(x)=n ⇒ n <= x < n+1, so lo >= n.
    if iv.lo < n:
        # shouldn't happen with // 
        return None
    if iv.hi < n + 1:
        return n
    return None


def element_iv(num, den: int, root: Iv) -> Iv:
    x, y, z = num
    r2 = root * root
    val = Iv(Fraction(x), Fraction(x)) + Iv(Fraction(y), Fraction(y)) * root + Iv(Fraction(z), Fraction(z)) * r2
    if den < 0:
        val = -val
        den = -den
    return val / den


def floor_element(num, den, A, B, C, root: Iv, bits_cap: int = 256) -> tuple[int, Iv]:
    bits = 32
    while bits <= bits_cap:
        got = None
        try:
            got = floor_iv(element_iv(num, den, root))
        except ZeroDivisionError:
            got = None
        if got is not None:
            return got, root
        root = refine_root(A, B, C, root, bits)
        bits += 32
    raise ValueError("floor did not separate")


def regular_cf_algebraic(A, B, C, root: Iv, steps: int = 20) -> dict:
    """Regular CF of the largest-purpose root passed in. Exact floors."""
    # value = root itself = (0,1,0)/1? No: the root is θ, element (0,1,0) only if we
    # evaluate y-coordinate. Easier to CF the interval directly.
    lo, hi = root.lo, root.hi
    # standard rational CF on the interval by always refining when ambiguous,
    # using the true algebraic floor via the polynomial.
    a_list = []
    # represent current complete quotient as a fractional linear image of θ.
    # Start with θ.
    num, den = (0, 1, 0), 1
    prev_h, h = 0, 1
    prev_k, k = 1, 0
    best = None
    for _ in range(steps):
        a, root = floor_element(num, den, A, B, C, root)
        a_list.append(a)
        h, prev_h = a * h + prev_h, h
        k, prev_k = a * k + prev_k, k
        # error interval of |root - h/k| but root here is θ, convergent approximates θ
        # only if we started from θ. yes num/den starts at θ.
        # After subtracting a and inverting, the convergent still approximates the ORIGINAL θ.
        err = element_iv((0, 1, 0), 1, root) - Fraction(h, k) if False else None
        # measure original root against convergent: use the refined root interval of θ.
        # We have mutated `root` as the isolating interval of the SAME θ (refine only).
        theta_iv = root
        # Wait: refine_root keeps the same root. floor_element refines `root` in place
        # of the original θ only while num/den is still θ. After inversion, we must
        # NOT treat `root` as changed identity — refine_root only narrows θ's interval.
        # Good: `root` always isolates the original θ.
        approx = Fraction(h, k)
        # rebuild a fresh narrow interval? `root` is still θ. But element_iv((0,1,0),1,root)
        # is θ. Difference:
        diff = element_iv((0, 1, 0), 1, root) - approx
        width = diff.hi - diff.lo
        # certified |error| < max(|lo|,|hi|) once width is smaller than the gap
        mag = max(abs(diff.lo), abs(diff.hi))
        if best is None or (k > 0 and mag < best["mag"]):
            best = {"mag": mag, "k_bits": k.bit_length(), "h": h, "k": k, "a_steps": len(a_list)}
        # next complete quotient 1/(ξ - a)
        # ξ = num/den, ξ - a = (num - a*den*(1,0,0))/den
        num2 = (num[0] - a * den, num[1], num[2])
        # invert num2/den
        adj = adjoint(num2, A, B, C)
        nrm = norm_cubic(num2, A, B, C)
        # inv = den * adj / nrm, so new_num = den * adj, new_den = nrm
        num = scale3(adj, den)
        den = nrm
        g = content3(num)
        g = gcd(g, abs(den))
        if g > 1:
            num = (num[0] // g, num[1] // g, num[2] // g)
            den //= g
    out_best = None
    if best is not None:
        out_best = {
            "k_bits": best["k_bits"],
            "mag_num": str(best["mag"].numerator),
            "mag_den": str(best["mag"].denominator),
            "steps": best["a_steps"],
        }
    return {"partial_quotients_head": a_list[:12], "n_steps": len(a_list), "best": out_best}


def jpa_quotients(A, B, C, root: Iv, steps: int = 16) -> dict:
    """Jacobi–Perron partial quotients of (θ, θ^2), exact floors.

    α_{n+1} = 1/(β_n - b_n), β_{n+1} = (α_n - a_n) α_{n+1}.
    A column of the accumulated SL(3) matrix is tested for field norm ±1.
    """
    alpha = ((0, 1, 0), 1)       # θ
    beta = ((0, 0, 1), 1)        # θ^2
    # G accumulates M_0 M_1 ... as a matrix on coefficient columns.
    # Forward convention tested: column vector of convergents.
    G = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    quotients = []
    unit_hits = []
    for n in range(steps):
        a, root = floor_element(alpha[0], alpha[1], A, B, C, root)
        b, root = floor_element(beta[0], beta[1], A, B, C, root)
        quotients.append((a, b))
        # subtract
        an = (alpha[0][0] - a * alpha[1], alpha[0][1], alpha[0][2]), alpha[1]
        bn = (beta[0][0] - b * beta[1], beta[0][1], beta[0][2]), beta[1]
        # inv(bn)
        adj = adjoint(bn[0], A, B, C)
        nrm = norm_cubic(bn[0], A, B, C)
        inv_b = (scale3(adj, bn[1]), nrm)  # den * adj / nrm
        g = gcd(content3(inv_b[0]), abs(inv_b[1]))
        if g > 1:
            inv_b = ((inv_b[0][0] // g, inv_b[0][1] // g, inv_b[0][2] // g), inv_b[1] // g)
        alpha = inv_b
        # beta_next = an * alpha
        prod = mul_cubic(an[0], alpha[0], A, B, C)
        den = an[1] * alpha[1]
        g = gcd(content3(prod), abs(den))
        if g > 1:
            prod = (prod[0] // g, prod[1] // g, prod[2] // g)
            den //= g
        beta = (prod, den)
        # matrix sending the previous convergent basis forward.
        # Two SL(3) conventions are multiplied; columns are tested either way.
        M = [
            [a, 1, 0],
            [b, 0, 1],
            [1, 0, 0],
        ]
        G = matmul3(G, M)
        for col in range(3):
            vec = (G[0][col], G[1][col], G[2][col])
            if vec == (0, 0, 0):
                continue
            nrm_v = norm_cubic(vec, A, B, C)
            if nrm_v in (1, -1) and not (vec[1] == 0 and vec[2] == 0 and abs(vec[0]) == 1):
                unit_hits.append({"step": n + 1, "vec": list(vec), "norm": nrm_v, "bits": bits3(vec)})
    # rank of unit hits
    vecs = [tuple(h["vec"]) for h in unit_hits]
    # unique
    uniq = []
    for v in vecs:
        if v not in uniq and scale3(v, -1) not in uniq:
            uniq.append(v)
    rnk = rank_of_units(uniq, A, B, C, exp_cap=6) if uniq else 0
    return {
        "steps": steps,
        "quotient_head": quotients[:8],
        "unit_hit_count": len(unit_hits),
        "unique_units": len(uniq),
        "unit_rank_seen": rnk,
        "first_units": unit_hits[:4],
        "final_matrix_bits": max(abs(G[i][j]).bit_length() for i in range(3) for j in range(3)),
    }


def matmul3(P, Q):
    R = [[0, 0, 0] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            R[i][j] = P[i][0] * Q[0][j] + P[i][1] * Q[1][j] + P[i][2] * Q[2][j]
    return R


def trace_gram(A, B, C):
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    G = [[0, 0, 0] for _ in range(3)]
    prods = {}
    for i in range(3):
        for j in range(3):
            key = (i, j)
            prods[key] = mul_cubic(basis[i], basis[j], A, B, C)
            G[i][j] = trace_cubic(prods[key], A, B, C)
    return G


def lll_trace(A, B, C) -> dict:
    """Exact LLL (δ=3/4) on the trace form Tr(αβ), coefficient basis tracked.

    Valid as a Euclidean lattice only when the trace form is positive definite,
    i.e. the field is totally real. The caller must check that.
    """
    G0 = trace_gram(A, B, C)
    # basis coefficients U, rows are short vectors' coordinates in 1,θ,θ^2
    U = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    # Gram of current basis, updated
    G = [[G0[i][j] for j in range(3)] for i in range(3)]
    delta = Fraction(3, 4)
    swaps = 0
    k = 1
    # store GS data
    def recompute_mu():
        # from Gram, produce mu and Bstar squared norms as Fractions
        mu = [[Fraction(0) for _ in range(3)] for _ in range(3)]
        bstar = [Fraction(0) for _ in range(3)]
        # <b_i*, b_j*> via standard recurrence
        # r_ij = <bi, bj*> 
        r = [[Fraction(0) for _ in range(3)] for _ in range(3)]
        for i in range(3):
            for j in range(i + 1):
                s = Fraction(G[i][j])
                for t in range(j):
                    s -= mu[i][t] * r[j][t]
                r[i][j] = s
                if i == j:
                    bstar[i] = s
                else:
                    mu[i][j] = s / r[j][j] if r[j][j] != 0 else Fraction(0)
        return mu, bstar

    while k < 3 and swaps < 64:
        mu, bstar = recompute_mu()
        # size reduce k against k-1 .. 0
        for j in range(k - 1, -1, -1):
            q = int((mu[k][j] + Fraction(1, 2)).numerator // (mu[k][j] + Fraction(1, 2)).denominator) if False else nearest_int(mu[k][j])
            # nearest_int already
            if q != 0:
                for t in range(3):
                    U[k][t] -= q * U[j][t]
                for t in range(3):
                    G[k][t] -= q * G[j][t]
                    if t != k:
                        G[t][k] = G[k][t]
                G[k][k] = sum(U[k][a] * sum(G0[a][b] * U[k][b] for b in range(3)) for a in range(3))
                # recompute row k of G from U to avoid drift
                for t in range(3):
                    G[k][t] = sum(U[k][a] * sum(G0[a][b] * U[t][b] for b in range(3)) for a in range(3))
                    G[t][k] = G[k][t]
                mu, bstar = recompute_mu()
        # Lovász
        left = bstar[k]
        right = (delta - mu[k][k - 1] ** 2) * bstar[k - 1]
        if bstar[k - 1] > 0 and left < right:
            U[k], U[k - 1] = U[k - 1], U[k]
            # rebuild G from U
            for i in range(3):
                for j in range(3):
                    G[i][j] = sum(U[i][a] * sum(G0[a][b] * U[j][b] for b in range(3)) for a in range(3))
            swaps += 1
            k = max(k - 1, 1)
        else:
            k += 1
    vecs = [tuple(row) for row in U]
    checked = []
    for v in vecs:
        nrm = norm_cubic(v, A, B, C)
        checked.append({"vec": list(v), "norm": nrm, "height": height3(v), "trace_sq": trace_cubic(mul_cubic(v, v, A, B, C), A, B, C)})
    units = [c for c in checked if c["norm"] in (1, -1) and c["vec"] not in ([1, 0, 0], [-1, 0, 0])]
    return {"swaps": swaps, "reduced": checked, "units_in_reduced_basis": units}


def nearest_int(fr: Fraction) -> int:
    # round half away from zero? LLL uses nearest, ties toward any; use round half up via +1/2 floor
    return int((fr + Fraction(1, 2)).numerator // (fr + Fraction(1, 2)).denominator) if fr >= 0 else -int(((-fr) + Fraction(1, 2)).numerator // ((-fr) + Fraction(1, 2)).denominator)


def sail_minima(A, B, C, roots: list[Iv], H: int) -> dict:
    """Voronoi-style undominated points of the positive cone, height ≤ H.

    A point is kept when every real embedding is strictly positive.
    It is a minimum when no other kept point is strictly smaller in every embedding.
    """
    if len(roots) != 3:
        return {"skipped": True, "reason": "sail cone needs 3 real embeddings", "real_roots": len(roots)}
    pts = []
    evals = 0
    for x in range(-H, H + 1):
        for y in range(-H, H + 1):
            for z in range(-H, H + 1):
                if x == 0 and y == 0 and z == 0:
                    continue
                if height3((x, y, z)) > H:
                    continue
                evals += 1
                embs = []
                good = True
                for rt in roots:
                    iv = element_iv((x, y, z), 1, rt)
                    if iv.hi <= 0:
                        good = False
                        break
                    if iv.lo <= 0:
                        good = False
                        break
                    embs.append(iv)
                if good:
                    nrm = norm_cubic((x, y, z), A, B, C)
                    pts.append(((x, y, z), embs, nrm))
    minima = []
    for i, (vi, ei, ni) in enumerate(pts):
        dominated = False
        for j, (vj, ej, nj) in enumerate(pts):
            if i == j:
                continue
            if all(ej[t].hi < ei[t].lo for t in range(3)):
                dominated = True
                break
        if not dominated:
            minima.append((vi, ni))
    unit_min = [list(v) for v, n in minima if n in (1, -1)]
    return {
        "H": H,
        "cone_points": len(pts),
        "minima": len(minima),
        "unit_minima": len(unit_min),
        "unit_minimum_sample": unit_min[:6],
        "norm_evaluations": evals,
    }


def pure_cubic_scan(n_max: int = 30, H: int = 8) -> dict:
    """Norm form x^3 + N y^3 + N^2 z^3 - 3 N x y z, which is N_{Q(N^{1/3})/Q}.

    Unit rank is 1 (one real cube root). Record the minimal height of a norm-±1
    element other than ±1. θ = N^{1/3} itself has norm N, not ±1, unless N=±1.
    """
    rows = []
    for N in range(2, n_max + 1):
        c = 1
        while c * c * c < N:
            c += 1
        if c * c * c == N:
            continue
        best = None
        evals = 0
        for x in range(-H, H + 1):
            for y in range(-H, H + 1):
                for z in range(-H, H + 1):
                    if y == 0 and z == 0:
                        continue
                    evals += 1
                    nrm = x ** 3 + N * y ** 3 + N * N * z ** 3 - 3 * N * x * y * z
                    if nrm in (1, -1):
                        h = max(abs(x), abs(y), abs(z))
                        if best is None or h < best[0]:
                            best = (h, x, y, z, nrm)
        rows.append({
            "N": N,
            "unit_height": None if best is None else best[0],
            "unit": None if best is None else [best[1], best[2], best[3], best[4]],
            "capped": best is None,
        })
    found = [r for r in rows if r["unit_height"] is not None]
    found.sort(key=lambda r: -r["unit_height"])
    return {"H_cap": H, "hardest_found": found[:5], "unfound_within_cap": [r["N"] for r in rows if r["capped"]]}


def field_report(name: str, A: int, B: int, C: int, H_enum: int = 5, H_sail: int = 4, jpa_steps: int = 12) -> dict:
    real = sturm_real_roots(A, B, C)
    rank = unit_rank(real)
    disc = disc_cubic(A, B, C)
    roots = isolate_roots(A, B, C, bits=64)
    # keep only true sign-changing isolates; isolate_roots may include extras
    roots = [refine_root(A, B, C, r, 80) for r in roots]
    # pick the largest root (rightmost interval)
    root = max(roots, key=lambda r: r.lo) if roots else None
    theta_norm = norm_cubic((0, 1, 0), A, B, C)
    enum = minimal_rank2_height(A, B, C, Hmax=H_enum) if rank >= 1 else {}
    # For rank 1 the "height reaching rank" uses target 1.
    descent = None
    recurrence = None
    jpa = None
    sail = None
    lll = None
    cf = None
    if root is not None:
        mid = (root.lo + root.hi) / 2
        descent = congruent_cubic_steps(A, B, C, mid, steps=8)
        recurrence = nearest_recurrence_powers(A, B, C, mid, steps=6)
        cf = regular_cf_algebraic(A, B, C, root, steps=12)
        if real == 3:
            jpa = jpa_quotients(A, B, C, root, steps=jpa_steps)
            sail = sail_minima(A, B, C, roots, H_sail)
            # positive definite check: Tr(1)=3 > 0 and leading minors later via LLL not crashing
            try:
                lll = lll_trace(A, B, C)
            except Exception as exc:  # exact arithmetic should not fail; record it
                lll = {"error": str(exc)}
        else:
            jpa = {"skipped": True, "reason": "rank-1 field: JPA is not required to see a second unit; recurrence already generates the unit direction"}
            sail = {"skipped": True, "reason": "only one real embedding; Arnold sail of a totally real cubic does not apply"}
            lll = {"skipped": True, "reason": "trace form is indefinite when r2>0; LLL on Tr(αβ) is not the Minkowski lattice"}
    return {
        "name": name,
        "A": A,
        "B": B,
        "C": C,
        "polynomial": f"t^3 + {-A} t^2 + {-B} t + {-C}",
        "discriminant": disc,
        "real_roots_sturm": real,
        "dirichlet_unit_rank": rank,
        "norm_of_theta": theta_norm,
        "theta_already_unit": theta_norm in (1, -1),
        "enum": enum,
        "congruent_descent": descent,
        "nearest_multiplier_recurrence": recurrence,
        "cf": cf,
        "jpa": jpa,
        "sail": sail,
        "lll_trace": lll,
    }


# ---------------------------------------------------------------------------
# Composition tower: bhāvanā → Hurwitz → Zorn. Silicon obstructions.
# ---------------------------------------------------------------------------

def quat_mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (
        a * e - b * f - c * g - d * h,
        a * f + b * e + c * h - d * g,
        a * g - b * h + c * e + d * f,
        a * h + b * g - c * f + d * e,
    )


def quat_norm(x) -> int:
    return x[0] * x[0] + x[1] * x[1] + x[2] * x[2] + x[3] * x[3]


def eisenstein_mul(x, y):
    """Z[ω], ω^2 + ω + 1 = 0. (a + b ω)(c + d ω) = (a c - b d) + (a d + b c - b d) ω."""
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def eisenstein_norm(x) -> int:
    a, b = x
    return a * a - a * b + b * b


def zorn_mul(x, y):
    """Layout of mixed_radix_zorn_crt.py: (a, u1, u2, u3, v1, v2, v3, b)."""
    a, u1, u2, u3, v1, v2, v3, b = x
    c, w1, w2, w3, z1, z2, z3, d = y
    cu1 = u2 * w3 - u3 * w2
    cu2 = u3 * w1 - u1 * w3
    cu3 = u1 * w2 - u2 * w1
    cv1 = v2 * z3 - v3 * z2
    cv2 = v3 * z1 - v1 * z3
    cv3 = v1 * z2 - v2 * z1
    return (
        a * c + u1 * z1 + u2 * z2 + u3 * z3,
        a * w1 + d * u1 - cv1,
        a * w2 + d * u2 - cv2,
        a * w3 + d * u3 - cv3,
        c * v1 + b * z1 + cu1,
        c * v2 + b * z2 + cu2,
        c * v3 + b * z3 + cu3,
        v1 * w1 + v2 * w2 + v3 * w3 + b * d,
    )


def zorn_norm(x) -> int:
    return x[0] * x[7] - (x[1] * x[4] + x[2] * x[5] + x[3] * x[6])


def zorn_conj(x):
    """Candidate adjoint: (b, -u, -v, a). Checked against x * conj = N * 1."""
    a, u1, u2, u3, v1, v2, v3, b = x
    return (b, -u1, -u2, -u3, -v1, -v2, -v3, a)


def cartan_det_D4() -> int:
    # D4 Dynkin: node 4 joined to the central node 2.
    C = [
        [2, -1, 0, 0],
        [-1, 2, -1, -1],
        [0, -1, 2, 0],
        [0, -1, 0, 2],
    ]
    return det_n(C)


def cartan_det_E8() -> int:
    # E8: path 1-2-3-4-5-6-7, node 8 joined to node 5.
    C = [[2 if i == j else 0 for j in range(8)] for i in range(8)]
    for i in range(6):
        C[i][i + 1] = C[i + 1][i] = -1
    C[4][7] = C[7][4] = -1
    return det_n(C)


def det_n(M) -> int:
    A = [[Fraction(c) for c in row] for row in M]
    n = len(A)
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        det *= A[col][col]
        for r in range(col + 1, n):
            if A[r][col] == 0:
                continue
            factor = A[r][col] / A[col][col]
            for j in range(col, n):
                A[r][j] -= factor * A[col][j]
    if det.denominator != 1:
        raise ValueError("non-integral det")
    return int(det)


def polar_rank_f2(dim: int, bilinear) -> int:
    """Rank over F_2 of the polar matrix."""
    rows = []
    for i in range(dim):
        ei = tuple(1 if t == i else 0 for t in range(dim))
        row = []
        for j in range(dim):
            ej = tuple(1 if t == j else 0 for t in range(dim))
            row.append(bilinear(ei, ej) & 1)
        rows.append(row)
    rank = 0
    col = 0
    while col < dim and rank < dim:
        piv = next((r for r in range(rank, dim) if rows[r][col] == 1), None)
        if piv is None:
            col += 1
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for r in range(dim):
            if r != rank and rows[r][col] == 1:
                rows[r] = [a ^ b for a, b in zip(rows[r], rows[rank])]
        rank += 1
        col += 1
    return rank


def composition_tower() -> dict:
    # bhāvanā norm multiplicativity, both signs
    samples = [((3, 2), (9, 4), 13), ((8, 1), (39, 5), 61)]
    bhav_ok = True
    for (x1, y1), (x2, y2), N in samples:
        for s in (1, -1):
            x, y = bhavana(x1, y1, x2, y2, N, s)
            if bhavana_norm(x, y, N) != bhavana_norm(x1, y1, N) * bhavana_norm(x2, y2, N):
                bhav_ok = False
    # Gaussian is bhāvanā at N=-1
    g1, g2 = (2, 3), (1, -4)  # norms 4+9=13, 1+16=17
    gx, gy = bhavana(2, 3, 1, -4, -1, +1)  # (2*1 + 3*4, 2*(-4)+3*1)? sign +1: x1x2 + N y1 y2 = 2*1 + (-1)*3*(-4)=2+12=14
    # standard complex (2+3i)(1-4i)=2-8i+3i-12 i^2 = 14 -5i
    gauss_ok = (gx, gy) == (14, -5) and bhavana_norm(gx, gy, -1) == 13 * 17
    # Eisenstein vs bhāvanā at N=-3 on Z[√-3], which is NOT the maximal order
    e_ok = True
    for a, b, c, d in ((2, 1, 3, -1), (5, -2, 4, 3), (1, 1, 1, -1)):
        prod = eisenstein_mul((a, b), (c, d))
        if eisenstein_norm(prod) != eisenstein_norm((a, b)) * eisenstein_norm((c, d)):
            e_ok = False
    # conductor witness: (1+√-3)/2 is an Eisenstein integer not in Z[√-3]
    # norm of ω is 1, while the Z[√-3] element √-3 has norm 3.
    # Hurwitz / Hamilton
    q_ok = True
    quats = [((1, 2, 3, 4), (2, -1, 0, 5)), ((1, 1, 1, 1), (1, -1, 0, 2))]
    for u, v in quats:
        if quat_norm(quat_mul(u, v)) != quat_norm(u) * quat_norm(v):
            q_ok = False
    noncomm = quat_mul((1, 1, 0, 0), (1, 0, 1, 0)) != quat_mul((1, 0, 1, 0), (1, 1, 0, 0))
    # Zorn norm multiplicativity and nonassociativity
    z1 = (1, 2, 0, -1, 3, 1, 0, 4)
    z2 = (2, -1, 1, 0, 0, 2, -2, 1)
    z3 = (0, 1, -1, 2, 1, 0, 1, -3)
    z_norm_ok = zorn_norm(zorn_mul(z1, z2)) == zorn_norm(z1) * zorn_norm(z2)
    assoc_l = zorn_mul(zorn_mul(z1, z2), z3)
    assoc_r = zorn_mul(z1, zorn_mul(z2, z3))
    associator = tuple(p - q for p, q in zip(assoc_l, assoc_r))
    # nilpotent zero divisor, integral, hence also mod 256
    eu1 = (0, 1, 0, 0, 0, 0, 0, 0)
    nilpotent = zorn_mul(eu1, eu1) == (0, 0, 0, 0, 0, 0, 0, 0)
    # conjugate: x * conj(x) should be N * identity, identity = (1,0,0,0,0,0,0,1)
    def is_scalar_norm(prod, nrm):
        return prod == (nrm, 0, 0, 0, 0, 0, 0, nrm)
    conj_ok = is_scalar_norm(zorn_mul(z1, zorn_conj(z1)), zorn_norm(z1))
    # antara-style conjugate inversion costs a full product; the norm itself is 5 multiplies
    # identity is already norm 1
    ident = (1, 0, 0, 0, 0, 0, 0, 1)
    # mod 2 polar ranks
    def q_polar(x, y):
        return quat_norm(tuple(a + b for a, b in zip(x, y))) - quat_norm(x) - quat_norm(y)
    def z_polar(x, y):
        return zorn_norm(tuple(a + b for a, b in zip(x, y))) - zorn_norm(x) - zorn_norm(y)
    q_rank = polar_rank_f2(4, q_polar)
    z_rank = polar_rank_f2(8, z_polar)
    # a^2+b^2+c^2+d^2 ≡ -1 (mod 4) is impossible: squares mod 4 are 0 or 1, sum of 4 is in 0..4,
    # ≡3 mod 4 would need three 1's and a 0 ≡ 3, that IS possible. -1 ≡ 3 mod 4.
    # Kernel claim was a^2+b^2 ≡ -1 mod 4 impossible (two squares: 0,1,2 not 3).
    two_sq_mod4 = { (a * a + b * b) % 4 for a in range(4) for b in range(4) }
    four_sq_mod4 = { quat_norm((a, b, c, d)) % 4 for a in range(2) for b in range(2) for c in range(2) for d in range(2) }
    # mod 4 full check of two squares already done; four squares can be 3.
    four_can_be_3 = 3 in {
        quat_norm((a, b, c, d)) % 4
        for a in range(4) for b in range(4) for c in range(4) for d in range(4)
    }
    # alternativity sample: (xx)y == x(xy)
    alt_ok = zorn_mul(zorn_mul(z1, z1), z2) == zorn_mul(z1, zorn_mul(z1, z2))
    # Hensel obstruction mod 2 → mod 4 for the quaternion norm value -1
    return {
        "bhavana_both_signs_multiplicative": bhav_ok,
        "gaussian_is_bhavana_at_N_minus_1": gauss_ok,
        "eisenstein_norm_multiplicative": e_ok,
        "eisenstein_note": "Z[ω] norm a^2-ab+b^2 is multiplicative. Z[√-3] is the index-2 order; bhāvanā at N=-3 composes that order, not automatically the maximal Eisenstein order.",
        "hamilton_norm_multiplicative": q_ok,
        "hamilton_noncommutative": noncomm,
        "zorn_norm_multiplicative": z_norm_ok,
        "zorn_associator": list(associator),
        "zorn_associator_nonzero": any(c != 0 for c in associator),
        "zorn_alternativity_sample": alt_ok,
        "zorn_nilpotent_zero_divisor_e_u1_squared": nilpotent,
        "zorn_conjugate_is_norm_scalar": conj_ok,
        "identity_norm": zorn_norm(ident),
        "cartan_det_D4": cartan_det_D4(),
        "cartan_det_E8": cartan_det_E8(),
        "quaternion_polar_rank_mod_2": q_rank,
        "zorn_polar_rank_mod_2": z_rank,
        "two_squares_mod_4_image": sorted(two_sq_mod4),
        "four_squares_can_be_3_mod_4": four_can_be_3,
        "four_squares_mod_4_on_unit_box": sorted(four_sq_mod4),
        "norm1_solver": {
            "quadratic_trivial_solution": [1, 0],
            "zorn_trivial_solution": list(ident),
            "conclusion": "samāsa/antara composes known solutions. It does not find the first norm-1 element: the identity is already norm 1. Conjugate multiplication IS the adjoint inverse, and it is defined only when the norm is a unit. On the nilpotent e_u1 it returns zero, so it does not lift through zero divisors.",
        },
    }


# ---------------------------------------------------------------------------
# Kuṭṭaka / vallī versus explicit CRT
# ---------------------------------------------------------------------------

def egcd(a: int, b: int):
    steps = 0
    x0, x1, y0, y1 = 1, 0, 0, 1
    while b != 0:
        q = a // b
        a, b = b, a - q * b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
        steps += 1
    if a < 0:
        a, x0, y0 = -a, -x0, -y0
    return a, x0, y0, steps


def valli_solve(a: int, c: int, b: int) -> dict:
    """Solve a x ≡ c (mod b), i.e. a x - b y = c.

    The vallī is the Euclidean quotient column. The upward recurrence is the
    continuant (extended Euclid). If gcd does not divide c the congruence is
    rejected — Bhāskara I's compatibility test.
    """
    g, xg, yg, steps = egcd(a, b)
    if c % g != 0:
        return {"soluble": False, "gcd": g, "euclid_steps": steps}
    x = xg * (c // g)
    # particular solution reduced into 0..b/g
    mod = b // g
    x %= mod
    return {
        "soluble": True,
        "gcd": g,
        "x": x,
        "euclid_steps": steps,
        "check": (a * x - c) % b == 0,
    }


def sieve_primes(limit: int) -> list[int]:
    mark = bytearray(b"\x01") * (limit + 1)
    mark[0:2] = b"\x00\x00"
    p = 2
    while p * p <= limit:
        if mark[p]:
            mark[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
        p += 1
    return [i for i in range(limit + 1) if mark[i]]


def pool_16bit(n_primes: int) -> list[int]:
    primes = sieve_primes(70000)
    big = [p for p in primes if p.bit_length() == 16]
    big.reverse()
    return [256] + big[:n_primes]


def pool_silicon_first(target_bits: int) -> list[int]:
    """256, then odd primes ≤251 descending, then primes >251 ascending.

    Matches mixed_radix_zorn_crt.odd_prime_channels + a bit-length target.
    """
    primes = sieve_primes(5000)
    silicon = [p for p in primes if p <= 251 and p % 2 == 1]
    silicon.reverse()
    extended = [p for p in primes if p > 251]
    moduli = [256]
    prod = 256
    for p in silicon + extended:
        if prod.bit_length() - 1 >= target_bits and prod >= 1 << target_bits:
            break
        moduli.append(p)
        prod *= p
        if prod >= 1 << target_bits:
            break
    return moduli


def reconstruct_compare(moduli: list[int], residues: list[int]) -> dict:
    """Three reconstructions, exact counters, worst-case and this residue vector.

    unreduced explicit: term_i = r_i * (M/m_i) * y_i, sum, one mod M.
    reduced explicit: digit_i = (r_i * y_i) mod m_i, term_i = digit_i * (M/m_i), sum, one mod M.
    Garner / vallī: mixed radix, no mod M. Each digit inverse is one euclidean column.
    """
    M = 1
    for m in moduli:
        M *= m
    n = len(moduli)
    Mi = [M // m for m in moduli]
    invs = []
    euclid = 0
    for i, m in enumerate(moduli):
        g, x, _y, steps = egcd(Mi[i] % m, m)
        if g != 1:
            raise ValueError("moduli not coprime")
        invs.append(x % m)
        euclid += steps
    # unreduced
    terms_u = [residues[i] * Mi[i] * invs[i] for i in range(n)]
    sum_u = sum(terms_u)
    x_u = sum_u % M
    peak_u = max([sum_u.bit_length()] + [t.bit_length() for t in terms_u])
    # reduced
    digits = [(residues[i] * invs[i]) % moduli[i] for i in range(n)]
    terms_r = [digits[i] * Mi[i] for i in range(n)]
    sum_r = sum(terms_r)
    x_r = sum_r % M
    peak_r = max([sum_r.bit_length()] + [t.bit_length() for t in terms_r] + [d.bit_length() for d in digits])
    # Garner, channel 0 first. Digit stage.
    value = residues[0] % moduli[0]
    prod = moduli[0]
    peak_g = value.bit_length()
    digit_peak = 0
    big_muls = 0
    small_divs = 0
    g_euclid = 0
    for i in range(1, n):
        mi = moduli[i]
        g, inv, _y, steps = egcd(prod % mi, mi)
        g_euclid += steps
        if g != 1:
            raise ValueError("garner gcd")
        inv %= mi
        # value % mi is a division of a growing integer by a small modulus
        small_divs += 1
        digit_in = (residues[i] - (value % mi)) % mi
        digit = (digit_in * inv) % mi
        digit_peak = max(digit_peak, (digit_in * inv).bit_length(), mi.bit_length())
        prod_term = digit * prod
        big_muls += 1
        value = value + prod_term
        peak_g = max(peak_g, prod_term.bit_length(), value.bit_length())
        prod *= mi
    if value >= M or value < 0:
        raise ValueError("garner left the canonical range")
    return {
        "M_bits": M.bit_length(),
        "channels": n,
        "agree": x_u == x_r == value,
        "unreduced_peak_bits": peak_u,
        "unreduced_overshoot_bits": peak_u - (M.bit_length() - 1 if False else M.bit_length()),
        "reduced_peak_bits": peak_r,
        "garner_peak_bits": peak_g,
        "garner_digit_product_peak_bits": digit_peak,
        "garner_small_divs": small_divs,
        "garner_big_muls": big_muls,
        "garner_euclid_steps": g_euclid,
        "explicit_euclid_steps": euclid,
        "explicit_big_muls_unreduced": n,
        "explicit_final_mod_M": 1,
        "garner_mod_M": 0,
        "max_prime_bits": max(m.bit_length() for m in moduli),
        "certified_unreduced_upper_bits": (n * max(moduli) * M - 1).bit_length(),
        "certified_garner_value_bits": (M - 1).bit_length(),
        "certified_digit_bits": max((m * m - 1).bit_length() for m in moduli),
    }


def crt_suite() -> dict:
    """64/128/180/256-bit targets and the 136-bit shape 256 + 8×16-bit primes."""
    specs = []
    # neon shape
    mods = pool_16bit(8)
    Mcheck = 1
    for m in mods:
        Mcheck *= m
    residues_hi = [m - 1 for m in mods]
    rec = reconstruct_compare(mods, residues_hi)
    specs.append({"name": "256+8x16bit", "target_note": "neon 136-bit shape", "M_bits": Mcheck.bit_length(), **rec})
    for target, n16 in ((64, 4), (128, 8), (180, 11), (256, 16)):
        mods = pool_16bit(n16)
        # shrink or the n16 choice is documented by actual bits
        residues_hi = [m - 1 for m in mods]
        rec = reconstruct_compare(mods, residues_hi)
        specs.append({"name": f"16bit_limbs_n={n16}", "target_bits": target, **rec})
    silicon = []
    for target in (64, 128, 180, 256):
        mods = pool_silicon_first(target)
        residues_hi = [m - 1 for m in mods]
        rec = reconstruct_compare(mods, residues_hi)
        silicon.append({"name": "silicon_first", "target_bits": target, **rec})
    # non-coprime compatibility, successive vallī
    # compatible: x ≡ 2 (mod 4), x ≡ 6 (mod 8)? 2≢6 mod gcd(4,8)=4. incompatible.
    # compatible: x ≡ 3 (mod 4), x ≡ 7 (mod 10), gcd=2 divides 7-3.
    v_incompat = valli_solve(4, (7 - 3) % 10, 10)  # 4 t ≡ 4 (mod 10)? let's do it properly below
    # successive:
    # x = 3 + 4 t, 3 + 4 t ≡ 7 (mod 10) => 4 t ≡ 4 (mod 10). gcd(4,10)=2 divides 4.
    step = valli_solve(4, 4, 10)
    # incompatible system x ≡ 1 (mod 4), x ≡ 2 (mod 6): 1+4t ≡ 2 mod 6 => 4t ≡ 1 mod 6, gcd=2 does not divide 1.
    bad = valli_solve(4, 1, 6)
    good_check = None
    if step["soluble"]:
        t = step["x"]
        x = 3 + 4 * t
        # general solution modulus lcm(4,10)=20
        good_check = {"x": x % 20, "mod4": x % 4 == 3, "mod10": x % 10 == 7}
    return {
        "limb16": specs,
        "silicon_first": silicon,
        "valli_single_example": {
            "problem": "221 x ≡ 65 (mod 195)",
            "result": valli_solve(221, 65, 195),
            "note": "Worked congruence in the vallī shape. Not asserted to be a numeral from Āryabhaṭīya 32–33.",
        },
        "noncoprime_compatible": {"solve": step, "reconstruction": good_check},
        "noncoprime_rejected": bad,
    }


def cubic_suite() -> dict:
    reports = []
    # Tribonacci / plastic constant, rank 1, norm already 1.
    reports.append(field_report("tribonacci_t3-t2-t-1", 1, 1, 1, H_enum=4, H_sail=3, jpa_steps=8))
    # Neon: totally real rank 2.
    reports.append(field_report("neon_t3-3t-1", 0, 3, 1, H_enum=4, H_sail=3, jpa_steps=10))
    reports.append(field_report("neon_t3-t2-2t+1_disc49", 1, 2, -1, H_enum=4, H_sail=3, jpa_steps=10))
    # A small totally real cubic whose root is NOT already a unit (constant term of
    # the monic polynomial t^3+a t^2+b t+c is not ±1).  t^3 - 4t + 2? check in report.
    # t^3 + t^2 - 2t - 1 is the 7th cyclotomic real subfield, constant -1, θ not unit?
    # poly t^3 + t^2 - 2t - 1 = t^3 - A t^2 - B t - C => A=-1, B=2, C=1, norm(θ)=C=1, still a unit.
    # Want C not ±1. Use t^3 - 4t - 2? a=0,b=-4,c=-2 => A=0,B=4,C=2. norm(θ)=2.
    reports.append(field_report("t3-4t-2", 0, 4, 2, H_enum=5, H_sail=3, jpa_steps=10))
    pure = pure_cubic_scan(20, 6)
    # identity check: general norm equals the ternary cubic form
    A = B = 0
    C = 19
    form_ok = True
    for x, y, z in ((1, 0, 0), (1, 1, 0), (-1, 1, 0), (2, -1, 1), (1, 1, 1)):
        general = norm_cubic((x, y, z), 0, 0, C)
        special = x ** 3 + C * y ** 3 + C * C * z ** 3 - 3 * C * x * y * z
        if general != special:
            form_ok = False
    return {"form_identity_ok": form_ok, "fields": reports, "pure_cubic_scan": pure}


def main() -> None:
    famous_assert = chakravala_plus(61)
    if famous_assert["x"] != 1766319049 or famous_assert["y"] != 226153980:
        raise SystemExit("D=61 fundamental solution mismatch")
    if famous_assert["compositions"] != 7:
        raise SystemExit(f"D=61 composition count {famous_assert['compositions']} != 7")
    quad = sweep_quadratic(2, 1000)
    cubic = cubic_suite()
    tower = composition_tower()
    crt = crt_suite()
    out = {
        "quadratic_sweep_2_to_1000": quad,
        "cubic": cubic,
        "composition_tower": tower,
        "kuttaka_crt": crt,
    }
    text = json.dumps(out, indent=2)
    path = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_ring_jan01_lpi496_bharatiya_ganita/probes/chakravala_cubic_results.json"
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(text)
        fh.write("\n")
    # short stdout summary for the log
    print("D61", famous_assert["compositions"], famous_assert["final_bits"])
    print("quad_mean_index", quad["mean_ratio_index_over_ch"], "median", quad["median_ratio_index"])
    print("quad_bitwork_cf_over_ch", quad["bitwork_ratio_cf_over_ch"])
    print("disagree", quad["solution_disagreements"][:8], "count", len(quad["solution_disagreements"]))
    print("slower", quad["ch_slower_than_cf_index"][:8], "count", len(quad["ch_slower_than_cf_index"]))
    for f in cubic["fields"]:
        print(
            "FIELD", f["name"], "rank", f["dirichlet_unit_rank"],
            "N(theta)", f["norm_of_theta"],
            "enumH", f["enum"].get("height_reaching_rank"),
            "descent_red", None if not f["congruent_descent"] else f["congruent_descent"]["nontrivial_reductions"],
            "jpa_rank", None if not isinstance(f["jpa"], dict) else f["jpa"].get("unit_rank_seen", f["jpa"].get("skipped")),
        )
    print("D4det", tower["cartan_det_D4"], "E8det", tower["cartan_det_E8"])
    print("q_polar", tower["quaternion_polar_rank_mod_2"], "z_polar", tower["zorn_polar_rank_mod_2"])
    print("nilpotent", tower["zorn_nilpotent_zero_divisor_e_u1_squared"], "assoc", tower["zorn_associator_nonzero"])
    neon = crt["limb16"][0]
    print("neon_peak_u", neon["unreduced_peak_bits"], "g", neon["garner_peak_bits"], "M", neon["M_bits"], "digit", neon["garner_digit_product_peak_bits"])


if __name__ == "__main__":
    main()
