#!/usr/bin/env python3
"""Exact probes for Jiuzhang / Tianyuan bare operators.

Historical bookkeeping is separated from later fraction-free and CRT algorithms.
All arithmetic is int or fractions.Fraction except the circle/trapezoid tail,
which uses decimal.Decimal (explicit precision, no binary float in the verdicts).
"""

from __future__ import annotations

import math
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import combinations
from math import gcd


def fail(msg: str) -> None:
    raise SystemExit("FAIL " + msg)


def require(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def bitlen(n: int) -> int:
    return abs(int(n)).bit_length()


def max_bits(rows) -> int:
    m = 0
    for row in rows:
        for x in row:
            m = max(m, bitlen(x))
    return m


# ---------------------------------------------------------------------------
# Zhengfu: Liu Hui's four clauses are Z subtraction, nothing else.
# 同名相除, 异名相益, 正无人负之, 负无人正之.
# ---------------------------------------------------------------------------

def rod_sub(a: int, b: int) -> int:
    """Subtract rod b from rod a by the four 正负术 clauses."""
    if a == 0 and b == 0:
        return 0
    if b == 0:
        return a
    if a == 0:
        return -b  # 正无人负之 / 负无人正之
    if (a > 0 and b > 0) or (a < 0 and b < 0):
        return a - b  # 同名相除
    return a - b  # 异名相益: opposite names add the magnitudes, which is a-b


def check_zhengfu() -> None:
    samples = [0, 1, -1, 4, -7, 12, -12]
    for a in samples:
        for b in samples:
            require(rod_sub(a, b) == a - b, "zhengfu != Z subtraction on %d,%d" % (a, b))


# ---------------------------------------------------------------------------
# Fangcheng 直除: col_j := piv * col_j - head_j * col_pivot. No division.
# Bareiss: the same cross-multiply, then exact // previous pivot.
# They agree at depth 1 and diverge at depth >= 2.
# ---------------------------------------------------------------------------

def copy_cols(cols):
    return [c[:] for c in cols]


def fangcheng_eliminate(cols):
    """In-place column elimination, rightmost pivot first (九章右行).

    Returns the list of pivot multipliers applied to other columns
    (each multiplies det) and the max bit-size after every pivot.
    """
    n = len(cols)
    m = len(cols[0])
    factors = []
    bits = [max_bits([[cols[c][r] for c in range(n)] for r in range(m)])]
    # Pivot columns from the right, as in the Nine Chapters layout.
    for stage, k in enumerate(range(n - 1, 0, -1)):
        piv = cols[k][stage]
        require(piv != 0, "zero head at stage %d" % stage)
        for j in range(k):
            head = cols[j][stage]
            cols[j] = [piv * cols[j][r] - head * cols[k][r] for r in range(m)]
            factors.append(piv)
        bits.append(max_bits([[cols[c][r] for c in range(n)] for r in range(m)]))
    return factors, bits


def bareiss_eliminate(cols):
    """Same column order and cross-multiply, with exact // prev pivot."""
    n = len(cols)
    m = len(cols[0])
    prev = 1
    bits = [max_bits([[cols[c][r] for c in range(n)] for r in range(m)])]
    for stage, k in enumerate(range(n - 1, 0, -1)):
        piv = cols[k][stage]
        require(piv != 0, "bareiss zero head at stage %d" % stage)
        for j in range(k):
            head = cols[j][stage]
            new = []
            for r in range(m):
                num = piv * cols[j][r] - head * cols[k][r]
                require(num % prev == 0, "bareiss division not exact")
                new.append(num // prev)
            cols[j] = new
        prev = piv
        bits.append(max_bits([[cols[c][r] for c in range(n)] for r in range(m)]))
    return bits


def det_by_bareiss_rows(matrix):
    """Row Bareiss, no swap. Requires nonzero leading principal minors."""
    n = len(matrix)
    a = [row[:] for row in matrix]
    prev = 1
    for k in range(n - 1):
        piv = a[k][k]
        require(piv != 0, "row bareiss zero pivot")
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = a[k][k] * a[i][j] - a[i][k] * a[k][j]
                require(num % prev == 0, "row bareiss not exact")
                a[i][j] = num // prev
            a[i][k] = 0
        prev = piv
    return a[n - 1][n - 1]


def back_sub_fraction(cols):
    """Final-step division only. cols are upper-triangular in the historical
    right-to-left elimination order: after elimination, column j has zeros
    in rows 0..n-2-j? We solve the triangular system produced by fangcheng_eliminate
    on an augmented matrix whose last entry of each column is the constant.

    Layout: each column is [a0, a1, ..., a_{n-1}, const], equations are columns.
    After right-to-left elimination of heads 0,1,...,n-2, column k (0-based from
    the left) is zero in positions 0..n-2-k? Easier to solve generically by
    exact Fraction GE on the original, and use this only as a check that the
    triangular rods reproduce that solution.

    Here we read the triangular columns directly:
    the rightmost column was the first pivot and was never replaced.
    Its head sits at row 0. Subsequent pivot heads sit at row = stage.
    """
    n = len(cols)
    # Rebuild a row-echelon view: pivot row r is stored as the surviving
    # nonzero head. Use Fraction on the triangular columns as they stand.
    # Unknown x[r] multiplies row r. Column c is one equation.
    A = [[cols[c][r] for c in range(n)] for r in range(n)]
    b = [cols[c][n] for c in range(n)]
    x = [Fraction(0) for _ in range(n)]
    for r in range(n - 1, -1, -1):
        acc = Fraction(b[r])
        piv = None
        piv_c = None
        for c in range(n):
            if A[r][c] != 0 and all(A[rr][c] == 0 for rr in range(r)):
                # candidate pivot column for this row: first nonzero is here
                if piv is None:
                    piv = A[r][c]
                    piv_c = c
        require(piv is not None and piv != 0, "no pivot in row %d" % r)
        for c in range(n):
            if c != piv_c:
                acc -= Fraction(A[r][c]) * x[c]
        x[piv_c] = acc / Fraction(piv)
    return x


def grain_problem():
    """Nine Chapters, fangcheng problem 1, literal rod trace.

    Columns left, middle, right. Rows: 上禾, 中禾, 下禾, 实.
    """
    left = [1, 2, 3, 26]
    mid = [2, 3, 1, 34]
    right = [3, 2, 1, 39]
    # 以右行上禾遍乘中行而以直除
    mid = [3 * x for x in mid]
    mid = [mid[i] - 2 * right[i] for i in range(4)]
    require(mid == [0, 5, 1, 24], "middle column after first 直除 %s" % mid)
    left = [3 * x for x in left]
    left = [left[i] - 1 * right[i] for i in range(4)]
    require(left == [0, 4, 8, 39], "left column after first 直除 %s" % left)
    # 以中行中禾遍乘左行而以直除
    left = [5 * x for x in left]
    left = [left[i] - 4 * mid[i] for i in range(4)]
    require(left == [0, 0, 36, 99], "left column after second 直除 %s" % left)
    # Final division only.
    inferior = Fraction(99, 36)
    require(inferior == Fraction(11, 4), "下禾")
    # 5 * medium + 1 * inferior = 24
    medium = (Fraction(24) - inferior) / 5
    require(medium == Fraction(17, 4), "中禾")
    # 3 * superior + 2 * medium + 1 * inferior = 39
    superior = (Fraction(39) - 2 * medium - inferior) / 3
    require(superior == Fraction(37, 4), "上禾")
    coeff = [
        [1, 2, 3],
        [2, 3, 2],
        [3, 1, 1],
    ]
    det = det_by_bareiss_rows(coeff)
    require(det == -12, "grain det %s" % det)
    # Fangcheng diagonal product 36 * 5 * 3 = 540 = |det| * 3 * 3 * 5.
    require(36 * 5 * 3 == 540 and 540 // abs(det) == 45, "scale factor")
    return {
        "solution": (superior, medium, inferior),
        "det": det,
        "fangcheng_diag_product": 36 * 5 * 3,
        "bareiss_final_equals_det": det,
        "extra_factor": 45,
        "factor_breakdown": "3 * 3 * 5 (each scaled column contributes its pivot)",
    }


def eliminate_compare(matrix, consts=None):
    n = len(matrix)
    if consts is None:
        consts = [0] * n
    cols_f = [[matrix[r][c] for r in range(n)] + [consts[c]] for c in range(n)]
    cols_b = copy_cols(cols_f)
    factors, bits_f = fangcheng_eliminate(cols_f)
    bits_b = bareiss_eliminate(cols_b)
    # Depth-1 blocks must match exactly (prev pivot = 1).
    return {
        "factors": factors,
        "bits_fangcheng": bits_f,
        "bits_bareiss": bits_b,
        "max_fangcheng": max(bits_f),
        "max_bareiss": max(bits_b),
        "fangcheng_final_col0_bits": max(bitlen(x) for x in cols_f[0]),
        "bareiss_final_col0_bits": max(bitlen(x) for x in cols_b[0]),
    }


def schur_cross(A):
    p = A[0][0]
    n = len(A)
    return [[p * A[i][j] - A[i][0] * A[0][j] for j in range(1, n)] for i in range(1, n)], p


def schur_bareiss(A, prev):
    p = A[0][0]
    n = len(A)
    S = []
    for i in range(1, n):
        row = []
        for j in range(1, n):
            num = p * A[i][j] - A[i][0] * A[0][j]
            require(num % prev == 0, "nested bareiss schur not exact")
            row.append(num // prev)
        S.append(row)
    return S, p


def nested_schur(A):
    """Depth-k integer Schur.

    Depth 1 is one cross-multiply: fangcheng and Bareiss agree (divisor = 1).
    From depth 2, Bareiss divides by the pivot from the previous stage.
    The two chains no longer share pivots. The last Bareiss entry is det(A);
    the last cross-multiply entry is det(A) times the accumulated pivot product.
    """
    cross = [row[:] for row in A]
    bare = [row[:] for row in A]
    prev = 1
    report = []
    steps = len(A) - 1
    for depth in range(1, steps + 1):
        cross, p_cross = schur_cross(cross)
        bare, p_bare = schur_bareiss(bare, prev)
        if depth == 1:
            require(cross == bare, "depth-1 schur diverged")
        prev = p_bare
        report.append({
            "depth": depth,
            "cross_pivot_in": p_cross,
            "bareiss_pivot_in": p_bare,
            "cross_max_bits": max_bits(cross),
            "bareiss_max_bits": max_bits(bare),
            "cross00": cross[0][0],
            "bareiss00": bare[0][0],
        })
    det = det_by_bareiss_rows(A)
    require(report[-1]["bareiss00"] == det, "final bareiss schur != det (%s vs %s)" % (report[-1]["bareiss00"], det))
    require(report[-1]["cross00"] % det == 0, "cross final not a multiple of det")
    return det, report


def round_div(a: int, b: int) -> int:
    """Integer quotient q minimizing |a - q b|, ties toward 0."""
    if b < 0:
        q = round_div(-a, -b)
        return q
    q = a // b
    r = a - q * b
    if r > b - r:
        # r > b/2
        q += 1
    elif r == b - r:
        # tie: toward 0 means don't increase q if a and b same sign and q already toward 0
        if q > 0 or (q == 0 and a < 0):
            pass
        else:
            q += 1 if a > 0 else 0
    return q


def hnf_report(matrix):
    n = len(matrix)
    cols = [[matrix[r][c] for r in range(n)] for c in range(n)]
    peak = max(bitlen(cols[c][r]) for c in range(n) for r in range(n))

    def touch():
        nonlocal peak
        peak = max(peak, max(bitlen(cols[c][r]) for c in range(n) for r in range(n)))

    swaps = 0
    for i in range(n):
        guard = 0
        while any(cols[c][i] != 0 for c in range(i + 1, n)):
            guard += 1
            require(guard < 10000, "hnf guard")
            # place a nonzero pivot
            idxs = [c for c in range(i, n) if cols[c][i] != 0]
            c0 = min(idxs, key=lambda c: (abs(cols[c][i]), c))
            if c0 != i:
                cols[i], cols[c0] = cols[c0], cols[i]
                swaps += 1
                touch()
            piv = cols[i][i]
            for c in range(i + 1, n):
                if cols[c][i] == 0:
                    continue
                q = round_div(cols[c][i], piv)
                if q != 0:
                    for r in range(i, n):
                        cols[c][r] -= q * cols[i][r]
                    touch()
        if cols[i][i] == 0:
            return {"singular": True}
        if cols[i][i] < 0:
            for r in range(n):
                cols[i][r] = -cols[i][r]
            swaps += 1
            touch()
        piv = cols[i][i]
        for c in range(i):
            q = cols[c][i] // piv
            if cols[c][i] - q * piv < 0:
                q -= 1
            if q != 0:
                for r in range(i, n):
                    cols[c][r] -= q * cols[i][r]
                touch()
            require(0 <= cols[c][i] < piv, "hnf residue range")
    diag = [cols[i][i] for i in range(n)]
    result_bits = max(bitlen(cols[c][r]) for c in range(n) for r in range(n))
    return {
        "singular": False,
        "diag": diag,
        "diag_product": math.prod(diag),
        "intermediate_peak_bits": peak,
        "result_bits": result_bits,
        "swaps": swaps,
    }


# ---------------------------------------------------------------------------
# Dingshu
# ---------------------------------------------------------------------------

def factor_map(n: int) -> dict:
    require(n > 0, "modulus")
    vals = {}
    x = n
    p = 2
    while p * p <= x:
        while x % p == 0:
            vals[p] = vals.get(p, 0) + 1
            x //= p
        p += 1 if p == 2 else 2
    if x > 1:
        vals[x] = vals.get(x, 0) + 1
    return vals


def lcm(a: int, b: int) -> int:
    return a // gcd(a, b) * b


def lcm_all(xs) -> int:
    m = 1
    for x in xs:
        m = lcm(m, x)
    return m


def dingshu_valuation(moduli):
    """Assign each prime's maximal power to the first modulus that attains it.

    d_i | m_i, pairwise coprime, product = lcm. This is the operator that
    preserves the modulus. It is not Qin Jiushao's parity sentence.
    """
    facts = [factor_map(m) for m in moduli]
    owner = {}
    for i, f in enumerate(facts):
        for p, v in f.items():
            if p not in owner or v > owner[p][0]:
                owner[p] = (v, i)
    ding = [1] * len(moduli)
    for p, (v, i) in owner.items():
        ding[i] *= p ** v
    return ding


def yue_qi_bu_yue_ou(moduli):
    """Repeat 约奇弗约偶. Undefined when a sharing pair is both even or both odd.

    No 或约得五 exception: that sentence is a separate repair, tested apart.
    """
    m = list(moduli)
    for step in range(64):
        progressed = False
        for i, j in combinations(range(len(m)), 2):
            g = gcd(m[i], m[j])
            if g == 1:
                continue
            if m[i] % 2 == 0 and m[j] % 2 == 1:
                m[j] //= g
                progressed = True
            elif m[i] % 2 == 1 and m[j] % 2 == 0:
                m[i] //= g
                progressed = True
            else:
                kind = "even" if m[i] % 2 == 0 else "odd"
                return m, "UNDEFINED both-%s pair (%d,%d) at step %d" % (kind, m[i], m[j], step)
        if not progressed:
            return m, "STABLE"
    return m, "STEP_CAP"


def yue_with_five_ten_exception(moduli):
    """约奇弗约偶, but if reducing the odd one leaves a shared factor, reduce the even one instead.

    This is a reading of 或约得五，而彼有十，乃约偶而弗约奇. It still has no
    instruction when both moduli are even or both are odd.
    """
    m = list(moduli)
    for step in range(64):
        progressed = False
        for i, j in combinations(range(len(m)), 2):
            g = gcd(m[i], m[j])
            if g == 1:
                continue
            if m[i] % 2 == 1 and m[j] % 2 == 0:
                odd_i, even_i = i, j
            elif m[i] % 2 == 0 and m[j] % 2 == 1:
                odd_i, even_i = j, i
            else:
                kind = "even" if m[i] % 2 == 0 else "odd"
                return m, "UNDEFINED both-%s pair (%d,%d)" % (kind, m[i], m[j])
            trial = m[odd_i] // g
            if gcd(trial, m[even_i]) == 1:
                m[odd_i] = trial
            else:
                m[even_i] = m[even_i] // g
            progressed = True
        if not progressed:
            return m, "STABLE"
    return m, "STEP_CAP"


def coprime_descending(candidates, count, avoid=()):
    """Same guard as residue_product.coprime_descending / mixed_radix_zorn_crt."""
    kept = []
    for n in candidates:
        if len(kept) == count:
            break
        if all(gcd(n, q) == 1 for q in avoid) and all(gcd(n, q) == 1 for q in kept):
            kept.append(n)
    return kept


def garner(residues, moduli):
    value = residues[0] % moduli[0]
    prod = moduli[0]
    digit_bits = bitlen(moduli[0])
    for i in range(1, len(moduli)):
        mi = moduli[i]
        # digit = (r_i - value) * inv(prod) mod mi
        inv = pow(prod % mi, -1, mi)
        digit = ((residues[i] - value) * inv) % mi
        value = value + digit * prod
        prod *= mi
        digit_bits = max(digit_bits, bitlen(mi - 1) + bitlen(inv))
    return value, prod, digit_bits


def explicit_crt_peak_bits(moduli):
    M = math.prod(moduli)
    # one term r*(M/p)*inv is < p * (M/p) * p = p*M, times len sum
    peak = (len(moduli) * max(moduli) * M).bit_length()
    return M, peak


def check_dingshu_properties(moduli, ding):
    require(math.prod(ding) == lcm_all(moduli), "ding product != lcm for %s -> %s" % (moduli, ding))
    for i, j in combinations(range(len(ding)), 2):
        require(gcd(ding[i], ding[j]) == 1, "ding not coprime")
    for d, m in zip(ding, moduli):
        require(m % d == 0, "ding does not divide original modulus")


def crt_pairwise(residues, moduli):
    r, m = residues[0] % moduli[0], moduli[0]
    for ri, mi in zip(residues[1:], moduli[1:]):
        g = gcd(m, mi)
        if (ri - r) % g != 0:
            return None
        l = (m // g) * mi
        # r + m * t ≡ ri (mod mi)
        t = ((ri - r) // g) * pow(m // g, -1, mi // g) % (mi // g)
        r = (r + m * t) % l
        m = l
    return r, m


def dayan_qiuyi(a: int, m: int) -> int:
    """Euclidean continuant with the step-parity correction.

    Place 奇数 a, 定数 m, 天元 1. Each division updates 乘率 D := Q*D + C,
    swapping the previous D into C. Stop when the remainder is 1.
    Odd number of divisions returns (m - D) mod m; even returns D mod m.
    Verified below against pow(a, -1, m), not assumed.
    """
    require(gcd(a, m) == 1, "dayan not coprime")
    A, B = m, a % m
    if B == 0:
        fail("dayan zero")
    if B == 1:
        return 1
    C, D = 0, 1
    steps = 0
    while B != 1:
        Q = A // B
        A, B = B, A % B
        C, D = D, Q * D + C
        steps += 1
        require(steps < m + 2, "dayan loop")
    if steps % 2 == 1:
        return (m - D) % m
    return D % m


# ---------------------------------------------------------------------------
# Liu Hui polygon areas, exact Decimal half-angle, vs one-step weight 1/3.
# ---------------------------------------------------------------------------

def pi_decimal() -> Decimal:
    def atan_unit(k: int) -> Decimal:
        x = Decimal(1) / Decimal(k)
        term = x
        s = x
        xx = x * x
        # enough terms for 70 decimals at k>=5
        for n in range(1, 80):
            term *= -xx
            s += term / Decimal(2 * n + 1)
        return s

    return 4 * (4 * atan_unit(5) - atan_unit(239))


def polygon_doubling(levels: int):
    s = Decimal(3).sqrt() / 2  # sin(2π/6)
    c = Decimal(1) / 2         # cos(2π/6)
    n = 6
    out = []
    for _ in range(levels):
        area = (Decimal(n) / 2) * s
        out.append((n, area))
        s2 = ((1 - c) / 2).sqrt()
        c2 = ((1 + c) / 2).sqrt()
        s, c = s2, c2
        n *= 2
    return out


def trap_quarter_circle(n: int) -> Decimal:
    h = Decimal(1) / Decimal(n)
    acc = Decimal(1) / 2  # f(0)/2 + f(1)/2, f(1)=0
    for i in range(1, n):
        x = h * Decimal(i)
        acc += (1 - x * x).sqrt()
    return acc * h


# ---------------------------------------------------------------------------
# Yingbuzu
# ---------------------------------------------------------------------------

def yingbuzu(x1: Fraction, y1: Fraction, x2: Fraction, y2: Fraction) -> Fraction:
    """Signed excess/deficit. y>0 excess, y<0 deficit. Secant root."""
    return (x1 * y2 - x2 * y1) / (y2 - y1)


def divdiff2(f, a, b, c):
    def d1(u, v):
        return (f(u) - f(v)) / (u - v)
    return (d1(b, c) - d1(a, b)) / (c - a)


# ---------------------------------------------------------------------------
# Zengcheng shift tableau
# ---------------------------------------------------------------------------

def zengcheng_shift(coeffs_high, q: Fraction):
    """Repeated synthetic multiplication. coeffs of p(x+q), highest first."""
    res = []
    cur = [Fraction(c) for c in coeffs_high]
    while cur:
        row = []
        s = Fraction(0)
        for c in cur:
            s = c + q * s
            row.append(s)
        res.append(row[-1])
        cur = row[:-1]
    res.reverse()
    return res


def sign_variations(coeffs) -> int:
    nz = [c for c in coeffs if c != 0]
    return sum(1 for a, b in zip(nz, nz[1:]) if a * b < 0)


def taylor_shift_reference(coeffs_high, q: Fraction):
    """p(x+q) via binomial theorem on the monomial basis. Independent check."""
    # coeffs_high: degree d down to 0
    d = len(coeffs_high) - 1
    # convert to low-to-high
    low = list(reversed(coeffs_high))
    out_low = [Fraction(0) for _ in range(d + 1)]
    for k, ck in enumerate(low):
        # ck * (x+q)^k
        # binomial
        term = [Fraction(1)]
        for _ in range(k):
            nxt = [Fraction(0) for _ in range(len(term) + 1)]
            for i, v in enumerate(term):
                nxt[i] += v * q
                nxt[i + 1] += v
            term = nxt
        for i, v in enumerate(term):
            out_low[i] += ck * v
    return list(reversed(out_low))


# ---------------------------------------------------------------------------
# Zhaochafa: integer Newton binomial basis vs Faulhaber/Bernoulli monomials
# ---------------------------------------------------------------------------

def forward_diffs(seq):
    table = [list(seq)]
    while len(table[-1]) > 1 and any(table[-1]):
        row = table[-1]
        table.append([row[i + 1] - row[i] for i in range(len(row) - 1)])
        if all(v == 0 for v in table[-1]):
            break
    return table


def binom(n: int, k: int) -> int:
    if k < 0 or n < 0 or k > n:
        # Newton series for the polynomial extension uses generalized binomial
        # only at nonnegative integers here.
        return 0
    v = 1
    for i in range(k):
        v = v * (n - i) // (i + 1)
    return v


BERNOULLI = {
    0: Fraction(1),
    1: Fraction(-1, 2),  # the convention that makes Faulhaber match sum_{k=1}^n
    2: Fraction(1, 6),
    3: Fraction(0),
    4: Fraction(-1, 30),
    5: Fraction(0),
    6: Fraction(1, 42),
    7: Fraction(0),
    8: Fraction(-1, 30),
}


def faulhaber(p: int, n: int) -> Fraction:
    # 1/(p+1) * sum_{j=0}^p (-1)^j * C(p+1, j) * B_j * n^{p+1-j}
    s = Fraction(0)
    for j in range(p + 1):
        s += ((-1) ** j) * Fraction(binom(p + 1, j)) * BERNOULLI[j] * (n ** (p + 1 - j))
    return s / (p + 1)


def newton_binom_coeffs(seq):
    """Leading forward differences at 0: the Zhu-style integer triangle head."""
    table = forward_diffs(seq)
    return [row[0] for row in table if row]


# ---------------------------------------------------------------------------
# Polynomials: naive cross-multiply prem vs Sylvester Bareiss
# ---------------------------------------------------------------------------

def poly_trim(p):
    p = dict(p)
    return {k: v for k, v in p.items() if v != 0}


def poly_deg(p):
    p = poly_trim(p)
    if not p:
        return -1
    return max(p)


def poly_lc(p):
    d = poly_deg(p)
    if d < 0:
        return 0
    return p[d]


def poly_add(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, 0) + v
    return poly_trim(out)


def poly_scale(a, s):
    if s == 0:
        return {}
    return {k: v * s for k, v in a.items()}


def poly_shift(a, m):
    if m == 0:
        return dict(a)
    return {k + m: v for k, v in a.items()}


def poly_sub(a, b):
    return poly_add(a, poly_scale(b, -1))


def poly_bits(p):
    if not p:
        return 0
    return max(bitlen(v) for v in p.values())


def prem_cross(f, g):
    """Repeated 互乘 cross-multiply pseudo-remainder in Z[x]. No content removal."""
    f = poly_trim(f)
    g = poly_trim(g)
    if poly_deg(g) < 0:
        fail("prem by zero")
    steps = 0
    peak = max(poly_bits(f), poly_bits(g))
    while poly_deg(f) >= poly_deg(g):
        df, dg = poly_deg(f), poly_deg(g)
        # lc(g)*f - lc(f)*x^{df-dg}*g
        f = poly_sub(poly_scale(f, poly_lc(g)), poly_shift(poly_scale(g, poly_lc(f)), df - dg))
        steps += 1
        peak = max(peak, poly_bits(f))
        require(steps < 64, "prem steps")
    return f, steps, peak


def content(p):
    p = poly_trim(p)
    if not p:
        return 0
    g = 0
    for v in p.values():
        g = gcd(g, abs(v))
    return g


def det_fraction(matrix):
    """Exact det over Q. Row swaps allowed. Returns the integer determinant for an integer matrix."""
    n = len(matrix)
    a = [[Fraction(x) for x in row] for row in matrix]
    sign = 1
    det = Fraction(1)
    peak_num = 1
    for k in range(n):
        if a[k][k] == 0:
            swap_at = None
            for i in range(k + 1, n):
                if a[i][k] != 0:
                    swap_at = i
                    break
            if swap_at is None:
                return 0, peak_num
            a[k], a[swap_at] = a[swap_at], a[k]
            sign = -sign
        piv = a[k][k]
        det *= piv
        peak_num = max(peak_num, bitlen(det.numerator), bitlen(det.denominator))
        for i in range(k + 1, n):
            if a[i][k] == 0:
                continue
            factor = a[i][k] / piv
            for j in range(k, n):
                a[i][j] -= factor * a[k][j]
                peak_num = max(peak_num, bitlen(a[i][j].numerator), bitlen(a[i][j].denominator))
    out = sign * det
    require(out.denominator == 1, "integer matrix det left Q")
    return out.numerator, peak_num


def sylvester_det(f, g):
    """Resultant Res(f, g). Sylvester entries are the original coefficients.

    Determinant is over Q with pivoting, because a no-swap Bareiss run dies
    on a zero leading minor of this Sylvester matrix. That zero minor is
    itself a fact: the board cross-multiply never consults it.
    """
    f = poly_trim(f)
    g = poly_trim(g)
    m = poly_deg(f)
    n = poly_deg(g)
    require(m >= 0 and n >= 0, "sylvester deg")
    size = m + n
    M = [[0] * size for _ in range(size)]
    fc = [f.get(m - k, 0) for k in range(m + 1)]
    gc = [g.get(n - k, 0) for k in range(n + 1)]
    for i in range(n):
        for k, c in enumerate(fc):
            M[i][i + k] = c
    for i in range(m):
        for k, c in enumerate(gc):
            M[n + i][i + k] = c
    det, peak = det_fraction(M)
    return det, max_bits(M), peak


def poly_eval(p, x):
    s = 0
    for k, v in p.items():
        s += v * (x ** k)
    return s


# ---------------------------------------------------------------------------
# Chongcha as 2x2 fangcheng (depth 1: cross-multiply == Bareiss)
# ---------------------------------------------------------------------------

def chongcha(p, d, s1, s2):
    """Island height and distance from two poles.

    H = p + p*d/(s2-s1), D = s1*d/(s2-s1), with s2 != s1.
    Unknowns (H, D) from the similar-triangle rows.
    """
    # H*s1 - p*D = p*s1
    # H*s2 - p*D = p*s2 + p*d
    # Cross-multiply (depth-1 fangcheng / Cramer).
    # | p*s1   -p |      | s1  -p |
    # | p*s2+p*d -p |    | s2  -p |
    # det = -p*s1 - (-p)*s2 = p*(s2-s1)
    det = p * (s2 - s1)
    # replace first column by constants for H:
    # | b1  -p |
    # | b2  -p | = -p*b1 - (-p)*b2 = p*(b2-b1)
    b1 = p * s1
    b2 = p * s2 + p * d
    H = Fraction(p * (b2 - b1), det)
    # replace second column:
    # | s1 b1 |
    # | s2 b2 | = s1*b2 - s2*b1
    D = Fraction(s1 * b2 - s2 * b1, det)
    return H, D


def main():
    getcontext().prec = 70
    check_zhengfu()
    grain = grain_problem()
    print("GRAIN", grain)

    # Depth-1 identity on the grain coefficient columns, then a 4x4 where depth>=2 splits.
    grain_m = [
        [1, 2, 3],
        [2, 3, 2],
        [3, 1, 1],
    ]
    # Compare square (no constant) bit tracks by padding consts 0 — still scales.
    gcmp = eliminate_compare(grain_m, [26, 34, 39])
    print("GRAIN_BITS fangcheng", gcmp["bits_fangcheng"], "bareiss", gcmp["bits_bareiss"])

    M4 = [
        [12, 5, 3, 1],
        [7, 15, 4, 2],
        [3, 8, 11, 6],
        [1, 4, 9, 14],
    ]
    det4 = det_by_bareiss_rows(M4)
    require(det4 != 0, "M4 singular")
    cmp4 = eliminate_compare(M4, [1, 1, 1, 1])
    det4s, sch4 = nested_schur(M4)
    require(det4s == det4, "det mismatch")
    print("M4 det", det4)
    print("M4_BITS fangcheng", cmp4["bits_fangcheng"], "bareiss", cmp4["bits_bareiss"])
    print("M4_SCHUR", sch4)
    h4 = hnf_report(M4)
    require(not h4["singular"], "hnf singular")
    require(h4["diag_product"] == abs(det4), "hnf diag product %s vs %s" % (h4["diag_product"], det4))
    print("M4_HNF", h4)

    M6 = [
        [8, 3, 1, 4, 2, 5],
        [2, 9, 4, 1, 3, 2],
        [1, 2, 11, 5, 1, 3],
        [4, 1, 2, 10, 4, 1],
        [3, 2, 1, 3, 12, 4],
        [1, 4, 3, 2, 1, 9],
    ]
    det6 = det_by_bareiss_rows(M6)
    require(det6 != 0, "M6 singular")
    cmp6 = eliminate_compare(M6)
    det6s, sch6 = nested_schur(M6)
    require(det6s == det6, "M6 det")
    h6 = hnf_report(M6)
    require(h6["diag_product"] == abs(det6), "M6 hnf %s vs %s" % (h6["diag_product"], det6))
    print("M6 det", det6, "det_bits", bitlen(det6))
    print("M6_BITS fangcheng", cmp6["bits_fangcheng"], "bareiss", cmp6["bits_bareiss"])
    print("M6_SCHUR", sch6)
    print("M6_HNF diag", h6["diag"], "peak", h6["intermediate_peak_bits"], "result", h6["result_bits"])

    # One-step Schur equality, second-step divergence, on M4's top-left 3x3 as well.
    A3 = [row[:3] for row in M4[:3]]
    c1, p1 = schur_cross(A3)
    b1, _ = schur_bareiss(A3, 1)
    require(c1 == b1, "depth 1 schur must agree")
    c2, _ = schur_cross(c1)
    b2, _ = schur_bareiss(b1, p1)
    require(c2 != b2, "depth 2 schur must diverge")
    # c2 should be p1 * b2
    require(c2[0][0] == p1 * b2[0][0], "depth2 factor")
    print("DEPTH_SPLIT pivot", p1, "cross", c2[0][0], "bareiss", b2[0][0])

    # ----- dingshu -----
    pool = [256, 192, 240, 251, 257]
    ding = dingshu_valuation(pool)
    check_dingshu_properties(pool, ding)
    kept = coprime_descending(pool, 5)
    prod_kept = math.prod(kept)
    L = lcm_all(pool)
    require(prod_kept * 15 == L, "dropped factor should be 15, got L/kept=%s" % (Fraction(L, prod_kept)))
    yue, status = yue_qi_bu_yue_ou(pool)
    require(status.startswith("UNDEFINED"), status)
    yue2, status2 = yue_with_five_ten_exception(pool)
    require(status2.startswith("UNDEFINED"), status2)

    # (25, 10): bare parity repetition collapses a prime power; the five/ten exception saves it.
    bare_25, st_25 = yue_qi_bu_yue_ou([25, 10])
    require(st_25 == "STABLE", st_25)
    require(math.prod(bare_25) == 10 and lcm_all([25, 10]) == 50, "25,10 collapse %s" % bare_25)
    fix_25, stf = yue_with_five_ten_exception([25, 10])
    require(stf == "STABLE", stf)
    check_dingshu_properties([25, 10], dingshu_valuation([25, 10]))
    require(math.prod(fix_25) == 50 and gcd(fix_25[0], fix_25[1]) == 1, "exception failed %s" % fix_25)

    # (45, 75): both odd. Parity rule undefined. Full-gcd subtraction either way loses a token.
    both_odd, st_odd = yue_qi_bu_yue_ou([45, 75])
    require(st_odd.startswith("UNDEFINED"), st_odd)
    # strip full gcd from either side, then repeat: product != lcm
    def strip_all(a, b):
        aa, bb = a, b
        for _ in range(8):
            g = gcd(aa, bb)
            if g == 1:
                break
            aa //= g
        return aa, bb
    lost_a = strip_all(45, 75)
    lost_b = strip_all(75, 45)
    require(lost_a[0] * lost_a[1] != lcm(45, 75), "expected loss")
    require(lost_b[0] * lost_b[1] != lcm(45, 75), "expected loss")
    ding_45 = dingshu_valuation([45, 75])
    check_dingshu_properties([45, 75], ding_45)

    # kernels-style recovery vs dropped tokens vs spurious non-coprime Garner
    x_true = 123456789
    res = [x_true % m for m in pool]
    rec = crt_pairwise(res, pool)
    require(rec is not None and rec[0] == x_true % L and rec[1] == L, "pairwise crt")
    # reduced residues on dingshu digits
    res_d = [x_true % d if d != 1 else 0 for d in ding]
    # drop 1-moduli
    mods_d = [d for d in ding if d != 1]
    res_d = [x_true % d for d in mods_d]
    g_val, g_mod, g_digit_bits = garner(res_d, mods_d)
    require(g_val == x_true % L and g_mod == L, "garner dingshu")
    digit_mul_bits = max((m - 1) * (m - 1) for m in mods_d).bit_length()
    M_explicit, peak_explicit = explicit_crt_peak_bits(mods_d)
    # coprime_descending reconstruction cannot see mod 15
    res_k = [x_true % m for m in kept]
    g_drop, g_drop_mod, _ = garner(res_k, kept)
    require(g_drop_mod == prod_kept, "dropped modulus")
    require(g_drop != x_true % L, "dropped garner must not equal the full class")
    # incompatible system: reduced coprime CRT is spurious without the gcd check
    spur_m = [8, 12]
    spur_r = [7, 1]
    require((spur_r[0] - spur_r[1]) % gcd(8, 12) != 0, "should be incompatible")
    require(crt_pairwise(spur_r, spur_m) is None, "pairwise must reject")
    d_spur = dingshu_valuation(spur_m)
    # d should be [8, 3]
    check_dingshu_properties(spur_m, d_spur)
    r_spur = [spur_r[i] % d_spur[i] for i in range(2)]
    bad, bad_mod, _ = garner(r_spur, d_spur)
    require(bad_mod == 24, "spur modulus")
    require(bad % 12 != spur_r[1] % 12, "spurious class fails the original congruence")

    # dayan inverses
    dayan_fail = 0
    for m in range(2, 60):
        for a in range(1, m):
            if gcd(a, m) != 1:
                continue
            got = dayan_qiuyi(a, m)
            if got != pow(a, -1, m):
                dayan_fail += 1
                print("DAYAN_MISMATCH", a, m, got, pow(a, -1, m))
                break
        if dayan_fail:
            break
    require(dayan_fail == 0, "dayan mismatch count")

    # residue_product-style packer on range(256,1,-1): first two channels
    packed = coprime_descending(list(range(256, 1, -1)), 6)
    require(packed[0] == 256 and packed[1] == 255, "packer head %s" % packed[:4])

    print("DINGSHU pool", pool, "lcm", L, "lcm_bits", bitlen(L))
    print("  valuation", ding, "product", math.prod(ding))
    print("  yue_qi", status)
    print("  coprime_descending", kept, "product", prod_kept, "dropped_factor", L // prod_kept)
    print("  garner digit-stage counter", g_digit_bits, "max_digit_square_bits", digit_mul_bits, "horner bits", bitlen(g_mod))
    print("  explicit CRT peak bits", peak_explicit, "overshoot", peak_explicit - bitlen(M_explicit))
    print("  (25,10) bare parity ->", bare_25, "product", math.prod(bare_25), "lcm", 50)
    print("  (25,10) five/ten exception ->", fix_25)
    print("  (45,75) parity", st_odd, "strip", lost_a, lost_b, "lcm", lcm(45, 75), "valuation", ding_45)
    print("  spurious reduced CRT", bad, "mod", bad_mod, "ding", d_spur)
    print("  packer head", packed)
    print("  dayan sample", dayan_qiuyi(3800 % 83 if False else 65, 83) if gcd(65, 83) == 1 else None)

    # ----- geyuan -----
    pi = pi_decimal()
    areas = polygon_doubling(8)  # 6..768
    print("PI", pi)
    print("GEYUAN ratios (pi-S2n)/(S2n-Sn) and errors of weight 0, 1, 1/3")
    for i in range(len(areas) - 1):
        n, sn = areas[i]
        n2, s2 = areas[i + 1]
        gap = s2 - sn
        # enclosure: s2 < pi < s2 + gap
        require(s2 < pi < s2 + gap, "liu hui enclosure failed at n=%d" % n2)
        ratio = (pi - s2) / gap
        est = s2 + gap / 3
        err_lo = pi - s2
        err_hi = (s2 + gap) - pi
        err_third = abs(est - pi)
        print(
            "  n=%4d -> %4d ratio=%s err_lower=%s err_upper=%s err_1/3=%s"
            % (n, n2, ratio, err_lo, err_hi, err_third)
        )
    # one Romberg/Takebe second column at the fine end: combine two 1/3 estimates
    # r_{k,1} = s_{k} + (s_k - s_{k-1})/3
    # r_{k,2} = r_{k,1} + (r_{k,1} - r_{k-1,1})/(16-1)
    def col1(i):
        # i is the fine index
        return areas[i][1] + (areas[i][1] - areas[i - 1][1]) / 3
    i_fine = len(areas) - 1
    t1 = col1(i_fine)
    t1_prev = col1(i_fine - 1)
    t2 = t1 + (t1 - t1_prev) / (Decimal(16) - 1)
    print("  TAKEBE_COL fine_n", areas[i_fine][0], "err_1/3", abs(t1 - pi), "err_m2", abs(t2 - pi))

    print("SINGULAR trapezoid ratios for int_0^1 sqrt(1-x^2), target of 1/3 is the WRONG constant")
    target = pi / 4
    prev_T = None
    prev_E = None
    for n in (16, 32, 64, 128, 256, 512):
        T = trap_quarter_circle(n)
        E = T - target  # f''<0: graph lies above chords, so the trapezoid underestimates
        if prev_E is not None:
            ratio = E / (prev_E - E) if prev_E != E else None
            est = T + (T - prev_T) / 3
            print("  n=%3d E=%s ratio=%s err_of_1/3=%s" % (n, E, ratio, abs(est - target)))
        prev_T, prev_E = T, E
    r = Decimal(2) ** (Decimal("-1.5"))
    print("  predicted h^{3/2} ratio limit", (r / (1 - r)))

    # ----- yingbuzu -----
    def f_quad(x):
        return x * x - 2
    a, b = Fraction(1), Fraction(2)
    xs = yingbuzu(a, f_quad(a), b, f_quad(b))
    require(xs == Fraction(4, 3), "yingbuzu quad %s" % xs)
    # third divided difference of monic quadratic is 1
    # identity: x* - xs = -(x*-a)(x*-b)/(a+b), checked algebraically by clearing sqrt
    # Let e = xs_from_formula. We check the polynomial identity
    # (x-xs)*(a+b) + (x-a)(x-b) == 0 when x^2=2, i.e. the remainder in the basis (1, x).
    # (x-4/3)*3 + (x-1)(x-2) = 3x - 4 + x^2 - 3x + 2 = x^2 - 2. Zero on the root. Good.
    ident = lambda x: (x - xs) * (a + b) + (x - a) * (x - b)
    # ident(x) = x^2 - 2, so it vanishes exactly on the roots. Coefficient check:
    # expand ident
    # (x - 4/3)*3 + (x-1)(x-2) = 3x - 4 + x^2 - 3x + 2 = x^2 - 2
    require(ident(Fraction(0)) == -2 and ident(Fraction(1)) == -1, "identity expansion failed")
    # since ident(x) - (x^2 - 2) is quadratic and matches at 3 points? check leading and value:
    require(ident(Fraction(3)) == (9 - 2), "ident != x^2-2")
    # bound: max |(x-1)(x-2)| on [1,2] is 1/4
    err_bound = Fraction(1, 4) / (a + b)
    require(err_bound == Fraction(1, 12), "bound")
    enc = (xs - err_bound, xs + err_bound)
    require(enc == (Fraction(5, 4), Fraction(17, 12)), "enclosure %s" % (enc,))
    # true root is in the enclosure because |sqrt(2)-4/3| = |ident contribution| and
    # |(sqrt(2)-1)(sqrt(2)-2)| = |2 - 3*sqrt(2) + 2 wait| we already proved ident(x)=x^2-2
    # so error = -(x-a)(x-b)/(a+b) and |(x-a)(x-b)|<=1/4. Containment is the bound, not a float check.
    print("YINGBUZU xs", xs, "bound", err_bound, "enclosure", enc, "bracket_width", b - a)

    # non-monotone cubic: secant point is not a root
    def f_cubic(x):
        return x * x * x - x
    a2, b2 = Fraction(-2), Fraction(3, 2)
    xs2 = yingbuzu(a2, f_cubic(a2), b2, f_cubic(b2))
    require(f_cubic(xs2) != 0, "cubic secant accidentally a root")
    # roots in bracket: -1, 0, 1. distances
    print("YINGBUZU cubic xs", xs2, "f(xs)", f_cubic(xs2), "dist to {-1,0,1}",
          [abs(xs2 - r) for r in (Fraction(-1), Fraction(0), Fraction(1))])

    # convexity sign: for f(x)=x^2-2, f[a,b,x*]=1>0 and (x*-a)(x*-b)<0, so x*>xs.
    # The certified one-sided enclosure using the sign plus the bracket is [xs, b].
    print("YINGBUZU one-sided", (xs, b), "width", b - xs, "vs bound width", 2 * err_bound)

    # ----- chongcha -----
    p, d, s1, s2 = 3, 1000, 5, 8
    H, D = chongcha(p, d, s1, s2)
    require(H == 3 + Fraction(3 * 1000, 3), "H formula")
    require(D == Fraction(5 * 1000, 3), "D formula")
    # depth-1 cross multiply on the 2x2 equals Bareiss (prev=1)
    cols = [
        [s1, s2, p * s1],
        [-p, -p, p * s2 + p * d],
    ]
    # Not square unknowns in this layout. Cramer det already checked.
    M2 = [[s1, -p], [s2, -p]]
    require(det_by_bareiss_rows(M2) == p * (s2 - s1), "2x2 det")
    c, _ = schur_cross(M2)
    b, _ = schur_bareiss(M2, 1)
    require(c == b, "chongcha depth 1 is the agreeing case")
    print("CHONGCHA H", H, "D", D, "depth1_agree", c[0][0])

    # ----- zengcheng / budan -----
    # p(x)=(x-1)(x-2)(x-3)=x^3-6x^2+11x-6
    pcoef = [Fraction(1), Fraction(-6), Fraction(11), Fraction(-6)]
    shifted = zengcheng_shift(pcoef, Fraction(1))
    require(shifted == taylor_shift_reference(pcoef, Fraction(1)), "zengcheng != binomial")
    # p(y+1)=y(y-1)(y-2)=y^3-3y^2+2y
    require(shifted == [Fraction(1), Fraction(-3), Fraction(2), Fraction(0)], "shift by 1 %s" % shifted)
    # rows are f^{(k)}(1)/k! read from low degree: constant 0, first 2, second/2! = -3, third/3!=1
    sv0 = sign_variations(pcoef)
    at4 = zengcheng_shift(pcoef, Fraction(4))
    sv4 = sign_variations(at4)
    require(sv0 - sv4 == 3, "budan count %s %s" % (sv0, sv4))
    # al-Tusi style depression: kill quadratic term by shift of -b/(3a) = 2
    depressed = zengcheng_shift(pcoef, Fraction(2))
    require(depressed[1] == 0, "quadratic term not killed %s" % depressed)
    # y^3 + p y + q with p=-1, q=0. Discriminant -4 p^3 - 27 q^2 = 4
    pp, qq = depressed[2], depressed[3]
    disc = -4 * (pp ** 3) - 27 * (qq ** 2)
    require(disc == 4, "depressed disc %s coeffs %s" % (disc, depressed))
    print("ZENGCHENG shift1", shifted, "signvar", sv0, sv4, "depressed", depressed, "disc", disc)

    # ----- zhaochafa -----
    print("ZHAOCHA newton-binomial heads are integers; Faulhaber denominators are not")
    for pwr in range(1, 7):
        seq = [n ** pwr for n in range(0, 12)]
        heads = newton_binom_coeffs(seq)
        # reconstruct n^pwr at n=0..11
        for n in range(12):
            acc = sum(heads[k] * binom(n, k) for k in range(len(heads)) if k < len(heads))
            require(acc == n ** pwr, "newton reconstruct")
        # power sum via summing the binomial form, compare Faulhaber
        # sum_{n=1}^N n^p = sum_k heads[k] * sum_{n=1}^N C(n,k)
        # sum_{n=1}^N C(n,k) = C(N+1, k+1)
        N = 20
        total = sum(heads[k] * binom(N + 1, k + 1) for k in range(len(heads)))
        fau = faulhaber(pwr, N)
        require(fau == total, "faulhaber %s vs %s" % (fau, total))
        require(all(Fraction(h).denominator == 1 for h in heads), "heads not integer")
        mono = [Fraction(0) for _ in range(pwr + 2)]
        for j in range(pwr + 1):
            mono[pwr + 1 - j] += ((-1) ** j) * Fraction(binom(pwr + 1, j)) * BERNOULLI[j] / (pwr + 1)
        dens = [c.denominator for c in mono if c != 0]
        print("  p=%d newton_heads=%s monomial_denoms=%s" % (pwr, [int(h) for h in heads], dens))

    # ----- elimination swell: cross-multiply prem vs Sylvester det -----
    # Knuth's classic univariate pair (swell benchmark of the same operator, not a Song-Yuan text).
    def from_high(cs):
        d = len(cs) - 1
        return {d - i: c for i, c in enumerate(cs) if c}

    f = from_high([1, 0, 1, 0, -3, -3, 8, 2, -5])
    g = from_high([3, 0, 5, 0, -4, -9, 21])
    res, syl_bits, syl_ge_peak = sylvester_det(f, g)
    # Full cross-multiply PRS: keep every pseudo-remainder raw.
    # Primitive PRS: divide each remainder by its integer content before continuing.
    def prs_report(f0, g0, primitive):
        a, b = poly_trim(f0), poly_trim(g0)
        peak = max(poly_bits(a), poly_bits(b))
        trace = []
        while poly_deg(b) >= 0:
            rem, steps, pk = prem_cross(a, b)
            cont = content(rem)
            peak = max(peak, pk)
            trace.append((poly_deg(rem), poly_bits(rem), cont, steps))
            a = b
            if primitive and cont:
                b = {k: v // cont for k, v in rem.items()}
            else:
                b = rem
            if poly_deg(b) < 0:
                break
        return trace, peak, a
    raw_trace, raw_peak, raw_last = prs_report(f, g, False)
    prim_trace, prim_peak, prim_last = prs_report(f, g, True)
    print("PRS_RAW", raw_trace, "peak", raw_peak, "last_deg", poly_deg(raw_last), "last_bits", poly_bits(raw_last))
    print("PRS_PRIM", prim_trace, "peak", prim_peak, "last_deg", poly_deg(prim_last), "last_bits", poly_bits(prim_last))
    print("SYLVESTER det", res, "det_bits", bitlen(res), "matrix_entry_bits", syl_bits, "ge_peak_bits", syl_ge_peak)
    # The last nonzero raw remainder of a coprime pair is a constant multiple of the resultant
    # only after the sequence reaches degree 0. Check whatever constant we landed on.
    if poly_deg(raw_last) == 0 and res != 0:
        raw_c = poly_lc(raw_last)
        print("RAW_LAST/RESULTANT", Fraction(raw_c, res))

    # sparse bivariate, eliminate y. Coeffs are polys in x stored by doing prem in y with poly coeffs
    # encoded as integers via Kronecker for a CHECK, plus a direct bivariate prem bit report.
    # f = y^3 + x^3 , g = y + x^5 + 1, resultant in y is -(x^5+1)^3 + x^3? 
    # f(y)= y^3 + x^3, g= y - (-x^5-1), res = f(-x^5-1) = -(x^5+1)^3 + x^3
    fy = {3: {0: 1}, 0: {3: 1}}  # y^3 + x^3
    gy = {1: {0: 1}, 0: {5: 1, 0: 1}}  # y + x^5 + 1
    # prem in y where coefficients are dicts of x. Implement quickly.
    def bprem(f, g):
        # f, g: dict ydeg -> dict xdeg -> coeff
        def bbits(poly):
            m = 0
            for coeff in poly.values():
                for v in coeff.values():
                    m = max(m, bitlen(v))
            return m
        def bdeg(poly):
            poly = {k: poly_trim(v) for k, v in poly.items()}
            poly = {k: v for k, v in poly.items() if v}
            if not poly:
                return -1
            return max(poly)
        def blc(poly):
            return poly[bdeg(poly)]
        def bscale(poly, sdict):
            # multiply every coeff poly by sdict
            out = {}
            for k, coeff in poly.items():
                out[k] = poly_mul_uni(coeff, sdict)
            return out
        def bsub(a, b):
            keys = set(a) | set(b)
            out = {}
            for k in keys:
                out[k] = poly_sub(a.get(k, {}), b.get(k, {}))
            return {k: v for k, v in out.items() if v}
        def yshift_mul(poly, sdict, shift):
            scaled = bscale(poly, sdict)
            return {k + shift: v for k, v in scaled.items()}
        peak = bbits(f)
        steps_b = 0
        while bdeg(f) >= bdeg(g):
            df, dg = bdeg(f), bdeg(g)
            f = bsub(bscale(f, blc(g)), yshift_mul(g, blc(f), df - dg))
            steps_b += 1
            peak = max(peak, bbits(f))
            require(steps_b < 16, "bprem")
        return f, steps_b, peak
    # poly_mul_uni
    def poly_mul_uni(a, b):
        out = {}
        for i, va in a.items():
            for j, vb in b.items():
                out[i + j] = out.get(i + j, 0) + va * vb
        return poly_trim(out)
    elim, st_b, pk_b = bprem(fy, gy)
    require(st_b >= 1, "no elim")
    # elim should be the constant-in-y polynomial x^3 - (x^5+1)^3 with a sign from the prem multipliers.
    # One cross-multiply: deg gap = 2, we do steps until deg < 1, so 3 steps? 
    # Start deg 3 vs deg 1. Each step drops degree by 1 if lc is degree 0 (lc(g)=1).
    # f1 = 1*f - lc(f)*y^2 * g = y^3 + x^3 - y^2 (y + x^5 + 1) = y^3 + x^3 - y^3 - (x^5+1) y^2
    #     = x^3 - (x^5+1) y^2
    # continue. We'll just evaluate the resulting y-free poly against f(-x^5-1).
    require(bdeg_y(elim) <= 0, "not eliminated")
    got = elim.get(0, {})
    # expected f(-x^5-1) = - (x^5+1)^3 + x^3
    base = {5: 1, 0: 1}
    cube = poly_mul_uni(poly_mul_uni(base, base), base)
    expect = poly_sub({3: 1}, cube)  # x^3 - (x^5+1)^3
    # prem may carry a sign/content. Since lc(g)=1, prem of monic divisor in the simple loop
    # equals the evaluation up to sign? Check ratio by matching a probe point.
    probe_vals = []
    for xv in range(-3, 4):
        gv = poly_eval(got, xv)
        ev = poly_eval(expect, xv)
        probe_vals.append((gv, ev))
        require(gv == ev or gv == -ev, "bprem value %s vs %s at %s" % (gv, ev, xv))
    print("BIPREM steps", st_b, "peak_bits", pk_b, "result_bits", poly_bits(got), "agree_at", probe_vals[0])
    # Sylvester matrix in y is (3+1)=4 rows, entries are polys. Count structural nonzeros
    # vs a dense 4x4. f has 2 nonzero y-coeffs, g has 2. Shifts: n=1 row-shifts of f (3+1 cols occupied each),
    # m=3 row-shifts of g.
    print("SYLVESTER_SHAPE y-size", 3 + 1, "f_nonzero_y", 2, "g_nonzero_y", 2)

    # Laurent tai grid: multiplication recenters; it does not beat the cleared Cauchy product.
    # Elimination is where the negative powers matter: clearing x^{-3}+x^{3} raises degree by 3
    # before a Sylvester matrix is even built.
    laurent = {-3: 1, 3: 1}  # x^{-3} + x^{3}
    shift = 3
    cleared = {k + shift: v for k, v in laurent.items()}
    require(cleared == {0: 1, 6: 1}, "clear")
    require(poly_deg(cleared) - poly_deg(laurent_as_nonneg(laurent)) == 0 or poly_deg(cleared) == 6, "deg")
    print("LAURENT support", sorted(laurent), "cleared_degree", poly_deg(cleared), "valuation_gap", shift)

    print("ALL_ASSERTS_PASSED")


def bdeg_y(poly):
    poly = {k: v for k, v in poly.items() if v}
    if not poly:
        return -1
    return max(poly)


def laurent_as_nonneg(p):
    m = min(p)
    return {k - m: v for k, v in p.items()}


if __name__ == "__main__":
    main()
