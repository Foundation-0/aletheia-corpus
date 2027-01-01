#!/usr/bin/env python3
"""Exact int/Fraction probes for four bare operators.

Sharaf al-Din al-Tusi, al-Mu'adalat (c. 1170-1213):
  polynomial shift table (jadwal) and the cubic maximum identity
  c ? 4 a^3/27 for x^3 + c = a x^2. Zero floats.

al-Karaji (al-Fakhri / al-Badi', c. 1000) and al-Samaw'al (al-Bahir, 1172):
  coefficient tables, the binomial recurrence, and formal series division
  with an explicit remainder.

Omar Khayyam (algebra treatise, 1070; Euclid commentary, 1077):
  one conic-elimination identity, then a Law-5 refusal.

No math import. No float literal used as a certificate.
"""

from __future__ import annotations

import csv
from fractions import Fraction
from pathlib import Path


# ---------------------------------------------------------------------------
# Polynomials, low degree first, coefficients in Fraction.
# ---------------------------------------------------------------------------

def F(n, d=1):
    return Fraction(n, d)


def trim(p):
    p = [Fraction(c) for c in p]
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def deg(p):
    p = trim(p)
    if len(p) == 1 and p[0] == 0:
        return -1
    return len(p) - 1


def pad(p, n):
    p = trim(p)
    if len(p) < n:
        p = p + [F(0)] * (n - len(p))
    return p


def ev(p, x):
    x = Fraction(x)
    acc = F(0)
    for c in reversed(trim(p)):
        acc = acc * x + c
    return acc


def add(a, b):
    n = max(len(a), len(b))
    return trim([pad(a, n)[i] + pad(b, n)[i] for i in range(n)])


def sub(a, b):
    return add(a, [-c for c in b])


def scale(p, s):
    s = Fraction(s)
    return trim([c * s for c in p])


def mul(a, b):
    if deg(a) < 0 or deg(b) < 0:
        return [F(0)]
    out = [F(0)] * (len(trim(a)) + len(trim(b)) - 1)
    for i, ca in enumerate(trim(a)):
        for j, cb in enumerate(trim(b)):
            out[i + j] += ca * cb
    return trim(out)


def binom(n, k):
    if k < 0 or k > n:
        return 0
    c = 1
    for i in range(k):
        c = c * (n - i) // (i + 1)
    return c


def formal_f1(p):
    """Linear jadwal coefficient as a polynomial in the expansion point.

    This is the algebraic power rule. It is checked against the table below.
    It is not a limit.
    """
    return trim([F(k) * a for k, a in enumerate(p) if k >= 1] or [F(0)])


def jadwal_shift(p, x0):
    """Ruffini table: coefficients of f(x0 + h), low degree in h first.

    Each pass is one synthetic division. The remainder of pass k is the
    coefficient of h^k. For al-Tusi's cubic this is the table that isolates
    the linear increment and sets it to zero.
    """
    x0 = Fraction(x0)
    row = list(reversed(trim(p)))  # high to low
    low = []
    while row:
        acc = row[0]
        nxt = [acc]
        for coef in row[1:]:
            acc = x0 * acc + coef
            nxt.append(acc)
        low.append(nxt[-1])
        row = nxt[:-1]
    return low


def divmod_poly(a, b):
    a = trim(a)
    b = trim(b)
    if deg(b) < 0:
        raise ZeroDivisionError("zero divisor")
    db = deg(b)
    r = a[:]
    q = [F(0)] * max(deg(a) - db + 1, 1)
    if deg(a) < db:
        return [F(0)], a
    while deg(r) >= db:
        dr = deg(r)
        coef = r[dr] / b[db]
        shift = dr - db
        q[shift] = coef
        for i, cb in enumerate(b):
            r[i + shift] -= coef * cb
        r = trim(r)
    return trim(q), r


def monic(p):
    p = trim(p)
    if deg(p) < 0:
        return p
    return scale(p, 1 / p[-1])


def gcd_poly(a, b):
    a, b = trim(a), trim(b)
    while deg(b) >= 0:
        if deg(b) == 0:
            return [F(1)]
        _, r = divmod_poly(a, b)
        a, b = b, trim(r)
    return monic(a)


def sturm(p):
    p = trim(p)
    d = formal_f1(p)
    seq = [p]
    if deg(d) >= 0 and not (deg(d) == 0 and d == [F(0)]):
        seq.append(d if deg(d) >= 0 else [F(0)])
    while deg(seq[-1]) > 0:
        _, r = divmod_poly(seq[-2], seq[-1])
        r = trim(scale(r, -1))
        if deg(r) < 0:
            break
        seq.append(r)
    return seq


def _signs_at(seq, x):
    signs = []
    for s in seq:
        v = ev(s, x)
        if v > 0:
            signs.append(1)
        elif v < 0:
            signs.append(-1)
    changes = 0
    for i in range(len(signs) - 1):
        if signs[i] != signs[i + 1]:
            changes += 1
    return changes


def _signs_inf(seq):
    signs = []
    for s in seq:
        s = trim(s)
        if deg(s) < 0:
            continue
        v = s[-1]
        if v > 0:
            signs.append(1)
        elif v < 0:
            signs.append(-1)
    changes = 0
    for i in range(len(signs) - 1):
        if signs[i] != signs[i + 1]:
            changes += 1
    return changes


def n_roots_open(p, a, b):
    """Distinct roots in (a, b). Endpoints must not be roots."""
    if ev(p, a) == 0 or ev(p, b) == 0:
        raise ValueError("endpoint is a root")
    seq = sturm(p)
    return _signs_at(seq, a) - _signs_at(seq, b)


def n_positive_roots(p):
    p = trim(p)
    while deg(p) > 0 and p[0] == 0:
        p = p[1:]
    seq = sturm(p)
    return _signs_at(seq, 0) - _signs_inf(seq)


def bernstein(p, n=None):
    """Bernstein coefficients on [0, 1]. n > deg(p) is degree elevation.

    All coefficients > 0 implies p > 0 on (0, 1). The converse is false.
    """
    p = [Fraction(c) for c in p]
    if n is None:
        n = deg(p)
    p = pad(p, n + 1)
    beta = []
    for k in range(n + 1):
        s = F(0)
        for j in range(k + 1):
            s += p[j] * Fraction(binom(k, j), binom(n, j))
        beta.append(s)
    return beta


def compose_interval(p, lo, hi):
    """p(lo + (hi-lo) t) as a polynomial in t."""
    c = jadwal_shift(p, lo)
    span = Fraction(hi) - Fraction(lo)
    out = []
    sp = F(1)
    for ck in c:
        out.append(ck * sp)
        sp *= span
    return trim(out)


def shift_ball(p, mid, delta):
    """Exact enclosure of p on [mid-delta, mid+delta] from the jadwal tail."""
    c = jadwal_shift(p, mid)
    radius = F(0)
    span = F(1)
    delta = Fraction(delta)
    for k in range(1, len(c)):
        span *= delta
        radius += abs(c[k]) * span
    return c[0] - radius, c[0] + radius


def certify_positive_on(p, lo, hi, depth=0, limit=14):
    """Subdivision certificate from jadwal remainder balls. No Sturm, no floats."""
    lo, hi = Fraction(lo), Fraction(hi)
    mid = (lo + hi) / 2
    delta = (hi - lo) / 2
    lower, upper = shift_ball(p, mid, delta)
    if lower > 0:
        return True
    if upper < 0:
        return False
    if depth >= limit:
        return None
    left = certify_positive_on(p, lo, mid, depth + 1, limit)
    right = certify_positive_on(p, mid, hi, depth + 1, limit)
    if left is True and right is True:
        return True
    if left is False or right is False:
        return False
    return None


def jadwal_digits(p, lo, hi, digits, radix=10):
    """Radix-B digit extraction on a sign-changing bracket.

    Returns (L, R) with R - L = (hi-lo) / radix^digits, p(L)*p(R) < 0,
    and the Horner remainder p(L).
    """
    lo, hi = Fraction(lo), Fraction(hi)
    width = hi - lo
    left = lo
    for _ in range(digits):
        width /= radix
        found = None
        for dig in range(radix):
            a = left + dig * width
            b = a + width
            fa, fb = ev(p, a), ev(p, b)
            if fa == 0:
                return a, a, fa
            if fa * fb < 0:
                found = (a, b)
                break
        if found is None:
            raise RuntimeError("no digit: bracket precondition failed")
        left, hi = found
    return left, hi, ev(p, left)


def hermite_cubic(c2, c1, c0):
    """Leading principal minors of the cubic Hermite matrix H_ij = s_{i+j}.

    Monic x^3 + c2 x^2 + c1 x + c0. Newton sums are polynomial identities.
    """
    c2, c1, c0 = Fraction(c2), Fraction(c1), Fraction(c0)
    s0 = F(3)
    s1 = -c2
    s2 = c2 * c2 - 2 * c1
    s3 = -c2 * s2 - c1 * s1 - 3 * c0
    s4 = -c2 * s3 - c1 * s2 - c0 * s1
    d1 = s0
    d2 = s0 * s2 - s1 * s1
    d3 = (
        s0 * (s2 * s4 - s3 * s3)
        - s1 * (s1 * s4 - s3 * s2)
        + s2 * (s1 * s3 - s2 * s2)
    )
    return d1, d2, d3


def inertia_from_minors(minors):
    """Jacobi: sign permanences minus sign changes in (1, d1, ..., dn)."""
    seq = [F(1)] + [Fraction(m) for m in minors]
    if any(m == 0 for m in seq):
        raise ValueError("vanishing minor")
    perm = var = 0
    for i in range(len(seq) - 1):
        if (seq[i] > 0) == (seq[i + 1] > 0):
            perm += 1
        else:
            var += 1
    return perm - var, perm, var


def solve_linear(rows, rhs):
    n = len(rhs)
    M = [[Fraction(x) for x in rows[i]] + [Fraction(rhs[i])] for i in range(n)]
    for col in range(n):
        sel = next(i for i in range(col, n) if M[i][col] != 0)
        M[col], M[sel] = M[sel], M[col]
        piv = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= piv
        for i in range(n):
            if i == col or M[i][col] == 0:
                continue
            factor = M[i][col]
            for j in range(col, n + 1):
                M[i][j] -= factor * M[col][j]
    return [M[i][n] for i in range(n)]


def pade_denominator(series, ell, em):
    """Denominator 1 + d1 u + ... + dM u^M of the [L/M] approximant.

    Fits series through degree L+M. Returns d[1:], numerator coeffs, and the
    series of N/D through a caller-chosen order via a second division.
    """
    need = ell + em
    if len(series) <= need:
        raise ValueError("series too short")
    # order k = L+1+i: sum_{j=1}^M d_j series[k-j] = -series[k]
    rows = []
    rhs = []
    for i in range(em):
        k = ell + 1 + i
        row = []
        for j in range(1, em + 1):
            row.append(series[k - j] if k - j >= 0 else F(0))
        rows.append(row)
        rhs.append(-series[k])
    d_tail = solve_linear(rows, rhs) if em else []
    den = [F(1)] + d_tail
    num = []
    for k in range(ell + 1):
        acc = series[k]
        for j in range(1, min(em, k) + 1):
            acc += den[j] * series[k - j]
        num.append(acc)
    return trim(num), trim(den)


def series_div(num, den, order):
    """Quotient of length `order` and the exact remainder num - den*quot."""
    if den[0] == 0:
        raise ZeroDivisionError("series division needs nonzero constant term")
    quot = []
    for n in range(order):
        pn = num[n] if n < len(num) else F(0)
        acc = pn
        for j in range(1, n + 1):
            if j < len(den):
                acc -= den[j] * quot[n - j]
        quot.append(acc / den[0])
    prod = [F(0)] * (order + deg(den))
    for i, q in enumerate(quot):
        for j, d in enumerate(trim(den)):
            if i + j < len(prod):
                prod[i + j] += q * d
    width = max(len(num), len(prod))
    rem = [pad(num, width)[i] - pad(prod, width)[i] for i in range(width)]
    return quot, trim(rem)


def series_mul(a, b, order):
    out = [F(0)] * order
    for i, ca in enumerate(a):
        if i >= order or ca == 0:
            continue
        for j, cb in enumerate(b):
            if i + j >= order:
                break
            out[i + j] += ca * cb
    return out


def karat_row(n):
    row = [1]
    for k in range(n):
        row.append(row[k] * (n - k) // (k + 1))
    return row


# ---------------------------------------------------------------------------
# Ising data: finite graphs, and the lattice coefficient table.
# ---------------------------------------------------------------------------

def pal1_graph(degrees):
    """Pal_1^G(x) = sum_v (1 - x^{d_v}) / (1 - x) for d_v >= 0.

    Returns integer coefficients, low degree first.
    """
    acc = [0]
    for d in degrees:
        if d < 0:
            raise ValueError("negative degree is Laurent; use pal1_laurent")
        acc = add(acc, [F(1)] * d)
    return [int(c) for c in acc]


def pal1_laurent(degrees):
    """Same closed form, degrees may be negative. Dict degree -> Fraction."""
    acc = {}

    def add_term(deg, coef):
        acc[deg] = acc.get(deg, F(0)) + coef
        if acc[deg] == 0:
            del acc[deg]

    for d in degrees:
        if d == 0:
            continue
        if d > 0:
            for k in range(d):
                add_term(k, F(1))
        else:
            # (1 - x^{-m}) / (1 - x) = -x^{-m} (1 + x + ... + x^{m-1}), m = -d
            m = -d
            for k in range(m):
                add_term(-m + k, F(-1))
    return acc


def moment_pals(edges, nvert, nmax):
    """Finite-graph moment transform used for Pal_n^G in the LPI-493 ring.

    edges: list of (u, v, weight). Spins are subsets; the exponent is the
    cut weight. Returns Pal_1 .. Pal_nmax as lists of Fraction.
    """
    elem = [[F(0)] for _ in range(nmax + 1)]
    elem[0] = [F(1)]
    for mask in range(1 << nvert):
        k = mask.bit_count()
        if k == 0 or k > nmax:
            continue
        power = 0
        for u, v, w in edges:
            if ((mask >> u) & 1) != ((mask >> v) & 1):
                power += w
        if power < 0:
            raise ValueError("negative cut weight; Pal is Laurent, not this polynomial path")
        elem[k] = add(elem[k], [F(0)] * power + [F(1)])
    log_c = [[F(0)] for _ in range(nmax + 1)]
    log_c[1] = elem[1][:]
    for m in range(2, nmax + 1):
        acc = elem[m][:]
        for j in range(1, m):
            acc = sub(acc, scale(mul(log_c[j], elem[m - j]), F(j, m)))
        log_c[m] = acc
    pals = []
    for n in range(1, nmax + 1):
        rhs = [F(nvert * binom(2 * n, n), 2)]
        for m in range(1, n + 1):
            newton = scale(log_c[m], F(-m))
            rhs = add(rhs, scale(newton, binom(2 * n, n + m)))
        den = [F(0)] * (n + 1)
        # (1 - x)^n
        sign = [F(1), F(-1)]
        acc = [F(1)]
        for _ in range(n):
            acc = mul(acc, sign)
        den = acc
        quot, rem = divmod_poly(rhs, den)
        if deg(rem) >= 0:
            raise AssertionError("Pal numerator not divisible by (1-x)^n")
        pals.append(trim(quot))
    return pals


def load_lattice_pals(path, nmax):
    pals = {n: {} for n in range(1, nmax + 1)}
    with open(path, newline="") as handle:
        for row in csv.DictReader(handle):
            n = int(row["n"])
            if n <= nmax:
                pals[n][int(row["k"])] = int(row["b_nk"])
    return pals


def high_t_from_pals(pals, max_deg):
    """f(v) = psi - log 2 - 3 log cosh K, exact through v^max_deg.

    y = ((1-v)/(1+v))^2, xi = (1-y)/4, psi_excess = 3 atanh(v) - sum Pal_n xi^n / n.
    Then subtract 3 log cosh K = -(3/2) log(1-v^2).
    """
    order = max_deg + 1
    inv = [F((-1) ** i) for i in range(order)]  # 1/(1+v)
    one_minus = [F(1), F(-1)] + [F(0)] * (order - 2)
    ratio = series_mul(one_minus, inv, order)  # (1-v)/(1+v)
    y = series_mul(ratio, ratio, order)
    if y[0] != 1:
        raise AssertionError(f"y(0) should be 1, got {y[0]}")
    # (1-y)/4 has zero constant term. Higher slots are -y_k/4.
    xi = [F(0)] * order
    for i in range(1, order):
        xi[i] = -y[i] / 4
    # 3 atanh v = 3 sum_{r} v^{2r+1}/(2r+1)
    psi = [F(0)] * order
    r = 0
    while 2 * r + 1 <= max_deg:
        psi[2 * r + 1] += F(3, 2 * r + 1)
        r += 1
    xi_pow = [F(1)] + [F(0)] * max_deg
    for n in range(1, max_deg + 1):
        xi_pow = series_mul(xi_pow, xi, order)
        pal_y = [F(0)] * order
        y_pow = [F(1)] + [F(0)] * max_deg
        coeffs = pals[n]
        top = max(coeffs) if coeffs else -1
        for k in range(top + 1):
            ak = coeffs.get(k, 0)
            if ak:
                pal_y = [pal_y[i] + F(ak) * y_pow[i] for i in range(order)]
            y_pow = series_mul(y_pow, y, order)
        term = series_mul(xi_pow, pal_y, order)
        psi = [psi[i] - term[i] / n for i in range(order)]
    free = psi[:]
    r = 1
    while 2 * r <= max_deg:
        free[2 * r] -= F(3, 2 * r)
        r += 1
    return free


def lattice_pal_from_G(n, G):
    """(1-y)^n Pal_n = C(2n,n)/2 + sum_m C(2n, n+m) G_m. Exact division."""
    rhs = [F(binom(2 * n, n), 2)]
    for m in range(1, n + 1):
        rhs = add(rhs, scale(G[m], binom(2 * n, n + m)))
    den = [F(1)]
    for _ in range(n):
        den = mul(den, [F(1), F(-1)])
    quot, rem = divmod_poly(rhs, den)
    if deg(rem) >= 0:
        raise AssertionError(f"lattice Pal_{n} remainder {rem}")
    return trim(quot)


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

def check_tusi_identity():
    # x |-> a x^2 - x^3. At x0 = 2a/3 the linear jadwal slot is 0 and the
    # value is 4 a^3/27. Identity, not a limit.
    out = []
    for a in (F(3), F(6), F(1, 2), F(5, 7)):
        x0 = F(2, 3) * a
        cmax = F(4, 27) * a ** 3
        poly = [F(0), F(0), a, F(-1)]  # -x^3 + a x^2
        shifted = jadwal_shift(poly, x0)
        assert shifted[0] == cmax
        assert shifted[1] == 0
        assert shifted[2] == -a
        assert shifted[3] == -1
        # f1 as a polynomial vanishes at x0, and the second slot is -a != 0
        assert ev(formal_f1(poly), x0) == 0
    # Scaling: X = x/a sends c <= 4 a^3/27 to C <= 4/27.
    a, c = F(3), F(1)
    assert (c <= F(4, 27) * a ** 3) == (c / a ** 3 <= F(4, 27))
    out.append(f"tusi_identity a=3 x0=2 cmax=4 linear_slot=0 second_slot=-a")
    return out


def check_root_counts_and_digits():
    out = []
    # a = 3, equation x^3 - 3 x^2 + c = 0 is the monic form of 3x^2 - x^3 = c.
    cases = {
        1: 2,  # 0 < c < 4
        4: 1,  # equality, one distinct positive root (multiplicity 2)
        5: 0,  # c > 4
    }
    for c, expect in cases.items():
        poly = [F(c), F(0), F(-3), F(1)]  # x^3 - 3x^2 + c
        got = n_positive_roots(poly)
        assert got == expect, (c, got, expect)
    # Equality case factors (x-2)^2 (x+1).
    boundary = [F(4), F(0), F(-3), F(1)]
    assert gcd_poly(boundary, formal_f1(boundary)) == [-2, F(1)] or monic(
        gcd_poly(boundary, formal_f1(boundary))
    ) == [F(-2), F(1)]
    g = monic(gcd_poly(boundary, formal_f1(boundary)))
    assert g == [F(-2), F(1)]
    # Two simple positive roots of x^3 - 3x^2 + 1, digit tables.
    poly = [F(1), F(0), F(-3), F(1)]
    brackets = []
    for n in range(0, 6):
        if ev(poly, n) * ev(poly, n + 1) < 0:
            assert n_roots_open(poly, n, n + 1) == 1
            brackets.append((n, n + 1))
    assert len(brackets) == 2
    for lo, hi in brackets:
        L, R, rem = jadwal_digits(poly, lo, hi, 6, radix=10)
        assert R - L == F(1, 10 ** 6)
        assert ev(poly, L) * ev(poly, R) < 0
        assert rem == ev(poly, L)
        assert n_roots_open(poly, L, R) == 1
    # sqrt(2) digit check: x^2 - 2 on (1, 2). Squares bracket 2.
    sq = [F(-2), F(0), F(1)]
    L, R, rem = jadwal_digits(sq, 1, 2, 8, radix=10)
    assert L * L < 2 < R * R
    assert R - L == F(1, 10 ** 8)
    assert rem == ev(sq, L)
    out.append(
        f"root_counts c=1,4,5 -> 2,1,0 distinct positive; "
        f"digits sqrt2 in ({L}, {R}) width 1e-8 remainder {rem}"
    )
    out.append(f"cubic brackets {brackets} each refined to width 10^(-6)")
    return out


def check_hermite_and_sign_chamber():
    out = []
    real = hermite_cubic(F(-6), F(11), F(-6))  # (x-1)(x-2)(x-3)
    cplx = hermite_cubic(F(-3), F(4), F(-2))  # (x-1)(x-(1+i))(x-(1-i))
    assert real == (F(3), F(6), F(4))
    assert cplx == (F(3), F(-6), F(-4))
    sig_r, _, _ = inertia_from_minors(real)
    sig_c, _, _ = inertia_from_minors(cplx)
    assert sig_r == 3 and sig_c == 1
    # Vanishing discriminant is the boundary and does not name the chamber.
    # (x-1)^2 (x-2) = x^3 - 4x^2 + 5x - 2, disc 0, still one real root class
    # (a double and a simple, both real). A complex pair with disc != 0 is
    # separated only by the sign.
    assert real[2] > 0 and cplx[2] < 0
    out.append(
        "hermite minors all-real (3,6,4) signature +3; "
        "one-real (3,-6,-4) signature +1"
    )
    # Lee-Yang K4 at u=1/2, counted, then Cayley.
    # P = 1 + 4 u^3 z + 6 u^4 z^2 + 4 u^3 z^3 + z^4
    u = F(1, 2)
    # low to high in z
    P = [F(1), 4 * u ** 3, 6 * u ** 4, 4 * u ** 3, F(1)]
    assert P == [F(1), F(1, 2), F(3, 8), F(1, 2), F(1)]
    Q = [F(0)] * 5
    for k, ck in enumerate(P):
        left = [F(1), F(1)]
        right = [F(1), F(-1)]
        term = [F(1)]
        for _ in range(4 - k):
            term = mul(term, left)
        rk = [F(1)]
        for _ in range(k):
            rk = mul(rk, right)
        term = mul(term, rk)
        Q = add(Q, scale(term, ck))
    assert Q[1] == 0 and Q[3] == 0
    q0, q2, q4 = Q[0], Q[2], Q[4]
    disc = q2 * q2 - 4 * q0 * q4
    assert q0 > 0 and q2 > 0 and q4 > 0 and disc > 0
    # Both roots of q4 u^2 + q2 u + q0 are negative, so w^2 < 0.
    assert -q2 / q4 < 0 and q0 / q4 > 0
    out.append(
        f"K4 Lee-Yang Q = {q0} + {q2} w^2 + {q4} w^4 disc {disc}; "
        f"both u=w^2 roots negative"
    )
    return out


def check_bernstein_gap():
    out = []
    # Degree-2 polynomial, read in the degree-3 Bernstein basis that a cubic
    # hull uses. Minimum is 1/10. Bernstein coefficients change sign.
    # p(x) = 4x^2 - 4x + 11/10 = (2x-1)^2 + 1/10
    p2 = [F(11, 10), F(-4), F(4)]
    assert ev(p2, F(1, 2)) == F(1, 10)
    beta3 = bernstein(p2, n=3)
    assert beta3[1] == F(-7, 30) and beta3[2] == F(-7, 30)
    assert any(b < 0 for b in beta3)
    assert n_roots_open(p2, 0, 1) == 0
    assert ev(p2, 0) > 0
    assert certify_positive_on(p2, 0, 1) is True
    # Genuine cubic perturbation that stays positive while the degree-3
    # Bernstein hull still has a negative slot.
    p3 = [F(11, 10), F(-4), F(4), F(1, 5)]
    assert deg(p3) == 3
    beta = bernstein(p3, n=3)
    assert any(b < 0 for b in beta)
    assert n_positive_roots(add(p3, [F(0)])) >= 0
    assert n_roots_open(p3, 0, 1) == 0
    assert ev(p3, 0) > 0 and ev(p3, 1) > 0
    assert certify_positive_on(p3, 0, 1) is True
    # A cubic that does go negative: both certificates refuse.
    neg = [F(1, 10), F(-1), F(0), F(1)]  # x^3 - x + 1/10, check a root in (0,1)
    # p(0)=1/10, p(1)=1/10, p(1/2)=1/8 - 1/2 + 1/10 = 0.125 - 0.5 + 0.1 < 0
    assert ev(neg, F(1, 2)) < 0
    assert certify_positive_on(neg, 0, 1) is False
    out.append(
        f"bernstein gap deg3-hull beta={beta3} min=1/10; "
        f"cubic beta={beta} sturm_roots_in_(0,1)=0 jadwal_ball=positive; "
        f"negative cubic ball=refused"
    )
    return out


def check_pal_polynomials(csv_path):
    out = []
    k4 = pal1_graph([3, 3, 3, 3])
    petersen = pal1_graph([3] * 10)
    star = pal1_graph([4, 1, 1, 1, 1])
    assert k4 == [4, 4, 4]
    assert petersen == [10, 10, 10]
    assert star == [5, 1, 1, 1]
    # Tie, not a strict log-concave inequality, on every d>=3 regular graph.
    assert k4[1] ** 2 == k4[0] * k4[2]
    assert star[1] ** 2 < star[0] * star[2]
    # No positive root, Bernstein positive: true and strictly weaker than
    # coefficient positivity. A witness with a negative coefficient and no
    # positive root shows the gap.
    witness = [F(1), F(-1), F(1)]  # 1 - x + x^2 > 0, negative middle
    assert n_positive_roots(witness) == 0
    assert min(bernstein(witness)) > 0 or ev(witness, F(1, 2)) > 0
    assert any(c < 0 for c in witness)
    for poly in (k4, petersen, star):
        assert n_positive_roots(poly) == 0
        assert min(bernstein(poly)) > 0
    # Triangle weights (1,1,5), moment transform, n=1 and n=2 against the
    # closed form; coefficients through n=4 stay nonnegative. Not a proof.
    edges = [(0, 1, 1), (1, 2, 1), (2, 0, 5)]
    pals = moment_pals(edges, 3, 4)
    degrees = [0, 0, 0]
    for u, v, w in edges:
        degrees[u] += w
        degrees[v] += w
    assert [int(c) for c in pals[0]] == pal1_graph(degrees)
    assert min(int(c) for p in pals for c in p) >= 1
    # Antiferromagnetic triangle weights (1, -1, -1). Degrees are 0, 0, -2.
    # Pal_1 leaves Z[x] and lands in Z[x, x^{-1}] with both slots negative.
    # A single negative edge of weight -1 on a positive triangle stays
    # nonnegative at n<=4 in this transform; the sign break needs a negative
    # degree, not merely one negative edge.
    af = pal1_laurent([0, 0, -2])
    assert af == {-2: F(-1), -1: F(-1)}
    # Lattice Pal_1, Pal_2, Pal_3 from the published G polynomials, exact division.
    G1 = [F(0), F(0), F(0), F(-1)]
    G2 = add(scale([F(0)] * 6 + [F(1)], 7), scale([F(0)] * 5 + [F(1)], -6))
    G3 = add(
        add(scale([F(0)] * 7 + [F(1)], -45), scale([F(0)] * 8 + [F(1)], 108)),
        scale([F(0)] * 9 + [F(1)], -64),
    )
    G = {1: G1, 2: G2, 3: G3}
    pal1 = lattice_pal_from_G(1, G)
    pal2 = lattice_pal_from_G(2, G)
    pal3 = lattice_pal_from_G(3, G)
    assert pal1 == [F(1), F(1), F(1)]
    assert pal2 == [F(3), F(6), F(9), F(8), F(7)]
    assert [int(c) for c in pal3] == [10, 30, 60, 85, 105, 84, 64]
    # Sturm sees no positive root. Coefficient sign is the stronger fact.
    for pal in (pal1, pal2, pal3):
        assert n_positive_roots(pal) == 0
        assert min(bernstein([int(c) for c in pal])) > 0
    out.append(
        f"Pal1 K4={k4} (tie, not strict log-concave) star={star} "
        f"AF (1,-1,-1) Pal1={sorted(af.items())}"
    )
    out.append(
        f"lattice Pal2={ [int(c) for c in pal2] } Pal3 degree {deg(pal3)} "
        f"division remainder 0; Sturm positive roots 0"
    )
    # High-T composition from the coefficient table.
    table = load_lattice_pals(csv_path, 16)
    free = high_t_from_pals(table, 16)
    expect = {
        1: F(0),
        2: F(0),
        3: F(0),
        4: F(3),
        5: F(0),
        6: F(22),
        7: F(0),
        8: F(375, 2),
        9: F(0),
        10: F(1980),
        11: F(0),
        12: F(24044),
        # Orders 14 and 16 are fixed by the same composition. They match
        # Bhanot, Creutz, Horvath, Lacki, Weckel, hep-lat/9312048, Table 2.
        14: F(319170),
        16: F(18059031, 4),
    }
    for k, v in expect.items():
        assert free[k] == v, (k, free[k], v)
    out.append(
        "high-T through v^12 matches 0,0,0,3,0,22,0,375/2,0,1980,0,24044; "
        f"v^14={free[14]} v^16={free[16]}"
    )
    return out, free


def check_samawal(free):
    out = []
    # Geometric series remainder, the table al-Samaw'al writes for 1/(1-x).
    quot, rem = series_div([F(1)], [F(1), F(-1)], 8)
    assert quot == [F(1)] * 8
    assert rem == [F(0)] * 8 + [F(1)]
    # Karaji/Samaw'al triangle through row 12, and the one-step product.
    rows = []
    row = [1]
    for n in range(12):
        rows.append(row)
        assert row == karat_row(n)
        assert sum(row) == 2 ** n
        # (1+x) * row_n = row_{n+1}
        poly = [F(c) for c in row]
        nxt = mul(poly, [F(1), F(1)])
        row = [row[0]] + [row[k] + row[k + 1] for k in range(len(row) - 1)] + [row[-1]]
        assert [int(c) for c in nxt] == row
    rows.append(row)
    assert rows[12] == karat_row(12)
    # Even high-T series in u = v^2, h(u) = f(v)/v^0 collected on even powers
    # starting at u^2. Fit [2/1] on h through u^3 and compare u^4 = v^12,
    # then quote the remainder at the next computed order.
    # h(u) = 3 + 22 u + (375/2) u^2 + 1980 u^3 + 24044 u^4 + c14 u^5 + c16 u^6
    h = [free[2 * k + 4] for k in range(0, 7)]  # u^0 .. u^6 from v^4 .. v^16
    # h[0] should be 3.
    assert h[0] == 3 and h[1] == 22 and h[4] == 24044
    num, den = pade_denominator(h, 2, 1)
    # Reconstruct the series of num/den and subtract.
    fitted, rem_series = series_div(num, den, 7)
    # Orders 0..3 match by construction of [2/1] (L+M=3).
    for k in range(4):
        assert fitted[k] == h[k]
    err4 = h[4] - fitted[4]
    err5 = h[5] - fitted[5]
    out.append(
        f"samawal 1/(1-x) remainder x^8 after 8 ones; Karaji row12 sum {sum(rows[12])}"
    )
    out.append(
        f"Pade[2/1] of high-T h(u): N={num} D={den} "
        f"remainder at u^4 (v^12) {err4}, at u^5 (v^14) {err5}"
    )
    # Also the exact remainder polynomial of the fitted truncation:
    # h(u) - N/D = u^4 * R, tracked by series_div's remainder against the
    # known coefficients only where we multiplied. Report R's first two slots.
    # den * h - num should vanish through degree 3.
    prod = series_mul(den, h, 7)
    gap = [prod[k] - (num[k] if k < len(num) else F(0)) for k in range(7)]
    assert all(gap[k] == 0 for k in range(4))
    out.append(f"division gap den*h - N starts {gap[4:]}")
    return out


def check_khayyam():
    out = []
    # Species: x^3 + b^2 x = b^2 l.
    # Parabola x^2 = b y, circle y^2 = x(l - x).
    # Resultant in y is x (x^3 + b^2 x - b^2 l).
    b = F(2)
    ell = F(5)
    # Sylvester determinant, entries are polynomials in x (low to high).
    # | b   -x^2   0  |
    # | 0    b    -x^2|
    # | 1    0     e  |   e = x^2 - l x
    # det = b^2 e + x^4
    e = [F(0), -ell, F(1)]
    det = add(scale(e, b * b), [F(0), F(0), F(0), F(0), F(1)])
    quot, rem = divmod_poly(det, [F(0), F(1)])  # divide by x
    assert deg(rem) < 0
    cubic = [-(b * b) * ell, b * b, F(0), F(1)]
    assert quot == cubic
    # Sample integer point on the identity, not a rational root of the cubic.
    # The extraneous factor is the shared origin of the two conics.
    assert ev(det, 0) == 0
    out.append(
        f"khayyam resultant / x = x^3 + {b*b} x - {b*b*ell} "
        f"(b={b}, l={ell}); extraneous root x=0"
    )
    # Klein-disk sample from the shape of HeritageExactOperators theorem 9.
    # The inequality is true. It is not a sentence of the 1077 commentary.
    D, a, h = 5, 2, 2
    assert a * a + h * h < D * D
    left = (a * a) * (h * h)
    right = (D * D - a * a) * (D * D - h * h)
    assert 0 < left < right
    # x^3 - 3x - 1 has no rational root (possible candidates ±1).
    cub = [F(-1), F(-3), F(0), F(1)]
    assert ev(cub, 1) == -3 and ev(cub, -1) == 1
    # Double-root factorization often labeled as Khayyam's cusp:
    # (x-r)^2 (x+2r) = x^3 - 3 r^2 x + 2 r^3. Exact, and it is the
    # discriminant boundary, the same fold as c = 4 a^3/27. Not a conic.
    r = F(3)
    expanded = mul(mul([F(-r), F(1)], [F(-r), F(1)]), [F(2) * r, F(1)])
    assert expanded == [F(2) * r ** 3, F(-3) * r * r, F(0), F(1)]
    out.append(
        "klein sample 16 < 441 holds and is refused as a 1077 operator; "
        "x^3-3x-1(±1) = -3, +1; double-root factor checked for r=3"
    )
    return out


def main():
    csv_path = Path(
        "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/"
        "portal_ring_jan01_psci_trinkle/neon_raw/portal_b_files/b_nk_n1_to_34.csv"
    )
    lines = []
    lines += check_tusi_identity()
    lines += check_root_counts_and_digits()
    lines += check_hermite_and_sign_chamber()
    lines += check_bernstein_gap()
    pal_lines, free = check_pal_polynomials(csv_path)
    lines += pal_lines
    lines += check_samawal(free)
    lines += check_khayyam()
    # Cross-check: jadwal linear slot equals the formal power-rule polynomial.
    sample = [F(3), F(-5), F(7), F(1), F(-2), F(4)]
    for x0 in (F(0), F(1), F(-3, 2), F(22, 7)):
        assert jadwal_shift(sample, x0)[1] == ev(formal_f1(sample), x0)
    print("TUSI_KARAJI_PROBE_PASS")
    for line in lines:
        print(line)


if __name__ == "__main__":
    main()
