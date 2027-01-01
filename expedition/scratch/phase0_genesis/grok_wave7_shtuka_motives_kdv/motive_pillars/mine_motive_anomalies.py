#!/usr/bin/env python3
"""Exact integral anomalies for Cartier windows and nodal cubic trace lattices.

Family C_n(t): the 2x2 integer matrix of selected coefficients of
(x^5 + t*x + 1)^((n-1)/2), the integral Cartier-Manin window of
y^2 = x^5 + t*x + 1 before any reduction modulo n.

Tracks
  A. Mod-5 vanishing wall at t=0 (proved for every odd n>=3).
  B. Closed Smith forms on the seven odd n whose windows are monomials.
  C. Invertibility gap: C_n(t) in GL(2,Q) and in GL(2,Z/nZ), while the
     Smith form has first invariant factor > 1 (torsion invisible over Q
     and invisible modulo n).
  D. Hasse-jet torsion that survives on the Cartier vanishing wall.
  E. Trace-Gram Smith form of the nodal/cuspidal order Z[x]/(x-r)^2(x-s),
     and two monogenic cubics with the same discriminant and different
     Smith forms.

Zero third-party imports. Arithmetic is int and fractions.Fraction.
There is no assert statement. Failures raise SystemExit.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from math import gcd


# ---------------------------------------------------------------------------
# Smith normal form
# ---------------------------------------------------------------------------

def egcd(a, b):
    a, b = abs(int(a)), abs(int(b))
    while b:
        a, b = b, a % b
    return a


def snf(matrix):
    """Positive invariant factors d1 | d2 | ... of an integer matrix.

    Zeros (free cokernel summands) are omitted. The zero matrix returns [].
    """
    if not matrix or not matrix[0]:
        return []
    A = [list(map(int, row)) for row in matrix]
    m = len(A)
    n = len(A[0])

    def row_swap(i, j):
        A[i], A[j] = A[j], A[i]

    def col_swap(i, j):
        for r in range(m):
            A[r][i], A[r][j] = A[r][j], A[r][i]

    def row_axpy(i, j, c):
        if c:
            ri = A[i]
            rj = A[j]
            for k in range(n):
                ri[k] += c * rj[k]

    def col_axpy(i, j, c):
        if c:
            for r in range(m):
                A[r][i] += c * A[r][j]

    r = 0
    while r < m and r < n:
        guard = 0
        while True:
            guard += 1
            if guard > 20000:
                raise RuntimeError("snf did not settle")
            pi = pj = None
            best = None
            for i in range(r, m):
                for j in range(r, n):
                    v = A[i][j]
                    if v and (best is None or abs(v) < best):
                        best = abs(v)
                        pi, pj = i, j
            if pi is None:
                diags = []
                for i in range(r):
                    if A[i][i]:
                        diags.append(abs(int(A[i][i])))
                return _normalize(diags)
            row_swap(r, pi)
            col_swap(r, pj)
            if A[r][r] < 0:
                for j in range(n):
                    A[r][j] = -A[r][j]
            changed = False
            piv = A[r][r]
            for i in range(r + 1, m):
                if A[i][r]:
                    q = A[i][r] // piv
                    row_axpy(i, r, -q)
                    if A[i][r]:
                        changed = True
            for j in range(r + 1, n):
                if A[r][j]:
                    q = A[r][j] // piv
                    col_axpy(j, r, -q)
                    if A[r][j]:
                        changed = True
            if changed:
                continue
            bad = False
            piv = A[r][r]
            for i in range(r, m):
                for j in range(r, n):
                    if A[i][j] % piv:
                        if i != r:
                            row_axpy(r, i, 1)
                        else:
                            col_axpy(r, j, 1)
                        bad = True
                        break
                if bad:
                    break
            if not bad:
                break
        r += 1
    diags = []
    for i in range(min(m, n)):
        if A[i][i]:
            diags.append(abs(int(A[i][i])))
        else:
            break
    return _normalize(diags)


def _normalize(diags):
    changed = True
    while changed:
        changed = False
        for i in range(len(diags) - 1):
            a, b = diags[i], diags[i + 1]
            g = egcd(a, b)
            if a != g:
                diags[i] = g
                diags[i + 1] = (a // g) * b
                changed = True
    return diags


def snf2(M):
    """Closed 2x2 Smith form, used as an independent check of snf()."""
    a, b = int(M[0][0]), int(M[0][1])
    c, d = int(M[1][0]), int(M[1][1])
    g = egcd(egcd(a, b), egcd(c, d))
    det = a * d - b * c
    if g == 0:
        return [], det
    if det == 0:
        return [g], det
    d2 = abs(det) // g
    if d2 * g != abs(det):
        raise RuntimeError("2x2 determinant is not divisible by the entry gcd")
    if d2 % g != 0:
        # Adjacent merge: Z/g x Z/d2 -> Z/gcd x Z/lcm. For a true entry-gcd
        # this branch does not fire; it is retained so a bug cannot pass quietly.
        h = egcd(g, d2)
        return _normalize([h, (g // h) * d2]), det
    return [g, d2], det


def det_small(M):
    """Exact determinant of a 0..4 square integer matrix."""
    n = len(M)
    if n == 0:
        return 1
    if n == 1:
        return int(M[0][0])
    if n == 2:
        return int(M[0][0]) * int(M[1][1]) - int(M[0][1]) * int(M[1][0])
    if n == 3:
        a, b, c = M[0]
        d, e, f = M[1]
        g, h, i = M[2]
        return (
            int(a) * (int(e) * int(i) - int(f) * int(h))
            - int(b) * (int(d) * int(i) - int(f) * int(g))
            + int(c) * (int(d) * int(h) - int(e) * int(g))
        )
    total = 0
    for j in range(n):
        minor = [[M[r][c] for c in range(n) if c != j] for r in range(1, n)]
        sign = -1 if j % 2 else 1
        total += sign * int(M[0][j]) * det_small(minor)
    return total


def determinantal_factors(M):
    """Invariant factors from gcd of minors. Independent of snf()."""
    if not M or not M[0]:
        return []
    rows = len(M)
    cols = len(M[0])
    rank_cap = min(rows, cols, 4)

    def combinations(indexes, k, start=0, prefix=None):
        if prefix is None:
            prefix = []
        if k == 0:
            yield tuple(prefix)
            return
        for i in range(start, len(indexes) - k + 1):
            prefix.append(indexes[i])
            yield from combinations(indexes, k - 1, i + 1, prefix)
            prefix.pop()

    delta = [1]
    rmax = 0
    for k in range(1, rank_cap + 1):
        g = 0
        any_minor = False
        for rs in combinations(list(range(rows)), k):
            for cs in combinations(list(range(cols)), k):
                minor = [[M[i][j] for j in cs] for i in rs]
                g = egcd(g, det_small(minor))
                any_minor = True
        if not any_minor or g == 0:
            break
        delta.append(g)
        rmax = k
    factors = []
    for i in range(1, rmax + 1):
        if delta[i] % delta[i - 1] != 0:
            raise RuntimeError("determinantal divisors failed divisibility")
        factors.append(delta[i] // delta[i - 1])
    return factors


# ---------------------------------------------------------------------------
# Polynomial windows
# ---------------------------------------------------------------------------

def binom(n, k):
    if k < 0 or n < 0 or k > n:
        return 0
    k = min(k, n - k)
    c = 1
    for i in range(k):
        c = c * (n - i) // (i + 1)
    return c


def coeff_trm(m, t, N):
    """Coefficient of x^N in (x^5 + t*x + 1)^m."""
    s = 0
    for alpha in range(m + 1):
        beta = N - 5 * alpha
        if beta < 0:
            continue
        gamma = m - alpha - beta
        if gamma < 0:
            continue
        s += binom(m, alpha) * binom(m - alpha, beta) * (t ** beta)
    return s


def window_terms(m):
    """Sparse polynomials for the four Cartier windows.

    Order is (M11, M12, M21, M22) =
    (coeff of x^{2m}, x^{4m+1}, x^{2m-1}, x^{4m}).
    Each entry is a list of (beta, coefficient).
    """
    targets = (2 * m, 4 * m + 1, 2 * m - 1, 4 * m)
    acc = [[] for _ in targets]
    for alpha in range(m + 1):
        for s, E in enumerate(targets):
            beta = E - 5 * alpha
            if beta < 0:
                continue
            gamma = m - alpha - beta
            if gamma < 0:
                continue
            coef = binom(m, alpha) * binom(m - alpha, beta)
            if coef:
                acc[s].append((beta, coef))
    return acc


def eval_terms(terms, t):
    s = 0
    for beta, coef in terms:
        s += coef * (t ** beta)
    return s


def cartier_matrix(m, t, terms=None):
    if terms is None:
        terms = window_terms(m)
    a = eval_terms(terms[0], t)
    b = eval_terms(terms[1], t)
    c = eval_terms(terms[2], t)
    d = eval_terms(terms[3], t)
    return [[a, b], [c, d]]


def content_gamma(terms):
    """gcd of every Z-coefficient of the four window polynomials.

    Returns 0 when every coefficient is 0 (the zero polynomial).
    """
    g = 0
    seen = False
    for entry in terms:
        for _beta, coef in entry:
            seen = True
            g = egcd(g, coef)
    return g if seen else 0


def cartier_at_zero_prediction(n):
    """Proved shape of C_n(0).

    (x^5+1)^m has only exponents divisible by 5. The four windows
    {n-1, n-2, 2n-1, 2n-2} meet that support only for n mod 5 in {1,2,3}.
    """
    m = (n - 1) // 2
    residue = n % 5
    zero = [[0, 0], [0, 0]]
    if residue in (0, 4):
        return zero, "zero"
    if residue == 1:
        # m divisible by 5. Diagonal binomials, off-diagonal zero.
        if m % 5 != 0:
            raise RuntimeError("n≡1 mod 5 failed to force 5|m")
        b11 = binom(m, (2 * m) // 5)
        b22 = binom(m, (4 * m) // 5)
        return [[b11, 0], [0, b22]], "diagonal"
    if residue == 2:
        # Only the (2,1) entry, exponent n-2 = 2m-1.
        if (2 * m - 1) % 5 != 0:
            raise RuntimeError("n≡2 mod 5 failed the exponent test")
        alpha = (2 * m - 1) // 5
        return [[0, 0], [binom(m, alpha), 0]], "M21"
    if residue == 3:
        # Only the (1,2) entry, exponent 2n-1 = 4m+1.
        if (4 * m + 1) % 5 != 0:
            raise RuntimeError("n≡3 mod 5 failed the exponent test")
        alpha = (4 * m + 1) // 5
        return [[0, binom(m, alpha)], [0, 0]], "M12"
    raise RuntimeError("unreachable residue")


def monomial_expected(n, t):
    """Closed Smith form for the seven monomial levels. None if n is not one."""
    if n == 3:
        return [1] if t == 0 else [1, abs(t)]
    if n == 5:
        return []
    if n == 7:
        return [3]
    if n == 9:
        return [] if t == 0 else [4 * abs(t), 4 * (abs(t) ** 3)]
    if n == 11:
        return [5, 5 * abs((t ** 5) - 2)]
    if n == 13:
        return [6] if t == 0 else [6, 60 * abs(t)]
    if n == 15:
        if t == 0:
            return []
        return [105 * (abs(t) ** 3) * egcd(t, 2)]
    return None


def hasse_jet(m, t, kmax=4):
    """Hasse-jet matrix on the four Cartier exponents.

    Row E, column k is the coefficient of x^E in θ_k(P),
    θ_k the k-th Hasse derivative. Column k=0 is the Cartier window,
    up to row order (n-2, n-1, 2n-2, 2n-1).
    """
    exponents = (2 * m - 1, 2 * m, 4 * m, 4 * m + 1)
    rows = []
    for E in exponents:
        row = []
        for k in range(kmax):
            row.append(binom(E + k, k) * coeff_trm(m, t, E + k))
        rows.append(row)
    return exponents, rows


def q_inverse(M):
    """Inverse over Q as Fractions, or None when det=0."""
    a, b = M[0]
    c, d = M[1]
    det = a * d - b * c
    if det == 0:
        return None, 0
    det_f = Fraction(det, 1)
    inv = [
        [Fraction(d, 1) / det_f, Fraction(-b, 1) / det_f],
        [Fraction(-c, 1) / det_f, Fraction(a, 1) / det_f],
    ]
    return inv, det


def denom_lcm(inv):
    if inv is None:
        return 0
    ell = 1
    for row in inv:
        for value in row:
            ell = abs(ell // gcd(ell, value.denominator) * value.denominator)
    return ell


def factor_small(n):
    n = abs(int(n))
    if n == 0:
        return "0"
    if n == 1:
        return "1"
    parts = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            parts.append(f"{p}^{e}" if e > 1 else str(p))
        p = 3 if p == 2 else p + 2
        if p > 10_000_000 and n > 1:
            parts.append(str(n))
            return "*".join(parts)
    if n > 1:
        parts.append(str(n))
    return "*".join(parts)


def valuation(n, p):
    if n == 0:
        return -1
    n = abs(int(n))
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


# ---------------------------------------------------------------------------
# Nodal / cuspidal trace Gram
# ---------------------------------------------------------------------------

def cubic_power_sums(a, b, c):
    p0 = 3
    p1 = -a
    p2 = a * a - 2 * b
    p3 = -a * p2 - b * p1 - 3 * c
    p4 = -a * p3 - b * p2 - c * p1
    return (p0, p1, p2, p3, p4)


def trace_gram(a, b, c):
    p = cubic_power_sums(a, b, c)
    return [[p[i + j] for j in range(3)] for i in range(3)]


def cubic_disc(a, b, c):
    return 18 * a * b * c - 4 * (a ** 3) * c + (a * a) * (b * b) - 4 * (b ** 3) - 27 * c * c


def node_polynomial(r, s):
    """x^3 + a x^2 + b x + c = (x-r)^2 (x-s)."""
    a = -(2 * r + s)
    b = r * r + 2 * r * s
    c = -(r * r) * s
    return a, b, c


def node_snf_formula(delta):
    """Smith form of the trace Gram of x^2 (x-delta).

    Positive factors of [gcd(3,delta), 2 delta^2 / gcd(3,delta)], zeros dropped.
    At delta=0 this is [3]: the cuspidal residual torsion.
    """
    g = egcd(3, delta)
    if g == 0:
        raise RuntimeError("gcd(3, delta) vanished")
    mass = 2 * delta * delta
    if mass % g != 0:
        raise RuntimeError("node mass is not divisible by gcd(3, delta)")
    second = mass // g
    factors = []
    if g:
        factors.append(g)
    if second:
        factors.append(second)
    return factors


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

class Report:
    def __init__(self):
        self.failures = []

    def check(self, name, cond, detail=""):
        if not cond:
            self.failures.append(f"{name}: {detail}")

    def check_eq(self, name, got, expected):
        if got != expected:
            self.failures.append(f"{name}: got {got} expected {expected}")


def run_checks(report, payload):
    report.check_eq(
        "snf-diag-2-3-6",
        snf([[2, 0, 0], [0, 3, 0], [0, 0, 6]]),
        [1, 6, 6],
    )
    report.check_eq("snf-2x2", snf([[4, 6], [2, 8]]), [2, 10])
    report.check_eq(
        "snf-vs-determinantal-2-3-6",
        determinantal_factors([[2, 0, 0], [0, 3, 0], [0, 0, 6]]),
        [1, 6, 6],
    )
    # Hand jet: n=9, t=0.
    hand = [
        [0, 0, 0, 720],
        [0, 0, 270, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 1140],
    ]
    report.check_eq("jet-n9-t0-hand-snf", snf(hand), [30, 540])
    report.check_eq("jet-n9-t0-hand-detdiv", determinantal_factors(hand), [30, 540])

    for item in payload["monomial_checks"]:
        report.check_eq(
            f"monomial-n{item['n']}-t{item['t']}",
            item["snf"],
            item["expected"],
        )
    for item in payload["wall_checks"]:
        report.check(item["name"], item["ok"], item.get("detail", ""))
    for item in payload["node_checks"]:
        report.check_eq(item["name"], item["snf"], item["expected"])
        report.check_eq(
            item["name"] + "-detdiv",
            item["detdiv"],
            item["expected"],
        )
    report.check_eq("disc-split-A", payload["disc_split"]["snf_a"], [1, 4, 8])
    report.check_eq("disc-split-B", payload["disc_split"]["snf_b"], [1, 2, 16])
    report.check_eq("disc-split-D", payload["disc_split"]["disc"], 32)
    for item in payload["gap_witnesses"]:
        report.check(item["label"], item["d1"] > 1, "d1<=1")
        report.check(item["label"] + "-gl", item["gcd_det_n"] == 1, str(item["gcd_det_n"]))
        report.check(item["label"] + "-det", item["det"] != 0, "det 0")
        report.check_eq(item["label"] + "-denom", item["inverse_denom_lcm"], item["d2"])
    if payload["gamma_one_in_range"]:
        report.failures.append(
            "unexpected gamma=1 at n>=7: " + str(payload["gamma_one_in_range"])
        )


# ---------------------------------------------------------------------------
# Mining
# ---------------------------------------------------------------------------

def mine():
    report = Report()
    odd_ns = list(range(3, 123, 2))
    t_scan = (0, 1, -1, 2, 3, 5)
    monomial_ns = (3, 5, 7, 9, 11, 13, 15)
    monomial_ts = (0, 1, -1, 2, 3, -3, 4)

    monomial_checks = []
    monomial_laws = []
    for n in monomial_ns:
        m = (n - 1) // 2
        terms = window_terms(m)
        counts = [len(entry) for entry in terms]
        report.check(f"monomial-count-n{n}", max(counts) <= 1, str(counts))
        law_rows = []
        for t in monomial_ts:
            M = cartier_matrix(m, t, terms)
            factors, det = snf2(M)
            factors_gen = snf(M)
            report.check_eq(f"snf-agree-n{n}-t{t}", factors_gen, factors)
            expected = monomial_expected(n, t)
            monomial_checks.append({"n": n, "t": t, "snf": factors, "expected": expected})
            if t in (0, 1, 2):
                law_rows.append({
                    "t": t,
                    "matrix": M,
                    "det": det,
                    "snf": factors,
                })
        monomial_laws.append({
            "n": n,
            "m": m,
            "n_mod_5": n % 5,
            "terms": [
                [{"beta": beta, "coef": coef} for beta, coef in entry]
                for entry in terms
            ],
            "samples": law_rows,
        })

    # Confirm no later odd n<=121 is accidentally monomial.
    extra_monomial = []
    gamma_table = []
    gamma_one = []
    wall_checks = []
    wall_rows = []
    for n in odd_ns:
        m = (n - 1) // 2
        terms = window_terms(m)
        counts = [len(entry) for entry in terms]
        if max(counts) <= 1 and n not in monomial_ns:
            extra_monomial.append(n)
        gamma = content_gamma(terms)
        gamma_table.append({
            "n": n,
            "m": m,
            "n_mod_5": n % 5,
            "gamma": gamma,
            "gamma_factored": factor_small(gamma),
        })
        if n >= 7 and gamma == 1:
            gamma_one.append(n)
        predicted, kind = cartier_at_zero_prediction(n)
        actual = cartier_matrix(m, 0, terms)
        ok = actual == predicted
        wall_checks.append({
            "name": f"wall-n{n}",
            "ok": ok,
            "detail": f"kind {kind} actual {actual} predicted {predicted}",
        })
        factors, det = snf2(actual)
        # gamma divides every specialization, including t=0 when the matrix
        # is not the zero matrix. The zero matrix is the wall case.
        if gamma and any(any(row) for row in actual):
            g_entries = 0
            for row in actual:
                for value in row:
                    g_entries = egcd(g_entries, value)
            if g_entries % gamma != 0:
                wall_checks.append({
                    "name": f"gamma-divides-t0-n{n}",
                    "ok": False,
                    "detail": f"gamma {gamma} entry-gcd {g_entries}",
                })
        if n <= 81 or n in (9, 11, 13, 19, 25, 27, 29, 31, 49, 81, 121):
            wall_rows.append({
                "n": n,
                "n_mod_5": n % 5,
                "kind": kind,
                "matrix": actual,
                "det": det,
                "snf": factors,
                "gamma": gamma,
            })

    report.check("no-extra-monomial", extra_monomial == [], str(extra_monomial))

    gap_hits = []
    gap_witness_specs = (
        (9, 1, "W1-n9-t1"),
        (11, 1, "W2-n11-t1"),
        (13, 1, "W3-n13-t1"),
        (19, 1, "W4-n19-t1"),
        (27, 1, "W5-n27-t1"),
        (33, 1, "W6-n33-t1"),
        (43, 1, "W7-n43-t1"),
    )
    gap_witnesses = []
    prime_power_rows = []
    for n in odd_ns:
        m = (n - 1) // 2
        terms = window_terms(m)
        gamma = content_gamma(terms)
        for t in t_scan:
            M = cartier_matrix(m, t, terms)
            factors, det = snf2(M)
            factors_gen = snf(M)
            if factors_gen != factors:
                report.failures.append(f"snf mismatch n={n} t={t}")
            if gamma and det != 0 and factors and factors[0] % gamma != 0:
                report.failures.append(
                    f"gamma {gamma} does not divide d1 at n={n} t={t} snf {factors}"
                )
            gdn = egcd(det, n)
            in_gl = det != 0 and gdn == 1
            d1 = factors[0] if factors else 0
            if in_gl and d1 > 1:
                gap_hits.append({
                    "n": n,
                    "t": t,
                    "n_mod_5": n % 5,
                    "det": det,
                    "snf": factors,
                    "gamma": gamma,
                    "d1": d1,
                })
            for spec_n, spec_t, label in gap_witness_specs:
                if n == spec_n and t == spec_t:
                    inv, _ = q_inverse(M)
                    d2 = factors[1] if len(factors) == 2 else None
                    gap_witnesses.append({
                        "label": label,
                        "n": n,
                        "t": t,
                        "n_mod_5": n % 5,
                        "matrix": M,
                        "det": det,
                        "snf": factors,
                        "d1": d1,
                        "d2": d2,
                        "gcd_det_n": gdn,
                        "gamma": gamma,
                        "inverse": None if inv is None else [
                            [str(value) for value in row] for row in inv
                        ],
                        "inverse_denom_lcm": denom_lcm(inv),
                    })
        # Prime-power and bad-modulus slice at t=0 and t=1.
        if n in (3, 5, 7, 9, 25, 27, 49, 81, 121) or (n <= 15):
            for t in (0, 1):
                M = cartier_matrix(m, t, terms)
                factors, det = snf2(M)
                # valuation against the odd part of n, when n is a prime power
                prime_power_rows.append({
                    "n": n,
                    "t": t,
                    "n_mod_5": n % 5,
                    "det": det,
                    "snf": factors,
                    "gcd_det_n": egcd(det, n),
                    "in_gl_n": bool(det != 0 and egcd(det, n) == 1),
                    "gamma": gamma,
                })

    # Hasse jets on the vanishing wall and on the three small gap witnesses.
    jet_rows = []
    jet_ns = [n for n in odd_ns if n % 5 in (0, 4) and n <= 49]
    jet_ns += [n for n in (9, 11, 13, 15, 19, 25, 27) if n not in jet_ns]
    for n in sorted(set(jet_ns)):
        m = (n - 1) // 2
        for t in ((0, 1) if n <= 29 else (0,)):
            exponents, J = hasse_jet(m, t)
            factors = snf(J)
            detdiv = determinantal_factors(J)
            report.check_eq(f"jet-agree-n{n}-t{t}", factors, detdiv)
            cartier_col = [[J[i][0]] for i in range(4)]
            # Column 0 is the Cartier window in exponent order, not matrix order.
            jet_rows.append({
                "n": n,
                "t": t,
                "n_mod_5": n % 5,
                "exponents": list(exponents),
                "snf": factors,
                "cartier_column_gcd": egcd(
                    egcd(J[0][0], J[1][0]), egcd(J[2][0], J[3][0])
                ) if any(J[i][0] for i in range(4)) else 0,
                "matrix": J,
            })

    # Nodal family.
    node_checks = []
    node_rows = []
    for delta in list(range(-12, 13)) + [15, 18, 24, -24, 27]:
        a, b, c = node_polynomial(0, delta)
        G = trace_gram(a, b, c)
        factors = snf(G)
        detdiv = determinantal_factors(G)
        expected = node_snf_formula(delta)
        node_checks.append({
            "name": f"node-delta-{delta}",
            "snf": factors,
            "detdiv": detdiv,
            "expected": expected,
        })
        if delta in (-6, -3, -1, 0, 1, 2, 3, 6, 9, 15):
            node_rows.append({
                "delta": delta,
                "a": a,
                "b": b,
                "c": c,
                "disc": cubic_disc(a, b, c),
                "snf": factors,
                "gram": G,
            })
    for r, s in ((-4, -1), (-2, 4), (1, -2), (3, 6), (5, 2), (-3, 0)):
        a, b, c = node_polynomial(r, s)
        factors = snf(trace_gram(a, b, c))
        expected = node_snf_formula(s - r)
        node_checks.append({
            "name": f"translate-r{r}-s{s}",
            "snf": factors,
            "detdiv": determinantal_factors(trace_gram(a, b, c)),
            "expected": expected,
        })

    # Same discriminant, two Smith forms. Minimal |D| inside [-12, 12]^3.
    by_disc = {}
    for a in range(-12, 13):
        for b in range(-12, 13):
            for c in range(-12, 13):
                D = cubic_disc(a, b, c)
                if D == 0:
                    continue
                factors = tuple(snf(trace_gram(a, b, c)))
                prod = 1
                for value in factors:
                    prod *= value
                if prod != abs(D) or len(factors) != 3:
                    report.failures.append(
                        f"disc/snf product mismatch ({a},{b},{c}) D={D} snf={factors}"
                    )
                bucket = by_disc.setdefault(D, {})
                bucket.setdefault(factors, (a, b, c))
    split_discs = []
    for D, shapes in by_disc.items():
        if len(shapes) > 1:
            split_discs.append((abs(D), D, shapes))
    split_discs.sort()
    minimal_split = None
    if split_discs:
        abs_D, D, shapes = split_discs[0]
        shape_list = []
        for factors, abc in shapes.items():
            shape_list.append({
                "snf": list(factors),
                "a": abc[0],
                "b": abc[1],
                "c": abc[2],
                "polynomial": f"x^3+({abc[0]})x^2+({abc[1]})x+({abc[2]})",
            })
        minimal_split = {"disc": D, "abs_disc": abs_D, "shapes": shape_list}

    # Hard witness, independent of the search box.
    Ga = trace_gram(-4, 2, 0)
    Gb = trace_gram(-6, 1, 0)
    disc_split = {
        "disc": cubic_disc(-4, 2, 0),
        "disc_b": cubic_disc(-6, 1, 0),
        "poly_a": "x^3-4x^2+2x",
        "coeffs_a": [-4, 2, 0],
        "snf_a": snf(Ga),
        "gram_a": Ga,
        "poly_b": "x^3-6x^2+x",
        "coeffs_b": [-6, 1, 0],
        "snf_b": snf(Gb),
        "gram_b": Gb,
        "coker_a": "Z/4 x Z/8",
        "coker_b": "Z/2 x Z/16",
        "search_minimal": minimal_split,
    }
    report.check_eq("disc-b-matches", disc_split["disc_b"], 32)
    report.check_eq(
        "disc-split-detdiv-a",
        determinantal_factors(Ga),
        [1, 4, 8],
    )
    report.check_eq(
        "disc-split-detdiv-b",
        determinantal_factors(Gb),
        [1, 2, 16],
    )

    payload = {
        "monomial_checks": monomial_checks,
        "wall_checks": wall_checks,
        "node_checks": node_checks,
        "disc_split": disc_split,
        "gap_witnesses": gap_witnesses,
        "gamma_one_in_range": gamma_one,
    }
    run_checks(report, payload)

    # Summaries that the log quotes.
    def hit_key(item):
        return (item["n"], item["t"])

    hits_sorted = sorted(gap_hits, key=hit_key)
    # One row per n: the t=1 hit if present, else the smallest |t| hit.
    by_n = {}
    for item in hits_sorted:
        by_n.setdefault(item["n"], item)
    # Prefer t=1 as the displayed row when it is a hit.
    for item in hits_sorted:
        if item["t"] == 1:
            by_n[item["n"]] = item

    summary = {
        "range_odd_n": [3, 121],
        "t_scan": list(t_scan),
        "monomial_n": list(monomial_ns),
        "extra_monomial_n": extra_monomial,
        "gamma_equals_1_for_n_at_least_7": gamma_one,
        "gap_hit_count": len(hits_sorted),
        "gap_n_count": len(by_n),
        "gap_n_list": sorted(by_n),
        "failures": list(report.failures),
    }

    result = {
        "summary": summary,
        "monomial_laws": monomial_laws,
        "gamma_table": gamma_table,
        "wall_at_t0": wall_rows,
        "gap_hits": hits_sorted,
        "gap_witnesses": gap_witnesses,
        "prime_power_and_small_n": prime_power_rows,
        "hasse_jets": [
            {
                "n": row["n"],
                "t": row["t"],
                "n_mod_5": row["n_mod_5"],
                "exponents": row["exponents"],
                "snf": row["snf"],
                "cartier_column_gcd": row["cartier_column_gcd"],
            }
            for row in jet_rows
        ],
        "hasse_jet_matrices_small": [
            row for row in jet_rows if row["n"] in (9, 11, 13, 15, 19) and row["t"] in (0, 1)
        ],
        "node_cusp": node_rows,
        "disc_split": {
            "disc": disc_split["disc"],
            "poly_a": disc_split["poly_a"],
            "coeffs_a": disc_split["coeffs_a"],
            "snf_a": disc_split["snf_a"],
            "coker_a": disc_split["coker_a"],
            "poly_b": disc_split["poly_b"],
            "coeffs_b": disc_split["coeffs_b"],
            "snf_b": disc_split["snf_b"],
            "coker_b": disc_split["coker_b"],
            "search_minimal_abs_disc_in_box": None if minimal_split is None else minimal_split["abs_disc"],
            "search_box": "[-12,12]^3",
        },
        "checks_failed": len(report.failures),
    }
    return result, report


def print_human(result):
    summary = result["summary"]
    print("motive-pillar-miner exact anomalies")
    print(
        f"odd n in {summary['range_odd_n']}, t in {summary['t_scan']}, "
        f"gap hits {summary['gap_hit_count']} across {summary['gap_n_count']} moduli, "
        f"checks_failed {result['checks_failed']}"
    )
    print("monomial Smith forms (closed):")
    print("  n=3  [[0,1],[t,0]]            t=0 -> [1]; else [1, |t|]")
    print("  n=5  zero matrix              every t -> []")
    print("  n=7  [[6t,0],[3,0]]           every t -> [3]")
    print("  n=9  [[4t^3,0],[12t^2,4t]]    t=0 -> []; else [4|t|, 4|t|^3]")
    print("  n=11 [[10,5t],[5t^4,5]]       every t -> [5, 5|t^5-2|]")
    print("  n=13 [[90t^2,6],[60t,0]]      t=0 -> [6]; else [6, 60|t|]")
    print("  n=15 [[105t^4,0],[210t^3,0]]  t=0 -> []; else [105|t|^3 gcd(t,2)]")
    print("minimal GL(2,Q) and GL(2,Z/nZ) witnesses with d1>1:")
    for item in result["gap_witnesses"]:
        print(
            f"  {item['label']}: C={item['matrix']} det={item['det']} "
            f"SNF={item['snf']} gcd(det,n)={item['gcd_det_n']} "
            f"inverse_denom_lcm={item['inverse_denom_lcm']}"
        )
    print("t=0 wall samples:")
    for row in result["wall_at_t0"]:
        if row["n"] in (3, 5, 7, 9, 11, 13, 15, 17, 19, 23, 25, 27, 29, 31, 49):
            print(
                f"  n={row['n']:3} mod5={row['n_mod_5']} kind={row['kind']:8} "
                f"SNF={row['snf']} gamma={row['gamma']}"
            )
    print("Hasse jet on the Cartier wall (column k=0 vanishes, jet torsion remains):")
    for row in result["hasse_jets"]:
        if row["t"] == 0 and row["n_mod_5"] in (0, 4) and row["n"] <= 45:
            print(f"  n={row['n']:3} t=0 jet SNF={row['snf']}")
    print("node/cusp trace SNF of x^2(x-delta):")
    for row in result["node_cusp"]:
        if row["delta"] in (0, 1, 2, 3, 6, 9):
            print(f"  delta={row['delta']:3} disc={row['disc']:6} SNF={row['snf']}")
    split = result["disc_split"]
    print(
        f"same disc {split['disc']}: {split['poly_a']} SNF={split['snf_a']} "
        f"vs {split['poly_b']} SNF={split['snf_b']}"
    )
    print("JSON_BEGIN")
    print(json.dumps(result, indent=2, sort_keys=True))
    print("JSON_END")


def main():
    result, report = mine()
    print_human(result)
    out_path = (
        "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/"
        "grok_wave7_shtuka_motives_kdv/motive_pillars/witnesses_motive.json"
    )
    with open(out_path, "w", encoding="utf-8") as handle:
        json.dump(result, handle, indent=2, sort_keys=True)
        handle.write("\n")
    if report.failures:
        for line in report.failures:
            print("FAIL", line, file=sys.stderr)
        raise SystemExit(1)
    return 0


if __name__ == "__main__":
    main()
