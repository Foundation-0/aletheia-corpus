#!/usr/bin/env python3
"""Exact rational simplex (Phase-1) for the F4 Delsarte primal, with exact
Farkas certificate extraction from the optimal dual multipliers.

Primal system (variables A_x >= 0 for x in xs):
  sum A_x = M-1                                    (eq row)
  sum A_x K_j(x) >= -K_j(0)   for j = 1..n         (MacWilliams rows)
  sum_{x even} A_x <= B0      (optional cut row)
  sum_{x odd}  A_x <= B1      (optional cut row)

Returns (status, payload):
  ("feasible",   {x: Fraction})          exact feasible weight distribution
  ("infeasible", certificate dict)       exact Farkas certificate:
      y (Fraction, free), z = {j: Fraction >= 0}, p, q (Fraction >= 0) with
        for all x in xs:  y - sum_j z_j K_j(x) + p*[x even] + q*[x odd] >= 0
        y*(M-1) + sum_j z_j K_j(0) + p*B0 + q*B1 < 0
Stdlib only, zero floats.
"""
from fractions import Fraction
from math import comb

Q = 4
_KCACHE = {}


def kraw(n):
    if n in _KCACHE:
        return _KCACHE[n]
    rows = [[1] * (n + 1), [(Q - 1) * n - Q * i for i in range(n + 1)]]
    for j in range(1, n):
        rows.append([
            ((a - (Q - 2) * j) * b - (Q - 1) * (n - j + 1) * c) // (j + 1)
            for a, b, c in zip(rows[1], rows[-1], rows[-2])
        ])
    for j in (0, 1, 2, n // 2, n):
        for x in (0, 1, n // 3, n):
            direct = sum((-1) ** i * (Q - 1) ** (j - i) * comb(x, i) * comb(n - x, j - i)
                         for i in range(0, j + 1))
            if direct != rows[j][x]:
                raise RuntimeError(f"Krawtchouk mismatch n={n} j={j} x={x}")
    _KCACHE[n] = rows
    return rows


def exact_primal(n, k, d, xs, B0=None, B1=None):
    K = kraw(n)
    M = Q ** k
    xs = list(xs)
    m = len(xs)
    if m == 0:
        return ("error", None)
    nrows = 1 + n + (2 if B0 is not None else 0)
    nvars = m + nrows
    T = [[Fraction(0)] * (nvars + 1) for _ in range(nrows)]
    for i in range(m):
        T[0][i] = Fraction(1)
    T[0][m] = Fraction(1)          # artificial a0 (eq row)
    T[0][nvars] = Fraction(M - 1)
    for j in range(1, n + 1):
        r = j
        for i, x in enumerate(xs):
            T[r][i] = Fraction(-K[j][x])
        T[r][m + j] = Fraction(1)  # slack
        T[r][nvars] = Fraction(K[j][0])
    if B0 is not None:
        r = n + 1
        for i, x in enumerate(xs):
            if x % 2 == 0:
                T[r][i] = Fraction(1)
        T[r][m + n + 1] = Fraction(1)
        T[r][nvars] = Fraction(B0)
        r = n + 2
        for i, x in enumerate(xs):
            if x % 2 == 1:
                T[r][i] = Fraction(1)
        T[r][m + n + 2] = Fraction(1)
        T[r][nvars] = Fraction(B1)
    basis = [m] + [m + j for j in range(1, n + 1)]
    if B0 is not None:
        basis += [m + n + 1, m + n + 2]
    # unit variable of each row (for dual extraction): row0->m, row j->m+j, cuts->m+n+1, m+n+2
    unit_var = [m] + [m + j for j in range(1, n + 1)]
    if B0 is not None:
        unit_var += [m + n + 1, m + n + 2]

    cost1 = [Fraction(0)] * nvars
    cost1[m] = Fraction(-1)  # maximize -a0  <=>  minimize a0

    def reduced(j, cb):
        return cost1[j] - sum(cb[i] * T[i][j] for i in range(nrows))

    while True:
        cb = [cost1[b] for b in basis]
        entering = -1
        for j in range(nvars):
            if j in basis or j == m:
                continue
            if reduced(j, cb) > 0:
                entering = j
                break
        if entering < 0:
            val = sum(cb[i] * T[i][nvars] for i in range(nrows))
            x = [Fraction(0)] * nvars
            for i in range(nrows):
                x[basis[i]] = T[i][nvars]
            # exact dual multipliers pi_i = cb^T B^{-1} e_i = sum_r cb[r] T[r][unit_var[i]]
            pi = [sum(cb[r] * T[r][unit_var[i]] for r in range(nrows)) for i in range(nrows)]
            break
        best = None
        leave = -1
        for i in range(nrows):
            a = T[i][entering]
            if a > 0:
                ratio = T[i][nvars] / a
                if best is None or ratio < best or (ratio == best and basis[i] < basis[leave]):
                    best = ratio
                    leave = i
        if leave < 0:
            return ("error", None)
        piv = T[leave][entering]
        T[leave] = [v / piv for v in T[leave]]
        for i in range(nrows):
            if i != leave and T[i][entering] != 0:
                f = T[i][entering]
                T[i] = [a - f * b for a, b in zip(T[i], T[leave])]
        basis[leave] = entering

    if val < 0:
        # infeasible: certificate = (y, z, p, q) = (pi_0, pi_1..pi_n, pi_{n+1}, pi_{n+2})
        y = pi[0]
        z = {j: pi[j] for j in range(1, n + 1) if pi[j] != 0}
        p = pi[n + 1] if B0 is not None else Fraction(0)
        q = pi[n + 2] if B0 is not None else Fraction(0)
        cert = {"y": y, "z": z, "p": p, "q": q, "B0": B0, "B1": B1,
                "xs": xs, "n": n, "k": k, "d": d, "M": M}
        ok = verify_certificate(cert)
        if not ok:
            return ("error", None)
        return ("infeasible", cert)
    # feasible
    A = {xs[i]: x[i] for i in range(m) if x[i] != 0}
    tot = sum(A.values())
    if tot != M - 1:
        return ("error", None)
    for j in range(1, n + 1):
        if sum(A.get(x, Fraction(0)) * K[j][x] for x in xs) < -K[j][0]:
            return ("error", None)
    if B0 is not None:
        if sum(A.get(x, Fraction(0)) for x in xs if x % 2 == 0) > B0:
            return ("error", None)
        if sum(A.get(x, Fraction(0)) for x in xs if x % 2 == 1) > B1:
            return ("error", None)
    if any(v < 0 for v in A.values()):
        return ("error", None)
    return ("feasible", A)


def verify_certificate(cert):
    """Independent exact verification of a Farkas certificate from its definition."""
    n, k, d, M = cert["n"], cert["k"], cert["d"], cert["M"]
    xs = cert["xs"]
    B0, B1 = cert["B0"], cert["B1"]
    K = kraw(n)
    y, z, p, q = cert["y"], cert["z"], cert["p"], cert["q"]
    if any(v < 0 for v in z.values()) or p < 0 or q < 0:
        return False
    for x in xs:
        lhs = y - sum(z.get(j, Fraction(0)) * K[j][x] for j in range(1, n + 1))
        if B0 is not None:
            lhs += p * (1 if x % 2 == 0 else 0) + q * (1 if x % 2 == 1 else 0)
        if lhs < 0:
            return False
    obj = y * (M - 1) + sum(z.get(j, Fraction(0)) * K[j][0] for j in range(1, n + 1))
    if B0 is not None:
        obj += p * B0 + q * B1
    if obj >= 0:
        return False
    return True


def certificate_to_int(cert):
    """Scale a Fraction certificate to an all-integer certificate."""
    from math import lcm
    dens = [cert["y"].denominator, cert["p"].denominator, cert["q"].denominator]
    dens += [v.denominator for v in cert["z"].values()]
    L = 1
    for dd in dens:
        L = lcm(L, dd)
    Y = cert["y"] * L
    Z = {j: v * L for j, v in cert["z"].items()}
    P = cert["p"] * L
    Qq = cert["q"] * L
    assert all(v.denominator == 1 for v in [Y, P, Qq] + list(Z.values()))
    return {
        "Y": int(Y), "Z": {str(j): int(v) for j, v in Z.items()},
        "P": int(P), "Q": int(Qq), "scale": L,
    }
