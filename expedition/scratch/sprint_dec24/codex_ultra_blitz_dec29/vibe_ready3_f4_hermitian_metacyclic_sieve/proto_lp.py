#!/usr/bin/env python3
"""Prototype: validate F4 Delsarte + Hermitian-cut LP machinery on sanity checks.

Run with a python that has scipy (HiGHS). Exact arithmetic via stdlib Fraction/int.
"""
import csv, sys, math
from math import comb
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

Q = 4
CSV = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door44_gfq_residue_lp_duals/data/gf4.csv"

def load_table():
    D = {}
    for n, k, l, h in list(csv.reader(open(CSV)))[1:]:
        D[(int(n), int(k))] = (int(l), int(h))
    return D

_KCACHE = {}
def kraw(n):
    """Krawtchouk rows K_j(x), j=0..n, x=0..n, exact ints, q=4."""
    if n in _KCACHE:
        return _KCACHE[n]
    rows = [[1] * (n + 1), [(Q - 1) * n - Q * i for i in range(n + 1)]]
    for j in range(1, n):
        rows.append([
            ((a - (Q - 2) * j) * b - (Q - 1) * (n - j + 1) * c) // (j + 1)
            for a, b, c in zip(rows[1], rows[-1], rows[-2])
        ])
    # verify against binomial definition on samples
    for j in (0, 1, 2, n // 2, n):
        for x in (0, 1, n // 3, n):
            direct = sum((-1) ** i * (Q - 1) ** (j - i) * comb(x, i) * comb(n - x, j - i)
                         for i in range(0, j + 1))
            if direct != rows[j][x]:
                raise RuntimeError(f"Krawtchouk mismatch n={n} j={j} x={x}")
    _KCACHE[n] = rows
    return rows

def cert_lp(n, k, d, xs, B0=None, B1=None):
    """Feasibility LP for a Farkas certificate of primal infeasibility.

    Primal: A_x >= 0 (x in xs), sum A = M-1, sum A_x K_j(x) >= -K_j(0) (j=1..n),
            [sum_{x even} A_x <= B0, sum_{x odd} A_x <= B1].
    Certificate (y free, z_j,p,q >= 0):
            y - sum_j z_j K_j(x) + p*[x even] + q*[x odd] >= 0  for all x in xs
            y*(M-1) + sum_j z_j K_j(0) + p*B0 + q*B1 <= -1.
    Returns (status, float solution dict). status: 'cert' | 'nocert' | 'error'.
    """
    K = kraw(n)
    M = Q ** k
    xs = list(xs)
    # column scales
    Mj = [max(1, max(abs(K[j][x]) for x in xs)) for j in range(n + 1)]
    nvar = 1 + n + (2 if B0 is not None else 0)  # y, w_1..w_n, [p,q]
    # rows: for each x: -y + sum_j w_j K_j(x)/Mj + ... <= 0  (i.e. y - ... >= 0)
    A_ub = []
    b_ub = []
    for x in xs:
        row = np.zeros(nvar)
        row[0] = -1.0
        for j in range(1, n + 1):
            row[j] = K[j][x] / Mj[j]
        if B0 is not None:
            row[n + 1] = -1.0 if x % 2 == 0 else 0.0
            row[n + 2] = -1.0 if x % 2 == 1 else 0.0
        A_ub.append(row)
        b_ub.append(0.0)
    # normalization row: y*(M-1) + sum w_j K_j(0)/Mj + p*B0 + q*B1 <= -1
    row = np.zeros(nvar)
    row[0] = float(M - 1)
    for j in range(1, n + 1):
        row[j] = K[j][0] / Mj[j]
    if B0 is not None:
        row[n + 1] = float(B0)
        row[n + 2] = float(B1)
    A_ub.append(row)
    b_ub.append(-1.0)
    bounds = [(None, None)] + [(0, None)] * (nvar - 1)
    res = linprog(np.zeros(nvar), A_ub=np.array(A_ub), b_ub=np.array(b_ub),
                  bounds=bounds, method="HiGHS")
    if res.status == 0:
        sol = {"y": res.x[0], "w": [res.x[j] for j in range(1, n + 1)]}
        if B0 is not None:
            sol["p"] = res.x[n + 1]
            sol["q"] = res.x[n + 2]
        return "cert", sol, Mj
    if res.status == 2:
        return "nocert", None, Mj
    return "error", None, Mj

def primal_lp(n, k, d, xs, B0=None, B1=None):
    """Float primal feasibility. Returns (status, A_float or None)."""
    K = kraw(n)
    M = Q ** k
    xs = list(xs)
    m = len(xs)
    # variables u_x = A_x / (M-1)
    A_ub = []
    b_ub = []
    # MacWilliams: sum_x A_x K_j(x) >= -K_j(0)  ->  -sum u_x K_j(x) <= K_j(0)/(M-1)
    for j in range(1, n + 1):
        row = np.zeros(m)
        for i, x in enumerate(xs):
            row[i] = -K[j][x] / (M - 1)
        A_ub.append(row)
        b_ub.append(K[j][0] / (M - 1))
    if B0 is not None:
        row = np.zeros(m)
        for i, x in enumerate(xs):
            if x % 2 == 0:
                row[i] = 1.0 / (M - 1)
        A_ub.append(row)
        b_ub.append(B0 / (M - 1))
        row = np.zeros(m)
        for i, x in enumerate(xs):
            if x % 2 == 1:
                row[i] = 1.0 / (M - 1)
        A_ub.append(row)
        b_ub.append(B1 / (M - 1))
    A_eq = [np.ones(m) / (M - 1) * (M - 1) / (M - 1)]  # sum u_x = 1
    A_eq = [np.ones(m)]
    b_eq = [1.0]
    res = linprog(np.zeros(m), A_ub=np.array(A_ub), b_ub=np.array(b_ub),
                  A_eq=np.array(A_eq), b_eq=np.array(b_eq),
                  bounds=[(0, None)] * m, method="HiGHS")
    if res.status == 0:
        return "feasible", {x: res.x[i] * (M - 1) for i, x in enumerate(xs)}
    if res.status == 2:
        return "infeasible", None
    return "error", None

def main():
    D = load_table()
    # Sanity 1: for sample cells, primal must be FEASIBLE at d = lo (real code exists).
    print("== sanity: primal feasible at d=lo ==")
    bad = 0
    tested = 0
    for (n, k), (lo, hi) in sorted(D.items()):
        if n > 40 or not (2 <= k <= 8) or lo == hi:
            continue
        if lo < 1:
            continue
        st, _ = primal_lp(n, k, lo, range(lo, n + 1))
        tested += 1
        if st != "feasible":
            bad += 1
            print("  FAIL", n, k, lo, hi, st)
        if tested >= 60:
            break
    print(f"  tested={tested} bad={bad}")
    # Sanity 2: certificate LP agrees with primal (cert iff primal infeasible)
    print("== sanity: cert LP vs primal LP agreement ==")
    disagree = 0
    tested = 0
    for (n, k), (lo, hi) in sorted(D.items()):
        if n > 40 or not (2 <= k <= 8) or lo == hi:
            continue
        for d in (lo, hi, hi + 1):
            if d > n:
                continue
            xs = list(range(d, n + 1))
            ps, _ = primal_lp(n, k, d, xs)
            cs, _, _ = cert_lp(n, k, d, xs)
            tested += 1
            agree = (ps == "feasible" and cs == "nocert") or (ps == "infeasible" and cs == "cert")
            if not agree:
                disagree += 1
                print("  DISAGREE", n, k, d, "primal:", ps, "cert:", cs)
        if tested >= 120:
            break
    print(f"  tested={tested} disagree={disagree}")
    # Sanity 3: with Hermitian 1D cuts, still feasible at d=lo (real codes satisfy cuts)
    print("== sanity: cut LP feasible at d=lo ==")
    bad = 0
    tested = 0
    for (n, k), (lo, hi) in sorted(D.items()):
        if n > 40 or not (2 <= k <= 8) or lo == hi or lo < 1:
            continue
        M = Q ** k
        B0, B1 = 3 * M // 4 - 3, 3 * M // 4
        xs = list(range(lo, n + 1))
        ps, _ = primal_lp(n, k, lo, xs, B0, B1)
        tested += 1
        if ps != "feasible":
            bad += 1
            print("  CUT-FAIL", n, k, lo, hi, ps)
        if tested >= 60:
            break
    print(f"  tested={tested} bad={bad}")

if __name__ == "__main__":
    main()
