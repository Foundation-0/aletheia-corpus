#!/usr/bin/env python3
"""Fast float64 screening simplex for the F4 Delsarte LP + exact confirmation.

The exact rational simplex (exact_simplex.exact_primal) is the source of truth for
every claimed exclusion.  This module adds a float64 phase-1 simplex used ONLY as a
screen:  every float "infeasible" verdict is re-confirmed by the exact simplex
before any exclusion is claimed, so no false exclusion can ever be claimed.
Float "feasible" verdicts are conservative (they can only miss an exclusion,
never fabricate one); the gray zone around zero is always sent to the exact simplex.

Scaling (row scaling never changes the feasible set):
  variables a_x = A_x / (M-1)  for x in xs, artificial a0
  row0 : sum a_x + a0 = 1
  rowj : -sum a_x (K_j(x)*s_j) + slack = K_j(0)*s_j/(M-1),  s_j = 1/max_x|K_j(x)|
  cut0 : sum_{x even} a_x + slack = B0/(M-1)
  cut1 : sum_{x odd } a_x + slack = B1/(M-1)
phase 1 minimizes a0.  min a0 > 0  <=>  infeasible.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact_simplex import exact_primal, kraw  # exact source of truth

Q = 4


def float_primal(n, k, d, xs, B0=None, B1=None, rule="dantzig"):
    """Returns (verdict, min_a0) with verdict in
    {"feasible", "infeasible", "gray", "error"}.

    Thresholds (calibrated on 1150 exact-screened cells: known-feasible LPs give
    min_a0 <= 0 within 1e-16; known-infeasible give min_a0 >= 6e-3):
      min_a0 <= 1e-9   -> "feasible"   (conservative; see screened_primal)
      min_a0 >  1e-6   -> "infeasible"
      otherwise        -> "gray"       (always exact-confirmed by screened_primal)
    rule="bland" uses first-positive entering instead of max (second opinion)."""
    K = kraw(n)
    M = Q ** k
    xs = list(xs)
    m = len(xs)
    if m == 0:
        return ("error", None)
    MF = float(M - 1)
    nrows = 1 + n + (2 if B0 is not None else 0)
    nvars = m + nrows  # a_x (m), artificial (1), slacks (nrows-1)
    # columns: [0..m-1] a_x ; [m] artificial a0 ; [m+1 .. m+n] macw slacks ; then cut slacks
    T = [[0.0] * (nvars + 1) for _ in range(nrows)]
    for i in range(m):
        T[0][i] = 1.0
    T[0][m] = 1.0            # artificial
    T[0][nvars] = 1.0
    for j in range(1, n + 1):
        r = j
        row = K[j]
        mx = max(abs(row[x]) for x in xs)
        if mx == 0:
            mx = 1
        s = 1.0 / mx
        for i, x in enumerate(xs):
            T[r][i] = -row[x] * s
        T[r][m + j] = s / MF          # scaled slack
        T[r][nvars] = row[0] * s / MF
    if B0 is not None:
        r = n + 1
        for i, x in enumerate(xs):
            if x % 2 == 0:
                T[r][i] = 1.0
        T[r][m + n + 1] = 1.0
        T[r][nvars] = B0 / MF
        r = n + 2
        for i, x in enumerate(xs):
            if x % 2 == 1:
                T[r][i] = 1.0
        T[r][m + n + 2] = 1.0
        T[r][nvars] = B1 / MF
    basis = [m] + [m + j for j in range(1, n + 1)]
    if B0 is not None:
        basis += [m + n + 1, m + n + 2]
    in_basis = set(basis)
    # phase-1 cost: maximize -a0  <=> minimize a0
    cost = [0.0] * nvars
    cost[m] = -1.0
    # reduced cost row maintained incrementally: rc[j] = cost[j] - sum_i cb_i T[i][j]
    cb = [cost[b] for b in basis]
    rc = [cost[j] - sum(cb[i] * T[i][j] for i in range(nrows)) for j in range(nvars)]

    EPS = 1e-12
    it = 0

    def fresh_rc():
        cb2 = [cost[b] for b in basis]
        return [cost[j] - sum(cb2[i] * T[i][j] for i in range(nrows)) for j in range(nvars)]

    while True:
        it += 1
        if it > 20000:
            return ("error", None)
        if it % 200 == 0:
            rc = fresh_rc()
        entering = -1
        best = EPS
        for j in range(nvars):
            if j in in_basis or j == m:
                continue
            v = rc[j]
            if rule == "bland":
                if v > best:
                    entering = j
                    break
            elif v > best:
                best = v
                entering = j
        if entering < 0:
            # possible drift-induced false optimum: recompute rc from scratch
            rc = fresh_rc()
            for j in range(nvars):
                if j in in_basis or j == m:
                    continue
                if rc[j] > EPS:
                    entering = j
                    if rule == "bland":
                        break
                    if rc[j] > best:
                        best = rc[j]
            if entering >= 0:
                continue
            # optimal: min a0 = value of artificial in solution = -objective
            obj = sum(cb[i] * T[i][nvars] for i in range(nrows))  # max of -a0
            min_a0 = -obj
            if min_a0 > 1e-6:
                return ("infeasible", min_a0)
            if min_a0 <= 1e-9:
                return ("feasible", min_a0)
            return ("gray", min_a0)
        # ratio test with partial pivoting: relative pivot floor + among rows within
        # tolerance of the minimal ratio choose the largest pivot element
        col = [T[i][entering] for i in range(nrows)]
        colmax = max(abs(c) for c in col)
        if colmax == 0.0:
            return ("error", None)
        PTOL = 1e-9 * colmax
        leave = -1
        best_ratio = None
        for i in range(nrows):
            a = col[i]
            if a > PTOL:
                ratio = T[i][nvars] / a
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio
        if best_ratio is None:
            return ("error", None)  # unbounded (should not happen in phase 1)
        limit = best_ratio + 1e-9 * (abs(best_ratio) + 1.0)
        best_piv = -1.0
        for i in range(nrows):
            a = col[i]
            if a > PTOL:
                ratio = T[i][nvars] / a
                if ratio <= limit and a > best_piv:
                    best_piv = a
                    leave = i
        if leave < 0:
            return ("error", None)
        piv = T[leave][entering]
        inv = 1.0 / piv
        T[leave] = [v * inv for v in T[leave]]
        rowL = T[leave]
        for i in range(nrows):
            if i != leave:
                f = T[i][entering]
                if f != 0.0:
                    Ti = T[i]
                    T[i] = [a - f * b for a, b in zip(Ti, rowL)]
        # update reduced costs: rc[j] -= rc[entering] * T[leave][j]  (after pivot row normalized)
        rce = rc[entering]
        if rce != 0.0:
            rc = [a - rce * b for a, b in zip(rc, rowL)]
        rc[entering] = 0.0
        in_basis.discard(basis[leave])
        basis[leave] = entering
        in_basis.add(entering)
        cb[leave] = cost[entering]


def screened_primal(n, k, d, xs, B0=None, B1=None):
    """Screen with float (two pivot rules); exact-confirm every non-feasible verdict.
    Returns (status, payload, info) where status in {"feasible","infeasible","error"}
    and payload is the exact payload (witness dict or certificate dict).

    Safety: a claimed "infeasible" always comes from the EXACT rational simplex.
    A float "feasible" is conservative (can only miss an exclusion, never fabricate
    one); both pivot rules must agree feasible, else exact confirmation runs."""
    v1, ma1 = float_primal(n, k, d, xs, B0, B1, rule="dantzig")
    info = {"float_verdict": v1, "float_min_a0": ma1}
    if v1 == "feasible":
        v2, ma2 = float_primal(n, k, d, xs, B0, B1, rule="bland")
        info["float_verdict2"] = v2
        info["float_min_a02"] = ma2
        if v2 == "feasible":
            return ("feasible", None, info)
    st, pay = exact_primal(n, k, d, xs, B0, B1)
    info["exact_status"] = st
    if st == "error":
        return ("error", None, info)
    return (st, pay, info)
