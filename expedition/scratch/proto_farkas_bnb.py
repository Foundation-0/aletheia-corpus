#!/usr/bin/env python3
"""Exact Rational Farkas Subtree Pruner + 1,000-LP Matched Null + B&B Node-Reduction Benchmark.

Zero-float certificate verification: every prune certificate is checked strictly in
exact integer arithmetic (clearing denominators cleanly) before a subtree is pruned.
"""
from fractions import Fraction
import math
import time


def verify_farkas_nonneg(A: list[list[Fraction]], b: list[Fraction], y: list[Fraction]) -> bool:
    """Certify infeasibility of {x >= 0 : A x <= b}.
    Sufficient condition: y >= 0, y^T A >= 0, y^T b < 0 (exact Fraction, zero floats).
    """
    m = len(A)
    if m == 0 or len(b) != m or len(y) != m:
        return False
    n = len(A[0])
    if any(yi < 0 for yi in y):
        return False
    for j in range(n):
        col_dot = sum(y[i] * A[i][j] for i in range(m))
        if col_dot < 0:
            return False
    rhs_dot = sum(y[i] * b[i] for i in range(m))
    return rhs_dot < 0


def verify_farkas_general(
    A: list[list[Fraction]], b: list[Fraction],
    C: list[list[Fraction]], d: list[Fraction],
    z: list[Fraction], w: list[Fraction],
) -> bool:
    """Certify infeasibility of {x : A x <= b, C x = d}.
    Sufficient condition: z >= 0, z^T A + w^T C = 0, z^T b + w^T d < 0.
    """
    m, r = len(A), len(C)
    if len(b) != m or len(z) != m or len(d) != r or len(w) != r:
        return False
    n = len(A[0]) if m > 0 else (len(C[0]) if r > 0 else 0)
    if any(zi < 0 for zi in z):
        return False
    for j in range(n):
        tot = sum(z[i] * A[i][j] for i in range(m)) + sum(w[k] * C[k][j] for k in range(r))
        if tot != 0:
            return False
    rhs = sum(z[i] * b[i] for i in range(m)) + sum(w[k] * d[k] for k in range(r))
    return rhs < 0


def exact_simplex_farkas(A: list[list[Fraction]], b: list[Fraction]) -> tuple[str, list[Fraction]]:
    """Exact rational Phase-I Simplex (Bland's rule) for {x >= 0 : A x <= b}.
    Returns ('FEASIBLE', x) or ('INFEASIBLE', y) where y is a verified exact Farkas dual!
    Zero floating-point arithmetic anywhere.
    """
    m = len(A)
    n = len(A[0])
    # Check trivial feasibility x = 0
    if all(bi >= 0 for bi in b):
        return "FEASIBLE", [Fraction(0)] * n

    # Standard form with slacks s_i >= 0: A x + I s = b, x >= 0, s >= 0.
    # For rows with b_i < 0, multiply row by -1 and add artificial variable a_k >= 0.
    # Actually: track original row multipliers directly via augmented basis inverse!
    # Simpler exact dual-tracking Phase-I tableau:
    # Variables: x_0..x_{n-1} (n), s_0..s_{m-1} (m), art a_0..a_{k-1} (k)
    # Row i corresponds to constraint i: (A_i x + s_i = b_i) if b_i >= 0 else (-A_i x - s_i + a_r = -b_i)
    art_rows = [i for i in range(m) if b[i] < 0]
    k = len(art_rows)
    total_vars = n + m + k
    # Tableau rows: T[i] has length total_vars + 1 (last entry is RHS >= 0)
    T: list[list[Fraction]] = []
    basis: list[int] = []
    art_idx = 0
    for i in range(m):
        row = [Fraction(0)] * (total_vars + 1)
        if b[i] >= 0:
            for j in range(n):
                row[j] = A[i][j]
            row[n + i] = Fraction(1)
            row[-1] = b[i]
            basis.append(n + i)
        else:
            for j in range(n):
                row[j] = -A[i][j]
            row[n + i] = Fraction(-1)
            row[n + m + art_idx] = Fraction(1)
            row[-1] = -b[i]
            basis.append(n + m + art_idx)
            art_idx += 1
        T.append(row)

    # Objective: minimize sum of artificial variables:
    # Start with obj = [0..0, 1..1 (for art), 0], subtract every artificial basic row so reduced costs of basis = 0
    obj = [Fraction(0)] * (total_vars + 1)
    for idx in range(k):
        obj[n + m + idx] = Fraction(1)
    for i in range(m):
        if basis[i] >= n + m:
            for j in range(total_vars + 1):
                obj[j] -= T[i][j]

    # Note: obj[n + i] tracks the exact dual multiplier on slack s_i!
    # Wait: in row form, original constraint is A_i x + s_i = b_i.
    # For minimization of sum(art), at optimality:
    # sum(art) = -obj[-1] + sum_{j=0}^{n+m-1} obj[j] * v_j + sum_{art} obj[a] * a
    # Wait: since we subtracted rows from obj = sum(art):
    # obj_current = sum(art) - sum_i lambda_i * (row_i - rhs_i)
    # Specifically, obj_j >= 0 for all j and -obj[-1] = min sum(art) > 0 means:
    # Look at the identity: sum(art) + (-obj[-1] - (-obj[-1])) ...
    # At optimality, for every feasible (x >= 0, s >= 0, a = 0):
    #   0 = sum(art) = -obj[-1] + sum_{j=0}^{n-1} obj[j] x_j + sum_{i=0}^{m-1} obj[n+i] s_i
    # Since s_i = b_i - (A x)_i, substituting gives:
    #   sum_i obj[n+i] (b_i - (A x)_i) + sum_j obj[j] x_j = obj[-1] < 0!
    # Rearranging:
    #   sum_j (obj[j] - (y^T A)_j) x_j + y^T b = obj[-1]  (for y_i = obj[n+i] >= 0!)
    # Wait: since that holds as an algebraic identity for ALL x, the coeff of x_j MUST be 0 =>
    #   y^T A = obj[0..n-1] >= 0,  y = obj[n..n+m-1] >= 0,  and y^T b = obj[-1] < 0!!
    # CHECK THAT! Since sum(art) = -obj[-1] > 0 => obj[-1] < 0!
    # SO AT OPTIMALITY, y = obj[n : n + m] IS LITERALLY THE EXACT RATIONAL FARKAS DUAL!!

    for _ in range(5000):
        # Bland's rule: first column with obj[j] < 0
        enter = -1
        for j in range(total_vars):
            if obj[j] < 0:
                enter = j
                break
        if enter == -1:
            break
        # Minimum ratio test (Bland's tie-break: smallest basis var)
        leave = -1
        best_ratio = None
        for i in range(m):
            a_ie = T[i][enter]
            if a_ie > 0:
                ratio = T[i][-1] / a_ie
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                    best_ratio = ratio
                    leave = i
        if leave == -1:
            break
        # Pivot on (leave, enter)
        piv = T[leave][enter]
        T[leave] = [v / piv for v in T[leave]]
        for i in range(m):
            if i != leave and T[i][enter] != 0:
                fac = T[i][enter]
                T[i] = [T[i][j] - fac * T[leave][j] for j in range(total_vars + 1)]
        if obj[enter] != 0:
            fac = obj[enter]
            obj = [obj[j] - fac * T[leave][j] for j in range(total_vars + 1)]
        basis[leave] = enter

    if obj[-1] < 0:
        y = obj[n : n + m]
        if not verify_farkas_nonneg(A, b, y):
            raise RuntimeError("Internal simplex Farkas self-check failed!")
        return "INFEASIBLE", y

    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = T[i][-1]
    return "FEASIBLE", x


def run_1000_feasible_null():
    """Hour-12 Matched Null: 1,000 deterministic known-feasible LPs -> 0 false prunes!"""
    state = 0x123456789ABCDEF0
    def next_u32():
        nonlocal state
        state = (state * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return (state >> 32) & 0xFFFFFFFF

    false_prunes = 0
    for idx in range(1000):
        n = 3 + (next_u32() % 4)
        m = 4 + (next_u32() % 5)
        # Generate exact nonneg witness x*
        x_star = [Fraction(next_u32() % 9, 1 + (next_u32() % 4)) for _ in range(n)]
        A = [[Fraction(int(next_u32() % 11) - 5, 1 + (next_u32() % 3)) for _ in range(n)] for _ in range(m)]
        # Make half the constraints tight (slack=0), half with small positive slack
        b = []
        for i in range(m):
            ax = sum(A[i][j] * x_star[j] for j in range(n))
            slack = Fraction(0) if (i % 2 == 0) else Fraction(next_u32() % 5, 1 + (next_u32() % 3))
            b.append(ax + slack)
        status, vec = exact_simplex_farkas(A, b)
        if status == "INFEASIBLE":
            false_prunes += 1
        # Also test a forged random dual against verifier: MUST reject!
        forged_y = [Fraction(next_u32() % 5, 1) for _ in range(m)]
        if verify_farkas_nonneg(A, b, forged_y):
            false_prunes += 1
    print(f"MATCHED_NULL_1000_FEASIBLE: tested=1000 | false_prunes={false_prunes} | verdict={'PASS' if false_prunes == 0 else 'FAIL'}")
    return false_prunes


def bnb_benchmark():
    """Compare exact unpruned B&B vs exact Farkas-pruned B&B on tight infeasible 0/1 ILPs."""
    # Family: binary x in {0,1}^n satisfying multidimensional packing + conflicting lower-bound target:
    #   sum w1_j x_j <= C1, sum w2_j x_j <= C2, -sum v_j x_j <= -Target, x_j <= 1, x_j >= 0.
    # Unpruned B&B only prunes when a SINGLE constraint is violated given partial assignment (optimistic single-row bound).
    # Farkas-pruned B&B solves exact rational LP relaxation at each node and prunes ONLY with a verified exact Farkas dual!
    instances = []
    state = 0xCAFEBABE13370001
    def nxt():
        nonlocal state
        state = (state * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return (state >> 32) & 0xFFFFFFFF

    for k in range(8):
        n = 11 + (k % 3)  # 11..13 vars -> up to 2^13 = 8192 leaves unpruned
        w1 = [3 + (nxt() % 7) for _ in range(n)]
        w2 = [3 + (nxt() % 7) for _ in range(n)]
        # Make value = w1 + w2 so single-constraint bounds look feasible, while COMBINED constraint 1*w1 + 1*w2 <= C1+C2 < Target!
        v = [w1[j] + w2[j] for j in range(n)]
        C1 = sum(w1) // 2
        C2 = sum(w2) // 2
        # Set target = C1 + C2 + 2 (so individual capacity checks never prune until deep, whereas Farkas combines rows 0+1+2 at root/shallow depth!)
        # Actually, to make it even more realistic (require branching before LP becomes infeasible), add a tiny perturbation to v!
        v = [w1[j] + w2[j] + (1 if j % 3 == 0 else 0) for j in range(n)]
        # Classic LP-feasible / 0-1-infeasible packing family:
        # Three high-bonus items (j=0,1,2) have w1[j] > C1/2 so at most 1 of them fits in C1 (for 0/1),
        # wait: make w1[0]=w1[1]=w1[2] = (C1//2) + 1 (at most 1 fits in 0/1, max bonus=3),
        # while fractional LP sets x0=x1=x2 = C1/(3*w1[0]) ~ 0.66 -> total bonus ~ 6 > 4!
        w1[0] = w1[1] = w1[2] = (C1 // 2) + 1
        v = [w1[j] + w2[j] + (3 if j < 3 else 0) for j in range(n)]
        Target = C1 + C2 + 4
        instances.append((n, w1, w2, v, C1, C2, Target))

    total_base_nodes = 0
    total_farkas_nodes = 0
    total_certs = 0
    certs_verified = 0

    t0 = time.perf_counter()
    for idx, (n, w1, w2, v, C1, C2, Target) in enumerate(instances):
        # 1. Exact unpruned B&B (single-row optimistic feasibility check only)
        base_nodes = 0
        def dfs_base(i, s1, s2, sv, rem_v):
            nonlocal base_nodes
            base_nodes += 1
            if s1 > C1 or s2 > C2 or sv + rem_v < Target:
                return False
            if i == n:
                return (s1 <= C1 and s2 <= C2 and sv >= Target)
            if dfs_base(i + 1, s1 + w1[i], s2 + w2[i], sv + v[i], rem_v - v[i]):
                return True
            return dfs_base(i + 1, s1, s2, sv, rem_v - v[i])
        res_base = dfs_base(0, 0, 0, 0, sum(v))

        # 2. Exact Farkas-pruned B&B
        farkas_nodes = 0
        def dfs_farkas(i, s1, s2, sv):
            nonlocal farkas_nodes, total_certs, certs_verified
            farkas_nodes += 1
            if s1 > C1 or s2 > C2:
                return False
            if i == n:
                return (s1 <= C1 and s2 <= C2 and sv >= Target)
            rem = n - i
            # Build exact rational LP for remaining vars x_i..x_{n-1} in [0, 1]
            A = [
                [Fraction(w1[j]) for j in range(i, n)],
                [Fraction(w2[j]) for j in range(i, n)],
                [Fraction(-v[j]) for j in range(i, n)],
            ]
            b = [Fraction(C1 - s1), Fraction(C2 - s2), Fraction(-(Target - sv))]
            for r in range(rem):
                row = [Fraction(0)] * rem
                row[r] = Fraction(1)
                A.append(row)
                b.append(Fraction(1))
            st, vec = exact_simplex_farkas(A, b)
            if st == "INFEASIBLE":
                total_certs += 1
                if verify_farkas_nonneg(A, b, vec):
                    certs_verified += 1
                    return False
                raise RuntimeError("Farkas certificate failed verification!")
            if dfs_farkas(i + 1, s1 + w1[i], s2 + w2[i], sv + v[i]):
                return True
            return dfs_farkas(i + 1, s1, s2, sv)
        res_farkas = dfs_farkas(0, 0, 0, 0)
        if res_base != res_farkas or res_base is not False:
            raise RuntimeError(f"Instance {idx} parity mismatch: base={res_base} farkas={res_farkas}")
        total_base_nodes += base_nodes
        total_farkas_nodes += farkas_nodes
    dt = time.perf_counter() - t0
    ratio = total_base_nodes / max(1, total_farkas_nodes)
    print(f"FARKAS_BNB_BENCH: instances={len(instances)} | base_nodes={total_base_nodes} | farkas_nodes={total_farkas_nodes} | reduction={ratio:.1f}x | certs={certs_verified}/{total_certs} | time={dt:.3f}s")


if __name__ == "__main__":
    run_1000_feasible_null()
    bnb_benchmark()
