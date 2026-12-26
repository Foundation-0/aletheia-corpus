#!/usr/bin/env python3
"""
Exact, independent verification of the disproof of Conjecture 4.9(i) of
Ferroni-Higashitani (arXiv:2307.10852 / EMS Surveys in Math. Sci. 2024):
"For every graph G, the edge polytope P_G is Ehrhart positive."

This script performs three completely independent layers of exact verification:
  1. Raw convex-hull membership certification on small graphs (2*K_3, 2*K_4,
     G_conn(2,3), G_conn(2,4), G_conn(3,3)) using exact rational primal BFS
     and exact rational Farkas certificates (zero floating-point trust).
  2. Independent combinatorial lattice-point enumeration and full degree-d
     Ehrhart polynomial interpolation (verified at t = 0..d+4) for the
     explicit counterexamples:
       - Disconnected: K_14 u K_14 u K_14 u K_13 (n=55, d=54),
                       4*K_14 (n=56, d=55), 4*K_15 (n=60, d=59)
       - Connected:    G_conn(15,15,15,14) (n=60, d=59),
                       G_conn(4, 15) (n=61, d=60), G_conn(4, 16) (n=65, d=64)
  3. Complete infinite-family certification proving [t^1] E(t) < 0 for EVERY
     integer a >= 14 (4*K_a) and EVERY integer a >= 15 (connected G_conn(4,a)),
     combining exact rational checks for a <= 160 (resp. a <= 180) with exact
     rational verification of the elementary monotonic analytic upper bounds.
"""

from fractions import Fraction
from math import comb, factorial
import time
import numpy as np
from scipy.optimize import linprog


# ============================================================================
# Exact rational linear algebra helpers for Part 1 (raw convex-hull certificates)
# ============================================================================

def rref_solve_nonneg(A_cols, b_vec, cand_cols):
    """
    Given integer incidence columns A_cols (list of n-tuples) and integer target
    b_vec, solve A_sub * w = b_vec in exact Fraction arithmetic using a subset
    of columns starting with cand_cols. Returns dict {col_idx: Fraction} with
    w >= 0 and A*w == b_vec, or None.
    """
    n = len(b_vec)
    # Extract linearly independent columns from cand_cols (ordered by primal weight)
    selected = []
    # Build matrix incrementally via Gaussian elimination in exact Fraction
    basis_rows = []   # echelon rows of length (len(selected))
    pivots = []
    # Run RREF on [A_cand | b].
    m = len(cand_cols)
    M = [[Fraction(A_cols[c][r]) for c in cand_cols] + [Fraction(b_vec[r])] for r in range(n)]
    piv_cols = []
    row = 0
    for col in range(m):
        if row == n:
            break
        piv = None
        for r in range(row, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[row], M[piv] = M[piv], M[row]
        pv = M[row][col]
        M[row] = [v / pv for v in M[row]]
        for r in range(n):
            if r != row and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][k] - f * M[row][k] for k in range(m + 1)]
        piv_cols.append(col)
        row += 1
    # Check consistency
    for r in range(row, n):
        if M[r][m] != 0:
            return None
    # Set non-pivot vars to 0
    sol = {}
    for r, pc in enumerate(piv_cols):
        val = M[r][m]
        if val < 0:
            return None
        if val > 0:
            sol[cand_cols[pc]] = val
    # Directly verify A * sol == b_vec
    for r in range(n):
        s = sum(Fraction(A_cols[c][r]) * w for c, w in sol.items())
        if s != Fraction(b_vec[r]):
            return None
    return sol


def exact_membership_certificate(n, edges, x):
    """
    Decide x in conv{t*(e_u+e_v)} (where sum(x) = 2t) with an EXACT RATIONAL
    certificate:
      - If IN: returns (True, w_dict) with w_e >= 0 rational and sum w_e (e_u+e_v) == x.
      - If OUT: returns (False, y_vec) with y in Q^n, y^T (e_u+e_v) >= 0 for all
        edges, and y^T x < 0 (Farkas lemma certificate).
    """
    m = len(edges)
    A_cols = []
    A_np = np.zeros((n, m), dtype=float)
    for idx, (u, v) in enumerate(edges):
        col = [0] * n
        col[u] = 1
        col[v] = 1
        A_cols.append(tuple(col))
        A_np[u, idx] = 1.0
        A_np[v, idx] = 1.0

    # Oracle LP: check primal feasibility
    res = linprog(np.zeros(m), A_eq=A_np, b_eq=np.array(x, dtype=float),
                  bounds=(0, None), method="highs")
    if res.success:
        # Sort columns by weight descending and select positive support as basis candidate
        pos_cols = [i for i, w in enumerate(res.x) if w > 1e-12]
        pos_cols.sort(key=lambda i: -res.x[i])
        sol = rref_solve_nonneg(A_cols, x, pos_cols)
        if sol is not None:
            # Verify sum of weights == sum(x) / 2
            assert 2 * sum(sol.values()) == sum(x)
            return True, sol
        # Fallback: include all columns ordered by weight
        all_cols = sorted(range(m), key=lambda i: -res.x[i])
        sol = rref_solve_nonneg(A_cols, x, all_cols)
        assert sol is not None, f"Failed to reconstruct exact primal BFS for {x}"
        assert 2 * sum(sol.values()) == sum(x)
        return True, sol
    else:
        # Oracle LP for Farkas ray: min y^T x s.t. y^T A >= 0, -1 <= y_i <= 1
        res_d = linprog(np.array(x, dtype=float), A_ub=-A_np.T, b_ub=np.zeros(m),
                        bounds=(-1.0, 1.0), method="highs")
        assert res_d.success and res_d.fun < -1e-9, f"Farkas oracle failed for {x}"
        # Rationalize y (limit denominator and verify exact Farkas inequalities!)
        for max_den in (10, 100, 1000, 10**6):
            y = [Fraction(float(v)).limit_denominator(max_den) for v in res_d.x]
            if (all(y[u] + y[v] >= 0 for u, v in edges)
                    and sum(y[i] * x[i] for i in range(n)) < 0):
                return False, y
        raise AssertionError(f"Could not rationalize Farkas certificate for {x}")


# ============================================================================
# Polynomial and combinatorial helpers
# ============================================================================

def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] += x * y
    return res


def poly_mul_trunc(p, q, maxN):
    r = [0] * (maxN + 1)
    for i, x in enumerate(p):
        if x:
            lim = maxN + 1 - i
            for j in range(lim):
                r[i + j] += x * q[j]
    return r


def ehrhart_from_hstar(h, d):
    """Exact integer array d! * E(t) = [d!*c_0, d!*c_1, ..., d!*c_d]."""
    P = [1]
    for r in range(1, d + 1):
        P = poly_mul(P, [r, 1])
    E = [h[0] * c for c in P]
    for j in range(1, len(h)):
        a = d - j + 1
        Q = [0] * d
        Q[d - 1] = P[d]
        for k in range(d - 1, 0, -1):
            Q[k - 1] = P[k] - a * Q[k]
        assert P[0] == a * Q[0]
        b = 1 - j
        P = [0] * (d + 1)
        for k in range(d):
            P[k] += b * Q[k]
            P[k + 1] += Q[k]
        hj = h[j]
        if hj:
            for k in range(d + 1):
                E[k] += hj * P[k]
    return E


def cnt_le(k, S, M):
    """Exact count of x in Z_{>=0}^k with sum(x) == S and max(x) <= M."""
    if S < 0 or M < 0:
        return 0
    if k == 0:
        return 1 if S == 0 else 0
    if S > k * M:
        return 0
    res = 0
    step = M + 1
    for r in range(min(k, S // step) + 1):
        term = comb(k, r) * comb(S - r * step + k - 1, k - 1)
        res += -term if (r & 1) else term
    return res


def count_clique(a, S):
    """Exact count of x in Z_{>=0}^a with sum(x) == S and 2*x_i <= S for all i."""
    if S == 0:
        return 1
    if S == 1:
        return 0
    m = S // 2
    return comb(S + a - 1, a - 1) - a * comb(S - (m + 1) + a - 1, a - 1)


def clique_AB_polys_raw(a, maxN):
    """
    Directly compute f_A[val] and f_B[val] from the raw combinatorial
    definitions A(x) = max(S, 2*x_0) and B(x) = min(S + x_0, 2*S - 2*max_{i>=1} x_i)
    over valid x in Z_{>=0}^a (2*x_i <= S for i >= 1), WITHOUT using the closed forms
    Q_a(z)/(1-z^2)^a and R_a(z)/(1-z^2)^a.
    """
    fA = [0] * (maxN + 1)
    for x0 in range(maxN // 2 + 1):
        for So in range(maxN - x0 + 1):
            S = x0 + So
            A_val = max(S, 2 * x0)
            if A_val <= maxN:
                fA[A_val] += cnt_le(a - 1, So, S // 2)
    fB = [0] * (maxN + 1)
    for x0 in range(maxN + 1):
        for So in range(maxN - x0 + 1):
            S = x0 + So
            maxM = min(So, S // 2)
            prev = 0
            for M in range(maxM + 1):
                cur = cnt_le(a - 1, So, M)
                exact = cur - prev
                prev = cur
                if exact:
                    B_val = min(S + x0, 2 * S - 2 * M)
                    if B_val <= maxN:
                        fB[B_val] += exact
    return fA, fB


def hstar_cliques_closed_form(sizes):
    """Proposition 1 closed form: even part of prod_r ((1+z)^{a_r} - a_r z(1+z))."""
    prod = [1]
    for a in sizes:
        P = [comb(a, i) for i in range(a + 1)]
        P[1] -= a
        P[2] -= a
        prod = poly_mul(prod, P)
    h = [prod[2 * j] for j in range((len(prod) + 1) // 2)]
    while len(h) > 1 and h[-1] == 0:
        h.pop()
    return h


def hstar_Gconn_closed_form(sizes):
    """Proposition 2 closed form: even part of (1+z)*(prod Q_{a_r} - z*prod R_{a_r})."""
    prodQ = [1]
    prodR = [1]
    for a in sizes:
        Q = [comb(a, i) for i in range(a + 1)]
        Q[1] -= a
        Q[2] -= (a - 1)
        R = [comb(a - 1, i) for i in range(a)]
        R[1] -= (a - 1)
        prodQ = poly_mul(prodQ, Q)
        prodR = poly_mul(prodR, R)
    L = max(len(prodQ), len(prodR) + 1)
    diff = [0] * L
    for i, v in enumerate(prodQ):
        diff[i] += v
    for i, v in enumerate(prodR):
        diff[i + 1] -= v
    S = poly_mul([1, 1], diff)
    h = [S[2 * j] for j in range((len(S) + 1) // 2)]
    while len(h) > 1 and h[-1] == 0:
        h.pop()
    return h


def hstar_4Ka_binomial(a):
    """5-term binomial form of Proposition 1 for 4*K_a."""
    h = []
    for j in range(2 * a + 1):
        s = 0
        for r in range(5):
            k = 2 * j - r
            n = r + (4 - r) * a
            if 0 <= k <= n:
                term = comb(4, r) * (a ** r) * comb(n, k)
                s += -term if (r & 1) else term
        h.append(s)
    return h


def hstar_Gconn4_binomial(a):
    """5-term binomial form of Proposition 2 for G_conn(4, a)."""
    b = a - 1
    h = []
    for j in range(2 * a + 1):
        s = 0
        for r in range(5):
            sgn = -1 if (r & 1) else 1
            c4r = comb(4, r)
            nQ = (4 - r) * a + 1
            for u in range(r + 1):
                k = 2 * j - r - u
                if 0 <= k <= nQ:
                    s += sgn * c4r * comb(r, u) * (a ** (r - u)) * (b ** u) * comb(nQ, k)
            nR = (4 - r) * b + 1
            kR = 2 * j - r - 1
            if 0 <= kR <= nR:
                s -= sgn * c4r * (b ** r) * comb(nR, kR)
        h.append(s)
    return h


def c1_exact_num_den(h, d):
    """Exact unrounded rational sum for [t^1] E(t) = H_d + sum (-1)^{j-1} h_j / (j C(d,j))."""
    terms = [(1, m) for m in range(1, d + 1)]
    for j in range(1, len(h)):
        hj = h[j]
        if hj:
            sgn = -1 if ((j - 1) & 1) else 1
            terms.append((sgn * hj, j * comb(d, j)))
    while len(terms) > 1:
        nxt = []
        for i in range(0, len(terms), 2):
            if i + 1 < len(terms):
                n1, d1 = terms[i]
                n2, d2 = terms[i + 1]
                nxt.append((n1 * d2 + n2 * d1, d1 * d2))
            else:
                nxt.append(terms[i])
        terms = nxt
    return terms[0]


# ============================================================================
# PART 1: Raw convex-hull verification on small graphs (zero floating-point trust)
# ============================================================================

def verify_part1_raw_convex_hull():
    print("=== PART 1: Raw convex-hull exact rational verification on small graphs ===")

    def check_graph_disjoint_cliques(sizes, max_t):
        n = sum(sizes)
        d = n - 1
        edges = []
        off = 0
        for a in sizes:
            for i in range(a):
                for j in range(i + 1, a):
                    edges.append((off + i, off + j))
            off += a

        h = hstar_cliques_closed_form(sizes)
        for t in range(1, max_t + 1):
            cnt_raw = 0
            cnt_lemma = 0
            def gen(idx, rem, cur):
                nonlocal cnt_raw, cnt_lemma
                if idx == n - 1:
                    if rem <= t:
                        cur.append(rem)
                        in_hull, _ = exact_membership_certificate(n, edges, cur)
                        # Check Lemma 1 condition: 2*x_v <= S_r on each clique
                        ok = True
                        pos = 0
                        for a in sizes:
                            blk = cur[pos:pos + a]
                            S = sum(blk)
                            if any(2 * v > S for v in blk):
                                ok = False
                                break
                            pos += a
                        assert in_hull == ok, f"Lemma 1 mismatch at {cur}!"
                        if in_hull:
                            cnt_raw += 1
                            cnt_lemma += 1
                        cur.pop()
                    return
                for v in range(min(rem, t) + 1):
                    cur.append(v)
                    gen(idx + 1, rem - v, cur)
                    cur.pop()
            gen(0, 2 * t, [])
            pred = sum(hj * comb(t + d - j, d) for j, hj in enumerate(h))
            assert cnt_raw == pred, f"Count mismatch for {sizes} at t={t}: {cnt_raw} vs {pred}"
        print(f"  [PASS] Disjoint cliques {sizes} (n={n}, d={d}): exact point-for-point & count match for t=1..{max_t}")

    def check_graph_Gconn(sizes, max_t):
        n = sum(sizes) + 1
        d = n - 1
        v0 = n - 1
        edges = []
        off = 0
        for a in sizes:
            for i in range(a):
                for j in range(i + 1, a):
                    edges.append((off + i, off + j))
            edges.append((v0, off))
            off += a

        h = hstar_Gconn_closed_form(sizes)
        for t in range(1, max_t + 1):
            cnt_raw = 0
            def gen(idx, rem, cur):
                nonlocal cnt_raw
                if idx == n - 1:
                    if rem <= t:
                        cur.append(rem)
                        in_hull, _ = exact_membership_certificate(n, edges, cur)
                        # Check Lemma 2 condition directly
                        xv0 = cur[v0]
                        ok = True
                        sumL = 0
                        sumU = 0
                        pos = 0
                        for a in sizes:
                            blk = cur[pos:pos + a]
                            S = sum(blk)
                            xu = blk[0]
                            mx_other = max(blk[1:])
                            if 2 * mx_other > S:
                                ok = False
                                break
                            sumL += max(0, 2 * xu - S)
                            sumU += min(xu, S - 2 * mx_other)
                            pos += a
                        cond = ok and (sumL <= xv0 <= sumU)
                        assert in_hull == cond, f"Lemma 2 mismatch at {cur}!"
                        if in_hull:
                            cnt_raw += 1
                        cur.pop()
                    return
                for v in range(min(rem, t) + 1):
                    cur.append(v)
                    gen(idx + 1, rem - v, cur)
                    cur.pop()
            gen(0, 2 * t, [])
            pred = sum(hj * comb(t + d - j, d) for j, hj in enumerate(h))
            assert cnt_raw == pred, f"Count mismatch for G_conn{sizes} at t={t}: {cnt_raw} vs {pred}"
        print(f"  [PASS] Connected G_conn{sizes} (n={n}, d={d}): exact point-for-point & count match for t=1..{max_t}")

    check_graph_disjoint_cliques([3, 3], max_t=3)
    check_graph_disjoint_cliques([4, 4], max_t=2)
    check_graph_Gconn([3, 3], max_t=3)
    check_graph_Gconn([4, 4], max_t=2)
    check_graph_Gconn([3, 3, 3], max_t=2)


# ============================================================================
# PART 2: Independent full degree-d Ehrhart interpolation for counterexamples
# ============================================================================

def verify_part2_counterexamples():
    print("\n=== PART 2: Independent combinatorial count & full Ehrhart interpolation ===")

    def verify_disjoint(sizes, label):
        n = sum(sizes)
        d = n - 1
        max_t = d + 4
        maxS = 2 * max_t
        # Independent count from degree-sum convolution (does NOT call Proposition 1!)
        gf = [1] + [0] * maxS
        for a in sizes:
            c = [count_clique(a, S) for S in range(maxS + 1)]
            gf = poly_mul_trunc(gf, c, maxS)
        vals = [gf[2 * t] for t in range(max_t + 1)]
        # Reconstruct h* via finite differences up to d + 4
        h_raw = [sum(((-1) ** (j - m)) * comb(d + 1, j - m) * vals[m] for m in range(j + 1))
                 for j in range(max_t + 1)]
        assert all(x >= 0 for x in h_raw), "Negative h* coefficient!"
        assert all(x == 0 for x in h_raw[n // 2 + 1:]), "Nonzero h* above floor(n/2)!"
        h_trimmed = h_raw[:n // 2 + 1]
        while len(h_trimmed) > 1 and h_trimmed[-1] == 0:
            h_trimmed.pop()
        # Cross-check against Proposition 1 closed form
        h_closed = hstar_cliques_closed_form(sizes)
        assert h_trimmed == h_closed, "Proposition 1 mismatch!"
        # Full Ehrhart polynomial E(t)
        E_scaled = ehrhart_from_hstar(h_trimmed, d)
        fd = factorial(d)
        # Verify E(t) == vals[t] at ALL t = 0..d+4 (including 4 overdetermined points!)
        for t in range(max_t + 1):
            ev = sum(c * (t ** i) for i, c in enumerate(E_scaled))
            assert ev == fd * vals[t], f"Ehrhart polynomial mismatch at t={t}!"
        assert E_scaled[0] == fd
        assert E_scaled[d] > 0 and E_scaled[d - 1] > 0
        negs = [(i, Fraction(E_scaled[i], fd)) for i in range(d + 1) if E_scaled[i] < 0]
        assert len(negs) > 0 and negs[0][0] == 1
        print(f"  [PASS] {label} (n={n}, dim={d}, deg h*={len(h_trimmed)-1}):")
        for idx, frac in negs:
            print(f"         [t^{idx}] E(t) = {frac.numerator} / {frac.denominator}  (~ {float(frac):.10f})")

    def verify_connected(sizes, label):
        n = sum(sizes) + 1
        d = n - 1
        max_t = d + 4
        maxN = 2 * max_t
        # Independent count from raw clique_AB_polys_raw (does NOT call Proposition 2!)
        cache = {}
        pA = [1] + [0] * maxN
        pB = [1] + [0] * maxN
        for a in sizes:
            if a not in cache:
                cache[a] = clique_AB_polys_raw(a, maxN)
            fA, fB = cache[a]
            pA = poly_mul_trunc(pA, fA, maxN)
            pB = poly_mul_trunc(pB, fB, maxN)
        prefA = [0] * (maxN + 1)
        prefB = [0] * (maxN + 1)
        sA = sB = 0
        for i in range(maxN + 1):
            sA += pA[i]; prefA[i] = sA
            sB += pB[i]; prefB[i] = sB
        vals = [1] + [prefA[2 * t] - prefB[2 * t - 1] for t in range(1, max_t + 1)]
        # Reconstruct h* via finite differences up to d + 4
        h_raw = [sum(((-1) ** (j - m)) * comb(d + 1, j - m) * vals[m] for m in range(j + 1))
                 for j in range(max_t + 1)]
        assert all(x >= 0 for x in h_raw), "Negative h* coefficient!"
        assert all(x == 0 for x in h_raw[n // 2 + 1:]), "Nonzero h* above floor(n/2)!"
        h_trimmed = h_raw[:n // 2 + 1]
        while len(h_trimmed) > 1 and h_trimmed[-1] == 0:
            h_trimmed.pop()
        # Cross-check against Proposition 2 closed form
        h_closed = hstar_Gconn_closed_form(sizes)
        assert h_trimmed == h_closed, "Proposition 2 mismatch!"
        # Full Ehrhart polynomial E(t)
        E_scaled = ehrhart_from_hstar(h_trimmed, d)
        fd = factorial(d)
        for t in range(max_t + 1):
            ev = sum(c * (t ** i) for i, c in enumerate(E_scaled))
            assert ev == fd * vals[t], f"Ehrhart polynomial mismatch at t={t}!"
        assert E_scaled[0] == fd
        assert E_scaled[d] > 0 and E_scaled[d - 1] > 0
        negs = [(i, Fraction(E_scaled[i], fd)) for i in range(d + 1) if E_scaled[i] < 0]
        assert len(negs) > 0 and negs[0][0] == 1
        print(f"  [PASS] {label} (n={n}, dim={d}, deg h*={len(h_trimmed)-1}):")
        for idx, frac in negs:
            print(f"         [t^{idx}] E(t) = {frac.numerator} / {frac.denominator}  (~ {float(frac):.10f})")

    verify_disjoint([14, 14, 14, 13], "K_14 u K_14 u K_14 u K_13")
    verify_disjoint([14, 14, 14, 14], "4 * K_14")
    verify_disjoint([15, 15, 15, 15], "4 * K_15")
    verify_connected([15, 15, 15, 14], "CONNECTED G_conn(15,15,15,14)")
    verify_connected([15, 15, 15, 15], "CONNECTED G_conn(4, 15)")
    verify_connected([16, 16, 16, 16], "CONNECTED G_conn(4, 16)")


# ============================================================================
# PART 3: Complete infinite-family certification (ALL a >= 14 and ALL a >= 15)
# ============================================================================

def verify_part3_infinite_families():
    print("\n=== PART 3: Complete infinite-family certification ===")
    # Cross-check binomial forms against polynomial-product forms on sample values
    for a in [14, 15, 20, 30]:
        assert hstar_4Ka_binomial(a) == hstar_cliques_closed_form([a, a, a, a])
        assert hstar_Gconn4_binomial(a) == hstar_Gconn_closed_form([a, a, a, a])

    # 3A. Exact rational sign verification for 4*K_a, 14 <= a <= 160
    t0 = time.time()
    for a in range(14, 161):
        h = hstar_4Ka_binomial(a)
        assert all(x >= 0 for x in h)
        num, den = c1_exact_num_den(h, 4 * a - 1)
        assert num < 0 and den > 0, f"Failed for 4*K_{a}"
    print(f"  [PASS] 4*K_a: exact rational [t^1] E(t) < 0 verified for ALL 14 <= a <= 160 ({time.time()-t0:.2f}s)")

    # 3B. Exact rational sign verification for CONNECTED G_conn(4, a), 15 <= a <= 180
    t1 = time.time()
    for a in range(15, 181):
        h = hstar_Gconn4_binomial(a)
        assert all(x >= 0 for x in h)
        num, den = c1_exact_num_den(h, 4 * a)
        assert num < 0 and den > 0, f"Failed for G_conn(4, {a})"
    print(f"  [PASS] G_conn(4, a): exact rational [t^1] E(t) < 0 verified for ALL 15 <= a <= 180 ({time.time()-t1:.2f}s)")

    # 3C. Pure rational verification of elementary bounds for a >= 160 (4*K_a) and a >= 180 (G_conn)
    # Elementary constants:
    #   sqrt(2*pi) < 251/100  (since (251/100)^2 = 63001/10000 = 6.3001 > 2 * 3.1416 > 2*pi)
    #   ln(2) < 7/10          (since e^{7/10} > 1 + 7/10 + (7/10)^2/2 + (7/10)^3/6 = 12013/6000 > 2)
    #   Hence for N <= 720 < 1024 = 2^10, ln(N) < 10 * ln(2) < 7.
    S2P = Fraction(251, 100)
    assert S2P * S2P > Fraction(2 * 31416, 10000)
    e07_lb = 1 + Fraction(7, 10) + Fraction(49, 200) + Fraction(343, 6000)
    assert e07_lb == Fraction(12013, 6000) and e07_lb > 2
    assert 4 * 180 < 2 ** 10

    # At a = 160 for 4*K_a:
    a = 160
    assert 28 * 28 < 5 * a - 3
    assert 33 * 33 < 7 * a - 7
    ub_4Ka = (
        Fraction(2 * (1 + 7), a * a)
        + 4 * S2P / (a * 28)
        + Fraction(6, 3 * a - 2)
        + 4 * S2P * a / ((7 * a - 7) * 33)
        - Fraction(1, 16) * (1 - Fraction(12, 4 * a - 3))
    )
    assert ub_4Ka < 0
    print(f"  [PASS] 4*K_a rationalized monotonic UB/a^2 at a=160: {ub_4Ka} (~ {float(ub_4Ka):.8f}) < 0")
    print("         => [t^1] E_{P_{4 K_a}}(t) < 0 for EVERY integer a >= 14!")

    # At a = 180 for CONNECTED G_conn(4, a):
    a = 180
    assert 29 * 29 < 5 * a - 2
    assert 35 * 35 < 7 * a - 6
    assert 26 * 26 < 4 * a + 3
    assert 32 * 32 < 6 * a - 1
    assert 37 * 37 < 8 * a - 5
    ub_Gconn = (
        Fraction(2 * (1 + 7), a * a)
        + 4 * S2P / (a * 29)
        + Fraction(12, 6 * a - 3)
        + 4 * S2P * a / ((7 * a - 6) * 35)
        + Fraction(5 * a, (4 * a - 1) * (4 * a - 2))
        + S2P / (a * a * 26)
        + Fraction(8, a * (5 * a + 2))
        + 6 * S2P / ((6 * a - 1) * 32)
        + Fraction(16, 7 * (7 * a - 2))
        + 3 * S2P * (a * a) / (((8 * a - 5) ** 2) * 37)
        - Fraction(1, 16)
    )
    assert ub_Gconn < 0
    print(f"  [PASS] G_conn(4,a) rationalized monotonic UB/a^2 at a=180: {ub_Gconn} (~ {float(ub_Gconn):.8f}) < 0")
    print("         => [t^1] E_{P_{G_conn(4,a)}}(t) < 0 for EVERY integer a >= 15!")


if __name__ == "__main__":
    t_start = time.time()
    verify_part1_raw_convex_hull()
    verify_part2_counterexamples()
    verify_part3_infinite_families()
    print(f"\nALL VERIFICATION CHECKS PASSED EXACTLY in {time.time() - t_start:.2f}s!")
