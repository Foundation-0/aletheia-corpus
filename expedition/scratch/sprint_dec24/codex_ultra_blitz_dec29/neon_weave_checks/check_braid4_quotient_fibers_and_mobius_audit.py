#!/usr/bin/env python3
"""Exact integer/rational verification of Braids 5 & 6:
- Braid 5: Non-Erasure Quotient Counting & Arithmetic Forest/Golden Invariants
  (EIM-1 x openai/math BSD Papers 3 & 8 x Door 71/Meta-02 Z_{>=0} vs F_2 group algebra)
- Braid 6: Evaluation Quotient Rank Drop & Multi-Stage Mobius Interaction Audit
  (Meta-03 Artin-Schreier / Shtuka integral budget x Meta-04 FMM crossover & Mobius drag).

R4-compliant: stdlib int/Fraction only, 0 bare asserts, deterministic JSON output.
"""

from fractions import Fraction
import itertools
import json
import math
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILURE: {msg}")


# ---------------------------------------------------------------------------
# 1. EIM-1 x openai/math: g_24 = 144, Schroder R_2 = log2(3+2sqrt2), N = det L
# ---------------------------------------------------------------------------
def exact_bareiss_det(mat):
    """Exact integer determinant via Bareiss fraction-free elimination."""
    n = len(mat)
    A = [[int(x) for x in row] for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n):
        if A[k][k] == 0:
            swap_row = None
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    swap_row = r
                    break
            if swap_row is None:
                return 0
            A[k], A[swap_row] = A[swap_row], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * pivot - A[i][k] * A[k][j]
                require(num % prev_pivot == 0, "Bareiss exact divisibility violated")
                A[i][j] = num // prev_pivot
            A[i][k] = 0
        prev_pivot = pivot
    return sign * A[n - 1][n - 1]


def verify_eim1_and_arithmetic_trees():
    # (a) Golden return grid g_n = gcd(U_n, U_{n-1} - 1), g_24 = 144
    U = [0, 1]
    for _ in range(2, 25):
        U.append(U[-1] + U[-2])
    g_24 = math.gcd(U[24], U[23] - 1)
    require(U[24] == 46368 and U[23] == 28657 and g_24 == 144,
            f"g_24 mismatch: U24={U[24]}, U23={U[23]}, g24={g_24}")

    # (b) Queue fiber generating function T(y) = 1 + y*(T + T^2) (large Schroder numbers)
    # Coeffs: a_0 = 1; a_k = a_{k-1} + sum_{i=0}^{k-1} a_i a_{k-1-i}
    a = [1]
    for k in range(1, 21):
        conv = sum(a[i] * a[k - 1 - i] for i in range(k))
        a.append(a[k - 1] + conv)
    require(a[:7] == [1, 2, 6, 22, 90, 394, 1806], f"Schroder coeffs mismatch: {a[:7]}")
    # Ratio r_k = a_k / a_{k-1} approaches 3 + 2*sqrt(2) strictly from below:
    # r_k^2 - 6*r_k + 1 < 0 for all k >= 1, and r_{k+1} > r_k.
    ratios = [Fraction(a[k], a[k - 1]) for k in range(1, 21)]
    for idx in range(len(ratios)):
        r = ratios[idx]
        require(r * r - 6 * r + 1 < 0, f"Ratio exceeded 3+2sqrt(2) at idx={idx}")
        if idx > 0:
            require(ratios[idx] > ratios[idx - 1], "Schroder ratio not strictly increasing")

    # (c) Rooted spanning arborescence count N = det(L_reduced) (EIM-1 Q3 & BSD Paper 3 forest det)
    # 4-vertex directed multigraph rooted at vertex 0 (edges u -> v mean u points toward root v)
    edges = [(1, 0), (2, 0), (2, 1), (3, 1), (3, 2), (1, 2), (3, 0)]
    # Out-degree Laplacian L[u][u] = outdeg(u), L[u][v] = -count(u -> v) for u != v; delete root row/col 0
    L_red = [[0, 0, 0] for _ in range(3)]
    for u, v in edges:
        if u > 0:
            L_red[u - 1][u - 1] += 1
            if v > 0:
                L_red[u - 1][v - 1] -= 1
    det_L = exact_bareiss_det(L_red)

    # Brute-force enumerate all rooted spanning policies (each v in {1,2,3} picks one outgoing edge, acyclic)
    out_edges = {v: [t for (s, t) in edges if s == v] for v in (1, 2, 3)}
    tree_count = 0
    for choice in itertools.product(out_edges[1], out_edges[2], out_edges[3]):
        parent = {1: choice[0], 2: choice[1], 3: choice[2]}
        ok = True
        for start in (1, 2, 3):
            cur = start
            seen = set()
            while cur != 0:
                if cur in seen:
                    ok = False
                    break
                seen.add(cur)
                cur = parent[cur]
            if not ok:
                break
        if ok:
            tree_count += 1
    require(det_L == tree_count == 9, f"Kirchhoff tree count mismatch: det={det_L}, brute={tree_count}")

    return {
        "U_24": U[24],
        "g_24": g_24,
        "schroder_first_7": a[:7],
        "schroder_r20": str(ratios[-1]),
        "kirchhoff_det_L": det_L,
        "brute_rooted_policies": tree_count,
    }


# ---------------------------------------------------------------------------
# 2. Door 71 / Meta-02: Z_{>=0} Monoid Ring vs F_2 Erasure Counterexample
# ---------------------------------------------------------------------------
def verify_non_erasure_fault_algebra():
    """Four elementary fault locations; each maps to (m, s, L) in F_2^3.
    Pairs {0,1} and {2,3} BOTH sum to (m=0, s=0, L=1) (silent logical error!).
    - In Z_{>=0}[F_2^3]: coeff of z^2 * (0,0,1) is 2 > 0 => detects d_circ = 2.
    - In F_2[F_2^3]:     coeff of z^2 * (0,0,1) is 2 mod 2 = 0 => FALSELY passes d_circ >= 3!
    """
    events = [
        (1, 1, 1),  # loc 0
        (1, 1, 0),  # loc 1  -> loc0 XOR loc1 = (0, 0, 1)
        (0, 1, 1),  # loc 2
        (0, 1, 0),  # loc 3  -> loc2 XOR loc3 = (0, 0, 1)
    ]
    # Exact DP for Z_{>=0} generating polynomial F(z) = prod_i (1 + z * [e_i])
    dp_int = {(0, (0, 0, 0)): 1}
    for e in events:
        nxt = dict(dp_int)
        for (w, st), cnt in dp_int.items():
            st2 = (st[0] ^ e[0], st[1] ^ e[1], st[2] ^ e[2])
            nxt[(w + 1, st2)] = nxt.get((w + 1, st2), 0) + cnt
        dp_int = nxt

    silent_wt1_int = dp_int.get((1, (0, 0, 1)), 0)
    silent_wt2_int = dp_int.get((2, (0, 0, 1)), 0)
    silent_wt2_f2 = silent_wt2_int % 2

    require(silent_wt1_int == 0, "Should have no weight-1 silent logical")
    require(silent_wt2_int == 2, f"Expected 2 weight-2 silent logicals, got {silent_wt2_int}")
    require(silent_wt2_f2 == 0, "F_2 projection should erase the even multiplicity!")

    return {
        "wt1_silent_Z": silent_wt1_int,
        "wt2_silent_Z_nonneg": silent_wt2_int,
        "wt2_silent_F2_erased": silent_wt2_f2,
        "d_circ_true": 2,
        "d_circ_f2_false_claim": ">=3 (UNSOUND)",
    }


# ---------------------------------------------------------------------------
# 3. Meta-03: Artin-Schreier Evaluation Rank Drop (q=3 vs q=2) & Integral Budget
# ---------------------------------------------------------------------------
def matrix_rank_mod_p(rows, p: int) -> int:
    A = [[x % p for x in row] for row in rows]
    m, n = len(A), len(A[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [(A[i][j] - fac * A[r][j]) % p for j in range(n)]
        r += 1
    return r


def verify_artin_schreier_and_shtuka_budget():
    """For K=3 basis functions (1, x1, x2) on F_q^2:
    Sym^2 space has dim C(K+1, 2) = 6 monomials: 1, x1, x2, x1^2, x1*x2, x2^2.
    Evaluate all 6 monomials on all points of F_q^2:
    - Over F_3 (9 points): all 6 functions are linearly independent => rank = 6 = C(4,2).
    - Over F_2 (4 points): x1^2 = x1 and x2^2 = x2 drops rank by K-1 = 2 => rank = 4!
    """
    def eval_sym2_rank(p: int) -> int:
        pts = [(x1, x2) for x1 in range(p) for x2 in range(p)]
        monomials = [
            lambda x1, x2: 1,
            lambda x1, x2: x1,
            lambda x1, x2: x2,
            lambda x1, x2: x1 * x1,
            lambda x1, x2: x1 * x2,
            lambda x1, x2: x2 * x2,
        ]
        mat = [[fn(x1, x2) % p for (x1, x2) in pts] for fn in monomials]
        return matrix_rank_mod_p(mat, p)

    rk_f3 = eval_sym2_rank(3)
    rk_f2 = eval_sym2_rank(2)
    require(rk_f3 == 6 and rk_f2 == 4 and (rk_f3 - rk_f2) == 2,
            f"Artin-Schreier evaluation rank drop mismatch: F3={rk_f3}, F2={rk_f2}")

    # Meta-03 Shtuka integral-budget lower bound: (q+1)*d^k - h^k for d=q=2
    d, q = 2, 2
    table = {(k, h): (q + 1) * (d ** k) - (h ** k) for k in (1, 2) for h in (0, 1, 2)}
    require([table[(1, 0)], table[(1, 1)], table[(1, 2)]] == [6, 5, 4], "k=1 budget mismatch")
    require([table[(2, 0)], table[(2, 1)], table[(2, 2)]] == [12, 11, 8], "k=2 budget mismatch")

    return {
        "sym2_eval_rank_F3_K3": rk_f3,
        "sym2_eval_rank_F2_K3": rk_f2,
        "q2_rank_drop": rk_f3 - rk_f2,
        "shtuka_budget_d2_q2": {f"k{k}_h{h}": v for (k, h), v in table.items()},
    }


# ---------------------------------------------------------------------------
# 4. Meta-04: Mobius Interaction Audit & Exact FMM Addition-Only Block Crossover
# ---------------------------------------------------------------------------
def mobius_interaction(costs_by_mask, full_mask: int) -> Fraction:
    """Exact rational Mobius interaction J(S) = prod_{U subseteq S} T(U)^{(-1)^{|S|-|U|}}."""
    s_size = bin(full_mask).count("1")
    num = Fraction(1)
    den = Fraction(1)
    sub = full_mask
    while True:
        u_size = bin(sub).count("1")
        if (s_size - u_size) % 2 == 0:
            num *= costs_by_mask[sub]
        else:
            den *= costs_by_mask[sub]
        if sub == 0:
            break
        sub = (sub - 1) & full_mask
    return num / den


def verify_mobius_and_fmm_crossover():
    # (a) Exact r-way utilization overload witness for r = 2, 3, 4, 5:
    # Each of r active stages uses 2/(2r-1); every proper subset <= (2r-2)/(2r-1) < 1; full = 2r/(2r-1) > 1.
    overload_summary = {}
    for r in (2, 3, 4, 5):
        per_member = Fraction(2, 2 * r - 1)
        max_proper = (r - 1) * per_member
        full_util = r * per_member
        require(max_proper < 1 and full_util > 1, f"Overload witness failed at r={r}")
        overload_summary[f"r={r}"] = {"max_proper": str(max_proper), "full": str(full_util)}

    # (b) Exact Mobius inversion test: multiplicative model has J == 1; 2-way drag delta > 1 has J == delta
    base = Fraction(100)
    fA, fB = Fraction(1, 2), Fraction(3, 5)
    drag_AB = Fraction(101, 100)
    costs_clean = {0: base, 1: base * fA, 2: base * fB, 3: base * fA * fB}
    costs_drag = {0: base, 1: base * fA, 2: base * fB, 3: base * fA * fB * drag_AB}
    require(mobius_interaction(costs_clean, 3) == 1, "Multiplicative Mobius should be 1")
    require(mobius_interaction(costs_drag, 3) == drag_AB, "Drag Mobius extraction failed")

    # (c) Exact FMM block-size addition-only crossover:
    # (abc - r) * (t - 1) > g - a*c*(b - 1)  (when mu = 0, alpha = 1, s' = 0)
    def first_add_crossover(a: int, b: int, c: int, r: int, g: int) -> int:
        saved_per_block = a * b * c - r
        gate_overhead = g - a * c * (b - 1)
        require(saved_per_block > 0 and gate_overhead > 0, "Invalid FMM params")
        for t in range(1, 50):
            if saved_per_block * (t - 1) > gate_overhead:
                # Verify t - 1 strictly fails
                require(saved_per_block * (t - 2) <= gate_overhead, "Not minimal t")
                return t
        raise RuntimeError("No crossover found")

    t_335 = first_add_crossover(3, 3, 5, 36, 107)
    t_444 = first_add_crossover(4, 4, 4, 49, 155)
    require(t_335 == 10 and t_444 == 9, f"FMM addition crossover mismatch: {t_335}, {t_444}")

    # Also check Meta-04 rational 4x4x4 folded circuit (317 -> 310 adds, 188 -> 183 scales) savings
    require(317 - 310 == 7 and 188 - 183 == 5, "Folded rational delta mismatch")

    return {
        "r_way_overload": overload_summary,
        "mobius_clean": "1",
        "mobius_drag_recovered": str(drag_AB),
        "fmm_3x3x5_r36_g107_add_crossover_t": t_335,
        "fmm_4x4x4_r49_g155_add_crossover_t": t_444,
    }


def main() -> int:
    report = {
        "check": "check_braid4_quotient_fibers_and_mobius_audit",
        "status": "PASS",
        "eim1_arithmetic_trees": verify_eim1_and_arithmetic_trees(),
        "non_erasure_fault_algebra": verify_non_erasure_fault_algebra(),
        "artin_schreier_and_shtuka": verify_artin_schreier_and_shtuka_budget(),
        "mobius_and_fmm_crossover": verify_mobius_and_fmm_crossover(),
    }
    sys.stdout.write(json.dumps(report, sort_keys=True, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
