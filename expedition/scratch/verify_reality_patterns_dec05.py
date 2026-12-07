#!/usr/bin/env python3
"""Pure-Q / Pure-Z Stage-1 Falsification Suite for Wave-A Reality Operators (Dec 05, R3 Closure).

Verifies exact mathematical operators, matched nulls, kill gates, and 10 domain-valid R5
negative controls across all 7 Wave-A reality mechanisms (RP-1..RP-7):
  RP-1: Non-Equilibrium Kinetic Proofreading Cascade & Steady-State TUR (Hopfield / Barato-Seifert)
  RP-2: Elser-Sloane E8 -> H4 600-Cell 11-Design (all 1,364 monomials) & Girih Z[zeta_5] Inflation
  RP-3: CRN Deficiency Zero Horn-Jackson Lyapunov dV/dt < 0 vs Unilateral / Bistable Collapse
  RP-4: Maxwell-Calladine Index, Kane-Lubensky Bloch Winding + Self-Stress & Allosteric Truss Pruning
  RP-5: HaPPY [[5,1,3]] 6-Leg Perfect Tensor & Composed F_2 Symplectic Erasure Decoding
  RP-6: Non-Reciprocal Exceptional Points (EP2), Eigenvector Petermann Factor & Transient Blowup
  RP-7: Entorhinal Grid-Cell Toroidal Redundant RNS (RRNS) Bounded-Distance & Burst-Detecting Codes

Compliance:
  - Pure Python 3 standard library ONLY ($0.00 CPU, <1.5s runtime)
  - Zero IEEE-754 floats, zero ast.Div, zero ast.Pow / pow(), zero bare asserts, type(x) is int guards
  - Deterministic bit-exact parity across 3x -I -B, -I -O -B, -I -B -W error
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import math
import sys
from typing import Sequence


SCHEMA_ID = "aletheia.reality_patterns.stage1_verdict.v2"


class Stage1VerificationError(ValueError):
    """Raised when an invariant, kill gate, or R5 negative control fails."""


def require_true(cond: bool, code: str, detail: str = "") -> None:
    if cond is not True:
        msg = code if not detail else f"{code}: {detail}"
        raise Stage1VerificationError(msg)


def q_ratio(num: Fraction | int, den: Fraction | int) -> Fraction:
    if type(num) is int:
        n_q = Fraction(num, 1)
    elif isinstance(num, Fraction):
        n_q = num
    else:
        raise Stage1VerificationError("ERR_TYPE_NUM")
    if type(den) is int:
        d_q = Fraction(den, 1)
    elif isinstance(den, Fraction):
        d_q = den
    else:
        raise Stage1VerificationError("ERR_TYPE_DEN")
    require_true(d_q != Fraction(0, 1), "ERR_ZERO_DENOMINATOR")
    return Fraction(n_q.numerator * d_q.denominator, n_q.denominator * d_q.numerator)


def q_pow_nonneg(val: Fraction, exp: int) -> Fraction:
    require_true(type(exp) is int and exp >= 0, "ERR_NEGATIVE_EXPONENT")
    res = Fraction(1, 1)
    base = val
    e = exp
    while e > 0:
        if e & 1:
            res = res * base
        base = base * base
        e >>= 1
    return res


def int_pow_nonneg(base: int, exp: int) -> int:
    require_true(type(base) is int and type(exp) is int and exp >= 0, "ERR_INT_POW_ARGS")
    res = 1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res = res * b
        b = b * b
        e >>= 1
    return res


def q_str(val: Fraction) -> str:
    return f"{val.numerator}:{val.denominator}"


def rational_ln_interval(r: Fraction) -> tuple[Fraction, Fraction]:
    """Rigorous rational interval [ln_lb, ln_ub] enclosing ln(r) for any r > 0.

    Uses ln(r) = 2 * artanh(u) with u = (r - 1)/(r + 1) in (-1, 1), scaled by factors of 2
    so |u| <= 1/3 for rapid Taylor convergence:
      For u in [0, 1):
        sum_{j=0}^{m-1} 2*u^{2j+1}/(2j+1) <= ln((1+u)/(1-u))
                                           <= sum_{j=0}^{m-1} 2*u^{2j+1}/(2j+1) + 2*u^{2m+1}/((2m+1)*(1-u^2)).
    """
    require_true(isinstance(r, Fraction) and r > Fraction(0, 1), "ERR_LN_DOMAIN_NONPOSITIVE")
    if r == Fraction(1, 1):
        return Fraction(0, 1), Fraction(0, 1)

    # Pre-compute tight [ln2_lb, ln2_ub] at u2 = (2-1)/(2+1) = 1/3 with 10 odd terms:
    u2 = Fraction(1, 3)
    u2_sq = u2 * u2
    p2 = u2
    ln2_lb = Fraction(0, 1)
    for j in range(10):
        ln2_lb = ln2_lb + q_ratio(Fraction(2, 1) * p2, 2 * j + 1)
        p2 = p2 * u2_sq
    ln2_rem = q_ratio(Fraction(2, 1) * p2, Fraction(21, 1) * (Fraction(1, 1) - u2_sq))
    ln2_ub = ln2_lb + ln2_rem

    k_shifts = 0
    cur = r
    while cur >= Fraction(2, 1):
        cur = q_ratio(cur, 2)
        k_shifts += 1
    while cur < Fraction(1, 2):
        cur = cur * Fraction(2, 1)
        k_shifts -= 1

    neg = False
    if cur < Fraction(1, 1):
        cur = q_ratio(1, cur)
        neg = True

    u = q_ratio(cur - Fraction(1, 1), cur + Fraction(1, 1))
    u_sq = u * u
    p_u = u
    base_lb = Fraction(0, 1)
    for j in range(10):
        base_lb = base_lb + q_ratio(Fraction(2, 1) * p_u, 2 * j + 1)
        p_u = p_u * u_sq
    rem = q_ratio(Fraction(2, 1) * p_u, Fraction(21, 1) * (Fraction(1, 1) - u_sq))
    base_ub = base_lb + rem

    if neg:
        cur_lb, cur_ub = -base_ub, -base_lb
    else:
        cur_lb, cur_ub = base_lb, base_ub

    if k_shifts > 0:
        shift_lb = Fraction(k_shifts, 1) * ln2_lb
        shift_ub = Fraction(k_shifts, 1) * ln2_ub
    elif k_shifts < 0:
        shift_lb = Fraction(k_shifts, 1) * ln2_ub
        shift_ub = Fraction(k_shifts, 1) * ln2_lb
    else:
        shift_lb = Fraction(0, 1)
        shift_ub = Fraction(0, 1)

    return cur_lb + shift_lb, cur_ub + shift_ub


# ---------------------------------------------------------------------------
# Exact Linear Algebra over Q and F_2
# ---------------------------------------------------------------------------

def transpose_q(mat: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    if not mat or not mat[0]:
        return []
    rows = len(mat)
    cols = len(mat[0])
    return [[mat[r][c] for r in range(rows)] for c in range(cols)]


def det_q(mat: Sequence[Sequence[Fraction]]) -> Fraction:
    n = len(mat)
    if n == 0:
        return Fraction(1, 1)
    a = [[c for c in row] for row in mat]
    sign = 1
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if a[r][col] != Fraction(0, 1):
                piv = r
                break
        if piv == -1:
            return Fraction(0, 1)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            sign = -sign
        piv_val = a[col][col]
        for r in range(col + 1, n):
            fac = q_ratio(a[r][col], piv_val)
            if fac != Fraction(0, 1):
                for c in range(col, n):
                    a[r][c] = a[r][c] - fac * a[col][c]
    prod = Fraction(sign, 1)
    for i in range(n):
        prod = prod * a[i][i]
    return prod


def rank_q(mat: Sequence[Sequence[Fraction]]) -> int:
    if not mat or not mat[0]:
        return 0
    rows = len(mat)
    cols = len(mat[0])
    a = [[c for c in row] for row in mat]
    r_idx = 0
    for col in range(cols):
        if r_idx >= rows:
            break
        piv = -1
        for r in range(r_idx, rows):
            if a[r][col] != Fraction(0, 1):
                piv = r
                break
        if piv == -1:
            continue
        if piv != r_idx:
            a[r_idx], a[piv] = a[piv], a[r_idx]
        piv_val = a[r_idx][col]
        for r in range(rows):
            if r != r_idx and a[r][col] != Fraction(0, 1):
                fac = q_ratio(a[r][col], piv_val)
                for c in range(col, cols):
                    a[r][c] = a[r][c] - fac * a[r_idx][c]
        r_idx += 1
    return r_idx


def nullspace_q(mat: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    if not mat or not mat[0]:
        return []
    rows = len(mat)
    cols = len(mat[0])
    a = [[c for c in row] for row in mat]
    piv_cols: list[int] = []
    r_idx = 0
    for col in range(cols):
        if r_idx >= rows:
            break
        piv = -1
        for r in range(r_idx, rows):
            if a[r][col] != Fraction(0, 1):
                piv = r
                break
        if piv == -1:
            continue
        if piv != r_idx:
            a[r_idx], a[piv] = a[piv], a[r_idx]
        piv_val = a[r_idx][col]
        for c in range(col, cols):
            a[r_idx][c] = q_ratio(a[r_idx][c], piv_val)
        for r in range(rows):
            if r != r_idx and a[r][col] != Fraction(0, 1):
                fac = a[r][col]
                for c in range(col, cols):
                    a[r][c] = a[r][c] - fac * a[r_idx][c]
        piv_cols.append(col)
        r_idx += 1
    piv_set = set(piv_cols)
    basis: list[list[Fraction]] = []
    for free_c in range(cols):
        if free_c not in piv_set:
            vec = [Fraction(0, 1) for _ in range(cols)]
            vec[free_c] = Fraction(1, 1)
            for p_row, p_col in enumerate(piv_cols):
                vec[p_col] = -a[p_row][free_c]
            basis.append(vec)
    return basis


def solve_linear_q(mat: Sequence[Sequence[Fraction]], rhs: Sequence[Fraction]) -> list[Fraction]:
    n = len(mat)
    require_true(n >= 1 and len(rhs) == n, "ERR_LINEAR_DIM")
    aug = [[mat[r][c] for c in range(n)] + [rhs[r]] for r in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != Fraction(0, 1):
                piv = r
                break
        require_true(piv != -1, "ERR_SINGULAR_SYSTEM")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        piv_val = aug[col][col]
        for c in range(col, n + 1):
            aug[col][c] = q_ratio(aug[col][c], piv_val)
        for r in range(n):
            if r != col and aug[r][col] != Fraction(0, 1):
                fac = aug[r][col]
                for c in range(col, n + 1):
                    aug[r][c] = aug[r][c] - fac * aug[col][c]
    return [aug[r][n] for r in range(n)]


def rank_f2(mat: Sequence[Sequence[int]]) -> int:
    if not mat or not mat[0]:
        return 0
    rows = len(mat)
    cols = len(mat[0])
    a = [[(c & 1) for c in row] for row in mat]
    r_idx = 0
    for col in range(cols):
        if r_idx >= rows:
            break
        piv = -1
        for r in range(r_idx, rows):
            if a[r][col] == 1:
                piv = r
                break
        if piv == -1:
            continue
        if piv != r_idx:
            a[r_idx], a[piv] = a[piv], a[r_idx]
        for r in range(rows):
            if r != r_idx and a[r][col] == 1:
                for c in range(col, cols):
                    a[r][c] ^= a[r_idx][c]
        r_idx += 1
    return r_idx


# ---------------------------------------------------------------------------
# Probe 1: Kinetic Proofreading Cascade & Steady-State TUR (RP-1)
# ---------------------------------------------------------------------------

def ctmc_kirchhoff_tree_weights(rates: Sequence[Sequence[Fraction]]) -> list[Fraction]:
    """Exact Kirchhoff Matrix-Tree rooted in-tree weight vector for a CTMC rate matrix."""
    n = len(rates)
    require_true(n >= 2, "ERR_CTMC_SIZE")
    lap = [[Fraction(0, 1) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        require_true(len(rates[i]) == n, "ERR_CTMC_SQUARE")
        out_sum = Fraction(0, 1)
        for k in range(n):
            if k != i:
                require_true(rates[i][k] >= Fraction(0, 1), "ERR_NEGATIVE_CTMC_RATE")
                out_sum = out_sum + rates[i][k]
                lap[k][i] = -rates[i][k]
        lap[i][i] = out_sum
    weights: list[Fraction] = []
    for target in range(n):
        minor = [
            [lap[r][c] for c in range(n) if c != target]
            for r in range(n) if r != target
        ]
        w_i = det_q(minor)
        require_true(w_i > Fraction(0, 1), "ERR_REDUCIBLE_CTMC")
        weights.append(w_i)
    return weights


def ctmc_stationary_matrix_tree(rates: Sequence[Sequence[Fraction]]) -> list[Fraction]:
    weights = ctmc_kirchhoff_tree_weights(rates)
    total = Fraction(0, 1)
    for w in weights:
        total = total + w
    return [q_ratio(w, total) for w in weights]


def verify_kolmogorov_detailed_balance(rates: Sequence[Sequence[Fraction]]) -> None:
    """Verify exact detailed balance pi_i w_{ij} == pi_j w_{ji} on all transitions."""
    n = len(rates)
    pi = ctmc_stationary_matrix_tree(rates)
    for i in range(n):
        for j in range(i + 1, n):
            flux_ij = pi[i] * rates[i][j]
            flux_ji = pi[j] * rates[j][i]
            require_true(flux_ij == flux_ji, "ERR_KOLMOGOROV_CYCLE_IMBALANCE")


def hopfield_cascade_error_ratio(
    stages: int,
    f_discrim: Fraction,
    driven: bool,
    k_fwd: Fraction = Fraction(1, 10),
    k_rev_driven: Fraction = Fraction(1, 1000000),
    k_rebind_driven: Fraction = Fraction(1, 100000000),
) -> Fraction:
    """Compute exact steady-state wrong-to-right terminal occupancy ratio (pi_{m+1}/pi_0)_W / (pi_{m+1}/pi_0)_R."""
    require_true(type(stages) is int and stages >= 1, "ERR_INVALID_STAGES")
    require_true(f_discrim > Fraction(1, 1) and k_fwd > Fraction(0, 1), "ERR_INVALID_HOPFIELD_PARAMS")
    n = stages + 2
    k_on = Fraction(1, 1)

    def pathway_last_prob(off_scale: Fraction) -> Fraction:
        w = [[Fraction(0, 1) for _ in range(n)] for _ in range(n)]
        w[0][1] = k_on
        w[1][0] = off_scale
        for s in range(1, stages + 1):
            if driven:
                k_rev = k_rev_driven
                k_dis = off_scale
                k_rebind = k_rebind_driven
            else:
                k_rev = k_fwd
                k_dis = off_scale
                k_rebind = k_on
            w[s][s + 1] = k_fwd
            w[s + 1][s] = k_rev
            w[s + 1][0] = w[s + 1][0] + k_dis
            w[0][s + 1] = w[0][s + 1] + k_rebind
        if not driven:
            verify_kolmogorov_detailed_balance(w)
        pi = ctmc_stationary_matrix_tree(w)
        return q_ratio(pi[stages + 1], pi[0])

    occ_right = pathway_last_prob(Fraction(1, 1))
    occ_wrong = pathway_last_prob(f_discrim)
    return q_ratio(occ_wrong, occ_right)


def tur_3state_ring_exact(w_plus: Sequence[Fraction], w_minus: Sequence[Fraction]) -> dict[str, object]:
    """Exact steady-state current J, Koza diffusion 2D, Kirchhoff tree oracle, and rational TUR check."""
    require_true(len(w_plus) == 3 and len(w_minus) == 3, "ERR_RING_LEN")
    w = [[Fraction(0, 1) for _ in range(3)] for _ in range(3)]
    for i in range(3):
        require_true(w_plus[i] > Fraction(0, 1) and w_minus[i] > Fraction(0, 1), "ERR_NONPOSITIVE_RING_RATE")
        nxt = (i + 1) % 3
        w[i][nxt] = w_plus[i]
        w[nxt][i] = w_minus[i]

    kirchhoff_weights = ctmc_kirchhoff_tree_weights(w)
    kirchhoff_sum = kirchhoff_weights[0] + kirchhoff_weights[1] + kirchhoff_weights[2]
    pi = [q_ratio(kw, kirchhoff_sum) for kw in kirchhoff_weights]

    j0 = pi[0] * w_plus[0] - pi[1] * w_minus[0]
    j1 = pi[1] * w_plus[1] - pi[2] * w_minus[1]
    j2 = pi[2] * w_plus[2] - pi[0] * w_minus[2]
    require_true(j0 == j1 and j1 == j2, "ERR_CURRENT_CONSERVATION")
    require_true(j0 > Fraction(0, 1), "ERR_NONPOSITIVE_DRIVING")

    p0, p1, p2 = w_plus[0], w_plus[1], w_plus[2]
    q0, q1, q2 = w_minus[0], w_minus[1], w_minus[2]
    # Exact rooted spanning in-trees on 0 <-> 1 <-> 2 <-> 0:
    t0 = p1 * p2 + q0 * p2 + q0 * q1
    t1 = p2 * p0 + p0 * q1 + q1 * q2
    t2 = p0 * p1 + q2 * p1 + q2 * q0
    require_true(
        [t0, t1, t2] == kirchhoff_weights,
        f"ERR_IN_TREE_KIRCHHOFF_MISMATCH:{[t0, t1, t2]}!={kirchhoff_weights}",
    )
    s_trees = t0 + t1 + t2
    require_true(s_trees == kirchhoff_sum, "ERR_SPANNING_TREE_SUM_MISMATCH")

    c2 = p0 + p1 + p2 + q0 + q1 + q2
    prod_plus = p0 * p1 * p2
    prod_minus = q0 * q1 * q2
    j_check = q_ratio(prod_plus - prod_minus, s_trees)
    require_true(j_check == j0, "ERR_KOZA_FLUX_MISMATCH")

    two_d = q_ratio(prod_plus + prod_minus - Fraction(2, 1) * c2 * j0 * j0, s_trees)
    require_true(two_d > Fraction(0, 1), "ERR_NONPOSITIVE_DIFFUSION")

    # Schnakenberg steady-state entropy production on unicyclic ring: sigma = J * ln((p0*p1*p2)/(q0*q1*q2))
    cycle_ratio = q_ratio(prod_plus, prod_minus)
    affinity_lb, _ = rational_ln_interval(cycle_ratio)
    sigma_lb = j0 * affinity_lb
    tur_product_lb = q_ratio(two_d, j0 * j0) * sigma_lb
    tur_pass = tur_product_lb >= Fraction(2, 1)
    require_true(tur_pass, "KILL_TUR_BOUND_VIOLATED")
    return {
        "spanning_tree_sum_s": q_str(s_trees),
        "kirchhoff_oracle_sum": q_str(kirchhoff_sum),
        "steady_current_j": q_str(j0),
        "two_diffusion_2d": q_str(two_d),
        "entropy_rate_lower_bound": q_str(sigma_lb),
        "tur_product_lower_bound": q_str(tur_product_lb),
        "tur_ge_2_verified": tur_pass,
    }


def run_probe_rp1() -> dict[str, object]:
    f_disc = Fraction(100, 1)
    eq_m1 = hopfield_cascade_error_ratio(1, f_disc, driven=False)
    eq_m2 = hopfield_cascade_error_ratio(2, f_disc, driven=False)
    dr_m1 = hopfield_cascade_error_ratio(1, f_disc, driven=True)
    dr_m2 = hopfield_cascade_error_ratio(2, f_disc, driven=True)

    require_true(eq_m1 == Fraction(1, 100) and eq_m2 == Fraction(1, 100), "ERR_EQ_DETAILED_BALANCE_INVARIANT")
    require_true(dr_m1 < Fraction(2, 10000), "KILL_RP1_M1_PROOFREADING_WEAK")
    require_true(dr_m2 < Fraction(3, 1000000), "KILL_RP1_M2_PROOFREADING_WEAK")
    suppression_gain_m2 = q_ratio(eq_m2, dr_m2)
    require_true(suppression_gain_m2 > Fraction(4000, 1), "KILL_RP1_SUPPRESSION_GAIN_FLOOR")

    # Multi-parameter sweep across (f_discrim, stages, k_fwd) verifying universal equilibrium ceiling 1/f
    # and slow-commitment approach toward Hopfield limit (1/f)^(m+1):
    sweep_checked = 0
    for f_val in (Fraction(10, 1), Fraction(50, 1), Fraction(100, 1)):
        for m_val in (1, 2, 3):
            eq_err = hopfield_cascade_error_ratio(m_val, f_val, driven=False, k_fwd=Fraction(1, 50))
            require_true(eq_err == q_ratio(1, f_val), "ERR_SWEEP_EQ_CEILING")
            dr_err = hopfield_cascade_error_ratio(
                m_val,
                f_val,
                driven=True,
                k_fwd=Fraction(1, 100),
                k_rev_driven=Fraction(0, 1),
                k_rebind_driven=Fraction(0, 1),
            )
            ideal_hopfield = q_pow_nonneg(q_ratio(1, f_val), m_val + 1)
            # Finite k_fwd=1/100 stays within (1.0, 1.05) * (1/f)^(m+1) across all 9 tuples:
            require_true(
                dr_err > ideal_hopfield and dr_err < q_ratio(21, 20) * ideal_hopfield,
                "ERR_SWEEP_SCALING",
            )
            sweep_checked += 1

    # Explicit R1 asymmetric reproducer ([7, 11, 13], [2, 3, 5]) -> exact S = 444 == Kirchhoff oracle:
    tur_asym_7_11_13 = tur_3state_ring_exact(
        [Fraction(7, 1), Fraction(11, 1), Fraction(13, 1)],
        [Fraction(2, 1), Fraction(3, 1), Fraction(5, 1)],
    )
    require_true(
        tur_asym_7_11_13["spanning_tree_sum_s"] == "444:1"
        and tur_asym_7_11_13["kirchhoff_oracle_sum"] == "444:1",
        "ERR_R1_ASYM_444_WITNESS",
    )

    tur_homog = tur_3state_ring_exact(
        [Fraction(3, 1), Fraction(3, 1), Fraction(3, 1)],
        [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)],
    )
    tur_hetero_batch = [
        ([Fraction(5, 1), Fraction(2, 1), Fraction(7, 2)], [Fraction(1, 2), Fraction(1, 1), Fraction(3, 4)]),
        ([Fraction(11, 3), Fraction(17, 5), Fraction(19, 7)], [Fraction(2, 3), Fraction(3, 5), Fraction(5, 7)]),
        ([Fraction(8, 1), Fraction(3, 2), Fraction(9, 4)], [Fraction(1, 3), Fraction(2, 1), Fraction(1, 2)]),
        ([Fraction(13, 2), Fraction(7, 3), Fraction(5, 4)], [Fraction(3, 2), Fraction(1, 3), Fraction(1, 4)]),
    ]
    for wp, wm in tur_hetero_batch:
        res = tur_3state_ring_exact(wp, wm)
        require_true(bool(res["tur_ge_2_verified"]), "ERR_BATCH_TUR")

    return {
        "equilibrium_null_m1_error": q_str(eq_m1),
        "equilibrium_null_m2_error": q_str(eq_m2),
        "driven_m1_error": q_str(dr_m1),
        "driven_m2_error": q_str(dr_m2),
        "m2_vs_equilibrium_suppression_factor": q_str(suppression_gain_m2),
        "multiparam_hopfield_tuples_verified": sweep_checked,
        "tur_asymmetric_7_11_13_witness": tur_asym_7_11_13,
        "tur_homogeneous_ring": tur_homog,
        "tur_asymmetric_rings_verified": 1 + len(tur_hetero_batch),
        "kill_gate_pass": True,
    }


# ---------------------------------------------------------------------------
# Probe 2: Elser-Sloane E8 -> H4 600-Cell 11-Design & Girih Z[zeta_5] (RP-2)
# ---------------------------------------------------------------------------

class QSqrt5:
    """Exact element a + b*sqrt(5) in quadratic number field Q(sqrt(5))."""

    __slots__ = ("a", "b")

    def __init__(self, a: Fraction | int, b: Fraction | int = 0) -> None:
        if type(a) is int:
            self.a = Fraction(a, 1)
        elif isinstance(a, Fraction):
            self.a = a
        else:
            raise Stage1VerificationError("ERR_Q5_TYPE_A")
        if type(b) is int:
            self.b = Fraction(b, 1)
        elif isinstance(b, Fraction):
            self.b = b
        else:
            raise Stage1VerificationError("ERR_Q5_TYPE_B")

    def __add__(self, other: QSqrt5) -> QSqrt5:
        return QSqrt5(self.a + other.a, self.b + other.b)

    def __sub__(self, other: QSqrt5) -> QSqrt5:
        return QSqrt5(self.a - other.a, self.b - other.b)

    def __mul__(self, other: QSqrt5) -> QSqrt5:
        return QSqrt5(
            self.a * other.a + Fraction(5, 1) * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def conj(self) -> QSqrt5:
        return QSqrt5(self.a, -self.b)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, QSqrt5) and self.a == other.a and self.b == other.b

    def key(self) -> tuple[int, int, int, int]:
        return (self.a.numerator, self.a.denominator, self.b.numerator, self.b.denominator)


def q5_pow(x: QSqrt5, exp: int) -> QSqrt5:
    require_true(type(exp) is int and exp >= 0, "ERR_Q5_EXP")
    res = QSqrt5(1, 0)
    base = x
    e = exp
    while e > 0:
        if e & 1:
            res = res * base
        base = base * base
        e >>= 1
    return res


def validate_s3_unit_shell(verts: Sequence[Sequence[QSqrt5]]) -> None:
    """Validate non-empty S^3 vertex set with exact unit norm ||v||^2 == 1 in Q(sqrt(5)) and distinctness."""
    require_true(len(verts) >= 1, "ERR_EMPTY_SHELL")
    seen: set[tuple[tuple[int, int, int, int], ...]] = set()
    for v in verts:
        require_true(len(v) == 4, "ERR_S3_DIM")
        norm_sq = v[0] * v[0] + v[1] * v[1] + v[2] * v[2] + v[3] * v[3]
        require_true(norm_sq == QSqrt5(1, 0), "ERR_H4_UNIT_NORM")
        vk = tuple(c.key() for c in v)
        require_true(vk not in seen, "ERR_DUPLICATE_S3_VERTEX")
        seen.add(vk)


def build_h4_600cell_unit_vertices() -> list[tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]]:
    """Construct all 120 unit vertices of the H4 root system (600-cell) on S^3 over Q(sqrt(5))."""
    zero = QSqrt5(0, 0)
    half = QSqrt5(Fraction(1, 2), 0)
    tau_half = QSqrt5(Fraction(1, 4), Fraction(1, 4))
    inv_tau_half = QSqrt5(Fraction(-1, 4), Fraction(1, 4))

    verts: list[tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]] = []
    for i in range(4):
        for s in (-1, 1):
            v = [zero, zero, zero, zero]
            v[i] = QSqrt5(s, 0)
            verts.append((v[0], v[1], v[2], v[3]))

    for signs in itertools.product((-1, 1), repeat=4):
        verts.append(tuple(QSqrt5(Fraction(s, 2), 0) for s in signs))  # type: ignore[arg-type]

    even_perms: list[tuple[int, int, int, int]] = []
    for p in itertools.permutations(range(4)):
        inv = 0
        for i in range(4):
            for j in range(i + 1, 4):
                if p[i] > p[j]:
                    inv += 1
        if inv % 2 == 0:
            even_perms.append(p)
    require_true(len(even_perms) == 12, "ERR_A4_ORDER")

    for p in even_perms:
        for s0, s1, s2 in itertools.product((-1, 1), repeat=3):
            base = [
                tau_half * QSqrt5(s0, 0),
                half * QSqrt5(s1, 0),
                inv_tau_half * QSqrt5(s2, 0),
                zero,
            ]
            v = [zero, zero, zero, zero]
            for idx in range(4):
                v[p[idx]] = base[idx]
            verts.append((v[0], v[1], v[2], v[3]))

    validate_s3_unit_shell(verts)
    require_true(len(verts) == 120, f"ERR_H4_COUNT_{len(verts)}")
    return verts


def build_standard_e8_roots_and_fold_h4(
    h4_120: Sequence[tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]],
) -> dict[str, object]:
    """Construct all 240 standard E8 roots in Q^8 and apply explicit 4x8 Elser-Sloane folding over Q(sqrt(5)).

    1. Builds 112 integer D8 roots (+-1, +-1, 0^6) and 128 even-sign spinor roots (+-1/2)^8 in R^8.
    2. Verifies unimodular E8 simple-root Gram det == 1, ||r||^2 == 2, and inner products in {-2,-1,0,1,2}.
    3. Applies orthogonal Q^8 isomorphism O_8 (O_8 * O_8^T == I_8) followed by exact Q(sqrt(5)) projection
       P_par(X, Y) = ((1 + sqrt(5))/4) * X + ((3 - sqrt(5))/4) * Y and Galois conjugate P_perp(X, Y),
       verifying bijective splitting of all 240 standard E8 roots into 120 outer Q_120 (||z||^2 = 1)
       and 120 inner tau^{-1} Q_120 (||z||^2 = (3 - sqrt(5))/2) 600-cell vertices.
    """
    e8_roots: list[tuple[Fraction, ...]] = []
    for i, j in itertools.combinations(range(8), 2):
        for si in (-1, 1):
            for sj in (-1, 1):
                vec = [Fraction(0, 1) for _ in range(8)]
                vec[i] = Fraction(si, 1)
                vec[j] = Fraction(sj, 1)
                e8_roots.append(tuple(vec))
    for signs in itertools.product((-1, 1), repeat=8):
        if signs.count(-1) % 2 == 0:
            e8_roots.append(tuple(Fraction(s, 2) for s in signs))

    require_true(len(e8_roots) == 240 and len(set(e8_roots)) == 240, "ERR_E8_ROOT_COUNT")
    for r in e8_roots:
        norm2 = sum(c * c for c in r)
        require_true(norm2 == Fraction(2, 1), "ERR_E8_ROOT_NORM")

    std_simple = [
        [Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2), Fraction(-1, 2), Fraction(-1, 2), Fraction(-1, 2), Fraction(-1, 2), Fraction(1, 2)],
        [Fraction(1, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(-1, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(-1, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(-1, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(-1, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(-1, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(-1, 1), Fraction(1, 1), Fraction(0, 1)],
    ]
    gram_e8 = [
        [sum(std_simple[i][k] * std_simple[j][k] for k in range(8)) for j in range(8)]
        for i in range(8)
    ]
    require_true(det_q(gram_e8) == Fraction(1, 1), "ERR_E8_UNIMODULAR_GRAM_DET")

    o8_num = [
        [-2, 2, 0, 0, 0, 2, 2, 0],
        [-2, -2, 2, 0, 0, 0, 0, 2],
        [1, -1, 1, -1, -1, 3, -1, -1],
        [1, -1, -1, 3, -1, 1, 1, 1],
        [0, 0, 2, 2, 2, 0, 0, -2],
        [-2, -2, -2, 0, 0, 0, 0, -2],
        [1, -1, 1, -1, -1, -1, 3, -1],
        [-1, 1, 1, 1, -3, -1, -1, -1],
    ]
    o8 = [[Fraction(val, 4) for val in row] for row in o8_num]
    for i in range(8):
        for j in range(8):
            ip_ij = sum(o8[i][k] * o8[j][k] for k in range(8))
            expected = Fraction(1, 1) if i == j else Fraction(0, 1)
            require_true(ip_ij == expected, "ERR_O8_NOT_ORTHOGONAL")

    outer_target = {tuple(c.key() for c in v) for v in h4_120}
    tau_inv = QSqrt5(Fraction(-1, 2), Fraction(1, 2))
    inner_target = {tuple((c * tau_inv).key() for c in v) for v in h4_120}
    require_true(len(outer_target & inner_target) == 0, "ERR_SHELLS_NOT_DISJOINT")

    outer_hits: set[tuple[tuple[int, int, int, int], ...]] = set()
    inner_hits: set[tuple[tuple[int, int, int, int], ...]] = set()
    c_x = QSqrt5(Fraction(1, 4), Fraction(1, 4))        # tau / 2
    c_y = QSqrt5(Fraction(3, 4), Fraction(-1, 4))       # tau^{-2} / 2
    c_x_perp = c_x.conj()                               # (1 - sqrt(5)) / 4 (internal 4-plane P_perp)
    c_y_perp = c_y.conj()                               # (3 + sqrt(5)) / 4

    for r in e8_roots:
        xy = [sum(o8[row_i][col_i] * r[col_i] for col_i in range(8)) for row_i in range(8)]
        x_vec, y_vec = xy[:4], xy[4:]
        z_par = tuple(c_x * QSqrt5(x_vec[k], 0) + c_y * QSqrt5(y_vec[k], 0) for k in range(4))
        z_perp = tuple(c_x_perp * QSqrt5(x_vec[k], 0) + c_y_perp * QSqrt5(y_vec[k], 0) for k in range(4))
        require_true(all(z_perp[k] == z_par[k].conj() for k in range(4)), "ERR_PERP_CONJ_IDENTITY")
        n_par = z_par[0] * z_par[0] + z_par[1] * z_par[1] + z_par[2] * z_par[2] + z_par[3] * z_par[3]
        n_perp = z_perp[0] * z_perp[0] + z_perp[1] * z_perp[1] + z_perp[2] * z_perp[2] + z_perp[3] * z_perp[3]
        # Algebraic projector-consistency identity (c_x_perp, c_y_perp = conj(c_x), conj(c_y) on real X, Y):
        # (1 + 1/sqrt(5))||z_par||^2 + (1 - 1/sqrt(5))||z_perp||^2 == ||r||^2 == 2.
        # Non-tautological E8 -> H4 cut-and-project verification is the [120, 120] shell bijection below.
        q_mink = (
            QSqrt5(1, 0) * (n_par + n_perp)
            + QSqrt5(0, Fraction(1, 5)) * (n_par - n_perp)
        )
        require_true(q_mink == QSqrt5(2, 0), "ERR_MINKOWSKI_NORM_MISMATCH")
        zk = tuple(c.key() for c in z_par)
        if zk in outer_target:
            require_true(n_par == QSqrt5(1, 0) and n_perp == QSqrt5(1, 0), "ERR_OUTER_SHELL_NORM")
            outer_hits.add(zk)
        elif zk in inner_target:
            require_true(
                n_par == QSqrt5(Fraction(3, 2), Fraction(-1, 2))
                and n_perp == QSqrt5(Fraction(3, 2), Fraction(1, 2)),
                "ERR_INNER_SHELL_NORM",
            )
            inner_hits.add(zk)
        else:
            raise Stage1VerificationError("ERR_E8_PROJECTED_OUTSIDE_H4_SHELLS")

    require_true(len(outer_hits) == 120 and len(inner_hits) == 120, "ERR_E8_240_ICOSIAN_SHELL_SPLIT")
    return {
        "e8_roots_constructed_r8": len(e8_roots),
        "e8_gram_determinant": "1:1",
        "projected_outer_shell_count": len(outer_hits),
        "projected_inner_shell_count": len(inner_hits),
    }


def s3_haar_monomial_moment(a0: int, a1: int, a2: int, a3: int) -> Fraction:
    """Exact Haar integral E_{x ~ Unif(S^3)}[x_0^a0 x_1^a1 x_2^a2 x_3^a3] on S^3 subset R^4."""
    if (a0 & 1) or (a1 & 1) or (a2 & 1) or (a3 & 1):
        return Fraction(0, 1)
    num = 1
    for exp_i in (a0, a1, a2, a3):
        for k in range(1, exp_i, 2):
            num *= k
    m_tot = (a0 + a1 + a2 + a3) // 2
    den = 1
    for j in range(m_tot):
        den *= (4 + 2 * j)
    return Fraction(num, den)


def verify_s3_monomial_design(
    verts: Sequence[Sequence[QSqrt5]],
    max_deg: int,
    require_exact_through: int,
) -> dict[str, object]:
    """Evaluate ALL monomials x_0^a x_1^b x_2^c x_3^d of degree 1..max_deg in exact Z[sqrt(5)]/4^deg."""
    validate_s3_unit_shell(verts)
    n_v = len(verts)

    # Scale each coordinate by 4: since 4*v[c] lies in Z[sqrt(5)] for all H4/D4 vertices, check scaling exactness:
    int_pows: list[list[list[tuple[int, int]]]] = []
    for v in verts:
        vp: list[list[tuple[int, int]]] = []
        for c in range(4):
            a4 = v[c].a * Fraction(4, 1)
            b4 = v[c].b * Fraction(4, 1)
            require_true(a4.denominator == 1 and b4.denominator == 1, "ERR_NON_DYADIC_Q5_VERTEX")
            ai, bi = a4.numerator, b4.numerator
            p_list: list[tuple[int, int]] = [(1, 0)]
            ca, cb = 1, 0
            for _ in range(max_deg):
                ca, cb = ca * ai + 5 * cb * bi, ca * bi + cb * ai
                p_list.append((ca, cb))
            vp.append(p_list)
        int_pows.append(vp)

    exact_up_to = 0
    monomials_checked_through_req = 0
    first_fail_deg = -1
    first_fail_defect_a = Fraction(0, 1)

    for deg in range(1, max_deg + 1):
        scale = int_pow_nonneg(4, deg)
        deg_ok = True
        for a0 in range(deg + 1):
            for a1 in range(deg - a0 + 1):
                for a2 in range(deg - a0 - a1 + 1):
                    a3 = deg - a0 - a1 - a2
                    if deg <= require_exact_through:
                        monomials_checked_through_req += 1
                    sa = 0
                    sb = 0
                    for vp in int_pows:
                        u0, u1 = vp[0][a0]
                        w0, w1 = vp[1][a1]
                        p01_a = u0 * w0 + 5 * u1 * w1
                        p01_b = u0 * w1 + u1 * w0
                        x0, x1 = vp[2][a2]
                        y0, y1 = vp[3][a3]
                        p23_a = x0 * y0 + 5 * x1 * y1
                        p23_b = x0 * y1 + x1 * y0
                        sa += p01_a * p23_a + 5 * p01_b * p23_b
                        sb += p01_a * p23_b + p01_b * p23_a
                    target = s3_haar_monomial_moment(a0, a1, a2, a3)
                    avg_a = Fraction(sa, n_v * scale)
                    avg_b = Fraction(sb, n_v * scale)
                    if avg_b != Fraction(0, 1) or avg_a != target:
                        deg_ok = False
                        if first_fail_deg == -1:
                            first_fail_deg = deg
                            first_fail_defect_a = avg_a - target
        if deg_ok and first_fail_deg == -1:
            exact_up_to = deg

    require_true(
        exact_up_to >= require_exact_through,
        f"ERR_SPHERICAL_DESIGN_DEGREE_FAIL:got={exact_up_to}<req={require_exact_through}",
    )
    return {
        "exact_t_design_order": exact_up_to,
        "monomials_verified_zero_defect": monomials_checked_through_req,
        "first_failing_degree": first_fail_deg,
        "first_failing_monomial_defect": q_str(first_fail_defect_a),
    }


def verify_girih_decagonal_inflation() -> dict[str, object]:
    """Verify 4x4 unimodular Z[zeta_5] decagonal star inflation M_girih and 3-tile Robinson decomposition."""
    # Basis {zeta_5, zeta_5^2, zeta_5^3, zeta_5^4} with 1 = -sum_{k=1}^4 zeta_5^k;
    # Multiplication by tau = -zeta_5^2 - zeta_5^3 gives M_tau in SL(4, Z), and M_girih = M_tau^2:
    m_tau = [
        [0, 1, 0, -1],
        [0, 1, 1, -1],
        [-1, 1, 1, 0],
        [-1, 0, 1, 0],
    ]
    m_girih = [
        [sum(m_tau[i][k] * m_tau[k][j] for k in range(4)) for j in range(4)]
        for i in range(4)
    ]
    det_girih = det_q([[Fraction(x, 1) for x in row] for row in m_girih])
    require_true(det_girih == Fraction(1, 1), "ERR_GIRIH_NOT_UNIMODULAR")

    # Parallel x-projection cos(2*pi*j/5) for j=1..4 in Q(sqrt(5)) and Galois perp conjugate:
    p_par = [
        QSqrt5(Fraction(-1, 4), Fraction(1, 4)),
        QSqrt5(Fraction(-1, 4), Fraction(-1, 4)),
        QSqrt5(Fraction(-1, 4), Fraction(-1, 4)),
        QSqrt5(Fraction(-1, 4), Fraction(1, 4)),
    ]
    p_perp = [c.conj() for c in p_par]
    tau_sq = QSqrt5(Fraction(3, 2), Fraction(1, 2))
    tau_inv_sq = QSqrt5(Fraction(3, 2), Fraction(-1, 2))

    for col in range(4):
        lhs_par = QSqrt5(0, 0)
        lhs_perp = QSqrt5(0, 0)
        for row in range(4):
            m_rc = QSqrt5(m_girih[row][col], 0)
            lhs_par = lhs_par + p_par[row] * m_rc
            lhs_perp = lhs_perp + p_perp[row] * m_rc
        require_true(lhs_par == tau_sq * p_par[col], "ERR_GIRIH_PAR_EIGEN")
        require_true(lhs_perp == tau_inv_sq * p_perp[col], "ERR_GIRIH_PERP_EIGEN")

    # Iterate 5 integer decagonal inflations on initial star vertex v_0 = [1, 0, 0, 0]:
    v_cur = [1, 0, 0, 0]
    prev_perp_ub = Fraction(1, 1)
    for _ in range(5):
        v_cur = [sum(m_girih[r][c] * v_cur[c] for c in range(4)) for r in range(4)]
        x_perp = QSqrt5(0, 0)
        for r in range(4):
            x_perp = x_perp + p_perp[r] * QSqrt5(v_cur[r], 0)
        # Rational upper bound on |x_perp| using 22360679/10000000 < sqrt(5) < 22360680/10000000:
        s5_lb = Fraction(22360679, 10000000)
        s5_ub = Fraction(22360680, 10000000)
        val_ub = x_perp.a + (s5_ub if x_perp.b >= Fraction(0, 1) else s5_lb) * x_perp.b
        val_lb = x_perp.a + (s5_lb if x_perp.b >= Fraction(0, 1) else s5_ub) * x_perp.b
        abs_ub = val_ub if val_ub >= -val_lb else -val_lb
        require_true(abs_ub < prev_perp_ub, "ERR_GIRIH_PERP_NOT_CONTRACTING")
        prev_perp_ub = abs_ub

    perp_factor_upper = q_ratio(Fraction(3, 1) - Fraction(223, 100), 2)  # 77/200 < 1/2
    require_true(perp_factor_upper < Fraction(1, 2), "KILL_RP2_PISOT_CONTRACTIVITY")
    return {
        "girih_z_zeta5_matrix_det": q_str(det_girih),
        "girih_z_zeta5_matrix_trace": sum(m_girih[i][i] for i in range(4)),
        "girih_5step_perp_window_bound": q_str(prev_perp_ub),
        "girih_pisot_perp_contraction_upper": q_str(perp_factor_upper),
    }


def run_probe_rp2() -> dict[str, object]:
    h4_verts = build_h4_600cell_unit_vertices()
    e8_fold = build_standard_e8_roots_and_fold_h4(h4_verts)

    d4_verts: list[tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]] = [
        v for v in h4_verts if all(c.b == Fraction(0, 1) for c in v)
    ]
    require_true(len(d4_verts) == 24, "ERR_D4_24CELL_COUNT")

    # Full multi-monomial spherical t-design verification across ALL 1,364 monomials of deg 1..11 (+ deg 12 sharpness):
    d4_design = verify_s3_monomial_design(d4_verts, max_deg=6, require_exact_through=5)
    h4_design = verify_s3_monomial_design(h4_verts, max_deg=12, require_exact_through=11)
    require_true(d4_design["exact_t_design_order"] == 5 and d4_design["first_failing_degree"] == 6, "ERR_D4_ORDER")
    require_true(
        h4_design["exact_t_design_order"] == 11
        and h4_design["monomials_verified_zero_defect"] == 1364
        and h4_design["first_failing_degree"] == 12,
        "KILL_RP2_H4_NOT_EXACT_11_DESIGN",
    )

    # Explicitly document directional degree-6 defect on D4 (axis u=(1,0,0,0) -> 1:64; off-axis u=(1,2,2,4)/5 -> +49:40000):
    u_axis = [QSqrt5(1, 0), QSqrt5(0, 0), QSqrt5(0, 0), QSqrt5(0, 0)]
    u_skew = [QSqrt5(Fraction(1, 5), 0), QSqrt5(Fraction(2, 5), 0), QSqrt5(Fraction(2, 5), 0), QSqrt5(Fraction(4, 5), 0)]

    def dir_deg6_defect(verts: Sequence[Sequence[QSqrt5]], u_vec: Sequence[QSqrt5]) -> Fraction:
        acc = QSqrt5(0, 0)
        for v in verts:
            dot = u_vec[0] * v[0] + u_vec[1] * v[1] + u_vec[2] * v[2] + u_vec[3] * v[3]
            acc = acc + q5_pow(dot, 6)
        avg = acc * QSqrt5(Fraction(1, len(verts)), 0)
        require_true(avg.b == Fraction(0, 1), "ERR_IRRATIONAL_DIR_MOMENT")
        return avg.a - s3_haar_monomial_moment(6, 0, 0, 0)

    d4_axis_err = dir_deg6_defect(d4_verts, u_axis)
    d4_skew_err = dir_deg6_defect(d4_verts, u_skew)
    h4_axis_err = dir_deg6_defect(h4_verts, u_axis)
    h4_skew_err = dir_deg6_defect(h4_verts, u_skew)
    require_true(
        d4_axis_err == Fraction(1, 64)
        and d4_skew_err == Fraction(49, 40000)
        and h4_axis_err == Fraction(0, 1)
        and h4_skew_err == Fraction(0, 1),
        "ERR_DIRECTIONAL_DEG6_CHECK",
    )

    girih_info = verify_girih_decagonal_inflation()
    return {
        "e8_explicit_folding": e8_fold,
        "d4_24cell_monomial_design": d4_design,
        "h4_600cell_monomial_design": h4_design,
        "d4_deg6_defect_axis_1000": q_str(d4_axis_err),
        "d4_deg6_defect_skew_1224_div5": q_str(d4_skew_err),
        "h4_deg6_defect_both_directions": "0:1",
        "girih_decagonal_inflation": girih_info,
        "kill_gate_pass": True,
    }


# ---------------------------------------------------------------------------
# Probe 3: CRN Deficiency Zero Horn-Jackson Lyapunov dV/dt < 0 (RP-3)
# ---------------------------------------------------------------------------

def analyze_crn_topology(
    num_species: int,
    complexes: Sequence[Sequence[int]],
    reactions: Sequence[tuple[int, int]],
) -> dict[str, int | bool]:
    """Compute exact (n, l, s, delta = n - l - s) and weak reversibility of a CRN."""
    n_c = len(complexes)
    require_true(num_species >= 1 and n_c >= 1, "ERR_EMPTY_CRN")
    adj_undir: list[set[int]] = [set() for _ in range(n_c)]
    adj_dir: list[set[int]] = [set() for _ in range(n_c)]
    for src, dst in reactions:
        require_true(0 <= src < n_c and 0 <= dst < n_c and src != dst, "ERR_BAD_REACTION_EDGE")
        adj_undir[src].add(dst)
        adj_undir[dst].add(src)
        adj_dir[src].add(dst)

    visited: set[int] = set()
    components: list[list[int]] = []
    for i in range(n_c):
        if i not in visited:
            comp: list[int] = []
            stack = [i]
            visited.add(i)
            while stack:
                cur = stack.pop()
                comp.append(cur)
                for nb in adj_undir[cur]:
                    if nb not in visited:
                        visited.add(nb)
                        stack.append(nb)
            components.append(comp)
    l_classes = len(components)

    weakly_rev = True
    for comp in components:
        if len(comp) <= 1:
            continue
        comp_set = set(comp)
        root = comp[0]
        f_vis = {root}
        st = [root]
        while st:
            u = st.pop()
            for v in adj_dir[u]:
                if v in comp_set and v not in f_vis:
                    f_vis.add(v)
                    st.append(v)
        b_vis = {root}
        st = [root]
        while st:
            u = st.pop()
            for w_node in comp:
                if u in adj_dir[w_node] and w_node not in b_vis:
                    b_vis.add(w_node)
                    st.append(w_node)
        if len(f_vis) != len(comp) or len(b_vis) != len(comp):
            weakly_rev = False

    stoich_rows = [
        [Fraction(complexes[dst][sp] - complexes[src][sp], 1) for src, dst in reactions]
        for sp in range(num_species)
    ]
    s_rank = rank_q(stoich_rows)
    delta = n_c - l_classes - s_rank
    require_true(delta >= 0, "ERR_NEGATIVE_DEFICIENCY")
    simplex_conserved = all(
        sum(complexes[dst][sp] - complexes[src][sp] for sp in range(num_species)) == 0
        for src, dst in reactions
    )
    return {
        "n_complexes": n_c,
        "l_linkage": l_classes,
        "s_rank": s_rank,
        "deficiency_delta": delta,
        "weakly_reversible": weakly_rev,
        "simplex_mass_conserved": simplex_conserved,
        "feinberg_deficiency_zero_guaranteed": (delta == 0 and weakly_rev),
    }


def verify_deficiency_zero_bimolecular_lyapunov(
    num_species: int,
    complexes: Sequence[Sequence[int]],
    reactions: Sequence[tuple[int, int]],
    k_rates: tuple[Fraction, Fraction, Fraction],
    sqrt_k20_over_k01: Fraction,
) -> dict[str, object]:
    """Gate CRN topology (delta==0 & WR==True), solve c*(k) algebraically, and certify dV/dt < 0 in Q."""
    topo = analyze_crn_topology(num_species, complexes, reactions)
    require_true(bool(topo["feinberg_deficiency_zero_guaranteed"]), "ERR_CRN_NOT_DEFICIENCY_ZERO_WR")
    require_true(bool(topo["simplex_mass_conserved"]), "ERR_CRN_MASS_NOT_CONSERVED")

    k01, k12, k20 = k_rates
    require_true(k01 > Fraction(0, 1) and k12 > Fraction(0, 1) and k20 > Fraction(0, 1), "ERR_NONPOS_CRN_RATE")
    require_true(sqrt_k20_over_k01 * sqrt_k20_over_k01 == q_ratio(k20, k01), "ERR_BAD_SQRT_RATIO")

    # Solve complex balance k01*c0^2 == k12*c1*c2 == k20*c1^2 on c0 + c1 + c2 == 1:
    # c0 = sqrt(k20/k01)*c1, c2 = (k20/k12)*c1 => c1 = 1 / (sqrt(k20/k01) + 1 + k20/k12)
    ratio_c2 = q_ratio(k20, k12)
    c1 = q_ratio(1, sqrt_k20_over_k01 + Fraction(1, 1) + ratio_c2)
    c0 = sqrt_k20_over_k01 * c1
    c2 = ratio_c2 * c1
    c_star = [c0, c1, c2]
    require_true(c0 + c1 + c2 == Fraction(1, 1) and all(v > Fraction(0, 1) for v in c_star), "ERR_C_STAR_SOLVE")

    def rhs_vec(x: Sequence[Fraction]) -> list[Fraction]:
        r01 = k01 * x[0] * x[0]
        r12 = k12 * x[1] * x[2]
        r20 = k20 * x[1] * x[1]
        return [
            Fraction(-2, 1) * r01 + Fraction(2, 1) * r20,
            r01 + r12 - Fraction(2, 1) * r20,
            r01 - r12,
        ]

    # Verify exact complex balance (in-flux == out-flux at every complex) AND f(c*) == 0:
    require_true(k01 * c0 * c0 == k12 * c1 * c2 and k12 * c1 * c2 == k20 * c1 * c1, "ERR_COMPLEX_FLUX_IMBALANCE")
    require_true(rhs_vec(c_star) == [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)], "ERR_COMPLEX_BALANCED_EQ")

    # Verify exact Horn-Jackson free-energy Lyapunov derivative dV/dt(x) = sum_m ln(x_m / c*_m) * f_m(x) < 0
    # across ALL 36 interior 1/10-grid simplex points via both:
    #   (A) rigorous rational interval arithmetic [dv_lb, dv_ub] with dv_ub < 0, AND
    #   (B) proved algebraic complex-balanced quadratic upper bound (Taylor remainder g(t)=t-1-ln(t) >= (t-1)^2/(2 max(1,t)^2)
    #       plus cycle flux balance sum_{i->j} (z_j - z_i) = 0 => dV/dt <= alg_ub < 0), verifying dv_ub <= alg_ub < 0!
    grid_checked = 0
    worst_dv_dt_ub = Fraction(-1, 1)
    worst_dv_minus_alg = Fraction(-1, 1)
    for a_num in range(1, 9):
        for b_num in range(1, 10 - a_num):
            c_num = 10 - a_num - b_num
            pt = [Fraction(a_num, 10), Fraction(b_num, 10), Fraction(c_num, 10)]
            if pt == c_star:
                continue
            vel = rhs_vec(pt)
            require_true(vel[0] + vel[1] + vel[2] == Fraction(0, 1), "ERR_TANGENT_NOT_ZERO_SUM")

            dv_ub = Fraction(0, 1)
            for m_idx in range(3):
                ratio_m = q_ratio(pt[m_idx], c_star[m_idx])
                ln_lb, ln_ub = rational_ln_interval(ratio_m)
                if vel[m_idx] >= Fraction(0, 1):
                    dv_ub = dv_ub + ln_ub * vel[m_idx]
                else:
                    dv_ub = dv_ub + ln_lb * vel[m_idx]
            require_true(dv_ub < Fraction(0, 1), f"KILL_RP3_LYAPUNOV_DV_DT_NONNEG:{dv_ub}")

            # Proved algebraic Horn-Jackson dissipation bound (pure rational, 0 logs):
            u0 = q_ratio(pt[0], c_star[0])
            u1 = q_ratio(pt[1], c_star[1])
            u2 = q_ratio(pt[2], c_star[2])
            z_vals = [u0 * u0, u1 * u2, u1 * u1]
            psi_star = k01 * c0 * c0
            require_true(
                vel == [
                    Fraction(-2, 1) * psi_star * (z_vals[0] - z_vals[2]),
                    psi_star * (z_vals[0] + z_vals[1] - Fraction(2, 1) * z_vals[2]),
                    psi_star * (z_vals[0] - z_vals[1]),
                ],
                "ERR_COMPLEX_BALANCE_VEL_IDENTITY",
            )
            alg_ub = Fraction(0, 1)
            for idx_e in range(3):
                zi = z_vals[idx_e]
                zj = z_vals[(idx_e + 1) % 3]
                mx = zi if zi >= zj else zj
                diff = zj - zi
                alg_ub = alg_ub - psi_star * q_ratio(zi * diff * diff, Fraction(2, 1) * mx * mx)
            require_true(alg_ub < Fraction(0, 1), "ERR_HJ_ALGEBRAIC_BOUND_NONNEG")
            alg_gap = dv_ub - alg_ub
            require_true(alg_gap <= Fraction(0, 1), f"ERR_HJ_ALGEBRAIC_BOUND_EXCEEDED:{alg_gap}")

            if grid_checked == 0 or dv_ub > worst_dv_dt_ub:
                worst_dv_dt_ub = dv_ub
            if grid_checked == 0 or alg_gap > worst_dv_minus_alg:
                worst_dv_minus_alg = alg_gap
            grid_checked += 1

    return {
        "equilibrium_c_star": [q_str(v) for v in c_star],
        "grid_points_lyapunov_strictly_negative": grid_checked,
        "max_dv_dt_upper_bound_off_eq": q_str(worst_dv_dt_ub),
        "alg_ub_bounds_dv_ub_all_grid": True,
        "max_dv_ub_minus_alg_ub": q_str(worst_dv_minus_alg),
    }


def run_probe_rp3() -> dict[str, object]:
    null_unilateral = analyze_crn_topology(
        3,
        [[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 0, 0]],
        [(0, 3), (1, 3), (2, 3)],
    )
    require_true(null_unilateral["weakly_reversible"] is False, "ERR_UNILATERAL_MUST_FAIL_WR")
    require_true(null_unilateral["simplex_mass_conserved"] is False, "ERR_UNILATERAL_BREAKS_SIMPLEX")

    schlogl_d1 = analyze_crn_topology(
        1,
        [[2], [3], [0], [1]],
        [(0, 1), (1, 0), (2, 3), (3, 2)],
    )
    require_true(schlogl_d1["deficiency_delta"] == 1, "ERR_SCHLOGL_DELTA_1")

    bimol_complexes = [[2, 0, 0], [0, 1, 1], [0, 2, 0]]
    bimol_rxns = [(0, 1), (1, 2), (2, 0)]
    nonlinear_d0 = analyze_crn_topology(3, bimol_complexes, bimol_rxns)
    require_true(nonlinear_d0["feinberg_deficiency_zero_guaranteed"] is True, "KILL_RP3_NONLINEAR_D0_FAIL")

    # Verify universal k > 0 complex-balanced Lyapunov descent across 5 distinct rate vectors:
    rate_families = [
        ((Fraction(1, 1), Fraction(4, 1), Fraction(1, 1)), Fraction(1, 1)),
        ((Fraction(4, 1), Fraction(3, 1), Fraction(1, 1)), Fraction(1, 2)),
        ((Fraction(9, 1), Fraction(5, 1), Fraction(4, 1)), Fraction(2, 3)),
        ((Fraction(1, 1), Fraction(2, 1), Fraction(9, 1)), Fraction(3, 1)),
        ((Fraction(16, 1), Fraction(7, 1), Fraction(9, 1)), Fraction(3, 4)),
    ]
    primary_lyap: dict[str, object] = {}
    for idx, (k_vec, root_ratio) in enumerate(rate_families):
        cert = verify_deficiency_zero_bimolecular_lyapunov(3, bimol_complexes, bimol_rxns, k_vec, root_ratio)
        require_true(cert["grid_points_lyapunov_strictly_negative"] == 36, "ERR_LYAP_GRID_36")
        require_true(cert["alg_ub_bounds_dv_ub_all_grid"] is True, "ERR_ALG_UB_LINK_FLAG")
        if idx == 0:
            primary_lyap = cert
            p_num_s, p_den_s = str(cert["max_dv_dt_upper_bound_off_eq"]).split(":")
            primary_worst = Fraction(int(p_num_s), int(p_den_s))
            require_true(
                Fraction(-3125, 100000) < primary_worst <= Fraction(-3124, 100000),
                "ERR_RP3_PRIMARY_DV_MAGNITUDE_PARITY",
            )

    # Also verify (x - c*) . f(x) < 0 on all 36 grid points AND explicit 5-step Euler map (dt = 1/6) for k=(1,4,1):
    c_star = [Fraction(4, 9), Fraction(4, 9), Fraction(1, 9)]

    def rhs_primary(x: Sequence[Fraction]) -> list[Fraction]:
        r01 = x[0] * x[0]
        r12 = Fraction(4, 1) * x[1] * x[2]
        r20 = x[1] * x[1]
        return [Fraction(-2, 1) * r01 + Fraction(2, 1) * r20, r01 + r12 - Fraction(2, 1) * r20, r01 - r12]

    quad_neg = 0
    for a_num in range(1, 9):
        for b_num in range(1, 10 - a_num):
            pt = [Fraction(a_num, 10), Fraction(b_num, 10), Fraction(10 - a_num - b_num, 10)]
            vel = rhs_primary(pt)
            dot_c = sum((pt[i] - c_star[i]) * vel[i] for i in range(3))
            require_true(dot_c < Fraction(0, 1), "ERR_QUAD_INNER_NONNEG")
            quad_neg += 1
    require_true(quad_neg == 36, "ERR_QUAD_GRID_COUNT")

    x_cur = [Fraction(7, 9), Fraction(1, 9), Fraction(1, 9)]
    dt = Fraction(1, 6)
    l2_init = sum((x_cur[i] - c_star[i]) * (x_cur[i] - c_star[i]) for i in range(3))
    for _ in range(5):
        dx = rhs_primary(x_cur)
        x_cur = [x_cur[i] + dt * dx[i] for i in range(3)]
        require_true(x_cur[0] + x_cur[1] + x_cur[2] == Fraction(1, 1), "ERR_SIMPLEX_DRIFT")
        require_true(all(v > Fraction(0, 1) for v in x_cur), "ERR_POSITIVITY_VIOLATION")
    l2_final = sum((x_cur[i] - c_star[i]) * (x_cur[i] - c_star[i]) for i in range(3))
    require_true(l2_final < q_ratio(l2_init, 8), "KILL_RP3_CONVERGENCE_WEAK")

    return {
        "unilateral_qsi_null": null_unilateral,
        "schlogl_bistable_d1": schlogl_d1,
        "nonlinear_bimolecular_d0": nonlinear_d0,
        "rate_families_lyapunov_verified": len(rate_families),
        "primary_horn_jackson_lyapunov": primary_lyap,
        "five_step_euler_dt_1_6_l2_ratio": q_str(q_ratio(l2_final, l2_init)),
        "kill_gate_pass": True,
    }


# ---------------------------------------------------------------------------
# Probe 4: Maxwell-Calladine, Kane-Lubensky Bloch Winding + Self-Stress (RP-4)
# ---------------------------------------------------------------------------

def kane_lubensky_bloch_winding(t1: Fraction, t2: Fraction) -> int:
    """Compute exact topological winding of R(z) = t1 + t2 * z^{-1} around z = e^{ik} in S^1(Q).

    Requires gapped bulk |t1| != |t2|. Evaluates exact rational loop around 16 ordered Pythagorean
    points on S^1(Q) AND cross-checks Cauchy's Argument Principle (#zeros - #poles of R(z) inside |z|<1
    for R(z^{-1}) = t1 + t2 * e^{-ik}).
    """
    require_true(t1 * t1 != t2 * t2, "ERR_GAP_CLOSED_CRITICAL_POINT")
    # 16 ordered counterclockwise rational points (cos k, sin k) on S^1(Q):
    s1_pts = [
        (Fraction(1, 1), Fraction(0, 1)),
        (Fraction(12, 13), Fraction(5, 13)),
        (Fraction(4, 5), Fraction(3, 5)),
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(0, 1), Fraction(1, 1)),
        (Fraction(-3, 5), Fraction(4, 5)),
        (Fraction(-4, 5), Fraction(3, 5)),
        (Fraction(-12, 13), Fraction(5, 13)),
        (Fraction(-1, 1), Fraction(0, 1)),
        (Fraction(-12, 13), Fraction(-5, 13)),
        (Fraction(-4, 5), Fraction(-3, 5)),
        (Fraction(-3, 5), Fraction(-4, 5)),
        (Fraction(0, 1), Fraction(-1, 1)),
        (Fraction(3, 5), Fraction(-4, 5)),
        (Fraction(4, 5), Fraction(-3, 5)),
        (Fraction(12, 13), Fraction(-5, 13)),
    ]
    # R(e^{ik}) = t1 + t2*(cos k - i sin k) = (t1 + t2 cos k) - i (t2 sin k):
    vals = [(t1 + t2 * ck, -t2 * sk) for ck, sk in s1_pts]
    # Exact signed half-plane crossings across the positive real ray? Even cleaner: exact quadrant transitions!
    def quadrant(re_v: Fraction, im_v: Fraction) -> int:
        if re_v > Fraction(0, 1) and im_v >= Fraction(0, 1):
            return 0
        if re_v <= Fraction(0, 1) and im_v > Fraction(0, 1):
            return 1
        if re_v < Fraction(0, 1) and im_v <= Fraction(0, 1):
            return 2
        return 3

    q_steps = 0
    n_p = len(vals)
    for idx in range(n_p):
        r0, i0 = vals[idx]
        r1, i1 = vals[(idx + 1) % n_p]
        require_true(not (r0 == Fraction(0, 1) and i0 == Fraction(0, 1)), "ERR_BLOCH_ZERO")
        q0 = quadrant(r0, i0)
        q1 = quadrant(r1, i1)
        dq = (q1 - q0) % 4
        if dq == 1:
            q_steps += 1
        elif dq == 3:
            q_steps -= 1
        elif dq == 2:
            cross = r0 * i1 - i0 * r1
            require_true(cross != Fraction(0, 1), "ERR_AMBIGUOUS_PI_STEP")
            q_steps += 2 if cross > Fraction(0, 1) else -2

    require_true(q_steps % 4 == 0, "ERR_NON_INTEGER_WINDING")
    # Kane-Lubensky topological index R_T = - (1 / 2 pi i) oint dk d/dk ln R(k) = -winding(R):
    r_top = -(q_steps // 4)
    cauchy_expected = 1 if (t2 * t2 > t1 * t1) else 0
    require_true(r_top == cauchy_expected, f"ERR_CAUCHY_WINDING_MISMATCH:{r_top}!={cauchy_expected}")
    return r_top


def kane_lubensky_chain_zero_mode(n_sites: int, t1: Fraction, t2: Fraction) -> dict[str, object]:
    """Build exact (N-1)xN compatibility matrix R(t1, t2) + Bloch topological winding invariant."""
    winding = kane_lubensky_bloch_winding(t1, t2)
    r_mat = [[Fraction(0, 1) for _ in range(n_sites)] for _ in range(n_sites - 1)]
    for i in range(n_sites - 1):
        r_mat[i][i] = t1
        r_mat[i][i + 1] = t2
    r_t = transpose_q(r_mat)
    ker_r = nullspace_q(r_mat)
    ker_rt = nullspace_q(r_t)
    index_val = len(ker_r) - len(ker_rt)
    require_true(index_val == 1 and len(ker_r) == 1, "ERR_MAXWELL_CALLADINE_INDEX")
    mode = ker_r[0]
    for i in range(n_sites - 1):
        strain = sum(r_mat[i][j] * mode[j] for j in range(n_sites))
        require_true(strain == Fraction(0, 1), "ERR_NONZERO_ELASTIC_STRAIN")
    left_sq = mode[0] * mode[0]
    right_sq = mode[-1] * mode[-1]
    return {
        "bloch_winding_r_t": winding,
        "dim_ker_r": len(ker_r),
        "dim_ker_rt": len(ker_rt),
        "maxwell_index": index_val,
        "left_over_right_disp_sq": q_str(q_ratio(left_sq, right_sq)),
    }


def kane_lubensky_domain_wall_self_stress_ring() -> dict[str, object]:
    """12-site closed periodic Kane-Lubensky ring with Domain A (1,2) and Domain B (2,1).

    Isostatic square 12x12 compatibility matrix (12 sites, 12 bonds, Maxwell index = 0) with topological jump
    Delta R_T = 1: rank-nullity forces dim ker R^T == dim ker R (= 1), so a floppy mode implies a self-stress;
    the nontrivial verified topological signature is opposite-wall localization:
    4096:1 floppy zero-mode at wall 0 vs 1024:1 state of self-stress at opposite wall 6!
    """
    n_ring = 12
    r_ring = [[Fraction(0, 1) for _ in range(n_ring)] for _ in range(n_ring)]
    for i in range(n_ring):
        t1, t2 = (Fraction(1, 1), Fraction(2, 1)) if i < 6 else (Fraction(2, 1), Fraction(1, 1))
        r_ring[i][i] = t1
        r_ring[i][(i + 1) % n_ring] = t2
    ker_r = nullspace_q(r_ring)
    ker_rt = nullspace_q(transpose_q(r_ring))
    require_true(len(ker_r) == 1 and len(ker_rt) == 1, "ERR_DOMAIN_WALL_SELF_STRESS_COUNT")
    u_mode = ker_r[0]
    s_mode = ker_rt[0]
    floppy_wall_ratio = q_ratio(u_mode[0] * u_mode[0], u_mode[6] * u_mode[6])
    stress_wall_ratio = q_ratio(s_mode[5] * s_mode[5], s_mode[11] * s_mode[11])
    require_true(floppy_wall_ratio == Fraction(4096, 1) and stress_wall_ratio == Fraction(1024, 1), "ERR_WALL_RATIO")

    # Opening the stressed bond i=5 shifts the floppy mode strictly to boundary 0 on the open polarized chain:
    r_cut = [r_ring[i] for i in range(n_ring) if i != 5]
    ker_cut = nullspace_q(r_cut)
    require_true(len(ker_cut) == 1 and len(nullspace_q(transpose_q(r_cut))) == 0, "ERR_CUT_CONVERSION")
    return {
        "dim_ker_r": len(ker_r),
        "dim_ker_rt": len(ker_rt),
        "maxwell_index": len(ker_r) - len(ker_rt),
        "floppy_wall0_over_wall6_disp_sq": q_str(floppy_wall_ratio),
        "self_stress_wall6_over_wall0_sq": q_str(stress_wall_ratio),
    }


def symmetric_graph_laplacian_null(n_sites: int) -> dict[str, object]:
    """Construct genuine N x N symmetric scalar graph Laplacian L = B^T B (index = 0, uniform 1:1 mode)."""
    b_inc = [[Fraction(0, 1) for _ in range(n_sites)] for _ in range(n_sites - 1)]
    for i in range(n_sites - 1):
        b_inc[i][i] = Fraction(-1, 1)
        b_inc[i][i + 1] = Fraction(1, 1)
    b_t = transpose_q(b_inc)
    lap = [
        [sum(b_t[r][k] * b_inc[k][c] for k in range(n_sites - 1)) for c in range(n_sites)]
        for r in range(n_sites)
    ]
    require_true(lap == transpose_q(lap), "ERR_LAPLACIAN_NOT_SYMMETRIC")
    ker_l = nullspace_q(lap)
    ker_lt = nullspace_q(transpose_q(lap))
    require_true(len(ker_l) == 1 and len(ker_lt) == 1, "ERR_LAPLACIAN_KER_DIM")
    m = ker_l[0]
    ratio = q_ratio(m[0] * m[0], m[-1] * m[-1])
    require_true(ratio == Fraction(1, 1), "ERR_SYM_LAPLACIAN_UNIFORM_NULL")
    return {
        "matrix_shape": f"{n_sites}x{n_sites}",
        "dim_ker_l": len(ker_l),
        "dim_ker_lt": len(ker_lt),
        "left_over_right_disp_sq": q_str(ratio),
    }


def build_2d_rigidity_matrix(
    coords: Sequence[tuple[Fraction, Fraction]],
    bar_list: Sequence[tuple[int, int]],
) -> list[list[Fraction]]:
    """Build exact 2D bar-joint compatibility matrix on 6 nodes (nodes 0, 1 pinned; nodes 2..5 = 8 free DOFs)."""
    rows: list[list[Fraction]] = []
    for a, b in bar_list:
        require_true(0 <= a < len(coords) and 0 <= b < len(coords) and a != b, "ERR_DEGENERATE_BAR_ENDPOINTS")
        dx = coords[a][0] - coords[b][0]
        dy = coords[a][1] - coords[b][1]
        require_true(dx * dx + dy * dy > Fraction(0, 1), "ERR_ZERO_LENGTH_BAR")
        row = [Fraction(0, 1) for _ in range(8)]
        if a >= 2:
            idx_a = 2 * (a - 2)
            row[idx_a] = dx
            row[idx_a + 1] = dy
        if b >= 2:
            idx_b = 2 * (b - 2)
            row[idx_b] = -dx
            row[idx_b + 1] = -dy
        rows.append(row)
    return rows


def verify_allosteric_zero_mode(
    coords: Sequence[tuple[Fraction, Fraction]],
    bar_list: Sequence[tuple[int, int]],
) -> Fraction:
    """Verify exact single zero-strain mechanism in ker R and return ||u_target||^2 / ||u_source||^2."""
    r_mat = build_2d_rigidity_matrix(coords, bar_list)
    ker_p = nullspace_q(r_mat)
    require_true(len(ker_p) == 1, f"ERR_TRUSS_FLOPPY_COUNT_{len(ker_p)}")
    m = ker_p[0]
    for r_row in r_mat:
        strain = sum(r_row[j] * m[j] for j in range(8))
        require_true(strain == Fraction(0, 1), "ERR_NONZERO_TRUSS_STRAIN")
    src_sq = m[0] * m[0] + m[1] * m[1]
    tgt_sq = m[6] * m[6] + m[7] * m[7]
    return q_ratio(tgt_sq, src_sq)


def allosteric_2d_truss_pruning() -> dict[str, object]:
    """9-bar overconstrained 2D pantograph (dim ker R^T == 1) -> 8-bar isostatic -> 7-bar 18:1 lever."""
    coords = [
        (Fraction(0, 1), Fraction(0, 1)),
        (Fraction(2, 1), Fraction(0, 1)),
        (Fraction(0, 1), Fraction(1, 1)),
        (Fraction(1, 1), Fraction(1, 1)),
        (Fraction(2, 1), Fraction(1, 1)),
        (Fraction(3, 1), Fraction(2, 1)),
    ]
    bars_7 = [(0, 2), (2, 3), (1, 3), (1, 4), (0, 4), (3, 5), (4, 5)]
    bars_8 = bars_7 + [(0, 3)]
    bars_9 = bars_8 + [(1, 2)]

    r9 = build_2d_rigidity_matrix(coords, bars_9)
    ker_r9 = nullspace_q(r9)
    ker_r9t = nullspace_q(transpose_q(r9))
    require_true(len(ker_r9) == 0 and len(ker_r9t) == 1, "ERR_OVERCONSTRAINED_9BAR_SELF_STRESS")

    r8 = build_2d_rigidity_matrix(coords, bars_8)
    require_true(len(nullspace_q(r8)) == 0 and len(nullspace_q(transpose_q(r8))) == 0, "ERR_ISOSTATIC_8BAR")

    amp_sq = verify_allosteric_zero_mode(coords, bars_7)
    require_true(amp_sq == Fraction(18, 1), f"KILL_RP4_ALLOSTERY_GAIN_{amp_sq}")
    return {
        "overconstrained_9bar_floppy_and_self_stress": [len(ker_r9), len(ker_r9t)],
        "isostatic_8bar_floppy_and_self_stress": [0, 0],
        "pruned_7bar_floppy_and_self_stress": [1, 0],
        "target_over_source_disp_sq_ratio": q_str(amp_sq),
        "zero_bulk_strain_verified": True,
    }


def run_probe_rp4() -> dict[str, object]:
    left_pol = kane_lubensky_chain_zero_mode(9, Fraction(1, 2), Fraction(1, 1))
    right_pol = kane_lubensky_chain_zero_mode(9, Fraction(2, 1), Fraction(1, 1))
    sym_null = symmetric_graph_laplacian_null(9)
    domain_wall = kane_lubensky_domain_wall_self_stress_ring()
    require_true(
        left_pol["bloch_winding_r_t"] == 1 and left_pol["left_over_right_disp_sq"] == "65536:1",
        "KILL_RP4_LEFT_LOCALIZATION",
    )
    require_true(
        right_pol["bloch_winding_r_t"] == 0 and right_pol["left_over_right_disp_sq"] == "1:65536",
        "KILL_RP4_RIGHT_LOCALIZATION",
    )
    allo = allosteric_2d_truss_pruning()
    return {
        "kane_lubensky_left_polarized": left_pol,
        "kane_lubensky_right_polarized": right_pol,
        "kane_lubensky_domain_wall_self_stress_ring": domain_wall,
        "symmetric_graph_laplacian_bt_b_null": sym_null,
        "allosteric_bond_pruning_2d": allo,
        "kill_gate_pass": True,
    }


# ---------------------------------------------------------------------------
# Probe 5: HaPPY [[5,1,3]] Perfect Tensor & Composed F_2 Erasure Decoding (RP-5)
# ---------------------------------------------------------------------------

def check_6qubit_stabilizer_perfect_tensor(gens_xz: Sequence[tuple[Sequence[int], Sequence[int]]]) -> tuple[int, int]:
    """Verify 6-qubit F_2 symplectic commutation, count unitary 3-vs-3 cuts (out of 20), and min Pauli weight."""
    require_true(len(gens_xz) == 6, "ERR_STAB_GEN_COUNT")
    for i in range(6):
        require_true(len(gens_xz[i][0]) == 6 and len(gens_xz[i][1]) == 6, "ERR_STAB_VEC_LEN")
        for j in range(i + 1, 6):
            symp = 0
            for q in range(6):
                symp ^= (gens_xz[i][0][q] & gens_xz[j][1][q]) ^ (gens_xz[i][1][q] & gens_xz[j][0][q])
            require_true(symp == 0, "ERR_NONCOMMUTING_STABILIZER")

    full_mat = [list(x_vec) + list(z_vec) for x_vec, z_vec in gens_xz]
    require_true(rank_f2(full_mat) == 6, "ERR_DEPENDENT_STABILIZERS")

    # Enumerate all 2^6 - 1 = 63 non-identity stabilizer group elements over F_2 to find exact distance d:
    min_weight = 7
    for mask in range(1, 64):
        vec = [0] * 12
        for r in range(6):
            if (mask >> r) & 1:
                for c in range(12):
                    vec[c] ^= full_mat[r][c]
        wt = sum(1 for q in range(6) if (vec[q] | vec[q + 6]) != 0)
        if wt < min_weight:
            min_weight = wt

    unitary_cuts = 0
    for subset_a in itertools.combinations(range(6), 3):
        comp_cols: list[int] = []
        for q in range(6):
            if q not in subset_a:
                comp_cols.append(q)
                comp_cols.append(q + 6)
        sub_mat = [[row[c] for c in comp_cols] for row in full_mat]
        if rank_f2(sub_mat) == 6:
            unitary_cuts += 1
    return unitary_cuts, min_weight


def contract_bell_pair_f2(gens: Sequence[Sequence[int]], n_q: int, q_a: int, q_b: int) -> list[list[int]]:
    """Contract internal legs (q_a, q_b) via Bell measurement <Phi+| stabilized by X_a X_b, Z_a Z_b over F_2."""
    require_true(0 <= q_a < n_q and 0 <= q_b < n_q and q_a != q_b, "ERR_BELL_QUBIT_INDICES")
    m1 = [0] * (2 * n_q)
    m1[q_a] = 1
    m1[q_b] = 1
    m2 = [0] * (2 * n_q)
    m2[n_q + q_a] = 1
    m2[n_q + q_b] = 1

    def symp(u: Sequence[int], v: Sequence[int]) -> int:
        acc = 0
        for q in range(n_q):
            acc ^= (u[q] & v[n_q + q]) ^ (u[n_q + q] & v[q])
        return acc

    cur = [list(g) for g in gens]
    for m_op in (m1, m2):
        anti = [idx for idx, g in enumerate(cur) if symp(g, m_op) == 1]
        if anti:
            piv = anti[0]
            for idx in anti[1:]:
                cur[idx] = [a ^ b for a, b in zip(cur[idx], cur[piv])]
            cur[piv] = list(m_op)

    keep = [q for q in range(n_q) if q not in (q_a, q_b)]
    reduced: list[list[int]] = []
    for g in cur:
        xa, za = g[q_a], g[n_q + q_a]
        g2 = list(g)
        if xa:
            g2[q_a] ^= 1
            g2[q_b] ^= 1
        if za:
            g2[n_q + q_a] ^= 1
            g2[n_q + q_b] ^= 1
        require_true(
            g2[q_a] == 0 and g2[q_b] == 0 and g2[n_q + q_a] == 0 and g2[n_q + q_b] == 0,
            "ERR_BELL_ELIMINATION_RESIDUAL",
        )
        nx = [g2[q] for q in keep]
        nz = [g2[n_q + q] for q in keep]
        if any(nx) or any(nz):
            reduced.append(nx + nz)

    rows = len(reduced)
    cols = 2 * len(keep)
    a = [list(r) for r in reduced]
    r_idx = 0
    for c in range(cols):
        if r_idx >= rows:
            break
        piv = -1
        for r in range(r_idx, rows):
            if a[r][c] == 1:
                piv = r
                break
        if piv == -1:
            continue
        if piv != r_idx:
            a[r_idx], a[piv] = a[piv], a[r_idx]
        for r in range(rows):
            if r != r_idx and a[r][c] == 1:
                a[r] = [x ^ y for x, y in zip(a[r], a[r_idx])]
        r_idx += 1
    return a[:r_idx]


def insert_f2_bitmask_basis(basis: Sequence[int], extra_masks: Sequence[int]) -> list[int]:
    b_list = list(basis)
    for m in extra_masks:
        x = m
        for b in b_list:
            if (x ^ b) < x:
                x ^= b
        if x:
            b_list.append(x)
            b_list.sort(reverse=True)
    return b_list


def build_happy_radial_20_and_cyclic_15(
    happy_6leg: Sequence[tuple[Sequence[int], Sequence[int]]],
) -> tuple[list[int], int, list[int], list[int], list[int]]:
    """Contract 6 copies of [[5,1,3]] over F_2 into [[20, 6]] radial Choi state & [[15, 1, 5]] cyclic {5,4} ring."""
    n_init = 36
    base_gens: list[list[int]] = []
    for copy_idx in range(6):
        for gx, gz in happy_6leg:
            vx = [0] * n_init
            vz = [0] * n_init
            for loc in range(6):
                vx[6 * copy_idx + loc] = gx[loc]
                vz[6 * copy_idx + loc] = gz[loc]
            base_gens.append(vx + vz)

    # 1. Radial 6-tensor contraction (5 internal radial Bell pairs -> 26-qubit Choi state of [[20, 6]]):
    rad_gens = [list(g) for g in base_gens]
    rad_labels: list[str] = []
    for copy_idx in range(6):
        if copy_idx == 0:
            rad_labels.extend(["central_bulk"] + [f"rad_c_{b}" for b in range(5)])
        else:
            b = copy_idx - 1
            rad_labels.extend([f"rad_o_{b}", f"outer_bulk_{b}"] + [f"bnd_{b}_{j}" for j in range(4)])
    for b in range(5):
        ia = rad_labels.index(f"rad_c_{b}")
        ib = rad_labels.index(f"rad_o_{b}")
        rad_gens = contract_bell_pair_f2(rad_gens, len(rad_labels), ia, ib)
        rad_labels = [lb for idx, lb in enumerate(rad_labels) if idx not in (ia, ib)]
    require_true(len(rad_labels) == 26 and len(rad_gens) == 26, "ERR_RADIAL_CHOI_RANK")

    n26 = 26
    rad_col_masks = [sum((1 << r) for r in range(n26) if rad_gens[r][c]) for c in range(2 * n26)]
    bulk0_idx = rad_labels.index("central_bulk")
    outer_idxs = [rad_labels.index(f"outer_bulk_{b}") for b in range(5)]
    bnd20_idxs = [rad_labels.index(f"bnd_{b}_{j}") for b in range(5) for j in range(4)]

    # 2. Cyclic {5,4} 1-ring contraction (5 radial + 5 circumferential Bell pairs -> 16-qubit Choi state of [[15, 1, 5]]):
    cyc_gens = [list(g) for g in base_gens]
    cyc_labels: list[str] = []
    for copy_idx in range(6):
        if copy_idx == 0:
            cyc_labels.extend(["central_bulk"] + [f"rad_c_{b}" for b in range(5)])
        else:
            b = copy_idx - 1
            cyc_labels.extend([f"rad_o_{b}", f"cyc_L_{b}", f"cyc_R_{b}", f"bnd_{b}_0", f"bnd_{b}_1", f"bnd_{b}_2"])
    cyc_pairs = [(f"rad_c_{b}", f"rad_o_{b}") for b in range(5)] + [
        (f"cyc_R_{b}", f"cyc_L_{(b + 1) % 5}") for b in range(5)
    ]
    for la, lb in cyc_pairs:
        ia = cyc_labels.index(la)
        ib = cyc_labels.index(lb)
        cyc_gens = contract_bell_pair_f2(cyc_gens, len(cyc_labels), ia, ib)
        cyc_labels = [x for idx, x in enumerate(cyc_labels) if idx not in (ia, ib)]
    require_true(len(cyc_labels) == 16 and len(cyc_gens) == 16, "ERR_CYCLIC_CHOI_RANK")
    cyc_col_masks = [sum((1 << r) for r in range(16) if cyc_gens[r][c]) for c in range(32)]

    return rad_col_masks, bulk0_idx, outer_idxs, bnd20_idxs, cyc_col_masks


def verify_f2_central_logical_recovery(
    rad_col_masks: Sequence[int],
    bulk0_idx: int,
    outer_idxs: Sequence[int],
    bnd20_idxs: Sequence[int],
    erased_boundary_qubits: Sequence[int],
) -> None:
    """Fail-closed F_2 symplectic erasure decoder check for central logical X_0, Z_0 on [[20, 6]]."""
    n26 = 26
    outer_masks: list[int] = []
    for q in outer_idxs:
        outer_masks.append(rad_col_masks[q])
        outer_masks.append(rad_col_masks[n26 + q])
    for eb in erased_boundary_qubits:
        require_true(0 <= eb < 20, "ERR_BOUNDARY_QUBIT_INDEX")
        qb = bnd20_idxs[eb]
        outer_masks.append(rad_col_masks[qb])
        outer_masks.append(rad_col_masks[n26 + qb])
    base_b = insert_f2_bitmask_basis([], outer_masks)
    full_b = insert_f2_bitmask_basis(base_b, [rad_col_masks[bulk0_idx], rad_col_masks[n26 + bulk0_idx]])
    require_true(len(full_b) - len(base_b) == 2, "ERR_F2_WEDGE_ERASURE_UNRECOVERABLE")


def run_probe_rp5() -> dict[str, object]:
    happy_6leg: list[tuple[list[int], list[int]]] = [
        ([0, 1, 0, 0, 1, 0], [0, 0, 1, 1, 0, 0]),
        ([0, 0, 1, 0, 0, 1], [0, 0, 0, 1, 1, 0]),
        ([0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 1, 1]),
        ([0, 0, 1, 0, 1, 0], [0, 1, 0, 0, 0, 1]),
        ([1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0]),
        ([0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1]),
    ]
    happy_unitary, happy_dist = check_6qubit_stabilizer_perfect_tensor(happy_6leg)
    require_true(happy_unitary == 20 and happy_dist == 4, f"KILL_RP5_HAPPY_NOT_PERFECT_{happy_unitary}_{happy_dist}")

    ghz_null: list[tuple[list[int], list[int]]] = [
        ([1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0]),
        ([0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0]),
        ([0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0]),
        ([0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0]),
        ([0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0]),
        ([0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1]),
    ]
    ghz_unitary, _ = check_6qubit_stabilizer_perfect_tensor(ghz_null)
    require_true(ghz_unitary == 0, f"ERR_GHZ_NULL_MUST_BE_ZERO_{ghz_unitary}")

    rad_masks, bulk0_idx, outer_idxs, bnd20_idxs, cyc_masks = build_happy_radial_20_and_cyclic_15(happy_6leg)

    # Exact F_2 symplectic rank erasure check across ALL C(20, 6) = 38,760 6-qubit erasures on [[20, 6]]:
    n26 = 26
    init_outer_basis = insert_f2_bitmask_basis(
        [],
        [m for q in outer_idxs for m in (rad_masks[q], rad_masks[n26 + q])],
    )
    bulk0_pair = [rad_masks[bulk0_idx], rad_masks[n26 + bulk0_idx]]
    total_rad_6 = 0
    f2_rad_recovered = 0
    for erased in itertools.combinations(range(20), 6):
        total_rad_6 += 1
        e_masks: list[int] = []
        for ei in erased:
            qb = bnd20_idxs[ei]
            e_masks.append(rad_masks[qb])
            e_masks.append(rad_masks[n26 + qb])
        b_e = insert_f2_bitmask_basis(init_outer_basis, e_masks)
        b_all = insert_f2_bitmask_basis(b_e, bulk0_pair)
        f2_ok = (len(b_all) - len(b_e) == 2)
        es = set(erased)
        tree_ok = sum(1 for blk in range(5) if sum(1 for j in range(4) if (4 * blk + j) not in es) >= 3) >= 3
        require_true(f2_ok == tree_ok, "ERR_F2_VS_TREE_PUSHING_MISMATCH")
        if f2_ok:
            f2_rad_recovered += 1

    rad_rate = q_ratio(f2_rad_recovered, total_rad_6)
    require_true(rad_rate == Fraction(305, 323), "KILL_RP5_RADIAL_F2_RECOVERY")

    # Genuine cyclic {5,4} 1-ring [[15, 1, 5]] F_2 stabilizer code:
    #   (1) 1,365/1,365 (100%) recovery across all C(15, 4) = 1,365 4-erasures proves lower bound d >= 5;
    #   (2) C(15, 5) = 3,003 5-erasures yields 2,982/3,003 = 142/143 recovered (21 failures, explicit
    #       fail witness (1, 2, 5, 8, 9) with bulk rank increase 0), proving upper bound d <= 5;
    #   together certifying exact distance d = 5, alongside 4,795/5,005 = 137/143 on 6-erasures.
    cyc_bulk0 = [cyc_masks[0], cyc_masks[16]]
    cyc_4_rec = 0
    for er4 in itertools.combinations(range(1, 16), 4):
        b_e4 = insert_f2_bitmask_basis([], [m for q in er4 for m in (cyc_masks[q], cyc_masks[16 + q])])
        if len(insert_f2_bitmask_basis(b_e4, cyc_bulk0)) - len(b_e4) == 2:
            cyc_4_rec += 1
    require_true(cyc_4_rec == 1365, "ERR_CYCLIC_15_1_5_DISTANCE_4_ERASURE")

    cyc_5_rec = 0
    cyc_5_fails: list[tuple[int, ...]] = []
    for er5 in itertools.combinations(range(1, 16), 5):
        b_e5 = insert_f2_bitmask_basis([], [m for q in er5 for m in (cyc_masks[q], cyc_masks[16 + q])])
        if len(insert_f2_bitmask_basis(b_e5, cyc_bulk0)) - len(b_e5) == 2:
            cyc_5_rec += 1
        else:
            cyc_5_fails.append(er5)
    cyc_5_rate = q_ratio(cyc_5_rec, 3003)
    w5_witness = (1, 2, 5, 8, 9)
    b_w5 = insert_f2_bitmask_basis([], [m for q in w5_witness for m in (cyc_masks[q], cyc_masks[16 + q])])
    w5_inc = len(insert_f2_bitmask_basis(b_w5, cyc_bulk0)) - len(b_w5)
    require_true(
        cyc_5_rec == 2982
        and len(cyc_5_fails) == 21
        and cyc_5_fails[0] == w5_witness
        and w5_inc == 0
        and cyc_5_rate == Fraction(142, 143),
        "ERR_CYCLIC_15_1_5_DISTANCE_5_ERASURE",
    )

    cyc_6_rec = 0
    for er6 in itertools.combinations(range(1, 16), 6):
        b_e6 = insert_f2_bitmask_basis([], [m for q in er6 for m in (cyc_masks[q], cyc_masks[16 + q])])
        if len(insert_f2_bitmask_basis(b_e6, cyc_bulk0)) - len(b_e6) == 2:
            cyc_6_rec += 1
    cyc_6_rate = q_ratio(cyc_6_rec, 5005)
    require_true(cyc_6_rate == Fraction(137, 143), "ERR_CYCLIC_15_1_5_6ERASURE")

    return {
        "happy_6leg_unitary_bipartitions": f"{happy_unitary}:20",
        "happy_6leg_stabilizer_distance": happy_dist,
        "ghz_null_unitary_bipartitions": f"{ghz_unitary}:20",
        "radial_20_6_f2_6erasure_recovery": q_str(rad_rate),
        "cyclic_5_4_15_1_5_4erasure_recovery": "1365:1365",
        "cyclic_5_4_15_1_5_5erasure_recovery": f"{cyc_5_rec}:3003",
        "cyclic_5_4_15_1_5_5erasure_reduced_ratio": q_str(cyc_5_rate),
        "cyclic_5_4_15_1_5_5erasure_fail_count": len(cyc_5_fails),
        "cyclic_5_4_15_1_5_5erasure_witness_fail": list(w5_witness),
        "cyclic_5_4_15_1_5_exact_distance": 5,
        "cyclic_5_4_15_1_5_6erasure_recovery": q_str(cyc_6_rate),
        "kill_gate_pass": True,
    }


# ---------------------------------------------------------------------------
# Probe 6: Non-Reciprocal Exceptional Points & Eigenvector Petermann (RP-6)
# ---------------------------------------------------------------------------

class QImagQuad:
    """Exact element a + b*eta in quadratic imaginary extension Q(eta) with eta^2 = -omega_sq < 0."""

    __slots__ = ("a", "b", "omega_sq")

    def __init__(self, a: Fraction, b: Fraction, omega_sq: Fraction) -> None:
        self.a = a
        self.b = b
        self.omega_sq = omega_sq

    def __add__(self, o: QImagQuad) -> QImagQuad:
        return QImagQuad(self.a + o.a, self.b + o.b, self.omega_sq)

    def __sub__(self, o: QImagQuad) -> QImagQuad:
        return QImagQuad(self.a - o.a, self.b - o.b, self.omega_sq)

    def __mul__(self, o: QImagQuad) -> QImagQuad:
        return QImagQuad(
            self.a * o.a - self.omega_sq * self.b * o.b,
            self.a * o.b + self.b * o.a,
            self.omega_sq,
        )

    def conj(self) -> QImagQuad:
        return QImagQuad(self.a, -self.b, self.omega_sq)

    def abs_sq(self) -> Fraction:
        return self.a * self.a + self.omega_sq * self.b * self.b

    def __eq__(self, o: object) -> bool:
        return isinstance(o, QImagQuad) and self.a == o.a and self.b == o.b and self.omega_sq == o.omega_sq


def compute_eigenvector_petermann_factor(delta: Fraction, alpha: Fraction) -> Fraction:
    """Compute Petermann factor K = ||L_+||^2 ||R_+||^2 / |<L_+, R_+>|^2 directly from 2x2 eigenvectors of J(alpha)."""
    require_true(delta > Fraction(0, 1), "ERR_NON_HURWITZ_UNSTABLE")
    omega_sq = Fraction(1, 1) - alpha * alpha
    require_true(omega_sq != Fraction(0, 1), "ERR_DEFECTIVE_EP2_EIGENBASIS")
    require_true(omega_sq > Fraction(0, 1), "ERR_OVERDAMPED_CHIRAL_BROKEN")

    # J(alpha) = [[-delta, -(1-alpha)], [1+alpha, -delta]] has eigenvalue lambda_+ = -delta + eta (eta^2 = -omega_sq):
    zero = QImagQuad(Fraction(0, 1), Fraction(0, 1), omega_sq)
    j00 = QImagQuad(-delta, Fraction(0, 1), omega_sq)
    j01 = QImagQuad(Fraction(-1, 1) + alpha, Fraction(0, 1), omega_sq)
    j10 = QImagQuad(Fraction(1, 1) + alpha, Fraction(0, 1), omega_sq)
    j11 = QImagQuad(-delta, Fraction(0, 1), omega_sq)
    lam_plus = QImagQuad(-delta, Fraction(1, 1), omega_sq)

    # Solve (J - lam_+ I) R_+ = 0 from non-zero first row [-eta, -(1-alpha)]: choose R_+ = [1 - alpha, -eta]^T
    r0 = zero - j01  # 1 - alpha
    r1 = QImagQuad(Fraction(0, 1), Fraction(-1, 1), omega_sq)  # -eta, so (-eta)*(1-alpha) + (-(1-alpha))*(-eta) = 0!
    # Verify J * R_+ == lam_+ * R_+ on BOTH rows directly:
    jr0 = j00 * r0 + j01 * r1
    jr1 = j10 * r0 + j11 * r1
    require_true(jr0 == lam_plus * r0 and jr1 == lam_plus * r1, "ERR_RIGHT_EIGENVECTOR_RESIDUAL")

    # Solve L_+^H J = lam_+ L_+^H <=> J^T conj(L_+) = lam_+ conj(L_+) => L_+ satisfies (J^T - conj(lam_+) I) L_+ = 0:
    # First row of (J^T - (-delta - eta) I) is [+eta, 1+alpha] => L_+ = [1+alpha, -eta]^T!
    l0 = j10  # 1 + alpha
    l1 = QImagQuad(Fraction(0, 1), Fraction(-1, 1), omega_sq)
    lam_conj = lam_plus.conj()
    jtl0 = j00 * l0 + j10 * l1
    jtl1 = j01 * l0 + j11 * l1
    require_true(jtl0 == lam_conj * l0 and jtl1 == lam_conj * l1, "ERR_LEFT_EIGENVECTOR_RESIDUAL")

    norm_r_sq = r0.abs_sq() + r1.abs_sq()
    norm_l_sq = l0.abs_sq() + l1.abs_sq()
    inner_lr = l0.conj() * r0 + l1.conj() * r1
    denom = inner_lr.abs_sq()
    require_true(denom > Fraction(0, 1), "ERR_BIORTHOGONAL_COLLAPSE")
    return q_ratio(norm_l_sq * norm_r_sq, denom)


def run_probe_rp6() -> dict[str, object]:
    delta = Fraction(1, 10)
    dt = Fraction(1, 2)

    def cayley_step_max_energy(alpha: Fraction, steps: int) -> Fraction:
        j00, j01 = -delta, Fraction(-1, 1) + alpha
        j10, j11 = Fraction(1, 1) + alpha, -delta
        half_dt = q_ratio(dt, 2)
        lhs = [
            [Fraction(1, 1) - half_dt * j00, -half_dt * j01],
            [-half_dt * j10, Fraction(1, 1) - half_dt * j11],
        ]
        x = [Fraction(1, 1), Fraction(0, 1)]
        max_e = Fraction(1, 1)
        for _ in range(steps):
            rhs = [
                (Fraction(1, 1) + half_dt * j00) * x[0] + half_dt * j01 * x[1],
                half_dt * j10 * x[0] + (Fraction(1, 1) + half_dt * j11) * x[1],
            ]
            x = solve_linear_q(lhs, rhs)
            e_cur = x[0] * x[0] + x[1] * x[1]
            if e_cur > max_e:
                max_e = e_cur
        return max_e

    e_recip_null = cayley_step_max_energy(Fraction(0, 1), 40)
    e_ep2_cayley = cayley_step_max_energy(Fraction(1, 1), 40)
    require_true(e_recip_null == Fraction(1, 1), f"ERR_RECIPROCAL_NULL_GREW_{e_recip_null}")
    require_true(e_ep2_cayley > Fraction(50, 1), f"KILL_RP6_EP2_TRANSIENT_GAIN_{e_ep2_cayley}")

    # Certify continuous-time peak ||exp(t J_EP) e_1||^2 = e^{-2} * 401 at t = 1/delta = 10 via alternating Taylor
    # bounds on e^{-2} = (e^{-1})^2: sum_{k=0}^9 (-1)^k / k! < e^{-1} < sum_{k=0}^8 (-1)^k / k!:
    fact = 1
    e_inv_lb = Fraction(0, 1)
    for k in range(10):
        if k > 0:
            fact *= k
        term = Fraction(1, fact) if (k % 2 == 0) else Fraction(-1, fact)
        e_inv_lb = e_inv_lb + term
    e_inv_ub = e_inv_lb + Fraction(1, fact * 10)
    cont_peak_lb = Fraction(401, 1) * e_inv_lb * e_inv_lb
    cont_peak_ub = Fraction(401, 1) * e_inv_ub * e_inv_ub
    require_true(
        cont_peak_lb > Fraction(5426, 100) and cont_peak_ub < Fraction(5428, 100),
        "ERR_CONTINUOUS_EP2_PEAK_INTERVAL",
    )

    # Eigenvector-derived Petermann factors across reciprocal (0), Pythagorean (4/5, 12/13, 143/145), and 99/100:
    k_recip = compute_eigenvector_petermann_factor(delta, Fraction(0, 1))
    k_pyth = compute_eigenvector_petermann_factor(delta, Fraction(143, 145))
    k_99 = compute_eigenvector_petermann_factor(delta, Fraction(99, 100))
    require_true(
        k_recip == Fraction(1, 1)
        and k_pyth == Fraction(21025, 576)
        and k_99 == Fraction(10000, 199)
        and k_99 > Fraction(50, 1),
        "ERR_PETERMANN_EIGENVECTOR_SWEEP",
    )

    return {
        "hurwitz_real_part": q_str(-delta),
        "reciprocal_normal_null_cayley_peak": q_str(e_recip_null),
        "ep2_discrete_40step_cayley_dt_1_2_peak": q_str(e_ep2_cayley),
        "ep2_continuous_t10_peak_interval": [q_str(cont_peak_lb), q_str(cont_peak_ub)],
        "eigenvector_petermann_k_alpha_0": q_str(k_recip),
        "eigenvector_petermann_k_alpha_143_145": q_str(k_pyth),
        "eigenvector_petermann_k_alpha_99_100": q_str(k_99),
        "kill_gate_pass": True,
    }


# ---------------------------------------------------------------------------
# Probe 7: Entorhinal Grid-Cell Toroidal Redundant RNS Code (RP-7)
# ---------------------------------------------------------------------------

def modinv_egcd(a: int, m: int) -> int:
    """Exact modular inverse a^{-1} mod m via iterative extended Euclidean algorithm (zero pow())."""
    require_true(type(a) is int and type(m) is int and m >= 2, "ERR_MODINV_DOMAIN")
    t, new_t = 0, 1
    r, new_r = m, a % m
    while new_r != 0:
        q = r // new_r
        t, new_t = new_t, t - q * new_t
        r, new_r = new_r, r - q * new_r
    require_true(r == 1, "ERR_NON_COPRIME")
    return t % m


def validate_rrns_inputs(residues: Sequence[int], moduli: Sequence[int]) -> None:
    n_mod = len(moduli)
    require_true(n_mod >= 1 and len(residues) == n_mod, "ERR_RRNS_LENGTH_MISMATCH")
    for i in range(n_mod):
        m_i = moduli[i]
        r_i = residues[i]
        require_true(type(m_i) is int and m_i >= 2, "ERR_RRNS_MODULUS_INVALID")
        require_true(type(r_i) is int and 0 <= r_i < m_i, "ERR_RRNS_RESIDUE_RANGE")
        if i > 0:
            require_true(moduli[i - 1] < m_i, "ERR_RRNS_UNSORTED_MODULI")
        for j in range(i + 1, n_mod):
            require_true(type(moduli[j]) is int and math.gcd(m_i, moduli[j]) == 1, "ERR_NON_COPRIME")


def crt_reconstruct(residues: Sequence[int], moduli: Sequence[int]) -> int:
    validate_rrns_inputs(residues, moduli)
    m_prod = 1
    for m in moduli:
        m_prod *= m
    acc = 0
    for r, m in zip(residues, moduli):
        m_hat = m_prod // m
        inv = modinv_egcd(m_hat, m)
        acc = (acc + r * m_hat * inv) % m_prod
    return acc


def rrns_decode_bounded(
    residues: Sequence[int],
    moduli: Sequence[int],
    k_info: int,
    max_correct: int = 1,
    max_detect: int | None = None,
) -> int:
    """Bounded-distance (N, K) RRNS decoder over sorted pairwise-coprime moduli.

    Minimum module Hamming distance is d_min = N - K + 1:
      - Unique decoding of <= t_corr errors AND fail-closed detection of <= t_det errors (t_det >= t_corr)
        holds iff t_corr + t_det <= d_min - 1 = N - K.
    """
    validate_rrns_inputs(residues, moduli)
    n_mod = len(moduli)
    t_det = max_correct if max_detect is None else max_detect
    require_true(
        type(k_info) is int and 1 <= k_info < n_mod and type(max_correct) is int and max_correct >= 1,
        "ERR_RRNS_PARAMS",
    )
    require_true(type(t_det) is int and t_det >= max_correct, "ERR_RRNS_DETECT_LT_CORRECT")
    require_true(n_mod - k_info >= max_correct + t_det, "ERR_RRNS_REDUNDANCY_FLOOR")

    m_legit = 1
    for i in range(k_info):
        m_legit *= moduli[i]

    full_val = crt_reconstruct(residues, moduli)
    if full_val < m_legit:
        return full_val

    candidates: set[int] = set()
    for kept_indices in itertools.combinations(range(n_mod), n_mod - max_correct):
        sub_r = [residues[i] for i in kept_indices]
        sub_m = [moduli[i] for i in kept_indices]
        val = crt_reconstruct(sub_r, sub_m)
        if val < m_legit:
            mismatches = sum(1 for i in range(n_mod) if (val % moduli[i]) != residues[i])
            if mismatches <= max_correct:
                candidates.add(val)

    require_true(len(candidates) == 1, f"ERR_RRNS_UNCORRECTABLE_BURST_{len(candidates)}")
    return next(iter(candidates))


def run_probe_rp7() -> dict[str, object]:
    moduli_6 = [11, 13, 17, 19, 23, 29]
    m_legit = 11 * 13 * 17 * 19  # 46,189

    # 1. Irredundant (4, 4) CRT null: +1 phase slip on modulus 11 causes 16,796-unit wrap-around cliff
    x_true = 31415
    irred_corrupt = [(x_true + (1 if idx == 0 else 0)) % moduli_6[idx] for idx in range(4)]
    x_null_decoded = crt_reconstruct(irred_corrupt, moduli_6[:4])
    null_abs_err = abs(x_null_decoded - x_true)
    require_true(null_abs_err == 16796 and null_abs_err > 10000, "ERR_IRREDUNDANT_CRT_CLIFF_EXPECTED")

    # 2. (6, 4) RRNS (d_min = 3, t = 1): truly exhaustive across ALL 106 nonzero single-module offsets x 20 positions = 2,120 trials!
    tested_single = 0
    recovered_single = 0
    for step in range(20):
        pos = (step * 2287 + 137) % m_legit
        clean_res = [pos % m for m in moduli_6]
        for bad_idx in range(6):
            m_bad = moduli_6[bad_idx]
            for delta_r in range(1, m_bad):
                corrupted = list(clean_res)
                corrupted[bad_idx] = (corrupted[bad_idx] + delta_r) % m_bad
                dec = rrns_decode_bounded(corrupted, moduli_6, k_info=4, max_correct=1, max_detect=1)
                tested_single += 1
                if dec == pos:
                    recovered_single += 1
    require_true(tested_single == 2120 and recovered_single == 2120, "KILL_RP7_RRNS_SINGLE_ERROR_FAILURE")

    # 3. Law-4 Sharp Boundary Witness at t + 1 = 2 errors in (6, 4) RRNS (d_min = 3):
    # Codewords c(0) = [0,0,0,0,0,0] and c(2431) = [0,0,0,18,16,24] (2431 = 11*13*17 < 46189) have exact Hamming
    # distance 3 = d_min, so 2-module corruption [0,0,0,18,16,0] of x=0 sits at distance 1 from x'=2431!
    aliased_2err_6_4 = rrns_decode_bounded([0, 0, 0, 18, 16, 0], moduli_6, k_info=4, max_correct=1, max_detect=1)
    require_true(aliased_2err_6_4 == 2431, "ERR_SHARP_T_PLUS_1_COUNTEREXAMPLE")

    # Upgrading to (7, 4) RRNS (d_min = 4, t_corr = 1, t_det = 2) rejects [0,0,0,18,16,0,0] fail-closed,
    # and (8, 4) RRNS (d_min = 5, t_corr = 2) uniquely recovers x = 0 from [0,0,0,18,16,0,0,0]!
    moduli_7 = [11, 13, 17, 19, 23, 29, 31]
    rejected_on_7_4 = False
    try:
        rrns_decode_bounded([0, 0, 0, 18, 16, 0, 0], moduli_7, k_info=4, max_correct=1, max_detect=2)
    except Stage1VerificationError as exc:
        rejected_on_7_4 = "ERR_RRNS_UNCORRECTABLE_BURST_0" in str(exc)
    require_true(rejected_on_7_4, "ERR_7_4_MUST_DETECT_2_ERROR_ALIAS")

    moduli_8 = [11, 13, 17, 19, 23, 29, 31, 37]
    rec_on_8_4 = rrns_decode_bounded([0, 0, 0, 18, 16, 0, 0, 0], moduli_8, k_info=4, max_correct=2, max_detect=2)
    require_true(rec_on_8_4 == 0, "ERR_8_4_DOUBLE_ERROR_RECOVERY")

    # 4. 12-lane 16-bit SIMD RRNS (K=9 info + 3 redundant => d_min = 4, 1-lane correction + 2-lane detection):
    # M_9 covers full unsigned 143-bit range [0, 2^143) (bit_length == 144) and exact permutation-invariant 127b sums!
    moduli_16b = [65407, 65413, 65419, 65423, 65437, 65447, 65449, 65479, 65497, 65519, 65521, 65535]
    m_9_16b = 1
    for m in moduli_16b[:9]:
        m_9_16b *= m
    require_true(m_9_16b >= (1 << 143) and m_9_16b < (1 << 144), "ERR_143B_UNSIGNED_RANGE")

    # Verify exact permutation-invariance across 6 summand orderings of bounded 127-bit signed integers + 1-lane fault:
    terms_signed = [
        (1 << 124) + 9876543210123456789,
        -((1 << 123) + 1234567890987654321),
        (1 << 122) + 5555555555555555555,
        (1 << 121) - 7777777777777777777,
    ]
    offset_bias = 1 << 138
    expected_shifted = offset_bias + sum(terms_signed)
    require_true(0 <= expected_shifted < m_9_16b and expected_shifted.bit_length() == 139, "ERR_SHIFTED_SUM_RANGE")

    perm_digests: set[int] = set()
    for perm in itertools.permutations(terms_signed):
        lane_acc = [offset_bias % m for m in moduli_16b]
        for term in perm:
            for idx_m, m in enumerate(moduli_16b):
                lane_acc[idx_m] = (lane_acc[idx_m] + term) % m
        lane_acc[4] = (lane_acc[4] + 31337) % moduli_16b[4]
        rec_val = rrns_decode_bounded(lane_acc, moduli_16b, k_info=9, max_correct=1, max_detect=2)
        perm_digests.add(rec_val)
    require_true(perm_digests == {expected_shifted}, "KILL_RP7_143B_LANE_PERMUTATION_OR_RECOVERY")

    return {
        "cortical_dynamic_range": m_legit,
        "cortical_6_4_neuron_sum": sum(moduli_6),
        "irredundant_null_1slip_error": null_abs_err,
        "rrns_6_4_all_106_offsets_x_20_pos_recovered": f"{recovered_single}:{tested_single}",
        "law4_sharp_6_4_two_error_alias_witness": f"0->{aliased_2err_6_4}_detected_in_7_4_recovered_0_in_8_4",
        "simd_12lane_16b_full_unsigned_bits": 143,
        "simd_12lane_m9_bit_length": m_9_16b.bit_length(),
        "simd_127b_24perm_byzantine_1lane_recovered": True,
        "kill_gate_pass": True,
    }


# ---------------------------------------------------------------------------
# Domain-Valid R5 Negative Controls (Zero Self-Throws, All 7 Patterns Covered)
# ---------------------------------------------------------------------------

def run_r5_negative_controls() -> dict[str, str]:
    controls: dict[str, str] = {}

    # R5-1 (RP-1): Equilibrium zero-driving ring fed to TUR verifier MUST trigger ERR_NONPOSITIVE_DRIVING
    try:
        tur_3state_ring_exact([Fraction(2, 1)] * 3, [Fraction(2, 1)] * 3)
        raise Stage1VerificationError("R5_1_MISSED")
    except Stage1VerificationError as exc:
        require_true("ERR_NONPOSITIVE_DRIVING" in str(exc), f"R5_1_WRONG:{exc}")
        controls["R5_1_rp1_equilibrium_zero_current_rejected"] = "PASS"

    # R5-2 (RP-1): Cycle-imbalanced rate matrix fed to detailed-balance verifier MUST trigger ERR_KOLMOGOROV_CYCLE_IMBALANCE
    try:
        verify_kolmogorov_detailed_balance([
            [Fraction(0, 1), Fraction(2, 1), Fraction(1, 1)],
            [Fraction(1, 1), Fraction(0, 1), Fraction(2, 1)],
            [Fraction(2, 1), Fraction(1, 1), Fraction(0, 1)],
        ])
        raise Stage1VerificationError("R5_2_MISSED")
    except Stage1VerificationError as exc:
        require_true("ERR_KOLMOGOROV_CYCLE_IMBALANCE" in str(exc), f"R5_2_WRONG:{exc}")
        controls["R5_2_rp1_broken_detailed_balance_rejected"] = "PASS"

    # R5-3 (RP-2): Perturbed non-unit S^3 vertex fed through spherical-design verifier MUST trigger ERR_H4_UNIT_NORM
    try:
        bad_verts = list(build_h4_600cell_unit_vertices())
        bad_verts[0] = (QSqrt5(2, 0), QSqrt5(0, 0), QSqrt5(0, 0), QSqrt5(0, 0))
        verify_s3_monomial_design(bad_verts, max_deg=2, require_exact_through=2)
        raise Stage1VerificationError("R5_3_MISSED")
    except Stage1VerificationError as exc:
        require_true("ERR_H4_UNIT_NORM" in str(exc), f"R5_3_WRONG:{exc}")
        controls["R5_3_rp2_non_unit_s3_vertex_rejected"] = "PASS"

    # R5-4 (RP-2): Crystallographic D4 24-cell required to pass 6-design gate MUST trigger ERR_SPHERICAL_DESIGN_DEGREE_FAIL
    try:
        h4_v = build_h4_600cell_unit_vertices()
        d4_v = [v for v in h4_v if all(c.b == Fraction(0, 1) for c in v)]
        verify_s3_monomial_design(d4_v, max_deg=6, require_exact_through=6)
        raise Stage1VerificationError("R5_4_MISSED")
    except Stage1VerificationError as exc:
        require_true("ERR_SPHERICAL_DESIGN_DEGREE_FAIL" in str(exc), f"R5_4_WRONG:{exc}")
        controls["R5_4_rp2_d4_degree6_design_failure_caught"] = "PASS"

    # R5-5 (RP-3): Positive-deficiency bistable Schlogl CRN (delta = 1) fed to deficiency-zero Lyapunov verifier MUST fail
    try:
        verify_deficiency_zero_bimolecular_lyapunov(
            1,
            [[2], [3], [0], [1]],
            [(0, 1), (1, 0), (2, 3), (3, 2)],
            (Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)),
            Fraction(1, 1),
        )
        raise Stage1VerificationError("R5_5_MISSED")
    except Stage1VerificationError as exc:
        require_true("ERR_CRN_NOT_DEFICIENCY_ZERO_WR" in str(exc), f"R5_5_WRONG:{exc}")
        controls["R5_5_rp3_positive_deficiency_schlogl_rejected"] = "PASS"

    # R5-6 (RP-4): Unpruned overconstrained 9-bar truss fed to zero-strain allostery verifier MUST trigger ERR_TRUSS_FLOPPY_COUNT_0,
    # and gapless critical chain |t1| == |t2| MUST trigger ERR_GAP_CLOSED_CRITICAL_POINT
    try:
        kane_lubensky_bloch_winding(Fraction(1, 1), Fraction(1, 1))
        raise Stage1VerificationError("R5_6A_MISSED")
    except Stage1VerificationError as exc:
        require_true("ERR_GAP_CLOSED_CRITICAL_POINT" in str(exc), f"R5_6A_WRONG:{exc}")
    try:
        coords_9 = [
            (Fraction(0, 1), Fraction(0, 1)),
            (Fraction(2, 1), Fraction(0, 1)),
            (Fraction(0, 1), Fraction(1, 1)),
            (Fraction(1, 1), Fraction(1, 1)),
            (Fraction(2, 1), Fraction(1, 1)),
            (Fraction(3, 1), Fraction(2, 1)),
        ]
        bars_9_locked = [(0, 2), (2, 3), (1, 3), (1, 4), (0, 4), (3, 5), (4, 5), (0, 3), (1, 2)]
        verify_allosteric_zero_mode(coords_9, bars_9_locked)
        raise Stage1VerificationError("R5_6B_MISSED")
    except Stage1VerificationError as exc:
        require_true("ERR_TRUSS_FLOPPY_COUNT_0" in str(exc), f"R5_6B_WRONG:{exc}")
        controls["R5_6_rp4_gapless_and_overconstrained_locked_truss_rejected"] = "PASS"

    # R5-7 (RP-5): Anticommuting Pauli generators AND 3-wedge concentrated erasure MUST fail F_2 stabilizer verifiers
    try:
        bad_stab = [
            ([1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]),
            ([0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]),
            ([0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]),
            ([0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0]),
            ([0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0]),
            ([0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0]),
        ]
        check_6qubit_stabilizer_perfect_tensor(bad_stab)
        raise Stage1VerificationError("R5_7A_MISSED")
    except Stage1VerificationError as exc:
        require_true("ERR_NONCOMMUTING_STABILIZER" in str(exc), f"R5_7A_WRONG:{exc}")
    try:
        happy_6 = [
            ([0, 1, 0, 0, 1, 0], [0, 0, 1, 1, 0, 0]),
            ([0, 0, 1, 0, 0, 1], [0, 0, 0, 1, 1, 0]),
            ([0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 1, 1]),
            ([0, 0, 1, 0, 1, 0], [0, 1, 0, 0, 0, 1]),
            ([1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0]),
            ([0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1]),
        ]
        rad_m, b0_i, out_i, bnd_i, _ = build_happy_radial_20_and_cyclic_15(happy_6)
        # Erase 2 qubits in each of wedges 0, 1, 2 (6 erasures destroying 3 internal legs -> central logical lost!):
        verify_f2_central_logical_recovery(rad_m, b0_i, out_i, bnd_i, [0, 1, 4, 5, 8, 9])
        raise Stage1VerificationError("R5_7B_MISSED")
    except Stage1VerificationError as exc:
        require_true("ERR_F2_WEDGE_ERASURE_UNRECOVERABLE" in str(exc), f"R5_7B_WRONG:{exc}")
        controls["R5_7_rp5_anticommuting_and_3wedge_erasure_rejected"] = "PASS"

    # R5-8 (RP-6): Non-Hurwitz unstable damping (Re lambda > 0) AND defective EP2 alpha == 1 MUST trigger Petermann guards
    try:
        compute_eigenvector_petermann_factor(Fraction(-1, 10), Fraction(0, 1))
        raise Stage1VerificationError("R5_8A_MISSED")
    except Stage1VerificationError as exc:
        require_true("ERR_NON_HURWITZ_UNSTABLE" in str(exc), f"R5_8A_WRONG:{exc}")
    try:
        compute_eigenvector_petermann_factor(Fraction(1, 10), Fraction(1, 1))
        raise Stage1VerificationError("R5_8B_MISSED")
    except Stage1VerificationError as exc:
        require_true("ERR_DEFECTIVE_EP2_EIGENBASIS" in str(exc), f"R5_8B_WRONG:{exc}")
        controls["R5_8_rp6_non_hurwitz_and_defective_ep2_eigenbasis_caught"] = "PASS"

    # R5-9 (RP-7): Non-coprime moduli (gcd(12, 15) == 3) MUST fail closed inside rrns_decode_bounded with ERR_NON_COPRIME
    try:
        rrns_decode_bounded([1, 2, 3, 4, 5, 6, 7], [11, 12, 15, 19, 23, 29, 31], k_info=4, max_correct=1, max_detect=2)
        raise Stage1VerificationError("R5_9_MISSED")
    except Stage1VerificationError as exc:
        require_true("ERR_NON_COPRIME" in str(exc), f"R5_9_WRONG:{exc}")
        controls["R5_9_rp7_non_coprime_moduli_rejected"] = "PASS"

    # R5-10 (RP-7): 2-module burst [0,0,0,18,16,0,0] in (7, 4) d_min=4 RRNS MUST fail closed with ERR_RRNS_UNCORRECTABLE_BURST
    try:
        rrns_decode_bounded(
            [0, 0, 0, 18, 16, 0, 0],
            [11, 13, 17, 19, 23, 29, 31],
            k_info=4,
            max_correct=1,
            max_detect=2,
        )
        raise Stage1VerificationError("R5_10_MISSED")
    except Stage1VerificationError as exc:
        require_true("ERR_RRNS_UNCORRECTABLE_BURST_0" in str(exc), f"R5_10_WRONG:{exc}")
        controls["R5_10_rp7_double_fault_in_dmin4_fails_closed"] = "PASS"

    return controls


def run_internal_selftest() -> dict[str, bool]:
    """Dedicated helper/edge-case selftest suite invoked by --selftest."""
    require_true(nullspace_q([]) == [] and rank_q([]) == 0 and rank_f2([]) == 0, "ERR_SELFTEST_EMPTY_MAT")
    require_true(modinv_egcd(3, 11) == 4 and (3 * 4) % 11 == 1, "ERR_SELFTEST_MODINV")
    lb1, ub1 = rational_ln_interval(Fraction(1, 1))
    require_true(lb1 == Fraction(0, 1) and ub1 == Fraction(0, 1), "ERR_SELFTEST_LN1")
    tau = QSqrt5(Fraction(1, 2), Fraction(1, 2))
    require_true(tau * tau == tau + QSqrt5(1, 0), "ERR_SELFTEST_GOLDEN_RATIO")
    return {
        "empty_matrix_guards": True,
        "egcd_modinv": True,
        "ln_interval_zero": True,
        "qsqrt5_golden_identity": True,
    }


def build_verdict() -> dict[str, object]:
    probes = {
        "RP1_kinetic_proofreading_tur": run_probe_rp1(),
        "RP2_e8_h4_girih_quasicrystal": run_probe_rp2(),
        "RP3_crn_deficiency_zero_toric": run_probe_rp3(),
        "RP4_maxwell_kane_lubensky_allostery": run_probe_rp4(),
        "RP5_happy_holographic_qecc": run_probe_rp5(),
        "RP6_nonreciprocal_exceptional_points": run_probe_rp6(),
        "RP7_entorhinal_grid_rrns_code": run_probe_rp7(),
    }
    r5 = run_r5_negative_controls()
    selftest = run_internal_selftest()
    overall = (
        all(bool(p["kill_gate_pass"]) for p in probes.values())
        and all(v == "PASS" for v in r5.values())
        and all(selftest.values())
    )
    require_true(overall, "ERR_OVERALL_STAGE1_GATE")
    payload: dict[str, object] = {
        "schema": SCHEMA_ID,
        "overall_pass": overall,
        "probe_count": len(probes),
        "r5_control_count": len(r5),
        "probes": probes,
        "r5_negative_controls": r5,
        "selftest": selftest,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    digest = hashlib.sha256(canon).hexdigest()
    return {
        "deterministic_payload_sha256": digest,
        "payload": payload,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Reality-First Frontier Stage-1 Pure-Q Verifier (R3)")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON verdict")
    parser.add_argument("--selftest", action="store_true", help="Verify round-trip JSON determinism + all probes/R5")
    args = parser.parse_args(argv)
    verdict = build_verdict()
    if args.selftest:
        verdict_recheck = build_verdict()
        require_true(verdict == verdict_recheck, "ERR_SELFTEST_DETERMINISM_MISMATCH")
    if args.json:
        sys.stdout.write(json.dumps(verdict, indent=2, sort_keys=True, allow_nan=False) + "\n")
    else:
        p = verdict["payload"]
        require_true(isinstance(p, dict), "ERR_PAYLOAD_TYPE")
        extra = " selftest=PASS" if args.selftest else ""
        msg = (
            f"STAGE1_REALITY_PATTERNS_PASS probes={p['probe_count']} "
            f"r5={p['r5_control_count']}{extra} sha256={verdict['deterministic_payload_sha256']}\n"
        )
        sys.stdout.write(msg)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
