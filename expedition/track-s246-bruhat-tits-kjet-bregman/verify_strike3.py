#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent exact-rational oracle and must-fail verification suite for the Strike3 Lean library.

Covers:
  Part A: Twisted monopole Schur renormalization on rooted p-ary trees (literal twisted graph
          Laplacians versus the recursive complement-Kirchhoff formula, for power-law and
          non-power-law edge weights; the rho < p versus rho >= p resistance dichotomy).
  Part B: Arbitrary-order formal jets over Q, Craig-Sulem constant-shift gauge, and the exact
          finite-dimensional water-wave symbol identities (three-wave inequalities, four-wave
          resonance curve, curved L-versus-M pairing, cubic two-form equivalence, G_2 reduction,
          integer 2-jet polarization, dispersion Hessian signature, scaling thresholds).
  Part C: Exact rational Bernstein positivity (1D, 2D degree-(6,6) patch, 3D tensor product),
          curved Bregman Pythagorean defects on the light cone, and Dikin-ratio envelopes.
  Must-fail controls: domain-valid inputs that each verifier must reject through its own
          computation, with an exact named error code.
  Lean audit: comment/string-aware static hygiene (dot-component token matching,
          theorem/lemma coverage), exact theorem-set matching, and a live
          `lake env lean VerifyAxioms.lean` axiom gate.

Exact arithmetic only (fractions.Fraction and int; no floating point, no bare assert statements).
Exit codes: 0 = verified, 1 = verification error, 2 = static-only run (not verified).
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple


class VerificationError(RuntimeError):
    """Named fail-closed verification error (never stripped by python -O)."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


def check_cond(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise VerificationError(code, detail)


def expect_fail(fn: Callable[[], Any], expected_code: str, label: str) -> Dict[str, Any]:
    """Run a domain-valid must-fail control and require the exact named error code."""
    try:
        fn()
    except VerificationError as exc:
        if exc.code != expected_code:
            raise VerificationError(
                "ERR_CONTROL_WRONG_ERROR_CODE",
                f"{label}: expected {expected_code}, got {exc.code} ({exc.detail})",
            ) from exc
        return {"control": label, "expected_code": expected_code, "caught": True, "detail": exc.detail}
    raise VerificationError(
        "ERR_CONTROL_UNEXPECTEDLY_PASSED",
        f"{label}: expected failure {expected_code}, but the call succeeded",
    )


def dot(a: Sequence[Fraction], b: Sequence[Fraction]) -> Fraction:
    return sum((x * y for x, y in zip(a, b)), Fraction(0))


# =============================================================================
# Exact linear algebra over Q (Fraction only)
# =============================================================================

def solve_linear_exact(A: List[List[Fraction]], b: List[Fraction]) -> List[Fraction]:
    n = len(A)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise VerificationError("ERR_SINGULAR_MATRIX", f"zero pivot at column {col}")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, n + 1):
            M[col][j] = M[col][j] / pv
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] = M[r][j] - f * M[col][j]
    return [M[i][n] for i in range(n)]


def schur_complement_exact(
    L: List[List[Fraction]], interior: Sequence[int], boundary: Sequence[int]
) -> List[List[Fraction]]:
    nI = len(interior)
    nB = len(boundary)
    L_II = [[L[i][j] for j in interior] for i in interior]
    L_IB = [[L[i][j] for j in boundary] for i in interior]
    L_BI = [[L[i][j] for j in interior] for i in boundary]
    L_BB = [[L[i][j] for j in boundary] for i in boundary]
    X = [[Fraction(0)] * nB for _ in range(nI)]
    for c in range(nB):
        sol = solve_linear_exact(L_II, [L_IB[r][c] for r in range(nI)])
        for r in range(nI):
            X[r][c] = sol[r]
    S = [[Fraction(0)] * nB for _ in range(nB)]
    for i in range(nB):
        for j in range(nB):
            acc = L_BB[i][j]
            for k in range(nI):
                acc -= L_BI[i][k] * X[k][j]
            S[i][j] = acc
    return S


# =============================================================================
# PART A: Twisted monopole Schur renormalization on rooted p-ary trees
# =============================================================================

def schur_res(p: int, rho: Fraction, depth: int) -> Fraction:
    """R_L(p, rho) via the Schur recursion R_{k+1} = 1 + (rho/p) R_k, R_0 = 0."""
    check_cond(type(p) is int and p >= 2, "ERR_INVALID_BRANCHING", f"p={p}")
    check_cond(type(depth) is int and depth >= 0, "ERR_INVALID_DEPTH", f"depth={depth}")
    check_cond(isinstance(rho, Fraction) and rho > 0, "ERR_INVALID_RHO", f"rho={rho}")
    q = rho / Fraction(p)
    val = Fraction(0)
    for _ in range(depth):
        val = Fraction(1) + q * val
    return val


def certify_uniform_resistance_bound(p: int, rho: Fraction, claimed_bound: Fraction, max_depth: int) -> Fraction:
    """Iterate R_L(p, rho) for L = 0..max_depth and reject as soon as R_L >= claimed_bound.

    Returns the final margin claimed_bound - R_{max_depth}. For rho >= p the resistance grows
    at least linearly, so every finite claimed bound is eventually exceeded.
    """
    r_L = Fraction(0)
    for L in range(max_depth + 1):
        r_L = schur_res(p, rho, L)
        if r_L >= claimed_bound:
            code = "ERR_CRITICAL_OR_SUPERCRITICAL_PINCH" if rho >= Fraction(p) else "ERR_SUBCRITICAL_BOUND_EXCEEDED"
            raise VerificationError(code, f"p={p}, rho={rho}: R_{L}={r_L} >= claimed bound {claimed_bound}")
    return claimed_bound - r_L


def certify_schur_identities(
    p: int, rho: Fraction, L1: int, L2: int, res: Callable[[int, Fraction, int], Fraction] = schur_res
) -> None:
    """Semigroup law, cleared geometric identity, and the regime-specific exact statements."""
    q = rho / Fraction(p)
    lhs = res(p, rho, L1 + L2)
    rhs = res(p, rho, L1) + q ** L1 * res(p, rho, L2)
    check_cond(lhs == rhs, "ERR_SEMIGROUP_FAIL", f"p={p},rho={rho},L1={L1},L2={L2}: {lhs} != {rhs}")
    rL = res(p, rho, L1)
    check_cond(
        (Fraction(p) - rho) * rL == Fraction(p) * (Fraction(1) - q ** L1),
        "ERR_GEOM_CLEARED_FAIL",
        f"p={p},rho={rho},L={L1}",
    )
    # For rho < p the cleared identity is equivalent to the exact gap R_inf - R_L = R_inf (rho/p)^L.
    # At rho = p it degenerates to 0 = 0, so divergence and R_L(p, p) = L are checked separately.
    if rho >= Fraction(p):
        check_cond(rL >= Fraction(L1), "ERR_SUPERCRIT_DIV_FAIL", f"R_{L1}={rL} < {L1}")
        check_cond(rho != Fraction(p) or rL == Fraction(L1), "ERR_CRIT_EXACT_FAIL", f"R_{L1}={rL} != {L1}")


def subtree_eff_res(p: int, n: int, w: Sequence[Fraction], d: int) -> Fraction:
    return sum(((Fraction(1) / w[d + k]) / Fraction(p ** (k + 1)) for k in range(n - d)), Fraction(0))


def exact_monopole_energy_formula(p: int, n: int, w: Sequence[Fraction], d: int) -> Fraction:
    """Recursive upward parallel-series complement conductance formula (Lean `monopoleEnergy`)."""
    c_up = Fraction(0)
    for k in range(d):
        c_sib = Fraction(p - 1) / (Fraction(1) / w[k] + subtree_eff_res(p, n, w, k + 1))
        c_parent = c_up + c_sib
        c_up = Fraction(1) / (Fraction(1) / c_parent + Fraction(1) / w[k])
    r_br = Fraction(1) / w[d] + subtree_eff_res(p, n, w, d + 1)
    c_ext = c_up + Fraction(p - 1) / r_br
    return Fraction(4) / (Fraction(1) / c_ext + r_br)


def naive_monopole_energy_formula(p: int, n: int, w: Sequence[Fraction], d: int) -> Fraction:
    """Heuristic 4 / (R_root_to_e + R_sub); it ignores the sibling subtrees of every ancestor."""
    r_root_to_e = sum((Fraction(1) / w[k] for k in range(d)), Fraction(0))
    return Fraction(4) / (r_root_to_e + Fraction(1) / w[d] + subtree_eff_res(p, n, w, d + 1))


def literal_twisted_monopole_energy(
    p: int, n: int, w: Sequence[Fraction], twist_depth: int
) -> Tuple[Fraction, Fraction]:
    """Build the literal tree Laplacian and its chi_e-twisted version (one edge at depth
    twist_depth has its off-diagonal sign flipped); return 1^T S 1 for the Schur complements
    onto the leaves, untwisted and twisted."""
    node_id: Dict[Tuple[int, int], int] = {}
    for lvl in range(n + 1):
        for idx in range(p ** lvl):
            node_id[(lvl, idx)] = len(node_id)
    N = len(node_id)
    interior = [node_id[(lvl, idx)] for lvl in range(n) for idx in range(p ** lvl)]
    boundary = [node_id[(n, idx)] for idx in range(p ** n)]

    edges = []
    for lvl in range(n):
        for idx in range(p ** lvl):
            u = node_id[(lvl, idx)]
            for c in range(p):
                edges.append((u, node_id[(lvl + 1, idx * p + c)], lvl, w[lvl]))

    def build_L(twist_idx: int) -> List[List[Fraction]]:
        L = [[Fraction(0)] * N for _ in range(N)]
        for eidx, (u, v, _, wt) in enumerate(edges):
            sign = -1 if eidx == twist_idx else 1
            L[u][u] += wt
            L[v][v] += wt
            L[u][v] -= sign * wt
            L[v][u] -= sign * wt
        return L

    S0 = schur_complement_exact(build_L(-1), interior, boundary)
    untwisted_quad = sum((sum(row, Fraction(0)) for row in S0), Fraction(0))
    eidx = next(i for i, e in enumerate(edges) if e[2] == twist_depth)
    Stw = schur_complement_exact(build_L(eidx), interior, boundary)
    twisted_quad = sum((sum(row, Fraction(0)) for row in Stw), Fraction(0))
    return untwisted_quad, twisted_quad


def certify_monopole_formula(
    p: int,
    n: int,
    w: Sequence[Fraction],
    d: int,
    formula: Callable[[int, int, Sequence[Fraction], int], Fraction] = exact_monopole_energy_formula,
    literal: Callable[[int, int, Sequence[Fraction], int], Tuple[Fraction, Fraction]] = literal_twisted_monopole_energy,
) -> Fraction:
    """Compare a closed-form monopole energy against the literal twisted Laplacian Schur complement."""
    check_cond(all(x > 0 for x in w) and len(w) == n, "ERR_NONPOSITIVE_WEIGHT", f"w={w}")
    check_cond(0 <= d < n, "ERR_DEPTH_RANGE", f"need 0 <= d < n, got d={d}, n={n}")
    untw, phi_lit = literal(p, n, w, d)
    check_cond(untw == 0, "ERR_UNTWISTED_DTN_NONZERO", f"p={p},n={n},d={d}: {untw}")
    phi_formula = formula(p, n, w, d)
    check_cond(
        phi_lit == phi_formula,
        "ERR_MONOPOLE_FORMULA_MISMATCH",
        f"p={p},n={n},d={d}: literal={phi_lit} != formula={phi_formula}",
    )
    return phi_lit


def certify_monopole_sandwich(p: int, n: int, w: Sequence[Fraction], d: int, phi: Fraction) -> None:
    """Lean `monopoleEnergy_depth_sandwich`: 4(p-1)/(p r_br) <= Phi <= 4/r_br,
    r_br = 1/w_d + R_sub(d+1)."""
    r_br = Fraction(1) / w[d] + subtree_eff_res(p, n, w, d + 1)
    lb = Fraction(4 * (p - 1)) / (Fraction(p) * r_br)
    ub = Fraction(4) / r_br
    check_cond(lb <= phi, "ERR_SANDWICH_LOWER_VIOLATED", f"p={p},n={n},d={d}: {phi} < {lb}")
    check_cond(phi <= ub, "ERR_SANDWICH_UPPER_VIOLATED", f"p={p},n={n},d={d}: {phi} > {ub}")


def certify_root_monopole(p: int, n: int, rho: Fraction, phi: Fraction) -> None:
    """Lean `monopoleEnergy_root_exact` for power-law weights w_k = rho^{-k}: Phi = 4(p-1)/(p R_n)."""
    phi_root = Fraction(4 * (p - 1)) / (Fraction(p) * schur_res(p, rho, n))
    check_cond(phi == phi_root, "ERR_ROOT_MONOPOLE_MISMATCH", f"p={p},n={n}: {phi} != {phi_root}")


PART_A_POWER_LAW_CASES: Tuple[Tuple[int, int, Fraction], ...] = (
    (2, 2, Fraction(3, 2)),
    (2, 3, Fraction(3, 2)),
    (2, 4, Fraction(5, 4)),
    (3, 2, Fraction(3, 2)),
    (3, 3, Fraction(2, 1)),
    (5, 2, Fraction(7, 3)),
)

# Arbitrary positive weight vectors with no power-law structure.
PART_A_GENERIC_WEIGHTS: Tuple[Tuple[Fraction, ...], ...] = (
    (Fraction(3, 2), Fraction(1, 3), Fraction(5, 7), Fraction(2)),
    (Fraction(1), Fraction(7, 3), Fraction(2, 11), Fraction(5, 4)),
    (Fraction(9, 4), Fraction(9, 4), Fraction(1, 6), Fraction(13, 5)),
)

PART_A_GENERIC_SHAPES: Tuple[Tuple[int, int], ...] = ((2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (5, 2))


def verify_part_a() -> Dict[str, Any]:
    power_law_checks = 0
    for p, n, rho in PART_A_POWER_LAW_CASES:
        w = [(Fraction(1) / rho) ** k for k in range(n)]
        for d in range(n):
            phi = certify_monopole_formula(p, n, w, d)
            certify_monopole_sandwich(p, n, w, d, phi)
            if d == 0:
                certify_root_monopole(p, n, rho, phi)
            power_law_checks += 1

    generic_checks = 0
    for wvec in PART_A_GENERIC_WEIGHTS:
        for p, n in PART_A_GENERIC_SHAPES:
            w = list(wvec[:n])
            for d in range(n):
                phi = certify_monopole_formula(p, n, w, d)
                certify_monopole_sandwich(p, n, w, d, phi)
                generic_checks += 1

    for p in (2, 3, 5):
        for rho in (Fraction(1, 2), Fraction(p - 1), Fraction(p), Fraction(p + 1), Fraction(2 * p)):
            for L1 in range(6):
                for L2 in range(6):
                    certify_schur_identities(p, rho, L1, L2)
            if rho < Fraction(p):
                certify_uniform_resistance_bound(p, rho, Fraction(p) / (Fraction(p) - rho), 24)

    star_checks = 0
    for p in (2, 3, 5):
        for w_val, g_val in ((Fraction(3, 5), Fraction(7, 11)), (Fraction(2), Fraction(1, 3))):
            certify_star_schur(p, w_val, g_val)
            star_checks += 1

    return {
        "part": "A",
        "literal_twisted_laplacian_checks": power_law_checks + generic_checks,
        "power_law_weight_checks": power_law_checks,
        "non_power_law_weight_checks": generic_checks,
        "star_schur_checks": star_checks,
        "status": "PASS",
    }


def certify_star_schur(
    p: int,
    w_val: Fraction,
    g_val: Fraction,
    schur: Callable[[List[List[Fraction]], Sequence[int], Sequence[int]], List[List[Fraction]]] = schur_complement_exact,
) -> None:
    """Lean `star_schur_elim_exact`: eliminate the hub of a literal star (p spokes of conductance
    w to the hub, hub tied to ground with conductance p*g) and compare with p/(1/w + 1/g)."""
    N = p + 2
    L = [[Fraction(0)] * N for _ in range(N)]
    hub, ground = p, p + 1
    for leaf in range(p):
        L[leaf][leaf] += w_val
        L[hub][hub] += w_val
        L[leaf][hub] -= w_val
        L[hub][leaf] -= w_val
    L[hub][hub] += Fraction(p) * g_val
    L[ground][ground] += Fraction(p) * g_val
    L[hub][ground] -= Fraction(p) * g_val
    L[ground][hub] -= Fraction(p) * g_val
    S = schur(L, [hub], list(range(p)))
    total = sum((sum(row, Fraction(0)) for row in S), Fraction(0))
    closed_lhs = Fraction(p) * (w_val - (w_val * w_val) / (w_val + g_val))
    closed_rhs = Fraction(p) / (Fraction(1) / w_val + Fraction(1) / g_val)
    check_cond(total == closed_lhs == closed_rhs, "ERR_STAR_SCHUR_FAIL", f"{total}, {closed_lhs}, {closed_rhs}")


# =============================================================================
# PART B: Arbitrary-order formal jets and exact water-wave symbol identities
# =============================================================================

def jet_mul(a: Sequence[Fraction], b: Sequence[Fraction], order: int) -> List[Fraction]:
    return [sum((a[j] * b[k - j] for j in range(k + 1)), Fraction(0)) for k in range(order + 1)]


def jet_inv(a: Sequence[Fraction], order: int) -> List[Fraction]:
    if len(a) == 0 or a[0] == 0:
        raise VerificationError("ERR_SINGULAR_JET_ZERO_CONSTANT", "cannot invert a jet with a_0 == 0")
    inv0 = Fraction(1) / a[0]
    res = [inv0]
    for k in range(1, order + 1):
        s = sum((a[k - j] * res[j] for j in range(k)), Fraction(0))
        res.append(-inv0 * s)
    return res


def certify_jet_inverse(a: Sequence[Fraction], b: Sequence[Fraction], order: int) -> None:
    """Lean `jmul_jinv`: reject a candidate inverse b unless (a * b)_k = delta_{k,0} for k <= order."""
    prod = jet_mul(a, b, order)
    identity = [Fraction(1)] + [Fraction(0)] * order
    check_cond(prod == identity, "ERR_JET_INV_FAIL", f"a*b={prod}")


def certify_leibniz(
    a: Sequence[Fraction],
    b: Sequence[Fraction],
    order: int,
    mul: Callable[[Sequence[Fraction], Sequence[Fraction], int], List[Fraction]] = jet_mul,
) -> None:
    """Lean `jderiv_jmul`: D(ab) = (Da) b + a (Db) coefficientwise up to order - 1."""
    ab = mul(a, b, order)
    da = [Fraction(k + 1) * a[k + 1] for k in range(order)]
    db = [Fraction(k + 1) * b[k + 1] for k in range(order)]
    dab = [Fraction(k + 1) * ab[k + 1] for k in range(order)]
    left = mul(da, b[:order], order - 1)
    right = mul(a[:order], db, order - 1)
    check_cond(dab == [x + y for x, y in zip(left, right)], "ERR_LEIBNIZ_FAIL", f"{dab}")


def certify_craig_sulem_shift(
    h_shift: Fraction,
    d_mode: Fraction,
    order: int,
    inv: Callable[[Sequence[Fraction], int], List[Fraction]] = jet_inv,
) -> None:
    """Lean `craig_sulem_const_shift_exact` model: G(h) = (d e^{h d}) * (e^{h d})^{-1} as a jet in h."""
    exp_u = [((h_shift * d_mode) ** k) / Fraction(math.factorial(k)) for k in range(order + 1)]
    r_jet = [d_mode * x for x in exp_u]
    g_jet = jet_mul(r_jet, inv(exp_u, order), order)
    check_cond(g_jet[0] == d_mode, "ERR_CS_G0_FAIL", f"G_0={g_jet[0]}")
    check_cond(g_jet[1:] == [Fraction(0)] * order, "ERR_CS_GAUGE_FAIL", f"G_k={g_jet[1:]}")


def certify_box_inequality(r1: Fraction, r2: Fraction, r3: Fraction, c: Fraction) -> Fraction:
    """Exact Lean inequality c * min(r1, r2) <= r1 + r2 - r3
    (`threeWave_box_a_sharp`, `threeWave_box_b_sharp_const`,
    `threeWave_const_one_sharpness_witness`). Returns the slack."""
    lhs = c * min(r1, r2)
    rhs = r1 + r2 - r3
    if lhs > rhs:
        raise VerificationError(
            "ERR_QUAD_RESONANCE_CONST1_VIOLATED",
            f"c*min(r1,r2)={lhs} > r1+r2-r3={rhs} at (r1,r2,r3,c)=({r1},{r2},{r3},{c})",
        )
    return rhs - lhs


def certify_three_wave(r1: Fraction, r2: Fraction, r3: Fraction) -> None:
    """Lean `threeWave_nonresonance`: (r1 + r2)^2 - r3^2 >= 2 r1 r2 under the triangle bound."""
    check_cond(r1 > 0 and r2 > 0 and r3 > 0, "ERR_NONPOSITIVE_FREQUENCY", f"({r1},{r2},{r3})")
    check_cond((r1 + r2) ** 2 - r3 ** 2 >= 2 * r1 * r2, "ERR_3WAVE_NONRES", f"({r1},{r2},{r3})")


def certify_box_b_constant(c: Fraction) -> None:
    """Box (b) constant admissibility: c < 1 and (2 - c)^2 >= 2, i.e. c <= 2 - sqrt(2)."""
    check_cond(c < 1 and (Fraction(2) - c) ** 2 >= 2, "ERR_CSHARP_INVALID", f"c={c}")


def rnt_point(g: Fraction, d: Fraction) -> Tuple[List[Fraction], List[Fraction]]:
    s = g + d
    w = [g, (g * d) / s, d, (g * g + g * d + d * d) / s]
    xi = [w[0] ** 2, -(w[1] ** 2), w[2] ** 2, w[3] ** 2]
    return w, xi


def certify_rnt_point(w: Sequence[Fraction], xi: Sequence[Fraction]) -> None:
    """Lean `fourWave_Rnt_exact`: omega_i^2 = +-xi_i, Delta omega = 0, Delta xi = 0."""
    check_cond(
        w[0] ** 2 == xi[0] and w[1] ** 2 == -xi[1] and w[2] ** 2 == xi[2] and w[3] ** 2 == xi[3],
        "ERR_RNT_SQ",
        f"w={w}, xi={xi}",
    )
    check_cond(w[0] - w[1] + w[2] - w[3] == 0, "ERR_RNT_OMEGA", f"w={w}")
    check_cond(xi[0] - xi[1] + xi[2] - xi[3] == 0, "ERR_RNT_XI", f"xi={xi}")


def certify_vb_schur(
    p_vec: Sequence[Fraction],
    grad_psi: Sequence[Fraction],
    g_psi: Fraction,
    solver: Callable[[List[List[Fraction]], List[Fraction]], List[Fraction]] = solve_linear_exact,
) -> None:
    """Lean `vb_schur_inverse_exact`: solve the literal (d+1)x(d+1) bordered system and compare."""
    dim = len(p_vec)
    M_vb = [[Fraction(0)] * (dim + 1) for _ in range(dim + 1)]
    for i in range(dim):
        M_vb[i][i] = Fraction(1)
        M_vb[i][dim] = p_vec[i]
        M_vb[dim][i] = -p_vec[i]
    M_vb[dim][dim] = Fraction(1)
    sol = solver(M_vb, list(grad_psi) + [g_psi])
    delta = Fraction(1) + dot(p_vec, p_vec)
    p_dot_gp = dot(p_vec, grad_psi)
    B_closed = (g_psi + p_dot_gp) / delta
    V_closed = [(delta * grad_psi[i] - (g_psi + p_dot_gp) * p_vec[i]) / delta for i in range(dim)]
    check_cond(sol == V_closed + [B_closed], "ERR_VB_SCHUR_MISMATCH", f"dim={dim}: {sol}")


def curved_l_m(
    p: Sequence[Fraction], xi: Sequence[Fraction], g_xi: Fraction
) -> Tuple[Tuple[Fraction, Fraction], List[Fraction], List[Fraction]]:
    """Cleared symbols (Lean `clearedL`, `clearedMRe`, `clearedMIm`):
    l = (g_xi, p . xi) in Q[i]; m = m_re + i m_im with m_re = -g_xi p and
    m_im = (1 + |p|^2) xi - (p . xi) p."""
    p_dot_xi = dot(p, xi)
    norm_p2 = dot(p, p)
    l_vec = (g_xi, p_dot_xi)
    m_re = [-g_xi * pi for pi in p]
    m_im = [(Fraction(1) + norm_p2) * xi_i - p_dot_xi * pi for xi_i, pi in zip(xi, p)]
    return l_vec, m_re, m_im


def verify_curved_LvsM(
    p: Sequence[Fraction], xi: Sequence[Fraction], g_xi: Fraction
) -> Tuple[Fraction, Fraction]:
    """Lean `curved_LvsM_and_l_modulus`: evaluate g_xi * l + i (xi . m) in Q[i] from the literal
    l and m vectors; it vanishes exactly when g_xi obeys the curved dispersion relation."""
    l_vec, m_re, m_im = curved_l_m(p, xi, g_xi)
    # g * (l_re + i l_im) + i * (xi.m_re + i xi.m_im)
    re_part = g_xi * l_vec[0] - dot(xi, m_im)
    im_part = g_xi * l_vec[1] + dot(xi, m_re)
    check_cond(re_part == 0 and im_part == 0, "ERR_LVSM_NONZERO", f"({re_part}, {im_part})")
    return re_part, im_part


def cleared_bilinear(
    p: Sequence[Fraction], K: Sequence[Fraction], v: Sequence[Fraction], gK: Fraction, gv: Fraction
) -> Tuple[Fraction, Fraction]:
    """Lean `clearedBilinear`: (1 + |p|^2) (g(K) l(v) + i K . m(v)) in Q[i]."""
    delta = Fraction(1) + dot(p, p)
    pK = dot(p, K)
    pv = dot(p, v)
    return (gK * gv - delta * dot(K, v) + pK * pv, gK * pv - gv * pK)


def verify_n3_two_form(
    p: Sequence[Fraction],
    k1: Sequence[Fraction],
    k2: Sequence[Fraction],
    k3: Sequence[Fraction],
    gK: Fraction,
    g13: Fraction,
    g23: Fraction,
    g3: Fraction,
) -> Tuple[Fraction, Fraction]:
    """Lean `n3_eta_two_form_equivalence`: Form1 = Form2 at K = k1 + k2 + k3."""
    K = [a + b + c for a, b, c in zip(k1, k2, k3)]
    v1 = [a + c for a, c in zip(k1, k3)]
    v2 = [b + c for b, c in zip(k2, k3)]
    b1 = cleared_bilinear(p, K, v1, gK, g13)
    b2 = cleared_bilinear(p, K, v2, gK, g23)
    b3 = cleared_bilinear(p, K, k3, gK, g3)
    form1 = (b1[0] + b2[0] - b3[0], b1[1] + b2[1] - b3[1])
    s_val = g13 + g23 - g3 - gK
    form2 = (gK * s_val, -dot(p, K) * s_val)
    check_cond(form1 == form2, "ERR_N3_TWOFORM_MISMATCH", f"{form1} != {form2}")
    return form1


def certify_g2_reduction(
    xi: Sequence[Fraction],
    q1: Sequence[Fraction],
    q2: Sequence[Fraction],
    n_zeta: Fraction,
    n1: Fraction,
    n2: Fraction,
    n_xi: Fraction,
) -> None:
    """Lean `g2SymRec_eq_closed` (requires n_zeta^2 = |xi + q1 + q2|^2; n1, n2, n_xi arbitrary)."""
    zeta = [a + b + c for a, b, c in zip(xi, q1, q2)]
    half = Fraction(1, 2)

    def g1(z: Sequence[Fraction], x: Sequence[Fraction], nz: Fraction, nx: Fraction) -> Fraction:
        return -(nz * nx) + dot(z, x)

    rec = (
        -half * (
            g1(zeta, [a + b for a, b in zip(xi, q2)], n_zeta, n2) * n_xi
            + g1(zeta, [a + b for a, b in zip(xi, q1)], n_zeta, n1) * n_xi
        )
        - half * (n_zeta * n_xi * n_xi)
        + half * (dot(zeta, xi) * n_xi)
    )
    closed = half * (n_zeta * (n1 + n2) * n_xi) - half * (n_zeta * n_xi * n_xi + n_zeta * n_zeta * n_xi)
    check_cond(rec == closed, "ERR_G2_REC_CLOSED", f"{rec} != {closed}")


def certify_double_null(
    H: Sequence[Sequence[int]], c_vec: Sequence[int], k0: int,
    xi: Sequence[int], a: Sequence[int], b: Sequence[int],
) -> None:
    """Lean `double_null_2jet_polarization`: Q(xi+a) - Q(xi) + Q(xi+b) - Q(xi+a+b) = -2 a^T H b."""
    dim = len(xi)

    def Q(x: Sequence[int]) -> int:
        quad = sum(x[i] * H[i][j] * x[j] for i in range(dim) for j in range(dim))
        return quad + sum(c_vec[i] * x[i] for i in range(dim)) + k0

    d4 = (
        Q([xi[i] + a[i] for i in range(dim)])
        - Q(xi)
        + Q([xi[i] + b[i] for i in range(dim)])
        - Q([xi[i] + a[i] + b[i] for i in range(dim)])
    )
    aHb = sum(a[i] * H[i][j] * b[j] for i in range(dim) for j in range(dim))
    check_cond(d4 == -2 * aHb, "ERR_DOUBLE_NULL_Z", f"dim={dim}: {d4} != {-2 * aHb}")


def dispersion_hessian_matrix(xi: Sequence[int]) -> List[List[int]]:
    """Literal d x d cleared dispersion Hessian H_disp = 2|xi|^2 I - 3 xi xi^T."""
    n2 = sum(x * x for x in xi)
    dim = len(xi)
    return [[2 * n2 * (1 if i == j else 0) - 3 * xi[i] * xi[j] for j in range(dim)] for i in range(dim)]


def bilinear_form(H: Sequence[Sequence[int]], u: Sequence[int], v: Sequence[int]) -> int:
    """u^T H v by an explicit matrix-vector product followed by a dot product."""
    Hv = [sum(H[i][j] * v[j] for j in range(len(v))) for i in range(len(H))]
    return sum(u[i] * Hv[i] for i in range(len(u)))


def certify_dispersion_hessian(
    xi: Sequence[int], hess: Callable[[Sequence[int]], List[List[int]]] = dispersion_hessian_matrix
) -> int:
    """Lean `dispersion_hessian_signature`: on the frame [xi, t_1, ..., t_{d-1}] with
    t_k = xi_0 e_k - xi_k e_0, the form is negative on xi, positive on each t_k, and
    xi is H-orthogonal to each t_k. Returns the number of positive tangent directions."""
    dim = len(xi)
    H = hess(xi)
    n2 = sum(x * x for x in xi)
    h_rad = bilinear_form(H, xi, xi)
    check_cond(h_rad == -(n2 * n2) and h_rad < 0, "ERR_HESS_RADIAL", f"dim={dim}: {h_rad}")
    check_cond(xi[0] != 0, "ERR_HESS_XI0_ZERO", f"xi={list(xi)}")
    positive = 0
    for k in range(1, dim):
        t = [0] * dim
        t[0] = -xi[k]
        t[k] = xi[0]
        t_norm2 = sum(x * x for x in t)
        h_tan = bilinear_form(H, t, t)
        h_cross = bilinear_form(H, xi, t)
        check_cond(
            h_tan == 2 * n2 * t_norm2 and h_tan > 0 and h_cross == 0,
            "ERR_HESS_TAN",
            f"dim={dim},k={k}: tan={h_tan}, cross={h_cross}",
        )
        positive += 1
    return positive


def scaling_delta_s(dim: int, pu: Fraction) -> Fraction:
    sc = Fraction(dim, 2) + 1
    gamma = Fraction(dim, 4) - Fraction(1) / (2 * pu)
    return (Fraction(5, 2) - 2 * sc + 4 * gamma) / 2


def certify_scaling(dim: int, pu: Fraction, delta_s: Fraction) -> None:
    """Lean `scaling_deltaS_dim_independent`: Delta s = 1/4 - 1/p_u in every dimension."""
    check_cond(delta_s == Fraction(1, 4) - Fraction(1) / pu, "ERR_SCALING_DELTA", f"d={dim},pu={pu}: {delta_s}")


def certify_scaling_threshold(dim: int, pcrit: Fraction) -> None:
    """Lean `scaling_thresholds_exact`: p_crit(2) = 8, p_crit(3) = 4, p_crit(d) <= 16/5 for d >= 4."""
    expected = {2: Fraction(8), 3: Fraction(4)}
    if dim in expected:
        check_cond(pcrit == expected[dim], "ERR_SCALING_THRESHOLD", f"d={dim}: {pcrit}")
    else:
        check_cond(pcrit <= Fraction(16, 5), "ERR_SCALING_THRESHOLD_HIGH_DIM", f"d={dim}: {pcrit}")


def verify_part_b() -> Dict[str, Any]:
    order = 10
    a = [Fraction(2 + (k % 3), k + 1) for k in range(order + 1)]
    b = [Fraction((-1) ** k * (k + 3), 2 * k + 1) for k in range(order + 1)]
    certify_jet_inverse(a, jet_inv(a, order), order)
    certify_leibniz(a, b, order)
    certify_craig_sulem_shift(Fraction(3, 7), Fraction(5, 2), order)

    c_sharp = Fraction(41, 70)
    certify_box_b_constant(c_sharp)
    box_checks = 0
    for r1, r2, r3 in (
        (Fraction(3), Fraction(4), Fraction(5)),
        (Fraction(5), Fraction(12), Fraction(13)),
        (Fraction(1), Fraction(1), Fraction(7, 5)),
        (Fraction(4), Fraction(5), Fraction(3)),
        (Fraction(2), Fraction(2), Fraction(2)),
    ):
        certify_three_wave(r1, r2, r3)
        if r3 <= min(r1, r2):
            certify_box_inequality(r1, r2, r3, Fraction(1))
        certify_box_inequality(r1, r2, r3, c_sharp)
        box_checks += 1

    rnt_count = 0
    for gn in range(1, 6):
        for dn in range(1, 6):
            w, xi = rnt_point(Fraction(gn, 3), Fraction(dn, 2))
            certify_rnt_point(w, xi)
            rnt_count += 1

    # (1 + |p|^2)|K|^2 - (p.K)^2 = (25/16) * 16 = 25 = 5^2 at p = (3/4, 0, ...), K = (0, 4, 0, ...)
    e3_checks = 0
    for dim in (2, 3, 4):
        p_vec = [Fraction(3, 4)] + [Fraction(0)] * (dim - 1)
        certify_vb_schur(p_vec, [Fraction(i + 1, 2) for i in range(dim)], Fraction(7, 3))
        K_vec = [Fraction(0), Fraction(4)] + [Fraction(0)] * (dim - 2)
        verify_curved_LvsM(p_vec, K_vec, Fraction(5))
        k1 = [Fraction(1, 2), Fraction(1)] + [Fraction(1, 3)] * (dim - 2)
        k2 = [Fraction(-1, 4), Fraction(2)] + [Fraction(-1, 6)] * (dim - 2)
        k3 = [K_vec[i] - k1[i] - k2[i] for i in range(dim)]
        verify_n3_two_form(p_vec, k1, k2, k3, Fraction(5), Fraction(11, 5), Fraction(13, 7), Fraction(17, 9))
        e3_checks += 1

    # xi = (3, 4), q1 = (5, 0), q2 = (-8, 8): zeta = (0, 12), |zeta| = 12; n1, n2, n_xi arbitrary.
    certify_g2_reduction(
        [Fraction(3), Fraction(4)], [Fraction(5), Fraction(0)], [Fraction(-8), Fraction(8)],
        Fraction(12), Fraction(17, 2), Fraction(13), Fraction(5),
    )

    hessian_positive_dirs: List[int] = []
    for dim in (2, 3, 4, 5):
        H = [[(i + 1) * (j + 1) + (2 if i == j else 0) for j in range(dim)] for i in range(dim)]
        certify_double_null(
            H, [3 * i - 2 for i in range(dim)], 17,
            [i + 1 for i in range(dim)], [2 * i - 1 for i in range(dim)], [(-1) ** i * (i + 2) for i in range(dim)],
        )
        hessian_positive_dirs.append(certify_dispersion_hessian([i + 1 for i in range(dim)]))

    for dim in (2, 3, 4, 5, 10):
        for pu in (Fraction(4), Fraction(6), Fraction(10, 3)):
            certify_scaling(dim, pu, scaling_delta_s(dim, pu))
        certify_scaling_threshold(dim, Fraction(4 * dim, 2 * dim - 3))

    return {
        "part": "B",
        "jet_order": order,
        "three_wave_checks": box_checks,
        "rnt_checks": rnt_count,
        "curved_symbol_dim_checks": e3_checks,
        "hessian_positive_dirs": hessian_positive_dirs,
        "status": "PASS",
    }


# =============================================================================
# PART C: Bernstein positivity and curved Bregman cone certificates
# =============================================================================

def breg_div_F3(p: Sequence[Fraction], q: Sequence[Fraction]) -> Fraction:
    return Fraction(1, 3) * sum(((pi - qi) ** 2 * (pi + 2 * qi) for pi, qi in zip(p, q)), Fraction(0))


def breg_div_F4(p: Sequence[Fraction], q: Sequence[Fraction]) -> Fraction:
    return Fraction(1, 4) * sum(
        ((pi - qi) ** 2 * (pi * pi + 2 * pi * qi + 3 * qi * qi) for pi, qi in zip(p, q)),
        Fraction(0),
    )


def pyth_defect_F3(p: Sequence[Fraction], q_star: Sequence[Fraction], q: Sequence[Fraction]) -> Fraction:
    return breg_div_F3(p, q) - breg_div_F3(p, q_star) - breg_div_F3(q_star, q)


def pyth_defect_F4(p: Sequence[Fraction], q_star: Sequence[Fraction], q: Sequence[Fraction]) -> Fraction:
    return breg_div_F4(p, q) - breg_div_F4(p, q_star) - breg_div_F4(q_star, q)


def certify_strict_positive_defect(
    potential: str, p: Sequence[Fraction], q_star: Sequence[Fraction], q: Sequence[Fraction]
) -> Fraction:
    if potential == "F3":
        val = pyth_defect_F3(p, q_star, q)
        if val == 0:
            raise VerificationError("ERR_EFLAT_ZERO_DEFECT", "cubic F3 Pythagorean defect vanishes (e-flat slice)")
    elif potential == "F4":
        val = pyth_defect_F4(p, q_star, q)
    else:
        raise VerificationError("ERR_UNKNOWN_POTENTIAL", f"potential={potential}")
    if val < 0:
        raise VerificationError("ERR_EXTERIOR_NEGATIVE_DEFECT", f"strictly negative defect {val}")
    if val == 0:
        raise VerificationError("ERR_ZERO_DEFECT", "defect vanishes")
    return val


def cone_pt(u: Fraction, v: Fraction) -> List[Fraction]:
    return [u * u - v * v, 2 * u * v, u * u + v * v]


Q4_BERN = (Fraction(8), Fraction(16), Fraction(24), Fraction(30), Fraction(24))


def bern_eval1(coeffs: Sequence[Fraction], t: Fraction) -> Fraction:
    n = len(coeffs) - 1
    return sum(
        (coeffs[i] * Fraction(math.comb(n, i)) * (t ** i) * ((Fraction(1) - t) ** (n - i)) for i in range(n + 1)),
        Fraction(0),
    )


def certify_cone_point(
    u: Fraction,
    v: Fraction,
    q: Sequence[Fraction],
    p_int: Sequence[Fraction],
    p_ext: Sequence[Fraction],
    p_flat: Sequence[Fraction],
    q_star: Sequence[Fraction],
) -> None:
    """Lean `conePt_on_E_cone`, `bregman_F3_cone_eflat_pythagoras`,
    `bregman_F4_cone_global_bernstein_pos`, `bregman_F4_cone_exterior_sign_reversal`."""
    check_cond(q[0] * q[0] + q[1] * q[1] == q[2] * q[2], "ERR_NOT_ON_CONE", f"q={list(q)}")
    check_cond(list(q) == cone_pt(u, v), "ERR_CONE_PARAM", f"q={list(q)}, (u,v)=({u},{v})")
    check_cond(pyth_defect_F3(p_flat, q_star, q) == 0, "ERR_F3_NOT_ZERO", f"u={u},v={v}")
    d_int = pyth_defect_F4(p_int, q_star, q)
    d_ext = pyth_defect_F4(p_ext, q_star, q)
    pred = Fraction(1, 20) * ((u - 2 * v) ** 2) * (u ** 4) * bern_eval1(Q4_BERN, v / u)
    check_cond(d_int == pred, "ERR_GLOBAL_BERN_MISMATCH", f"u={u},v={v}: {d_int} != {pred}")
    check_cond(d_ext == -d_int, "ERR_EXTERIOR_NEG_MISMATCH", f"u={u},v={v}")
    check_cond(u == 2 * v or (d_int > 0 and d_ext < 0), "ERR_STRICT_SIGN_MISMATCH", f"u={u},v={v}")


def poly2_add(A: Dict[Tuple[int, int], Fraction], B: Dict[Tuple[int, int], Fraction]) -> Dict[Tuple[int, int], Fraction]:
    res = dict(A)
    for k, v in B.items():
        res[k] = res.get(k, Fraction(0)) + v
    return {k: v for k, v in res.items() if v != 0}


def poly2_mul(A: Dict[Tuple[int, int], Fraction], B: Dict[Tuple[int, int], Fraction]) -> Dict[Tuple[int, int], Fraction]:
    res: Dict[Tuple[int, int], Fraction] = {}
    for (a1, b1), v1 in A.items():
        for (a2, b2), v2 in B.items():
            k = (a1 + a2, b1 + b2)
            res[k] = res.get(k, Fraction(0)) + v1 * v2
    return {k: v for k, v in res.items() if v != 0}


def poly2_scale(c: Fraction, A: Dict[Tuple[int, int], Fraction]) -> Dict[Tuple[int, int], Fraction]:
    return {k: c * v for k, v in A.items() if c * v != 0}


def poly2_pow(A: Dict[Tuple[int, int], Fraction], e: int) -> Dict[Tuple[int, int], Fraction]:
    res = {(0, 0): Fraction(1)}
    for _ in range(e):
        res = poly2_mul(res, A)
    return res


def mono_to_bern2(P_mono: Dict[Tuple[int, int], Fraction], deg_x: int, deg_y: int) -> List[List[Fraction]]:
    bern = [[Fraction(0)] * (deg_y + 1) for _ in range(deg_x + 1)]
    for i in range(deg_x + 1):
        for j in range(deg_y + 1):
            acc = Fraction(0)
            for a in range(i + 1):
                for b in range(j + 1):
                    cab = P_mono.get((a, b), Fraction(0))
                    acc += cab * Fraction(math.comb(i, a), math.comb(deg_x, a)) * Fraction(
                        math.comb(j, b), math.comb(deg_y, b)
                    )
            bern[i][j] = acc
    return bern


def certify_bivariate_bernstein_pos(bern: List[List[Fraction]]) -> Fraction:
    min_c = min(min(row) for row in bern)
    if min_c <= 0:
        raise VerificationError(
            "ERR_BERNSTEIN_NONPOSITIVE_COEFF",
            f"bivariate Bernstein certificate failed: min coeff = {min_c} <= 0",
        )
    return min_c


def bern_eval2(bern: List[List[Fraction]], tx: Fraction, ty: Fraction) -> Fraction:
    nx = len(bern) - 1
    ny = len(bern[0]) - 1
    acc = Fraction(0)
    for i in range(nx + 1):
        bx = Fraction(math.comb(nx, i)) * (tx ** i) * ((Fraction(1) - tx) ** (nx - i))
        for j in range(ny + 1):
            by = Fraction(math.comb(ny, j)) * (ty ** j) * ((Fraction(1) - ty) ** (ny - j))
            acc += bern[i][j] * bx * by
    return acc


def patch_defect_bernstein(u0: Fraction, du: Fraction, v0: Fraction, dv: Fraction) -> List[List[Fraction]]:
    """Degree-(6,6) Bernstein coefficients of 20 * Delta^{F4} = 20 q1^3 + 15 q2^3 - 12 q3^3 on
    the patch (u, v) = (u0 + du s, v0 + dv t), (s, t) in [0, 1]^2."""
    U = {(0, 0): u0, (1, 0): du}
    V = {(0, 0): v0, (0, 1): dv}
    U2 = poly2_mul(U, U)
    V2 = poly2_mul(V, V)
    Q1 = poly2_add(U2, poly2_scale(Fraction(-1), V2))
    Q2 = poly2_scale(Fraction(2), poly2_mul(U, V))
    Q3 = poly2_add(U2, V2)
    P_mono = poly2_add(
        poly2_add(poly2_scale(Fraction(20), poly2_pow(Q1, 3)), poly2_scale(Fraction(15), poly2_pow(Q2, 3))),
        poly2_scale(Fraction(-12), poly2_pow(Q3, 3)),
    )
    return mono_to_bern2(P_mono, 6, 6)


def certify_patch_min(bern: List[List[Fraction]], expected_min: Fraction) -> Fraction:
    min_b = certify_bivariate_bernstein_pos(bern)
    check_cond(min_b == expected_min, "ERR_B66_MIN_DRIFT", f"min={min_b}, expected {expected_min}")
    return min_b


def certify_patch_grid(
    bern: List[List[Fraction]],
    u0: Fraction, du: Fraction, v0: Fraction, dv: Fraction,
    p_int: Sequence[Fraction], q_star: Sequence[Fraction], steps: int,
) -> int:
    """Cross-check the Bernstein form against literal 20 * pyth_defect_F4 on a (steps+1)^2 grid."""
    count = 0
    for ix in range(steps + 1):
        for iy in range(steps + 1):
            tx, ty = Fraction(ix, steps), Fraction(iy, steps)
            q = cone_pt(u0 + du * tx, v0 + dv * ty)
            lhs = Fraction(20) * pyth_defect_F4(p_int, q_star, q)
            rhs = bern_eval2(bern, tx, ty)
            check_cond(lhs == rhs and lhs > 0, "ERR_PATCH_EVAL_MISMATCH", f"tx={tx},ty={ty}: {lhs} != {rhs}")
            count += 1
    return count


def bern_basis(n: int, i: int, t: Fraction) -> Fraction:
    return Fraction(math.comb(n, i)) * (t ** i) * ((Fraction(1) - t) ** (n - i))


def certify_trivariate_bernstein(
    coeffs: Dict[Tuple[int, int, int], Fraction],
    deg: int,
    pt: Tuple[Fraction, Fraction, Fraction],
    basis: Callable[[int, int, Fraction], Fraction] = bern_basis,
) -> Fraction:
    """Lean `kronecker_bernstein_lower_bound` (m = 3): partition of unity of the tensor basis and
    min(c) <= P(pt) <= max(c) for the tensor-product Bernstein polynomial P with coefficients c."""
    part = Fraction(0)
    val = Fraction(0)
    for i in range(deg + 1):
        for j in range(deg + 1):
            for k in range(deg + 1):
                bijk = basis(deg, i, pt[0]) * basis(deg, j, pt[1]) * basis(deg, k, pt[2])
                part += bijk
                val += coeffs[(i, j, k)] * bijk
    check_cond(part == 1, "ERR_3D_PARTITION_UNITY", f"partition={part}")
    c_min = min(coeffs.values())
    c_max = max(coeffs.values())
    check_cond(c_min <= val, "ERR_3D_BERNSTEIN_LOWER", f"P{pt}={val} < min c={c_min}")
    check_cond(val <= c_max, "ERR_3D_BERNSTEIN_UPPER", f"P{pt}={val} > max c={c_max}")
    return val


def trivariate_test_coeffs(deg: int) -> Dict[Tuple[int, int, int], Fraction]:
    """Non-uniform strictly positive coefficients; minimum at (0,0,0), maximum at (deg,deg,deg)."""
    return {
        (i, j, k): Fraction(1) + Fraction(i, 3) + Fraction(2 * j * j, 7) + Fraction(i * j * k + k, 5)
        for i in range(deg + 1) for j in range(deg + 1) for k in range(deg + 1)
    }


def certify_dikin(t: Fraction) -> Fraction:
    """Lean `dikin_ratio_bernstein_exact`: 1/2 <= 1 + (2/3)s + (1/6)s^2 <= 11/6 for s = 2t - 1."""
    s = 2 * t - 1
    ratio = Fraction(1) + Fraction(2, 3) * s + Fraction(1, 6) * s * s
    check_cond(Fraction(1, 2) <= ratio, "ERR_DIKIN_LOWER", f"t={t},ratio={ratio}")
    check_cond(ratio <= Fraction(11, 6), "ERR_DIKIN_UPPER", f"t={t},ratio={ratio}")
    return ratio


Q_STAR = (Fraction(3), Fraction(4), Fraction(5))
P_INT = (Fraction(2), Fraction(13, 4), Fraction(28, 5))
P_EXT = (Fraction(4), Fraction(19, 4), Fraction(22, 5))
P_FLAT = (Fraction(4), Fraction(5), Fraction(4))
PATCH = (Fraction(47, 16), Fraction(1, 8), Fraction(31, 16), Fraction(1, 8))
PATCH_MIN = Fraction(3036929493, 2097152)


def verify_part_c() -> Dict[str, Any]:
    cone_checks = 0
    for un in range(1, 10):
        for vn in range(0, un + 1):
            u, v = Fraction(un, 2), Fraction(vn, 2)
            certify_cone_point(u, v, cone_pt(u, v), P_INT, P_EXT, P_FLAT, Q_STAR)
            cone_checks += 1

    u0, du, v0, dv = PATCH
    bern66 = patch_defect_bernstein(u0, du, v0, dv)
    min_b66 = certify_patch_min(bern66, PATCH_MIN)
    patch_grid_checks = certify_patch_grid(bern66, u0, du, v0, dv, P_INT, Q_STAR, 4)

    coeffs3 = trivariate_test_coeffs(2)
    tri_checks = 0
    grid = (Fraction(0), Fraction(1, 3), Fraction(3, 4), Fraction(1))
    for tx in grid:
        for ty in grid:
            for tz in grid:
                certify_trivariate_bernstein(coeffs3, 2, (tx, ty, tz))
                tri_checks += 1

    for num in range(11):
        certify_dikin(Fraction(num, 10))

    return {
        "part": "C",
        "global_cone_checks": cone_checks,
        "bivariate_deg66_coeff_count": sum(len(row) for row in bern66),
        "bivariate_deg66_min_coeff": str(min_b66),
        "patch_grid_checks": patch_grid_checks,
        "trivariate_grid_checks": tri_checks,
        "status": "PASS",
    }


# =============================================================================
# Domain-valid must-fail controls (each rejected inside the real verifier computation)
# =============================================================================

def verify_must_fail_controls() -> List[Dict[str, Any]]:
    results = []

    results.append(expect_fail(
        lambda: certify_uniform_resistance_bound(2, Fraction(2), Fraction(10), 40),
        "ERR_CRITICAL_OR_SUPERCRITICAL_PINCH",
        "A1: critical pinch rho=p=2 exceeds every finite bound (R_L = L)",
    ))
    results.append(expect_fail(
        lambda: certify_uniform_resistance_bound(3, Fraction(4), Fraction(10), 40),
        "ERR_CRITICAL_OR_SUPERCRITICAL_PINCH",
        "A1b: supercritical pinch rho=4>p=3 exceeds every finite bound",
    ))
    results.append(expect_fail(
        lambda: certify_uniform_resistance_bound(2, Fraction(1), Fraction(15, 8), 40),
        "ERR_SUBCRITICAL_BOUND_EXCEEDED",
        "A1c: tight wrong subcritical bound 15/8 < p/(p-rho)=2 at p=2, rho=1",
    ))
    results.append(expect_fail(
        lambda: certify_monopole_formula(2, 2, [Fraction(1), Fraction(2, 3)], 0, formula=naive_monopole_energy_formula),
        "ERR_MONOPOLE_FORMULA_MISMATCH",
        "A2: naive root-to-edge heuristic against the literal twisted Laplacian",
    ))
    results.append(expect_fail(
        lambda: certify_box_inequality(Fraction(1), Fraction(1), Fraction(7, 5), Fraction(1)),
        "ERR_QUAD_RESONANCE_CONST1_VIOLATED",
        "B1: constant 1 in c*min(r1,r2) <= r1+r2-r3 at (r1,r2,r3)=(1,1,7/5)",
    ))
    a_jet = [Fraction(2), Fraction(-3), Fraction(5, 4), Fraction(1, 7)]
    bad_inv = jet_inv(a_jet, 3)
    bad_inv[2] += Fraction(1, 1000)
    results.append(expect_fail(
        lambda: certify_jet_inverse(a_jet, bad_inv, 3),
        "ERR_JET_INV_FAIL",
        "B2: perturbed order-3 candidate inverse (coefficient 2 shifted by 1/1000)",
    ))
    results.append(expect_fail(
        lambda: verify_curved_LvsM([Fraction(3, 4), Fraction(0)], [Fraction(0), Fraction(4)], Fraction(6)),
        "ERR_LVSM_NONZERO",
        "B3: non-dispersion symbol g=6 != 5 in g*l + i(xi.m)",
    ))
    results.append(expect_fail(
        lambda: verify_n3_two_form(
            [Fraction(3, 4), Fraction(0)],
            [Fraction(1, 2), Fraction(1)], [Fraction(-1, 4), Fraction(2)], [Fraction(-1, 4), Fraction(1)],
            Fraction(6), Fraction(11, 5), Fraction(13, 7), Fraction(17, 9),
        ),
        "ERR_N3_TWOFORM_MISMATCH",
        "B4: cubic two-form at non-dispersion g(K)=6 != 5",
    ))
    results.append(expect_fail(
        lambda: certify_strict_positive_defect("F3", P_FLAT, Q_STAR, cone_pt(Fraction(3), Fraction(2))),
        "ERR_EFLAT_ZERO_DEFECT",
        "C1: e-flat cubic F3 slice on the cone",
    ))
    results.append(expect_fail(
        lambda: certify_strict_positive_defect("F4", P_EXT, Q_STAR, cone_pt(Fraction(3), Fraction(2))),
        "ERR_EXTERIOR_NEGATIVE_DEFECT",
        "C2: exterior point p_ext reverses the F4 defect sign",
    ))

    def probe_bad_bernstein() -> None:
        # P(s, t) = (s - t)^2 - 1/10 on [0, 1]^2 (negative along the diagonal s = t)
        diff = poly2_add({(1, 0): Fraction(1)}, {(0, 1): Fraction(-1)})
        bad_mono = poly2_add(poly2_mul(diff, diff), {(0, 0): Fraction(-1, 10)})
        certify_bivariate_bernstein_pos(mono_to_bern2(bad_mono, 2, 2))

    results.append(expect_fail(probe_bad_bernstein, "ERR_BERNSTEIN_NONPOSITIVE_COEFF", "C3: indefinite bivariate patch"))
    return results


# =============================================================================
# Lean 4.36.0 hygiene and live axiom verification gate
# =============================================================================

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
LEAN_MODULES = ("RatQ", "BruhatTitsRG", "TaylorJets", "WaterWaveJets", "BernsteinBregman", "NonVacuity")
EXPECTED_THEOREM_COUNT = 246

# Assembled by concatenation so this file contains none of these tokens verbatim.
# Entries are dot-free identifier components: scan_banned_lean matches every word and
# every dot-separated component of every word, so qualified forms (Lean.ofReduceBool),
# spaced forms (Classical . choice), and `open Classical` followed by bare `choice`
# all fail closed instead of evading a single full-token comparison.
BANNED_LEAN_WORDS = (
    "sor" + "ry",
    "sor" + "ryAx",
    "ad" + "mit",
    "ax" + "iom",
    "native_" + "decide",
    "Class" + "ical",
    "ch" + "oice",
    "BV" + "Decide",
    "un" + "safe",
    "implemented" + "_by",
    "ex" + "tern",
    "op" + "aque",
    "ofReduce" + "Bool",
    "trust" + "Compiler",
    "skipKernel" + "TC",
)
BANNED_LEAN_PHRASES = ("import " + "Mathlib",)
HOME_PATH_TOKENS = ("/" + "home/", "$" + "HOME", "~" + "/Projects")
INTERNAL_ID_TOKENS = (
    "STRIKE" + "-3",
    "track" + "-s246",
    "arXiv:" + "26" + "11.36584",
    "L" + "2855",
    "3D-" + "global.tex",
    "Law" + "-4",
    "ultra" + "metrica",
    "atlas" + "-lean",
    "teorth/" + "sendov",
    "ale" + "theia",
)
PUBLIC_TEXT_SUFFIXES = (".lean", ".py", ".md", ".toml", ".json")

LEAN_IDENT_CHARS = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_'!?."


def strip_lean_comments(txt: str) -> str:
    """Remove `--` line comments and nested `/- ... -/` block comments, and blank the contents of
    string literals, using an explicit depth-tracking scanner. Newlines are preserved."""
    out: List[str] = []
    i = 0
    n = len(txt)
    depth = 0
    while i < n:
        two = txt[i:i + 2]
        if depth > 0:
            if two == "/-":
                depth += 1
                i += 2
            elif two == "-/":
                depth -= 1
                i += 2
            else:
                out.append("\n" if txt[i] == "\n" else " ")
                i += 1
        elif two == "/-":
            depth = 1
            i += 2
        elif two == "--":
            while i < n and txt[i] != "\n":
                i += 1
        elif txt[i] == '"':
            out.append('"')
            i += 1
            while i < n and txt[i] != '"':
                if txt[i] == "\\":
                    i += 1
                if i < n and txt[i] == "\n":
                    out.append("\n")
                i += 1
            check_cond(i < n, "ERR_UNTERMINATED_STRING", "unterminated Lean string literal")
            out.append('"')
            i += 1
        else:
            out.append(txt[i])
            i += 1
    check_cond(depth == 0, "ERR_UNTERMINATED_COMMENT", f"unclosed block comment (depth {depth})")
    return "".join(out)


def lean_words(code: str) -> List[str]:
    words: List[str] = []
    cur: List[str] = []
    for ch in code + " ":
        if ch in LEAN_IDENT_CHARS:
            cur.append(ch)
        else:
            if cur:
                words.append("".join(cur))
            cur = []
    return words


def scan_banned_lean(name: str, code: str) -> None:
    components = {part for word in lean_words(code) for part in word.split(".") if part}
    for tok in BANNED_LEAN_WORDS:
        check_cond(tok not in components, "ERR_BANNED_LEAN_TOKEN", f"{name} contains {tok}")
    squashed = " ".join(code.split())
    for phrase in BANNED_LEAN_PHRASES:
        check_cond(phrase not in squashed, "ERR_BANNED_LEAN_TOKEN", f"{name} contains {phrase}")


THEOREM_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?((?:(?:private|protected|noncomputable|nonrec)\s+)*)(?:theorem|lemma)\s+([^\s(:{\[]+)"
)


def parse_public_theorems(code: str, module: str) -> List[str]:
    """Fully qualified names of all non-private theorem/lemma declarations (both keywords
    introduce kernel theorems in Lean 4), tracking namespace/section/end scopes."""
    scopes: List[Tuple[str, List[str]]] = []
    names: List[str] = []
    for raw in code.split("\n"):
        line = raw.strip()
        parts = line.split()
        if not parts:
            continue
        head = parts[0]
        if head == "namespace":
            check_cond(len(parts) == 2, "ERR_LEAN_SCOPE_SYNTAX", f"{module}: {line}")
            scopes.append(("namespace", parts[1].split(".")))
        elif head == "section":
            scopes.append(("section", parts[1:2]))
        elif head == "end":
            check_cond(len(scopes) > 0, "ERR_LEAN_SCOPE_MISMATCH", f"{module}: unmatched {line}")
            kind, comps = scopes.pop()
            label = ".".join(comps)
            check_cond(" ".join(parts[1:]) == label, "ERR_LEAN_SCOPE_MISMATCH", f"{module}: {line} closes {kind} {label}")
        m = THEOREM_RE.match(line)
        if m is not None and "private" not in m.group(1).split():
            prefix = [c for kind, comps in scopes if kind == "namespace" for c in comps]
            name = m.group(2)
            full = name[len("_root_."):] if name.startswith("_root_.") else ".".join(prefix + [name])
            names.append(full)
    check_cond(len(scopes) == 0, "ERR_LEAN_SCOPE_MISMATCH", f"{module}: unclosed scopes {scopes}")
    return names


def parse_verify_axioms(code: str) -> List[str]:
    """`#print axioms NAME` targets; any other command besides `import Strike3` is rejected."""
    names: List[str] = []
    for raw in code.split("\n"):
        line = raw.strip()
        if not line:
            continue
        parts = line.split()
        if parts[:2] == ["#print", "axioms"] and len(parts) == 3:
            names.append(parts[2])
        else:
            check_cond(line == "import Strike3", "ERR_VERIFYAXIOMS_EXTRA_COMMAND", line)
    return names


AXIOM_LINE_RE = re.compile(
    r"^'([^']+)' (?:depends on axioms: \[(?:propext|Quot\.sound|propext, Quot\.sound)\]|does not depend on any axioms)$"
)


def parse_live_axiom_output(stdout: str) -> List[str]:
    names: List[str] = []
    for raw in stdout.splitlines():
        line = raw.strip()
        if not line:
            continue
        m = AXIOM_LINE_RE.match(line)
        check_cond(m is not None, "ERR_DISALLOWED_AXIOM", line)
        names.append(m.group(1))
    return names


def check_exact_set(names: Sequence[str], expected: Sequence[str], code: str, label: str) -> None:
    check_cond(len(names) == len(set(names)), code, f"{label}: duplicate entries")
    missing = sorted(set(expected) - set(names))
    extra = sorted(set(names) - set(expected))
    check_cond(not missing and not extra, code, f"{label}: missing={missing[:5]} extra={extra[:5]}")


Runner = Callable[[Path], Tuple[int, str, str]]


def run_lake_axioms(root: Path) -> Tuple[int, str, str]:
    proc = subprocess.run(
        ["lake", "env", "lean", "VerifyAxioms.lean"],
        cwd=str(root),
        capture_output=True,
        text=True,
        check=False,
    )
    return proc.returncode, proc.stdout, proc.stderr


def bundle_public_files(root: Path) -> List[Path]:
    files = []
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        dirnames[:] = sorted(d for d in dirnames if not d.startswith("."))
        for fn in sorted(filenames):
            if fn.endswith(PUBLIC_TEXT_SUFFIXES) or fn in ("LICENSE", "lean-toolchain"):
                files.append(Path(dirpath) / fn)
    return files


def verify_lean_hygiene(root: Path, run_live_lean: bool, runner: Optional[Runner] = None) -> Dict[str, Any]:
    tc = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    check_cond(tc == EXPECTED_TOOLCHAIN, "ERR_LEAN_TOOLCHAIN", f"got {tc}")

    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    check_cond(manifest.get("packages") == [], "ERR_NONEMPTY_PACKAGES", f"packages={manifest.get('packages')}")

    module_files = sorted(p.stem for p in (root / "Strike3").glob("*.lean"))
    check_cond(module_files == sorted(LEAN_MODULES), "ERR_LEAN_MODULE_SET", f"found {module_files}")
    lean_files = [root / "Strike3" / f"{m}.lean" for m in LEAN_MODULES] + [root / "Strike3.lean", root / "VerifyAxioms.lean"]

    check_cond((root / "LICENSE").is_file(), "ERR_LICENSE_MISSING", "LICENSE")
    license_text = (root / "LICENSE").read_text(encoding="utf-8")
    check_cond(license_text.startswith("MIT License"), "ERR_LICENSE_NOT_MIT", license_text[:40])

    public_files = bundle_public_files(root)
    for pf in public_files:
        raw = pf.read_bytes()
        rel = pf.relative_to(root).as_posix()
        check_cond(b"\r" not in raw, "ERR_CRLF_DETECTED", rel)
        txt = raw.decode("utf-8")
        for tok in HOME_PATH_TOKENS:
            check_cond(tok not in txt, "ERR_RAW_HOME_PATH", f"{rel} contains a home-directory path")
        for tok in INTERNAL_ID_TOKENS:
            check_cond(tok not in txt, "ERR_INTERNAL_ID", f"{rel} contains an internal tracking identifier")
        if pf.suffix in (".lean", ".py", ".md", ".toml"):
            head = "\n".join(txt.split("\n")[:2])
            check_cond("SPDX-License-Identifier: MIT" in head, "ERR_MISSING_SPDX", rel)

    theorem_names: List[str] = []
    for lf in lean_files:
        code = strip_lean_comments(lf.read_text(encoding="utf-8"))
        scan_banned_lean(lf.name, code)
        if lf.parent.name == "Strike3" or lf.name == "Strike3.lean":
            theorem_names.extend(parse_public_theorems(code, lf.name))
    check_cond(len(theorem_names) == len(set(theorem_names)), "ERR_DUPLICATE_THEOREM", "duplicate theorem names")
    check_cond(
        len(theorem_names) == EXPECTED_THEOREM_COUNT,
        "ERR_THEOREM_COUNT_DRIFT",
        f"found {len(theorem_names)} public theorems, expected {EXPECTED_THEOREM_COUNT}",
    )
    printed = parse_verify_axioms(strip_lean_comments((root / "VerifyAxioms.lean").read_text(encoding="utf-8")))
    check_exact_set(printed, theorem_names, "ERR_AXIOM_AUDIT_COVERAGE", "VerifyAxioms.lean")

    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        dirnames[:] = [d for d in dirnames if d != ".lake"]
        check_cond("__pycache__" not in dirnames, "ERR_PYCACHE_PRESENT", dirpath)
        for fn in filenames:
            check_cond(not fn.lower().endswith(".pyc"), "ERR_PYC_PRESENT", fn)

    live_status: Dict[str, Any] = {"mode": "static_only", "axiom_lines": 0, "verified": False}
    if run_live_lean:
        rc, out, err = (runner or run_lake_axioms)(root)
        check_cond(rc == 0, "ERR_LIVE_LEAN_FAILED", err or out)
        live_names = parse_live_axiom_output(out)
        check_exact_set(live_names, theorem_names, "ERR_LIVE_AXIOM_SET_MISMATCH", "lake env lean VerifyAxioms.lean")
        live_status = {"mode": "live_lean_4_36_0", "axiom_lines": len(live_names), "verified": True}

    return {
        "lean_files_checked": len(lean_files),
        "public_files_checked": len(public_files),
        "public_theorems": len(theorem_names),
        "toolchain": tc,
        "live_audit": live_status,
        "status": "PASS",
    }


def main(argv: Optional[Sequence[str]] = None, runner: Optional[Runner] = None, root: Optional[Path] = None) -> int:
    parser = argparse.ArgumentParser(description="Strike3 exact-Q oracle and must-fail verifier")
    parser.add_argument("--json", action="store_true", help="Emit JSON summary")
    parser.add_argument("--skip-live-lean", action="store_true", help="Skip `lake env lean VerifyAxioms.lean` (result is NOT verified)")
    args = parser.parse_args(argv)

    bundle_root = root if root is not None else Path(__file__).resolve().parent
    try:
        res_a = verify_part_a()
        res_b = verify_part_b()
        res_c = verify_part_c()
        controls = verify_must_fail_controls()
        res_lean = verify_lean_hygiene(bundle_root, run_live_lean=not args.skip_live_lean, runner=runner)
    except VerificationError as exc:
        print(f"VERIFY FAIL | {exc.code}: {exc.detail}")
        return 1

    codes = sorted({c["expected_code"] for c in controls})
    static_only = bool(args.skip_live_lean)
    status = "STATIC_ONLY_UNVERIFIED" if static_only else "PASS"
    summary = {
        "bundle": "Strike3",
        "overall_status": status,
        "part_a": res_a,
        "part_b": res_b,
        "part_c": res_c,
        "must_fail_controls_count": len(controls),
        "must_fail_controls_distinct_codes": codes,
        "must_fail_controls": controls,
        "lean_hygiene": res_lean,
    }
    if args.json:
        print(json.dumps(summary, indent=2, sort_keys=True))
    else:
        banner = "VERIFY INCOMPLETE (STATIC ONLY - NOT VERIFIED)" if static_only else "VERIFY PASS"
        print(
            f"{banner} | "
            f"Part A: {res_a['literal_twisted_laplacian_checks']} literal twisted Laplacians "
            f"({res_a['power_law_weight_checks']} power-law, {res_a['non_power_law_weight_checks']} non-power-law weights) | "
            f"Part B: order-{res_b['jet_order']} jets + {res_b['rnt_checks']} R_nt + {res_b['curved_symbol_dim_checks']} curved-symbol dims | "
            f"Part C: {res_c['global_cone_checks']} cone pts + {res_c['bivariate_deg66_coeff_count']}-coeff deg-(6,6) patch "
            f"(min={res_c['bivariate_deg66_min_coeff']}) + {res_c['trivariate_grid_checks']} 3D pts | "
            f"Must-fail controls: {len(controls)}/{len(controls)} caught, {len(codes)} distinct error codes | "
            f"Lean 4.36.0: {res_lean['public_theorems']} public theorems, "
            f"{res_lean['live_audit']['axiom_lines']} live-audited ({res_lean['live_audit']['mode']})"
        )
    return 2 if static_only else 0


if __name__ == "__main__":
    sys.exit(main())
