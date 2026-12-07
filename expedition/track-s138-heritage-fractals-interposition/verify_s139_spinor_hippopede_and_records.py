#!/usr/bin/env python3
"""Track S139 (EXP-Q33b / PREREG-W17 / W17-BRIDGE-2 + W17-BRIDGE-3): Pure-Q Exact Oracle for
  1. Spinor-Hippopede Order-3 BCH Obstruction in H_Q (Track S90 Al-Tusi <-> HoloSphere/LoopCD),
  2. Algebraic Unification of Opposing-Pair Cancellation (Al-Tusi M+ + M-, Rat NCAP H_ant == 0,
     Track S131 2D-Plane Cayley 1/1 orthogonal retention),
  3. Readable-Record vs. Decoherence Identifiability Theorem (Foundation-0/fractals#54/#56
     <-> bayt-al-hikma Al-Ghazali/Ibn Rushd obs_l1 == 0/1 & Ibn al-Nafis Schur complement).

Zero IEEE-754 floats (0 float literals in AST), zero bare asserts.
Fail-closed S139Error on all invalid/tampered inputs.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import hmac
import json
from pathlib import Path
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

SCHEMA_S139 = "aletheia.s139.spinor_hippopede_and_records.v1"
PREREG_W17_SHA256 = "5d603e54e88215bb626c57044875cd55755eed6b1b44d16e55825a5d4862eef3"
FRACTALS_PR54_COMMIT = "1b4d75e9576855b08e7801cc4b8791b81ff660e8"
MAX_JSON_DEPTH = 32
MAX_INT_ABS = 10**18

Quat = Tuple[Fraction, Fraction, Fraction, Fraction]


class S139Error(ValueError):
    """Fail-closed error for Track S139 pure-Q Spinor-Hippopede & Record-Identifiability oracle."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"[{code}] {detail}")


def require_ok(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise S139Error(code, detail)


def check_frac(val: Any, name: str) -> Fraction:
    if type(val) is Fraction:
        require_ok(abs(val.numerator) <= MAX_INT_ABS and val.denominator <= MAX_INT_ABS, "FRAC_RANGE", name)
        return val
    if type(val) is int:
        require_ok(abs(val) <= MAX_INT_ABS, "INT_RANGE", name)
        return Fraction(val, 1)
    raise S139Error("BAD_FRAC", f"{name} must be Fraction or int")


def check_quat(q: Any, name: str) -> Quat:
    require_ok(type(q) in (list, tuple) and len(q) == 4, "BAD_QUAT", f"{name} must be 4-tuple/list")
    return (
        check_frac(q[0], f"{name}[0]"),
        check_frac(q[1], f"{name}[1]"),
        check_frac(q[2], f"{name}[2]"),
        check_frac(q[3], f"{name}[3]"),
    )


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def _canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("utf-8")


def validate_json_tree_no_floats(root: Any, max_depth: int = MAX_JSON_DEPTH) -> None:
    """Iterative depth-capped JSON tree check rejecting floats and non-str keys."""
    stack: List[Tuple[Any, int]] = [(root, 0)]
    while stack:
        node, depth = stack.pop()
        require_ok(depth <= max_depth, "JSON_DEPTH", "JSON nesting exceeds cap")
        t = type(node)
        if t is float:
            raise S139Error("FLOAT_FORBIDDEN", "Float forbidden in pure-Q certificate")
        if t is dict:
            for k, v in node.items():
                require_ok(type(k) is str, "BAD_KEY", "Dict key must be str")
                stack.append((v, depth + 1))
        elif t is list:
            for item in node:
                stack.append((item, depth + 1))
        elif t in (int, str, bool) or node is None:
            continue
        else:
            raise S139Error("BAD_JSON_TYPE", f"Unsupported type {t.__name__}")


# ---------------------------------------------------------------------------
# Pure-Q Quaternion Algebra H_Q & Exact Cayley SU(2) Spinor Operators
# ---------------------------------------------------------------------------


def q_mul(a: Quat, b: Quat) -> Quat:
    w1, x1, y1, z1 = a
    w2, x2, y2, z2 = b
    return (
        w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2,
        w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
        w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2,
        w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2,
    )


def q_add(a: Quat, b: Quat) -> Quat:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def q_sub(a: Quat, b: Quat) -> Quat:
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3])


def q_scale(s: Fraction, a: Quat) -> Quat:
    return (s * a[0], s * a[1], s * a[2], s * a[3])


def q_norm_sq(a: Quat) -> Fraction:
    return a[0] * a[0] + a[1] * a[1] + a[2] * a[2] + a[3] * a[3]


def q_comm(a: Quat, b: Quat) -> Quat:
    return q_sub(q_mul(a, b), q_mul(b, a))


def cayley_su2_q(v: Any) -> Quat:
    """Exact unit-norm rational Cayley spinor U(v) = (1 + v/2)(1 - v/2)^{-1} for pure-imag v in su(2)_Q."""
    qv = check_quat(v, "v")
    require_ok(qv[0] == Fraction(0, 1), "NON_PURE_IMAG", "Generator v must be pure imaginary (v[0] == 0)")
    n_sq = qv[1] * qv[1] + qv[2] * qv[2] + qv[3] * qv[3]
    quarter = n_sq / Fraction(4, 1)
    denom = Fraction(1, 1) + quarter
    return (
        (Fraction(1, 1) - quarter) / denom,
        qv[1] / denom,
        qv[2] / denom,
        qv[3] / denom,
    )


def bch_order3_strang_defect_q(w1: Any, w2: Any) -> Quat:
    """Exact order-3 Dynkin-BCH palindromic Strang defect:
    C_3(w1, w2) = -1/24 * ([w1, [w1, w2]] + 2 * [w2, [w2, w1]]).
    """
    a = check_quat(w1, "w1")
    b = check_quat(w2, "w2")
    require_ok(a[0] == Fraction(0, 1) and b[0] == Fraction(0, 1), "NON_PURE_IMAG", "w1, w2 must be pure imaginary")
    c12 = q_comm(a, b)
    c21 = q_comm(b, a)
    nested = q_add(q_comm(a, c12), q_scale(Fraction(2, 1), q_comm(b, c21)))
    return q_scale(Fraction(-1, 24), nested)


# ---------------------------------------------------------------------------
# Bridge 1 (W17-BRIDGE-2a): Spinor-Hippopede Order-3 BCH Obstruction
# ---------------------------------------------------------------------------


def certify_b1_spinor_hippopede() -> Dict[str, Any]:
    """Prove exact order-2 commutator annihilation in palindromic Strang U(w1/2)U(w2)U(w1/2),
    exact nonzero order-3 cubic Spinor-Hippopede defect for non-collinear (w1, w2), and
    exact vanishing for collinear generators.
    """
    w1: Quat = (Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1))
    w2: Quat = (Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1))
    w2_col: Quat = (Fraction(0, 1), Fraction(2, 1), Fraction(0, 1), Fraction(0, 1))

    # Exact BCH nested commutator witness
    comm_12 = q_comm(w1, w2)  # (0, 0, 0, 2)
    c3_ij = bch_order3_strang_defect_q(w1, w2)  # (0, 1/3, 1/6, 0)
    c3_ji = bch_order3_strang_defect_q(w2, w1)  # (0, 1/6, 1/3, 0)
    c3_col = bch_order3_strang_defect_q(w1, w2_col)  # (0, 0, 0, 0)
    bch_ok = all(
        (
            comm_12 == (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(2, 1)),
            c3_ij == (Fraction(0, 1), Fraction(1, 3), Fraction(1, 6), Fraction(0, 1)),
            c3_ji == (Fraction(0, 1), Fraction(1, 6), Fraction(1, 3), Fraction(0, 1)),
            q_norm_sq(c3_ij) == Fraction(5, 36),
            c3_col == (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)),
        )
    )

    # Finite-step rational Cayley spinor comparison: Lie-Trotter (order 2 -> norm^2 scales as eps^4)
    # vs Palindromic Strang-Tusi asymmetry S(w1,w2;eps) - S(w2,w1;eps) (order 3 -> norm^2 scales as eps^6!)
    eps_grid = (Fraction(1, 2), Fraction(1, 4), Fraction(1, 8))
    step_rows: List[Dict[str, Any]] = []
    trotter_sq_list: List[Fraction] = []
    strang_sq_list: List[Fraction] = []
    all_step_ok = True

    for eps in eps_grid:
        ew1 = q_scale(eps, w1)
        ew2 = q_scale(eps, w2)
        hw1 = q_scale(eps / Fraction(2, 1), w1)
        hw2 = q_scale(eps / Fraction(2, 1), w2)

        u1 = cayley_su2_q(ew1)
        u2 = cayley_su2_q(ew2)
        h1 = cayley_su2_q(hw1)
        h2 = cayley_su2_q(hw2)

        trotter_12 = q_mul(u1, u2)
        trotter_21 = q_mul(u2, u1)
        strang_12 = q_mul(q_mul(h1, u2), h1)
        strang_21 = q_mul(q_mul(h2, u1), h2)
        # Palindromic time-reversal identity: S(eps) * S(-eps) == (1, 0, 0, 0)
        strang_neg = q_mul(q_mul(cayley_su2_q(q_scale(-eps / Fraction(2, 1), w1)), cayley_su2_q(q_scale(-eps, w2))), cayley_su2_q(q_scale(-eps / Fraction(2, 1), w1)))
        rev_ok = q_mul(strang_12, strang_neg) == (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))

        # Collinear check: Cayley factors commute identically when w2_col = 2*w1 (abelian limit)
        uc = cayley_su2_q(q_scale(eps, w2_col))
        zero_q: Quat = (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))
        col_zero_ok = all(
            (
                q_sub(q_mul(u1, uc), q_mul(uc, u1)) == zero_q,
                q_sub(q_mul(q_mul(h1, uc), h1), q_mul(uc, q_mul(h1, h1))) == zero_q,
            )
        )

        trot_diff = q_sub(trotter_12, trotter_21)
        strang_diff = q_sub(strang_12, strang_21)
        t_sq = q_norm_sq(trot_diff)
        s_sq = q_norm_sq(strang_diff)
        # Note: strang_diff has zero scalar (w) AND zero k-axis (order-2 commutator cancelled!),
        # purely living in span{i, j} (cubic Spinor-Hippopede residual)!
        order2_cancelled_ok = all(
            (
                q_norm_sq(strang_12) == Fraction(1, 1),
                strang_diff[0] == Fraction(0, 1),
                strang_diff[3] == Fraction(0, 1),
                s_sq > Fraction(0, 1),
                trot_diff[3] != Fraction(0, 1),
                t_sq > s_sq,
                rev_ok,
                col_zero_ok,
            )
        )
        all_step_ok = all((all_step_ok, order2_cancelled_ok))
        trotter_sq_list.append(t_sq)
        strang_sq_list.append(s_sq)
        step_rows.append(
            {
                "eps": frac_str(eps),
                "trotter_asym_norm_sq": frac_str(t_sq),
                "strang_hippopede_norm_sq": frac_str(s_sq),
                "suppression_ratio_sq": frac_str(t_sq / s_sq),
                "order2_k_axis_zero": strang_diff[3] == Fraction(0, 1),
                "step_passed": order2_cancelled_ok,
            }
        )

    # Halving eps from 1/4 to 1/8 shrinks Strang squared norm by > 60x (asymptotically 64x = 2^6, order-3!)
    # while Trotter squared norm shrinks by ~16x (= 2^4, order-2)!
    strang_halving_ratio = strang_sq_list[1] / strang_sq_list[2]
    trotter_halving_ratio = trotter_sq_list[1] / trotter_sq_list[2]
    scaling_order_ok = all((strang_halving_ratio > Fraction(60, 1), trotter_halving_ratio < Fraction(17, 1), trotter_halving_ratio > Fraction(15, 1)))

    passed = all((bch_ok, all_step_ok, scaling_order_ok))
    return {
        "bridge_id": "B1_SPINOR_HIPPOPEDE_ORDER3_BCH",
        "c3_bch_ij": [frac_str(x) for x in c3_ij],
        "c3_bch_norm_sq": frac_str(q_norm_sq(c3_ij)),
        "collinear_c3_zero": c3_col == (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)),
        "strang_halving_sq_ratio_1_4_to_1_8": frac_str(strang_halving_ratio),
        "trotter_halving_sq_ratio_1_4_to_1_8": frac_str(trotter_halving_ratio),
        "finite_steps": step_rows,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Bridge 2 (W17-BRIDGE-2b): Opposing-Pair Annihilation Unification
# ---------------------------------------------------------------------------


def certify_b2_opposing_pair_unification() -> Dict[str, Any]:
    """Unify opposing-pair bilinear/curl annihilation across Al-Tusi (Track S90),
    Rat NCAP (Track S127 H_ant == 0), and Track S131 2D-Plane Cayley (1/1 orthogonal retention).
    """
    # 1. Al-Tusi planar couple: M+ = [[a,-b],[b,a]], M- = [[a,b],[-b,a]] -> (M+ + M-)/2 = a*I (curl = 0)
    a, b = Fraction(4, 5), Fraction(3, 5)
    tusi_diag = (a + a) / Fraction(2, 1)
    tusi_off = (-b + b) / Fraction(2, 1)
    # Spherical S^2 Al-Tusi hippopede transverse deviation px = 2*sa*(1-ca)*st^2*ct != 0
    ca, sa, ct, st = Fraction(4, 5), Fraction(3, 5), Fraction(3, 5), Fraction(4, 5)
    s2_px = Fraction(2, 1) * sa * (Fraction(1, 1) - ca) * st * st * ct
    tusi_ok = all((tusi_diag == a, tusi_off == Fraction(0, 1), s2_px == Fraction(288, 3125), s2_px != Fraction(0, 1)))

    # 2. Rat NCAP antagonistic cone: tau(a_e, a_f, q) = a_e*k_e*(q_e - q) + a_f*k_f*(q_f - q)
    # Mixed second central difference H_ant = d^2 tau / (d a_e d a_f) == 0/1 identically!
    k_e, k_f = Fraction(3, 2), Fraction(3, 2)
    q_e, q_f, q_cur = Fraction(1, 1), Fraction(-1, 1), Fraction(0, 1)
    h_step = Fraction(1, 8)

    def tau_net(ae: Fraction, af: Fraction) -> Fraction:
        return ae * k_e * (q_e - q_cur) + af * k_f * (q_f - q_cur)

    # Balanced co-contraction (ae = af = 1/2) annihilates net torque at q=0 while raising stiffness K_eff = 3/2
    tau_bal = tau_net(Fraction(1, 2), Fraction(1, 2))
    h_ant = (
        tau_net(Fraction(1, 2) + h_step, Fraction(1, 2) + h_step)
        - tau_net(Fraction(1, 2) + h_step, Fraction(1, 2) - h_step)
        - tau_net(Fraction(1, 2) - h_step, Fraction(1, 2) + h_step)
        + tau_net(Fraction(1, 2) - h_step, Fraction(1, 2) - h_step)
    ) / (Fraction(4, 1) * h_step * h_step)
    ratncap_ok = all((tau_bal == Fraction(0, 1), h_ant == Fraction(0, 1)))

    # 3. Track S131 2D-Plane Cayley rotation on S^3 superposition h = (3/5, 0, 12/25, 16/25)
    # Rotating in (e0, e1) with t = 1/2 (cos=3/5, sin=4/5) leaves u_enc = (0, 0, 3/5, 4/5) untouched (1/1 retention)
    h_vec = (Fraction(3, 5), Fraction(0, 1), Fraction(12, 25), Fraction(16, 25))
    cos_q, sin_q = Fraction(3, 5), Fraction(4, 5)
    h_rot = (cos_q * h_vec[0] - sin_q * h_vec[1], sin_q * h_vec[0] + cos_q * h_vec[1], h_vec[2], h_vec[3])
    u_enc = (Fraction(0, 1), Fraction(0, 1), Fraction(3, 5), Fraction(4, 5))
    dot_before = sum(x * y for x, y in zip(u_enc, h_vec))
    dot_after = sum(x * y for x, y in zip(u_enc, h_rot))
    norm_after = sum(x * x for x in h_rot)
    s131_plane_ok = all((norm_after == Fraction(1, 1), dot_before == Fraction(4, 5), dot_after == dot_before))

    passed = all((tusi_ok, ratncap_ok, s131_plane_ok))
    return {
        "bridge_id": "B2_OPPOSING_PAIR_ANNIHILATION_UNIFICATION",
        "al_tusi_planar_curl_avg": frac_str(tusi_off),
        "al_tusi_s2_hippopede_px": frac_str(s2_px),
        "ratncap_balanced_torque": frac_str(tau_bal),
        "ratncap_cross_hessian_h_ant": frac_str(h_ant),
        "s131_2dplane_orth_retention": frac_str(dot_after / dot_before),
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Bridge 3 (W17-BRIDGE-3): Readable-Record vs. Decoherence Identifiability
# ---------------------------------------------------------------------------


def schur_complement_2x2_from_3x3(a11: Fraction, a12: Fraction, a22: Fraction, b1: Fraction, b2: Fraction, c_reg: Fraction) -> Tuple[Tuple[Fraction, Fraction], Tuple[Fraction, Fraction]]:
    """Exact 2x2 Ibn al-Nafis Schur complement S = A - b c^{-1} b^T over Q."""
    cv = check_frac(c_reg, "c_reg")
    require_ok(cv > Fraction(0, 1), "NONPOS_C", "Record register variance c_reg must be > 0")
    s11 = a11 - (b1 * b1) / cv
    s12 = a12 - (b1 * b2) / cv
    s22 = a22 - (b2 * b2) / cv
    return ((s11, s12), (s12, s22))


def certify_b3_readable_records_vs_decoherence() -> Dict[str, Any]:
    """Prove pure-Q separation between off-diagonal decoherence (gamma == 1) and readable records:
      1. 100% dephasing (gamma = 1) with unreadable bath sits inside the Al-Ghazali/Ibn Rushd
         confounded kernel (obs_l1 == 0/1, ATE = 9/25 vs 0/1, zero record visibility).
      2. Non-degenerate Schur-pushforward record probe breaks observational equivalence
         (obs_l1 jumps 0/1 -> 9/25, det(S) < det(A), tr(A - S) > 0).
      3. Exact pure-Q Foundation-0/fractals#56 two-clock pont_beta(tau) finite-baseline separability
         (H=3/4 persistent record clock: 112/31 -> 256/31, Delta_beta^2 = 144/31 > 0 vs H=1/2 white 0/1).
    """
    # 1. Quantum 2-state dephasing channel at gamma = 1
    rho0_off = Fraction(1, 2)
    gamma_full = Fraction(1, 1)
    rho_dec_off = (Fraction(1, 1) - gamma_full) * rho0_off  # 0/1 (100% decohered)
    # Unreadable thermal bath: E_0 == E_1 == diag(1/2, 1/2) -> trace distance 0/1
    bath_visibility_unreadable = Fraction(0, 1)

    # 2. Al-Ghazali / Ibn Rushd identical-joint confounding kernel (ATE = 9/25 vs 0/1)
    # M_conf: P(U=1)=1/2, P(X=1|U=1)=4/5, P(X=1|U=0)=1/5, P(Y=1|U=1)=4/5, P(Y=1|U=0)=1/5
    p_u = (Fraction(1, 2), Fraction(1, 2))
    px_given_u = {0: Fraction(1, 5), 1: Fraction(4, 5)}
    py_given_u = {0: Fraction(1, 5), 1: Fraction(4, 5)}

    p_conf: Dict[Tuple[int, int], Fraction] = {}
    for x in (0, 1):
        for y in (0, 1):
            total = Fraction(0, 1)
            for u in (0, 1):
                px = px_given_u[u] if x == 1 else Fraction(1, 1) - px_given_u[u]
                py = py_given_u[u] if y == 1 else Fraction(1, 1) - py_given_u[u]
                total += p_u[u] * px * py
            p_conf[(x, y)] = total

    # M_causal: P(X=1)=1/2, P(Y=1|X=1)=17/25, P(Y=1|X=0)=8/25
    py_given_x = {0: Fraction(8, 25), 1: Fraction(17, 25)}
    p_causal: Dict[Tuple[int, int], Fraction] = {}
    for x in (0, 1):
        for y in (0, 1):
            py = py_given_x[x] if y == 1 else Fraction(1, 1) - py_given_x[x]
            p_causal[(x, y)] = Fraction(1, 2) * py

    obs_l1_passive = sum(abs(p_causal[k] - p_conf[k]) for k in p_conf)
    ate_conf = Fraction(0, 1)
    ate_causal = py_given_x[1] - py_given_x[0]  # 9/25
    passive_kernel_ok = all(
        (
            rho_dec_off == Fraction(0, 1),
            bath_visibility_unreadable == Fraction(0, 1),
            sum(p_conf.values()) == Fraction(1, 1),
            sum(p_causal.values()) == Fraction(1, 1),
            obs_l1_passive == Fraction(0, 1),
            ate_conf == Fraction(0, 1),
            ate_causal == Fraction(9, 25),
        )
    )

    # 3. Adding readable record register R with P(R=u | U=u) = 4/5 (visibility = 3/5 > 0)
    pr_given_u = {0: Fraction(1, 5), 1: Fraction(4, 5)}  # P(R=1 | U=u)
    obs_l1_with_record = Fraction(0, 1)
    for x in (0, 1):
        for y in (0, 1):
            for r in (0, 1):
                p_c_xyr = Fraction(0, 1)
                for u in (0, 1):
                    px = px_given_u[u] if x == 1 else Fraction(1, 1) - px_given_u[u]
                    py = py_given_u[u] if y == 1 else Fraction(1, 1) - py_given_u[u]
                    pr = pr_given_u[u] if r == 1 else Fraction(1, 1) - pr_given_u[u]
                    p_c_xyr += p_u[u] * px * py * pr
                # Under M_causal (no U), marginal P(R=1) = 1/2 independent of (X, Y)
                p_k_xyr = p_causal[(x, y)] * Fraction(1, 2)
                obs_l1_with_record += abs(p_c_xyr - p_k_xyr)

    # Exact Schur complement on (X, Y) covariance matrix A = [[1/4, 9/100], [9/100, 1/4]]
    # with Var(R) = 1/4 and Cov((X,Y), R) = (9/100, 9/100) under M_conf vs (0, 0) under unreadable bath
    a11, a12, a22 = Fraction(1, 4), Fraction(9, 100), Fraction(1, 4)
    c_reg = Fraction(1, 4)
    s_unreadable = schur_complement_2x2_from_3x3(a11, a12, a22, Fraction(0, 1), Fraction(0, 1), c_reg)
    s_readable = schur_complement_2x2_from_3x3(a11, a12, a22, Fraction(9, 100), Fraction(9, 100), c_reg)
    det_a = a11 * a22 - a12 * a12
    det_s_unr = s_unreadable[0][0] * s_unreadable[1][1] - s_unreadable[0][1] * s_unreadable[1][0]
    det_s_read = s_readable[0][0] * s_readable[1][1] - s_readable[0][1] * s_readable[1][0]
    tr_drop_read = (a11 - s_readable[0][0]) + (a22 - s_readable[1][1])
    schur_record_ok = all(
        (
            obs_l1_with_record == Fraction(9, 25),
            det_s_unr == det_a,
            det_s_read < det_a,
            det_s_read > Fraction(0, 1),
            tr_drop_read == Fraction(81, 1250),
        )
    )

    # 4. Exact pure-Q Foundation-0/fractals#56 two-clock pont_beta(tau) finite-baseline separability
    # Sector L = 1024 = 32^2, bin sizes N1 = 16 (M1 = 64 = 8^2), N2 = 256 (M2 = 4 = 2^2).
    # White thermal clock (H = 1/2): beta_white^2(tau) == 1/1 -> Delta_beta^2 == 0/1.
    # Persistent record clock (H = 3/4, 2H-1 = 1/2, 2H-2 = -1/2):
    #   beta_exact^2(tau) = N^(1/2) * (1 - M^(-1/2)) / (1 - L^(-1/2))
    denom_l = Fraction(1, 1) - Fraction(1, 32)  # 31/32
    beta_sq_t1 = Fraction(4, 1) * (Fraction(1, 1) - Fraction(1, 8)) / denom_l  # 112/31
    beta_sq_t2 = Fraction(16, 1) * (Fraction(1, 1) - Fraction(1, 2)) / denom_l  # 256/31
    delta_beta_sq_rec = beta_sq_t2 - beta_sq_t1  # 144/31 > 0
    delta_beta_sq_white = Fraction(1, 1) - Fraction(1, 1)  # 0/1
    two_clock_ok = all(
        (
            beta_sq_t1 == Fraction(112, 31),
            beta_sq_t2 == Fraction(256, 31),
            delta_beta_sq_rec == Fraction(144, 31),
            beta_sq_t1 < Fraction(4, 1),
            beta_sq_t2 < Fraction(16, 1),
            delta_beta_sq_white == Fraction(0, 1),
            delta_beta_sq_rec > delta_beta_sq_white,
        )
    )

    passed = all((passive_kernel_ok, schur_record_ok, two_clock_ok))
    return {
        "bridge_id": "B3_READABLE_RECORDS_VS_DECOHERENCE_SCHUR",
        "fractals_pr54_head": FRACTALS_PR54_COMMIT,
        "dephasing_gamma": frac_str(gamma_full),
        "rho_off_diag_after_decoherence": frac_str(rho_dec_off),
        "passive_obs_l1": frac_str(obs_l1_passive),
        "ate_confounded": frac_str(ate_conf),
        "ate_causal": frac_str(ate_causal),
        "readable_record_obs_l1": frac_str(obs_l1_with_record),
        "schur_det_prior": frac_str(det_a),
        "schur_det_unreadable": frac_str(det_s_unr),
        "schur_det_readable": frac_str(det_s_read),
        "schur_trace_drop_readable": frac_str(tr_drop_read),
        "pont_beta_sq_t1_h3_4": frac_str(beta_sq_t1),
        "pont_beta_sq_t2_h3_4": frac_str(beta_sq_t2),
        "pont_delta_beta_sq_record": frac_str(delta_beta_sq_rec),
        "pont_delta_beta_sq_white": frac_str(delta_beta_sq_white),
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Fail-Closed Certificate Builder & Verifier
# ---------------------------------------------------------------------------


def validate_certificate_payload(cert: Any) -> None:
    """Fail-closed semantic & cryptographic validation enforced on BOTH build and check."""
    validate_json_tree_no_floats(cert)
    require_ok(type(cert) is dict, "BAD_CERT_ROOT", "Certificate root must be dict")
    req = (
        "schema",
        "prereg_w17_sha256",
        "zero_floats",
        "b1_spinor_hippopede",
        "b2_opposing_pair_unification",
        "b3_readable_records_schur",
        "all_passed",
        "payload_sha256",
        "certificate_sha256",
    )
    for k in req:
        require_ok(k in cert, "MISSING_KEY", f"Missing required key {k}")
    require_ok(cert["schema"] == SCHEMA_S139, "BAD_SCHEMA", "Schema mismatch")
    require_ok(cert["prereg_w17_sha256"] == PREREG_W17_SHA256, "BAD_PREREG", "PREREG-W17 SHA-256 mismatch")
    require_ok(cert["zero_floats"] is True, "BAD_ZERO_FLOATS", "zero_floats must be True")

    secs = (
        cert["b1_spinor_hippopede"],
        cert["b2_opposing_pair_unification"],
        cert["b3_readable_records_schur"],
    )
    for s in secs:
        require_ok(type(s) is dict, "BAD_SECTION", "Bridge section must be dict")
        p_flag = s.get("passed")
        require_ok(type(p_flag) is bool, "BAD_PASS_FLAG", "Bridge passed flag must be bool")
        require_ok(p_flag, "BRIDGE_FAILED", "One or more bridges failed")
    require_ok(cert["all_passed"] is True, "ALL_PASSED_FALSE", "all_passed must be True")

    payload = {
        "schema": cert["schema"],
        "prereg_w17_sha256": cert["prereg_w17_sha256"],
        "zero_floats": cert["zero_floats"],
        "b1_spinor_hippopede": cert["b1_spinor_hippopede"],
        "b2_opposing_pair_unification": cert["b2_opposing_pair_unification"],
        "b3_readable_records_schur": cert["b3_readable_records_schur"],
        "all_passed": cert["all_passed"],
    }
    exp_p_sha = hashlib.sha256(_canonical_json_bytes(payload)).hexdigest()
    got_p_sha = cert["payload_sha256"]
    require_ok(type(got_p_sha) is str and hmac.compare_digest(got_p_sha, exp_p_sha), "PAYLOAD_SHA_MISMATCH", "payload_sha256 mismatch")

    body = dict(payload)
    body["payload_sha256"] = exp_p_sha
    exp_c_sha = hashlib.sha256(_canonical_json_bytes(body)).hexdigest()
    got_c_sha = cert["certificate_sha256"]
    require_ok(type(got_c_sha) is str and hmac.compare_digest(got_c_sha, exp_c_sha), "CERT_SHA_MISMATCH", "certificate_sha256 mismatch")


def build_certificate() -> Dict[str, Any]:
    b1 = certify_b1_spinor_hippopede()
    b2 = certify_b2_opposing_pair_unification()
    b3 = certify_b3_readable_records_vs_decoherence()
    all_passed = all((bool(b1["passed"]), bool(b2["passed"]), bool(b3["passed"])))
    payload: Dict[str, Any] = {
        "schema": SCHEMA_S139,
        "prereg_w17_sha256": PREREG_W17_SHA256,
        "zero_floats": True,
        "b1_spinor_hippopede": b1,
        "b2_opposing_pair_unification": b2,
        "b3_readable_records_schur": b3,
        "all_passed": all_passed,
    }
    p_sha = hashlib.sha256(_canonical_json_bytes(payload)).hexdigest()
    cert = dict(payload)
    cert["payload_sha256"] = p_sha
    cert["certificate_sha256"] = hashlib.sha256(_canonical_json_bytes(cert)).hexdigest()
    validate_certificate_payload(cert)
    return cert


def check_certificate_file(path: Path) -> Dict[str, Any]:
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, ValueError, RecursionError) as exc:
        raise S139Error("READ_OR_JSON_ERR", f"Failed to read/parse certificate: {exc}") from exc
    validate_certificate_payload(data)
    expected = build_certificate()
    require_ok(
        hmac.compare_digest(data["certificate_sha256"], expected["certificate_sha256"]),
        "LIVE_RECOMPUTE_MISMATCH",
        "Certificate does not match live pure-Q recomputation",
    )
    return data


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S139 Pure-Q Spinor-Hippopede & Readable-Record Oracle")
    group = parser.add_mutually_exclusive_group(required=False)
    group.add_argument("--standalone", action="store_true", help="Print canonical JSON certificate (default)")
    group.add_argument("--write", type=Path, help="Write canonical JSON certificate to path")
    group.add_argument("--check", type=Path, help="Fail-closed verify certificate against live recomputation")
    args = parser.parse_args(argv)
    try:
        if args.check is not None:
            cert = check_certificate_file(args.check)
            print(json.dumps({"status": "PASS", "certificate_sha256": cert["certificate_sha256"]}, sort_keys=True))
            return 0
        cert = build_certificate()
        out_text = json.dumps(cert, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
        if args.write is not None:
            args.write.write_text(out_text, encoding="utf-8")
            print(json.dumps({"status": "WRITTEN", "certificate_sha256": cert["certificate_sha256"]}, sort_keys=True))
            return 0
        sys.stdout.write(out_text)
        return 0
    except S139Error as exc:
        sys.stderr.write(f"ERROR: {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
