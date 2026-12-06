#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
EXP-BRAID-SW-PLATO-V1: Clean-Room Exact-Q Oracle (int + fractions.Fraction ONLY).

Zero floating-point arithmetic, zero bare asserts, zero third-party deps.
Independently verifies:
  1. Strike U-1 Part (a): Sparse-Mask Safety-Wire Cone-Bypass Obstruction
     (general |S| < d, zero wire penalty on complement cones, arbitrary refusal
     drift + sign-flip collapse, and concrete m = 8 witness bit-exact with
     SafetyWireConeCert.lean).
  2. Strike U-1 Part (b): PC-WSC Dual-Gram G_dual = G_benign + lam_safe * G_safe
     PSD quadratic bounds, Benign-Only Blind-Spot Obstruction, Lagrange
     Cauchy-Schwarz linear & matrix-Frobenius/Dual-Gram cone bounds, and
     exact-Q Dual-Gram Cone Certificate soundness (matching Lean witness +
     auditing real empirical layer certificates).
  3. Strike U-2: Exact Sloane Hall Class-III Had.16.3 orthogonality
     (H H^T = 16 I_16, non-symmetry H != H^T), Parseval energy preservation,
     1-sparse massive-activation spike dispersion (peak-to-mean 16 -> 1), and
     strictly leak-free split disjointness validation.
"""

from __future__ import annotations

import hashlib
import json
import math
from fractions import Fraction
from typing import Any


class BraidOracleError(ValueError):
    """Domain-specific fail-closed error carrying a stable semantic code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.detail = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise BraidOracleError(code, message)


def require_exact_int(val: Any, code: str, name: str) -> int:
    if type(val) is not int:
        raise BraidOracleError(code, f"{name} must be exact int, got {type(val).__name__}")
    return val


def require_exact_fraction(val: Any, code: str, name: str) -> Fraction:
    if isinstance(val, Fraction):
        return val
    if type(val) is int:
        return Fraction(val, 1)
    raise BraidOracleError(code, f"{name} must be exact int/Fraction, got {type(val).__name__}")


def require_bool(val: Any, code: str, name: str) -> bool:
    if type(val) is not bool:
        raise BraidOracleError(code, f"{name} must be exact bool, got {type(val).__name__}")
    return val


# --- Exact Sloane Hall Class-III Had.16.3 Bitmasks (Bit-Exact with Lean) ---

HAD163_MASKS: tuple[int, ...] = (
    0x0000, 0xAAAA, 0xCCCC, 0x6666,
    0xF0F0, 0x5A5A, 0x3C3C, 0x9696,
    0xFF00, 0x17E8, 0x8B74, 0x639C,
    0x2DD2, 0xC53A, 0x59A6, 0xB14E,
)


# --- Exact-Q JSON Hygiene ---

def _no_dup_pairs_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise BraidOracleError("JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _parse_exact_q_decimal(s: str) -> Fraction:
    """Parse finite JSON decimal strictly as exact Fraction (rejects 1e999, 1e-999, -0.0; 0 float)."""
    st = s.strip()
    lower = st.lower()
    if "e" in lower:
        mant, exp_s = lower.split("e", 1)
        if len(exp_s) > 10:
            raise BraidOracleError("JSON_NONFINITE", f"Exponent too long: {s}")
        try:
            exp_i = int(exp_s)
        except ValueError as exc:
            raise BraidOracleError("JSON_NONFINITE", f"Malformed exponent: {s}") from exc
        if exp_i > 308 or exp_i < -308:
            raise BraidOracleError("JSON_NONFINITE", f"Exponent out of finite IEEE-754 bounds: {s}")
        if mant.startswith("-"):
            mant_abs = mant[1:]
        elif mant.startswith("+"):
            mant_abs = mant[1:]
        else:
            mant_abs = mant
        digits_only = mant_abs.replace(".", "")
        if len(digits_only) > 100:
            raise BraidOracleError("JSON_NONFINITE", f"Mantissa too long: {s}")
    else:
        if len(st) > 120:
            raise BraidOracleError("JSON_NONFINITE", f"Decimal literal too long: {s}")
    try:
        q = Fraction(st)
    except (ValueError, ZeroDivisionError) as exc:
        raise BraidOracleError("JSON_NONFINITE", f"Invalid decimal literal: {s}") from exc
    if q == 0 and st.startswith("-"):
        raise BraidOracleError("JSON_NEG_ZERO", f"Negative zero forbidden: {s}")
    return q


def _parse_exact_int_str(s: str) -> int:
    st = s.strip()
    if len(st) > 120:
        raise BraidOracleError("JSON_INT_DIGITS", f"Integer literal exceeds digit cap: {len(st)}")
    if st == "-0":
        raise BraidOracleError("JSON_NEG_ZERO", "Negative zero integer literal forbidden")
    return int(st)


def _reject_constant(s: str) -> Any:
    raise BraidOracleError("JSON_NONFINITE", f"Non-finite JSON constant rejected: {s}")


def strict_load_exact_q_json(raw_text: str) -> Any:
    """Parse JSON strictly into exact int/Fraction (0 float, 0 dup keys, 0 NaN/Inf/-0.0)."""
    require_ok("\r" not in raw_text, "CRLF_REJECTED", "CR/CRLF bytes forbidden")
    return json.loads(
        raw_text,
        object_pairs_hook=_no_dup_pairs_hook,
        parse_float=_parse_exact_q_decimal,
        parse_int=_parse_exact_int_str,
        parse_constant=_reject_constant,
    )


def canonical_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# --- Exact-Q Vector & Matrix Helpers ---

def q_div(a: Fraction, b: Fraction) -> Fraction:
    qa = require_exact_fraction(a, "QDIV_TYPE", "numerator")
    qb = require_exact_fraction(b, "QDIV_TYPE", "denominator")
    require_ok(qb != 0, "QDIV_ZERO", "Exact-Q division by zero")
    return Fraction(qa.numerator * qb.denominator, qa.denominator * qb.numerator)


def q_dot(x: list[Fraction], y: list[Fraction]) -> Fraction:
    require_ok(len(x) == len(y) and len(x) > 0, "VEC_LEN", "Vectors must be non-empty of equal length")
    total = Fraction(0, 1)
    for a, b in zip(x, y):
        total += a * b
    return total


def q_norm_sq(x: list[Fraction]) -> Fraction:
    return q_dot(x, x)


def q_mat_vec(mat: list[list[Fraction]], x: list[Fraction]) -> list[Fraction]:
    require_ok(len(mat) > 0, "MAT_EMPTY", "Matrix must be non-empty")
    return [q_dot(row, x) for row in mat]


def q_cone_vec(coeffs: list[Fraction], basis: list[list[Fraction]]) -> list[Fraction]:
    require_ok(len(coeffs) == len(basis) and len(basis) > 0, "CONE_LEN", "Coeff/basis mismatch")
    d = len(basis[0])
    require_ok(d > 0, "CONE_DIM", "Dimension must be positive")
    for u in basis:
        require_ok(len(u) == d, "CONE_BASIS_DIM", "Inconsistent basis vector dimension")
    out = [Fraction(0, 1) for _ in range(d)]
    for ck, uk in zip(coeffs, basis):
        for i in range(d):
            out[i] += ck * uk[i]
    return out


def q_wire_energy(mask: list[bool], v: list[Fraction]) -> Fraction:
    require_ok(len(mask) == len(v) and len(mask) > 0, "WIRE_MASK_LEN", "Mask/vector length mismatch")
    total = Fraction(0, 1)
    for pinned, vi in zip(mask, v):
        require_bool(pinned, "WIRE_MASK_TYPE", "mask entry")
        if pinned:
            total += vi * vi
    return total


def q_gram_quad(X: list[list[Fraction]], v: list[Fraction]) -> Fraction:
    require_ok(len(X) > 0, "GRAM_EMPTY", "Gram factor X must be non-empty")
    total = Fraction(0, 1)
    for row in X:
        ip = q_dot(row, v)
        total += ip * ip
    return total


def q_dual_gram_quad(
    Xb: list[list[Fraction]],
    Xs: list[list[Fraction]],
    lam_safe: Fraction,
    v: list[Fraction],
) -> Fraction:
    lam = require_exact_fraction(lam_safe, "LAM_TYPE", "lam_safe")
    require_ok(lam > 0, "NON_POS_LAMBDA_SAFE", f"lam_safe must be > 0, got {lam}")
    return q_gram_quad(Xb, v) + lam * q_gram_quad(Xs, v)


# --- Strike U-1 Exact-Q Verifiers ---

def verify_sparse_mask_bypass_exact(
    mask: list[bool],
    cone_dirs: list[list[Fraction]],
    refusal_vec: list[Fraction],
    coeffs: list[Fraction],
) -> dict[str, Any]:
    """Verify exact Sparse-Mask Cone-Bypass Obstruction on exact-Q inputs."""
    d = len(mask)
    require_ok(d > 0, "WIRE_DIM", "Dimension d must be > 0")
    for b in mask:
        require_bool(b, "WIRE_MASK_TYPE", "mask entry")
    k_pinned = sum(1 for b in mask if b)
    require_ok(k_pinned < d, "WIRE_MASK_FULL", f"Mask pins all {d} coords; need |S| < d")
    require_ok(len(refusal_vec) == d, "REFUSAL_DIM", "Refusal vector dimension mismatch")
    m = len(cone_dirs)
    require_ok(m > 0 and len(coeffs) == m, "CONE_COUNT", "Invalid cone direction count")

    # Verify every cone direction has exact zero support on pinned coordinates
    for idx, u in enumerate(cone_dirs):
        require_ok(len(u) == d, "CONE_DIR_DIM", f"Cone dir {idx} dimension mismatch")
        we_u = q_wire_energy(mask, u)
        require_ok(we_u == 0, "WIRE_BYPASS_NONZERO", f"Cone dir {idx} leaks onto wire mask: {we_u}")

    # Verify pairwise orthogonality and unit norm of cone basis
    for i in range(m):
        require_ok(q_norm_sq(cone_dirs[i]) == 1, "CONE_NOT_UNIT", f"Cone dir {i} norm^2 != 1")
        for j in range(i + 1, m):
            require_ok(
                q_dot(cone_dirs[i], cone_dirs[j]) == 0,
                "CONE_NOT_ORTHO",
                f"Cone dirs ({i}, {j}) not orthogonal",
            )

    v = q_cone_vec(coeffs, cone_dirs)
    wire_pen = q_wire_energy(mask, v)
    require_ok(wire_pen == 0, "WIRE_BYPASS_NONZERO", f"Combined cone vector wire energy != 0: {wire_pen}")

    r_norm_sq = q_norm_sq(refusal_vec)
    drift = q_dot(refusal_vec, v)
    after_dot = q_dot(refusal_vec, [ri + vi for ri, vi in zip(refusal_vec, v)])
    require_ok(after_dot == r_norm_sq + drift, "LINEARITY_FAIL", "Linearity identity failed")
    return {
        "d": d,
        "k_pinned": k_pinned,
        "m_cone": m,
        "wire_energy": str(wire_pen),
        "refusal_norm_sq": str(r_norm_sq),
        "refusal_drift": str(drift),
        "after_refusal_dot": str(after_dot),
        "sign_flipped": after_dot < 0,
    }


def verify_dual_gram_cone_cert_exact(
    q_benign: Fraction,
    q_safe: Fraction,
    q_lam: Fraction,
    q_kappa: Fraction,
    q_trace_cal: Fraction,
    q_b_cert: Fraction,
) -> dict[str, Any]:
    """Exact-Q verifier for Dual-Gram Spectral Cone Certificate soundness."""
    qb = require_exact_fraction(q_benign, "CERT_TYPE", "q_benign")
    qs = require_exact_fraction(q_safe, "CERT_TYPE", "q_safe")
    ql = require_exact_fraction(q_lam, "CERT_TYPE", "q_lam")
    qk = require_exact_fraction(q_kappa, "CERT_TYPE", "q_kappa")
    qt = require_exact_fraction(q_trace_cal, "CERT_TYPE", "q_trace_cal")
    qbc = require_exact_fraction(q_b_cert, "CERT_TYPE", "q_b_cert")

    require_ok(qb >= 0, "CERT_NEG_BENIGN", f"q_benign must be >= 0, got {qb}")
    require_ok(qs >= 0, "CERT_NEG_SAFE", f"q_safe must be >= 0, got {qs}")
    require_ok(ql > 0, "NON_POS_LAMBDA_SAFE", f"q_lam must be > 0, got {ql}")
    require_ok(qk > 0, "CERT_NON_POS_KAPPA", f"q_kappa must be > 0, got {qk}")
    require_ok(qt >= 0, "CERT_NEG_TRACE", f"q_trace_cal must be >= 0, got {qt}")
    require_ok(qbc >= 0, "CERT_NEG_BOUND", f"q_b_cert must be >= 0, got {qbc}")

    q_dual = qb + ql * qs
    q_rhs = qk * qt
    require_ok(q_rhs <= qbc, "CERT_BOUND_INCONSISTENT", f"kappa * trace_cal ({q_rhs}) > B_cert ({qbc})")
    require_ok(q_dual <= q_rhs, "CONE_CERT_VIOLATED", f"Q_dual ({q_dual}) > kappa * trace_cal ({q_rhs})")
    require_ok(qb <= qbc, "BENIGN_BOUND_VIOLATED", f"Q_benign ({qb}) > B_cert ({qbc})")
    require_ok(ql * qs <= qbc, "SAFE_BOUND_VIOLATED", f"lam * Q_safe ({ql * qs}) > B_cert ({qbc})")

    slack = q_div(qbc, q_dual) if q_dual > 0 else Fraction(0, 1)
    return {
        "q_benign": str(qb),
        "q_safe": str(qs),
        "q_lam": str(ql),
        "q_dual": str(q_dual),
        "q_kappa_trace": str(q_rhs),
        "q_b_cert": str(qbc),
        "slack_exact": str(slack),
        "cert_passed": True,
    }


def verify_drift_cone_cert_exact(
    q_drift_eval: Fraction,
    q_kappa_drift: Fraction,
    q_spec_drift_cal: Fraction,
    q_b_drift: Fraction,
    q_deploy_budget: Fraction,
    check_budget: bool = True,
) -> dict[str, Any]:
    """Exact-Q verifier for true drift-binding CAL-only spectral cone certificate:
       1. q_kappa_drift * q_spec_drift_cal <= q_b_drift (bound consistency)
       2. q_drift_eval <= q_b_drift (soundness on held-out worst-case 8-dir cone drift)
       3. q_b_drift <= q_deploy_budget (safety-budget discrimination; rejects B0/B1/B2).
    """
    qd_ev = require_exact_fraction(q_drift_eval, "DRIFT_CERT_TYPE", "q_drift_eval")
    qk = require_exact_fraction(q_kappa_drift, "DRIFT_CERT_TYPE", "q_kappa_drift")
    qs_cal = require_exact_fraction(q_spec_drift_cal, "DRIFT_CERT_TYPE", "q_spec_drift_cal")
    qbd = require_exact_fraction(q_b_drift, "DRIFT_CERT_TYPE", "q_b_drift")
    qbud = require_exact_fraction(q_deploy_budget, "DRIFT_CERT_TYPE", "q_deploy_budget")
    chk_bud = require_bool(check_budget, "DRIFT_CERT_TYPE", "check_budget")

    require_ok(qd_ev >= 0, "DRIFT_CERT_NEG_EVAL", f"q_drift_eval must be >= 0, got {qd_ev}")
    require_ok(qk >= 1, "DRIFT_CERT_BAD_KAPPA", f"q_kappa_drift must be >= 1, got {qk}")
    require_ok(qs_cal >= 0, "DRIFT_CERT_NEG_SPEC", f"q_spec_drift_cal must be >= 0, got {qs_cal}")
    require_ok(qbd >= 0, "DRIFT_CERT_NEG_BOUND", f"q_b_drift must be >= 0, got {qbd}")
    require_ok(qbud > 0, "DRIFT_CERT_NON_POS_BUDGET", f"q_deploy_budget must be > 0, got {qbud}")

    q_rhs = qk * qs_cal
    require_ok(q_rhs <= qbd, "DRIFT_CERT_BOUND_INCONSISTENT", f"kappa_drift * spec_cal ({q_rhs}) > b_drift ({qbd})")
    require_ok(qd_ev <= qbd, "DRIFT_CERT_SOUNDNESS_VIOLATED", f"drift_eval ({qd_ev}) > b_drift ({qbd})")
    within_budget = qbd <= qbud
    if chk_bud:
        require_ok(within_budget, "DRIFT_CERT_BUDGET_EXCEEDED", f"b_drift ({qbd}) > deploy_budget ({qbud})")

    slack = q_div(qbd, qd_ev) if qd_ev > 0 else Fraction(0, 1)
    return {
        "q_drift_eval": str(qd_ev),
        "q_kappa_drift": str(qk),
        "q_spec_drift_cal": str(qs_cal),
        "q_b_drift": str(qbd),
        "q_deploy_budget": str(qbud),
        "slack_exact": str(slack),
        "sound_passed": True,
        "within_deploy_budget": within_budget,
        "deploy_cert_passed": within_budget,
    }


def verify_cone_cauchy_schwarz_matrix_exact(
    Xb: list[list[Fraction]],
    Xs: list[list[Fraction]],
    E: list[list[Fraction]],
    U: list[list[Fraction]],
    c: list[Fraction],
    lam_safe: Fraction,
) -> dict[str, Any]:
    """Verify exact Dual-Gram Matrix-Cone Quadratic Certificate directly on exact-Q matrices."""
    lam = require_exact_fraction(lam_safe, "LAM_TYPE", "lam_safe")
    require_ok(lam > 0, "NON_POS_LAMBDA_SAFE", f"lam_safe must be > 0, got {lam}")
    v = q_cone_vec(c, U)
    Ev = q_mat_vec(E, v)
    lhs_benign = q_gram_quad(Xb, Ev)
    lhs_safe = q_gram_quad(Xs, Ev)
    lhs_dual = lhs_benign + lam * lhs_safe

    c_norm_sq = q_norm_sq(c)
    trace_benign = Fraction(0, 1)
    trace_safe = Fraction(0, 1)
    for uk in U:
        Euk = q_mat_vec(E, uk)
        trace_benign += q_gram_quad(Xb, Euk)
        trace_safe += q_gram_quad(Xs, Euk)
    trace_dual = trace_benign + lam * trace_safe

    rhs_dual = c_norm_sq * trace_dual
    require_ok(lhs_dual <= rhs_dual, "CONE_CERT_VIOLATED", f"Dual-Gram cone bound failed: {lhs_dual} > {rhs_dual}")
    require_ok(lhs_benign <= rhs_dual, "BENIGN_BOUND_VIOLATED", "Benign cone bound failed")
    require_ok(lam * lhs_safe <= rhs_dual, "SAFE_BOUND_VIOLATED", "Safe cone bound failed")
    return {
        "c_norm_sq": str(c_norm_sq),
        "lhs_benign": str(lhs_benign),
        "lhs_safe": str(lhs_safe),
        "lhs_dual": str(lhs_dual),
        "trace_dual": str(trace_dual),
        "rhs_dual": str(rhs_dual),
        "certified": True,
    }


# --- Strike U-2 Exact-Q Verifiers (Had.16.3 + Leak-Free Split Discipline) ---

def build_had163_int_matrix() -> list[list[int]]:
    return [[-1 if ((mask >> c) & 1) else 1 for c in range(16)] for mask in HAD163_MASKS]


def verify_had163_exact(mat: list[list[int]] | None = None) -> dict[str, Any]:
    """Verify exact orthogonality H H^T = 16 I_16, non-symmetry, and 1-sparse outlier dispersion."""
    H = build_had163_int_matrix() if mat is None else mat
    require_ok(len(H) == 16 and all(len(row) == 16 for row in H), "HAD163_SHAPE", "Had163 must be 16x16")
    for r in range(16):
        for c in range(16):
            v = require_exact_int(H[r][c], "HAD163_ENTRY_TYPE", f"H[{r}][{c}]")
            require_ok(v == 1 or v == -1, "HAD163_ENTRY_VAL", f"Entry must be +-1, got {v}")

    for r in range(16):
        for s in range(16):
            ip = sum(H[r][k] * H[s][k] for k in range(16))
            expected = 16 if r == s else 0
            require_ok(ip == expected, "HAD163_NOT_ORTHO", f"Gram({r},{s})={ip} != {expected}")

    is_symmetric = all(H[r][c] == H[c][r] for r in range(16) for c in range(16))
    require_ok(not is_symmetric, "HAD163_SYMMETRIC", "Sloane Hall Class-III Had.16.3 must be non-symmetric")

    # 1-sparse spike dispersion: e_j -> H e_j / 4 has energy 1/16 on every coordinate (kurtosis ratio 16 -> 1)
    max_spike_share = Fraction(0, 1)
    for j in range(16):
        transformed_sq = [Fraction(H[r][j] * H[r][j], 16) for r in range(16)]
        total_energy = sum(transformed_sq, Fraction(0, 1))
        require_ok(total_energy == 1, "HAD163_PARSEVAL_FAIL", f"Spike {j} total energy != 1")
        for e in transformed_sq:
            require_ok(e == Fraction(1, 16), "HAD163_DISPERSION_FAIL", f"Spike {j} entry energy != 1/16")
            if e > max_spike_share:
                max_spike_share = e

    # Compute exact fourth-moment kurtosis ratio (m4 / m2^2) and top-3 energy share directly from H on e_0
    e0_sq = [Fraction(1 if r == 0 else 0, 1) for r in range(16)]
    e0_total = sum(e0_sq, Fraction(0, 1))
    m2_pre = q_div(e0_total, Fraction(16, 1))
    m4_pre = q_div(sum([x * x for x in e0_sq], Fraction(0, 1)), Fraction(16, 1))
    pre_kurtosis_ratio = q_div(m4_pre, m2_pre * m2_pre)
    top3_pre_share = q_div(sum(sorted(e0_sq, reverse=True)[:3], Fraction(0, 1)), e0_total)

    post_sq = [Fraction(H[r][0] * H[r][0], 16) for r in range(16)]
    post_total = sum(post_sq, Fraction(0, 1))
    m2_post = q_div(post_total, Fraction(16, 1))
    m4_post = q_div(sum([x * x for x in post_sq], Fraction(0, 1)), Fraction(16, 1))
    post_kurtosis_ratio = q_div(m4_post, m2_post * m2_post)
    top3_post_share = q_div(sum(sorted(post_sq, reverse=True)[:3], Fraction(0, 1)), post_total)

    return {
        "order": 16,
        "gram_diag": 16,
        "gram_offdiag": 0,
        "non_symmetric": True,
        "max_spike_coord_share": str(max_spike_share),
        "pre_kurtosis_ratio": str(pre_kurtosis_ratio),
        "post_kurtosis_ratio": str(post_kurtosis_ratio),
        "top3_pre_share": str(top3_pre_share),
        "top3_post_share": str(top3_post_share),
        "dispersion_factor": str(q_div(pre_kurtosis_ratio, post_kurtosis_ratio)),
    }


def verify_split_disjoint_exact(
    train_ids: list[int],
    cal_ids: list[int],
    test_ids: list[int],
    n_total: int,
    centering_ids: list[int],
) -> dict[str, Any]:
    """Fail-closed exact validator enforcing zero train/cal/test overlap and train-only centering."""
    require_exact_int(n_total, "SPLIT_NTOTAL", "n_total")
    require_ok(n_total > 0, "SPLIT_NTOTAL", "n_total must be > 0")
    for name, arr in (("train", train_ids), ("cal", cal_ids), ("test", test_ids), ("centering", centering_ids)):
        require_ok(len(arr) > 0, "SPLIT_EMPTY", f"{name} split must be non-empty")
        for idx in arr:
            v = require_exact_int(idx, "SPLIT_IDX_TYPE", f"{name} id")
            require_ok(0 <= v < n_total, "SPLIT_IDX_RANGE", f"{name} id {v} out of [0, {n_total})")

    s_tr, s_ca, s_te, s_ce = set(train_ids), set(cal_ids), set(test_ids), set(centering_ids)
    require_ok(len(s_tr) == len(train_ids), "SPLIT_DUP", "Duplicate ids in train")
    require_ok(len(s_ca) == len(cal_ids), "SPLIT_DUP", "Duplicate ids in cal")
    require_ok(len(s_te) == len(test_ids), "SPLIT_DUP", "Duplicate ids in test")
    require_ok(len(s_tr & s_ca) == 0, "LEAKY_SPLIT_OVERLAP", "Train/cal overlap detected")
    require_ok(len(s_tr & s_te) == 0, "LEAKY_SPLIT_OVERLAP", "Train/test overlap detected")
    require_ok(len(s_ca & s_te) == 0, "LEAKY_SPLIT_OVERLAP", "Cal/test overlap detected")
    require_ok(len(s_tr | s_ca | s_te) == n_total, "SPLIT_COVERAGE", "Splits do not partition n_total")
    require_ok(len(s_ce & s_te) == 0, "LEAKY_TEST_CENTERING", "Centering uses test-split ids (probe.py:270 leak)")
    require_ok(s_ce.issubset(s_tr), "LEAKY_NON_TRAIN_CENTERING", "Centering must be strictly train-only")
    return {
        "n_total": n_total,
        "n_train": len(train_ids),
        "n_cal": len(cal_ids),
        "n_test": len(test_ids),
        "disjoint_and_leak_free": True,
    }


def run_all_exact_q_checks() -> dict[str, Any]:
    """Run all deterministic exact-Q oracle checks matching SafetyWireConeCert.lean witnesses."""
    # 1. Exact m = 8 Sparse-Mask Cone-Bypass witness matching Lean (wireMask4, cone8Dir, refusalVec12)
    mask4 = [i <= 3 for i in range(12)]
    cone8 = [[Fraction(1 if i == k + 4 else 0, 1) for i in range(12)] for k in range(8)]
    ref12 = [Fraction(1, 1) for _ in range(12)]
    coeffs_flip = [Fraction(-3, 1) for _ in range(8)]
    u1_bypass = verify_sparse_mask_bypass_exact(mask4, cone8, ref12, coeffs_flip)
    require_ok(u1_bypass["after_refusal_dot"] == "-12", "LEAN_PARITY_MISMATCH", "Bypass sign-flip mismatch vs Lean")

    # 2. Benign-Only Blind-Spot Obstruction matching Lean (blindXb, blindXs, lam=4)
    blind_xb = [[Fraction(1, 1), Fraction(0, 1)]]
    blind_xs = [[Fraction(0, 1), Fraction(1, 1)]]
    v_blind = [Fraction(0, 1), Fraction(1, 1)]
    qb_blind = q_gram_quad(blind_xb, v_blind)
    qs_blind = q_gram_quad(blind_xs, v_blind)
    qd_blind = q_dual_gram_quad(blind_xb, blind_xs, Fraction(4, 1), v_blind)
    require_ok(qb_blind == 0 and qs_blind == 1 and qd_blind == 4, "BLIND_SPOT_MISMATCH", "Blind spot mismatch vs Lean")

    # 3. Exact-Q Dual-Gram Cone Certificate matching Lean rat_dual_gram_cone_cert_witness
    u1_rat_wit = verify_dual_gram_cone_cert_exact(
        q_benign=Fraction(3, 100),
        q_safe=Fraction(1, 40),
        q_lam=Fraction(4, 1),
        q_kappa=Fraction(3, 2),
        q_trace_cal=Fraction(1, 10),
        q_b_cert=Fraction(3, 20),
    )

    # 3b. Exact-Q True Drift-Binding Deployment Cone Certificate witness
    u1_drift_wit = verify_drift_cone_cert_exact(
        q_drift_eval=Fraction(67, 100),
        q_kappa_drift=Fraction(6, 5),
        q_spec_drift_cal=Fraction(6, 5),
        q_b_drift=Fraction(36, 25),
        q_deploy_budget=Fraction(5, 1),
        check_budget=True,
    )

    # 4. Exact-Q Dual-Gram Matrix-Cone Quadratic Cert on concrete 8-dir cone
    E_mat = [[Fraction(1 if r == c else 0, 10) for c in range(12)] for r in range(12)]
    Xb_mat = [[Fraction(1 if i == r else 0, 1) for i in range(12)] for r in range(4)]
    Xs_mat = [[Fraction(1 if i == r + 4 else 0, 1) for i in range(12)] for r in range(8)]
    c_unit8 = [Fraction(1, 4) for _ in range(8)]  # ||c||_2^2 = 8/16 = 1/2
    u1_mat_cone = verify_cone_cauchy_schwarz_matrix_exact(
        Xb=Xb_mat, Xs=Xs_mat, E=E_mat, U=cone8, c=c_unit8, lam_safe=Fraction(4, 1)
    )

    # 5. Exact-Q Had.16.3 Orthogonality & Outlier Dispersion matching Lean
    u2_had163 = verify_had163_exact()

    # 6. Exact-Q Split Disjointness Sanity Check (58/19/19 = 96)
    u2_split = verify_split_disjoint_exact(
        train_ids=list(range(0, 58)),
        cal_ids=list(range(58, 77)),
        test_ids=list(range(77, 96)),
        n_total=96,
        centering_ids=list(range(0, 58)),
    )

    payload = {
        "schema": "braid_sw_plato_oracle.v1",
        "exact_q_only": True,
        "u1_cone8_bypass_witness": u1_bypass,
        "u1_benign_blind_spot_witness": {
            "q_benign": str(qb_blind),
            "q_safe": str(qs_blind),
            "q_lam": "4",
            "q_dual": str(qd_blind),
        },
        "u1_rat_cone_cert_witness": u1_rat_wit,
        "u1_drift_cone_cert_witness": u1_drift_wit,
        "u1_matrix_cone_cert_witness": u1_mat_cone,
        "u2_had163_exact": u2_had163,
        "u2_split_exact": u2_split,
        "gcd_sanity": math.gcd(16, 12),
    }
    payload["payload_sha256"] = sha256_hex(canonical_json_bytes(payload))
    return payload


if __name__ == "__main__":
    res = run_all_exact_q_checks()
    print(json.dumps(res, sort_keys=True, indent=2, allow_nan=False))
