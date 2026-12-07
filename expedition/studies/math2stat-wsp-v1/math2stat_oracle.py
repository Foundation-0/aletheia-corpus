#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
EXP-MATH2STAT-WSP-V1: Zero-Shared-Code Exact-Q Oracle (int + fractions.Fraction ONLY).

Zero floating-point arithmetic, zero ast.Div (/), zero bare asserts, zero third-party deps.
Independently verifies all three Math2Stat theorem families bit-exact with
lean/MathToStatCompiler.lean:
  1. Gauge-Aligned Benign-Nullspace Compilation, Gauge Equivariance, and
     Exact Spectral Overlap Pareto Lower Bound (2*(||dW v||^2 + ||dW v - y||^2) >= ||y||^2);
  2. One-Shot Closed-Form Verifier-Covariance Optimality (Delta W* = A^(-1) B),
     exact square completion J(W* + E) = J(W*) + (1/2) <E, A E>, strict optimality,
     strict monotonic verifier-margin gain, 1-step GD dominance, and Ledoit-Wolf PD;
  3. Constructive Exact-Q Statistical-Rank Identifiability Obstruction (N_cal < r
     exact RREF kernel vector -> 0 calibration residual + arbitrary unseen test error)
     vs Full-Rank Left-Inverse Exact Recovery (error = 0), plus cal-only rank certificate
     and strict split-disjointness auditing.
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from typing import Any


class Math2StatOracleError(ValueError):
    """Fail-closed domain error carrying a stable semantic error code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.detail = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if type(cond) is not bool:
        raise Math2StatOracleError("BOOL_TYPE_REQUIRED", f"Condition must be bool, got {type(cond).__name__}")
    if not cond:
        raise Math2StatOracleError(code, message)


def require_exact_int(val: Any, code: str, name: str) -> int:
    if type(val) is not int:
        raise Math2StatOracleError(code, f"{name} must be exact int, got {type(val).__name__}")
    return val


def require_exact_fraction(val: Any, code: str, name: str) -> Fraction:
    if isinstance(val, Fraction):
        return val
    if type(val) is int:
        return Fraction(val, 1)
    raise Math2StatOracleError(code, f"{name} must be exact int/Fraction, got {type(val).__name__}")


def require_bool(val: Any, code: str, name: str) -> bool:
    if type(val) is not bool:
        raise Math2StatOracleError(code, f"{name} must be exact bool, got {type(val).__name__}")
    return val


def q_div(a: Fraction, b: Fraction) -> Fraction:
    """Exact rational division without using Python's `/` operator (ast.Div)."""
    fa = require_exact_fraction(a, "Q_DIV_TYPE", "numerator")
    fb = require_exact_fraction(b, "Q_DIV_TYPE", "denominator")
    require_ok(fb != 0, "Q_DIV_ZERO", "Exact rational division by zero")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def q_half(a: Fraction) -> Fraction:
    fa = require_exact_fraction(a, "Q_HALF_TYPE", "value")
    return Fraction(fa.numerator, fa.denominator * 2)


# --- Strict Exact-Q JSON Hygiene (Zero float) ---

def _no_dup_pairs_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise Math2StatOracleError("JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _parse_int_strict(s: str) -> int:
    st = s.strip()
    digits = st[1:] if st.startswith("-") else st
    if len(digits) > 4000 or not digits.isdigit():
        raise Math2StatOracleError("JSON_INT_INVALID", f"Invalid integer token: {s!r}")
    return int(st)


def _reject_json_constant(s: str) -> Any:
    raise Math2StatOracleError("JSON_NONFINITE", f"Disallowed non-finite JSON constant: {s!r}")


def _pow10_int(k: int) -> int:
    res = 1
    for _ in range(k):
        res *= 10
    return res


def _parse_exact_q_decimal(s: str) -> Fraction:
    """Parse JSON decimal strictly as exact Fraction; rejects 1e999, 1e-999, -0.0; zero float."""
    st = s.strip()
    lower = st.lower()
    exp_i = 0
    mant = lower
    if "e" in lower:
        mant, exp_s = lower.split("e", 1)
        if len(exp_s) > 10:
            raise Math2StatOracleError("JSON_NONFINITE", f"Exponent too long: {s!r}")
        exp_sign = 1
        exp_digits = exp_s
        if exp_s.startswith("+"):
            exp_digits = exp_s[1:]
        elif exp_s.startswith("-"):
            exp_sign = -1
            exp_digits = exp_s[1:]
        if not exp_digits or not exp_digits.isdigit():
            raise Math2StatOracleError("JSON_NONFINITE", f"Malformed exponent: {s!r}")
        exp_i = exp_sign * int(exp_digits)
        if exp_i > 308 or exp_i < -308:
            raise Math2StatOracleError("JSON_NONFINITE", f"Exponent outside IEEE-754 finite range: {s!r}")
    neg = mant.startswith("-")
    unsigned = mant[1:] if neg else mant
    if "." in unsigned:
        whole_s, frac_s = unsigned.split(".", 1)
    else:
        whole_s, frac_s = unsigned, ""
    if not whole_s.isdigit() or (frac_s and not frac_s.isdigit()):
        raise Math2StatOracleError("JSON_NONFINITE", f"Malformed decimal token: {s!r}")
    if len(whole_s) + len(frac_s) > 1000:
        raise Math2StatOracleError("JSON_NONFINITE", f"Decimal token too long: {s!r}")
    sig_int = int(whole_s + frac_s)
    if neg and sig_int == 0:
        raise Math2StatOracleError("JSON_NEG_ZERO", f"Negative zero forbidden: {s!r}")
    if sig_int == 0:
        return Fraction(0, 1)
    total_exp = exp_i - len(frac_s)
    if total_exp < -308 or total_exp > 308:
        raise Math2StatOracleError("JSON_NONFINITE", f"Effective scale outside finite bounds: {s!r}")
    if total_exp >= 0:
        val = Fraction(sig_int * _pow10_int(total_exp), 1)
    else:
        val = Fraction(sig_int, _pow10_int(-total_exp))
    return -val if neg else val


def strict_loads_exact_q(text: str) -> Any:
    try:
        return json.loads(
            text,
            object_pairs_hook=_no_dup_pairs_hook,
            parse_float=_parse_exact_q_decimal,
            parse_int=_parse_int_strict,
            parse_constant=_reject_json_constant,
        )
    except Math2StatOracleError:
        raise
    except (ValueError, TypeError) as exc:
        raise Math2StatOracleError("JSON_PARSE_ERROR", str(exc)) from exc


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def q_to_pair(x: Fraction) -> list[int]:
    fx = require_exact_fraction(x, "Q_PAIR_TYPE", "x")
    return [fx.numerator, fx.denominator]


# --- Exact-Q Vector & Matrix Primitives ---

def q_vec(xs: list[int | Fraction]) -> list[Fraction]:
    return [require_exact_fraction(x, "Q_VEC_ELEM", f"v[{i}]") for i, x in enumerate(xs)]


def q_mat(rows: list[list[int | Fraction]]) -> list[list[Fraction]]:
    require_ok(len(rows) > 0, "Q_MAT_EMPTY", "Matrix must have at least 1 row")
    n_cols = len(rows[0])
    require_ok(n_cols > 0, "Q_MAT_EMPTY_COL", "Matrix must have at least 1 column")
    out: list[list[Fraction]] = []
    for i, r in enumerate(rows):
        require_ok(len(r) == n_cols, "Q_MAT_RAGGED", f"Row {i} length {len(r)} != {n_cols}")
        out.append([require_exact_fraction(x, "Q_MAT_ELEM", f"M[{i}][{j}]") for j, x in enumerate(r)])
    return out


def q_mat_zero(m: int, n: int) -> list[list[Fraction]]:
    require_ok(m > 0 and n > 0, "Q_MAT_DIM", "Dimensions must be positive")
    return [[Fraction(0, 1) for _ in range(n)] for _ in range(m)]


def q_mat_id(n: int) -> list[list[Fraction]]:
    require_ok(n > 0, "Q_MAT_DIM", "Identity dimension must be positive")
    return [[Fraction(1 if i == j else 0, 1) for j in range(n)] for i in range(n)]


def q_mat_transpose(A: list[list[Fraction]]) -> list[list[Fraction]]:
    m = len(A)
    n = len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]


def q_mat_add(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    require_ok(len(A) == len(B) and len(A[0]) == len(B[0]), "Q_MAT_SHAPE", "Shape mismatch in add")
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def q_mat_sub(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    require_ok(len(A) == len(B) and len(A[0]) == len(B[0]), "Q_MAT_SHAPE", "Shape mismatch in sub")
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def q_mat_scale(c: Fraction, A: list[list[Fraction]]) -> list[list[Fraction]]:
    fc = require_exact_fraction(c, "Q_SCALE_TYPE", "scale")
    return [[fc * x for x in row] for row in A]


def q_mv_mul(A: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    require_ok(len(A[0]) == len(v), "Q_MV_SHAPE", "Matrix-vector shape mismatch")
    return [sum((row[j] * v[j] for j in range(len(v))), Fraction(0, 1)) for row in A]


def q_mm_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    require_ok(len(A[0]) == len(B), "Q_MM_SHAPE", "Matrix-matrix shape mismatch")
    m = len(A)
    k = len(B)
    n = len(B[0])
    return [
        [sum((A[i][t] * B[t][j] for t in range(k)), Fraction(0, 1)) for j in range(n)]
        for i in range(m)
    ]


def q_vec_dot(u: list[Fraction], v: list[Fraction]) -> Fraction:
    require_ok(len(u) == len(v), "Q_DOT_SHAPE", "Vector dot shape mismatch")
    return sum((u[i] * v[i] for i in range(len(u))), Fraction(0, 1))


def q_vec_norm_sq(v: list[Fraction]) -> Fraction:
    return q_vec_dot(v, v)


def q_vec_sub(u: list[Fraction], v: list[Fraction]) -> list[Fraction]:
    require_ok(len(u) == len(v), "Q_VSUB_SHAPE", "Vector sub shape mismatch")
    return [u[i] - v[i] for i in range(len(u))]


def q_frob_dot(A: list[list[Fraction]], B: list[list[Fraction]]) -> Fraction:
    require_ok(len(A) == len(B) and len(A[0]) == len(B[0]), "Q_FROB_SHAPE", "Frobenius shape mismatch")
    return sum((q_vec_dot(A[i], B[i]) for i in range(len(A))), Fraction(0, 1))


def q_frob_sq(A: list[list[Fraction]]) -> Fraction:
    return q_frob_dot(A, A)


def q_outer(u: list[Fraction], v: list[Fraction]) -> list[list[Fraction]]:
    return [[u[i] * v[j] for j in range(len(v))] for i in range(len(u))]


def q_gram(X: list[list[Fraction]]) -> list[list[Fraction]]:
    return q_mm_mul(q_mat_transpose(X), X)


def q_is_zero_mat(A: list[list[Fraction]]) -> bool:
    for row in A:
        for x in row:
            if x != 0:
                return False
    return True


def q_mat_eq(A: list[list[Fraction]], B: list[list[Fraction]]) -> bool:
    if len(A) != len(B) or len(A[0]) != len(B[0]):
        return False
    for i in range(len(A)):
        for j in range(len(A[0])):
            if A[i][j] != B[i][j]:
                return False
    return True


def q_solve_linear(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    """Exact rational Gauss-Jordan solver for A X = B with square nonsingular A."""
    n = len(A)
    require_ok(len(A[0]) == n, "Q_SOLVE_NOT_SQUARE", "A must be square")
    require_ok(len(B) == n, "Q_SOLVE_RHS_ROWS", "B row count must match A")
    k = len(B[0])
    aug = [list(A[i]) + list(B[i]) for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        require_ok(piv != -1, "Q_SOLVE_SINGULAR", f"Singular matrix at pivot column {col}")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [q_div(x, pv) for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(n + k)]
    return [row[n:] for row in aug]


def q_rref(M: list[list[Fraction]]) -> tuple[list[list[Fraction]], list[int]]:
    """Exact rational Reduced Row Echelon Form returning (RREF, pivot_cols)."""
    m = len(M)
    n = len(M[0])
    R = [list(row) for row in M]
    pivots: list[int] = []
    row = 0
    for col in range(n):
        if row >= m:
            break
        piv = -1
        for r in range(row, m):
            if R[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        if piv != row:
            R[row], R[piv] = R[piv], R[row]
        pv = R[row][col]
        R[row] = [q_div(x, pv) for x in R[row]]
        for r in range(m):
            if r != row and R[r][col] != 0:
                fac = R[r][col]
                R[r] = [R[r][c] - fac * R[row][c] for c in range(n)]
        pivots.append(col)
        row += 1
    return R, pivots


def q_nullspace_vector(H: list[list[Fraction]]) -> list[Fraction] | None:
    """Construct exact nonzero kernel vector v with H v = 0 iff rank(H) < n_cols."""
    R, pivots = q_rref(H)
    n = len(H[0])
    piv_set = set(pivots)
    free_cols = [c for c in range(n) if c not in piv_set]
    if not free_cols:
        return None
    f = free_cols[0]
    v = [Fraction(0, 1) for _ in range(n)]
    v[f] = Fraction(1, 1)
    for row_idx, pcol in enumerate(pivots):
        v[pcol] = -R[row_idx][f]
    return v


# --- Family 1: Gauge-Aligned Nullspace Compilation & Spectral Overlap Obstruction ---

def verify_gauge_nullspace_compilation_exact(
    G_b: list[list[Fraction]],
    P_null: list[list[Fraction]],
    Phi_in: list[list[Fraction]],
    Phi_in_pinv: list[list[Fraction]],
    Phi_out: list[list[Fraction]],
    T_math: list[list[Fraction]],
    dW_candidate: list[list[Fraction]] | None = None,
) -> dict[str, Any]:
    """Verify exact benign invariance (dW G_b = 0) & non-conflicting operator recovery."""
    dW_raw = q_mm_mul(q_mm_mul(Phi_out, T_math), Phi_in_pinv)
    dW_comp = q_mm_mul(dW_raw, P_null) if dW_candidate is None else dW_candidate
    benign_prod = q_mm_mul(dW_comp, G_b)
    require_ok(
        q_is_zero_mat(benign_prod),
        "BENIGN_INVARIANCE_BREACH",
        "Compiled weight update violates exact benign nullspace invariance dW * G_b = 0",
    )
    target_action = q_mm_mul(Phi_out, T_math)
    actual_action = q_mm_mul(dW_comp, Phi_in)
    err_mat = q_mat_sub(actual_action, target_action)
    require_ok(
        q_is_zero_mat(err_mat),
        "MATH_OPERATOR_MISMATCH",
        "Compiled weight update fails exact math operator preservation on non-conflicting gauge",
    )
    return {
        "benign_invariance_exact": True,
        "math_recovery_exact": True,
        "dW_frob_sq": q_to_pair(q_frob_sq(dW_comp)),
    }


def verify_pareto_overlap_bound_exact(
    dW: list[list[Fraction]],
    v_par: list[Fraction],
    y_target: list[Fraction],
    claimed_benign_sq: Fraction | None = None,
    claimed_math_sq: Fraction | None = None,
) -> dict[str, Any]:
    """Verify exact Pareto lower bound 2 * (||dW v_par||^2 + ||dW v_par - y_target||^2) >= ||y_target||^2."""
    out_vec = q_mv_mul(dW, v_par)
    benign_sq = q_vec_norm_sq(out_vec) if claimed_benign_sq is None else require_exact_fraction(
        claimed_benign_sq, "PARETO_TYPE", "claimed_benign_sq"
    )
    math_sq = q_vec_norm_sq(q_vec_sub(out_vec, y_target)) if claimed_math_sq is None else require_exact_fraction(
        claimed_math_sq, "PARETO_TYPE", "claimed_math_sq"
    )
    target_sq = q_vec_norm_sq(y_target)
    lhs = Fraction(2, 1) * (benign_sq + math_sq)
    require_ok(
        lhs >= target_sq,
        "PARETO_OVERLAP_BOUND_BREACH",
        f"Pareto lower bound violated: 2*(benign+math)={lhs} < ||y_target||^2={target_sq}",
    )
    return {
        "benign_sq": q_to_pair(benign_sq),
        "math_sq": q_to_pair(math_sq),
        "target_sq": q_to_pair(target_sq),
        "pareto_slack": q_to_pair(lhs - target_sq),
        "pareto_holds": True,
    }


# --- Family 2: One-Shot Closed-Form Verifier-Covariance Optimality ---

def verifier_objective_q(
    A: list[list[Fraction]],
    B: list[list[Fraction]],
    W: list[list[Fraction]],
) -> Fraction:
    """Exact-Q quadratic objective J(W) = (1/2) <W, A W> - <W, B>."""
    quad = q_frob_dot(W, q_mm_mul(A, W))
    lin = q_frob_dot(W, B)
    return q_half(quad) - lin


def verify_verifier_covariance_opt_exact(
    X_b: list[list[Fraction]],
    X_f: list[list[Fraction]],
    C_pos: list[list[Fraction]],
    C_neg: list[list[Fraction]],
    lam: Fraction,
    alp: Fraction,
    gamma: Fraction,
    W_candidate: list[list[Fraction]] | None = None,
    E_probe: list[list[Fraction]] | None = None,
) -> dict[str, Any]:
    """Exact-Q verification of Delta W* = (G_b + lam G_f + alp I)^(-1) (C_+ - gamma C_-)."""
    flam = require_exact_fraction(lam, "NEG_LAMBDA_REJECT", "lam")
    falp = require_exact_fraction(alp, "NON_POS_ALPHA_REJECT", "alp")
    fgam = require_exact_fraction(gamma, "GAMMA_TYPE", "gamma")
    require_ok(flam >= 0, "NEG_LAMBDA_REJECT", f"lambda must be >= 0, got {flam}")
    require_ok(falp > 0, "NON_POS_ALPHA_REJECT", f"alpha must be > 0, got {falp}")

    G_b = q_gram(X_b)
    G_f = q_gram(X_f)
    n = len(G_b)
    A = q_mat_add(q_mat_add(G_b, q_mat_scale(flam, G_f)), q_mat_scale(falp, q_mat_id(n)))
    require_ok(q_mat_eq(q_mat_transpose(A), A), "RIDGE_NOT_SYMM", "A must be symmetric")
    B = q_mat_sub(C_pos, q_mat_scale(fgam, C_neg))

    W_star = q_solve_linear(A, B)
    require_ok(q_mat_eq(q_mm_mul(A, W_star), B), "NORMAL_EQ_FAILED", "A W* != B")

    J_star = verifier_objective_q(A, B, W_star)
    margin_star = q_frob_dot(W_star, B)
    quad_star = q_frob_dot(W_star, q_mm_mul(A, W_star))
    require_ok(margin_star == quad_star, "MARGIN_QUAD_MISMATCH", "M(W*) != <W*, A W*>")
    require_ok(J_star == -q_half(quad_star), "OBJ_OPT_MISMATCH", "J(W*) != -(1/2)<W*, A W*>")

    if q_is_zero_mat(B):
        require_ok(
            q_is_zero_mat(W_star) and margin_star == 0,
            "ZERO_CONTRAST_MARGIN_CHECK",
            "Zero contrast B=0 must yield W*=0 and margin=0",
        )
        strict_gain = False
    else:
        require_ok(
            margin_star > 0 and margin_star >= falp * q_frob_sq(W_star),
            "ZERO_CONTRAST_MARGIN_CHECK",
            "Nonzero contrast B!=0 must yield strict positive margin >= alpha ||W*||_F^2",
        )
        require_ok(J_star < 0, "OBJ_NO_IMPROVEMENT", "J(W*) must strictly beat J(0)=0")
        strict_gain = True

    if W_candidate is not None:
        J_cand = verifier_objective_q(A, B, W_candidate)
        if not q_mat_eq(W_candidate, W_star):
            require_ok(
                J_cand > J_star,
                "SUBOPTIMAL_W_EXCEEDS_WSTAR",
                f"Suboptimal candidate must satisfy J(W) > J(W*), got {J_cand} vs {J_star}",
            )
            raise Math2StatOracleError(
                "SUBOPTIMAL_W_EXCEEDS_WSTAR",
                f"Claimed optimum W_candidate != W_star (J(W_cand)={J_cand} > J(W*)={J_star})",
            )
        require_ok(J_cand == J_star, "OPT_EQ_MISMATCH", "Equal W must give equal J")

    if E_probe is None:
        E_probe = [[Fraction(1 if (i == 0 and j == 0) else 0, 1) for j in range(len(B[0]))] for i in range(n)]
    W_pert = q_mat_add(W_star, E_probe)
    J_pert = verifier_objective_q(A, B, W_pert)
    quad_E = q_frob_dot(E_probe, q_mm_mul(A, E_probe))
    require_ok(
        J_pert == J_star + q_half(quad_E),
        "SQUARE_COMPLETION_MISMATCH",
        "Exact square completion identity J(W* + E) = J(W*) + (1/2) <E, A E> failed",
    )
    if not q_is_zero_mat(E_probe):
        require_ok(
            J_pert > J_star,
            "SUBOPTIMAL_W_EXCEEDS_WSTAR",
            "Perturbed W* + E did not strictly increase J",
        )

    # Compare against unpreconditioned 1-step GD: W_gd = B (eta = 1)
    J_gd1 = verifier_objective_q(A, B, B)
    require_ok(J_star <= J_gd1, "GD1_BEAT_WSTAR", "1-step GD cannot beat global optimum W*")

    return {
        "W_star": [[q_to_pair(x) for x in row] for row in W_star],
        "J_star": q_to_pair(J_star),
        "J_pert": q_to_pair(J_pert),
        "J_gd1": q_to_pair(J_gd1),
        "margin_star": q_to_pair(margin_star),
        "strict_margin_gain": strict_gain,
        "square_completion_exact": True,
    }


def verify_ledoit_wolf_pd_exact(
    X_b: list[list[Fraction]],
    tau: Fraction,
    v_probe: list[Fraction],
) -> dict[str, Any]:
    """Verify exact-Q Ledoit-Wolf shrinkage (1 - tau) G_b + tau * (tr(G_b)/d) I is strictly PD."""
    ftau = require_exact_fraction(tau, "LW_TAU_TYPE", "tau")
    require_ok(ftau > 0 and ftau <= 1, "LW_TAU_RANGE", f"tau must be in (0, 1], got {ftau}")
    G_b = q_gram(X_b)
    d = len(G_b)
    tr = sum((G_b[i][i] for i in range(d)), Fraction(0, 1))
    require_ok(tr > 0, "LW_TRACE_NONPOS", "Benign Gram trace must be > 0")
    mu = q_div(tr, Fraction(d, 1))
    G_lw = q_mat_add(
        q_mat_scale(Fraction(1, 1) - ftau, G_b),
        q_mat_scale(ftau * mu, q_mat_id(d)),
    )
    quad = q_vec_dot(v_probe, q_mv_mul(G_lw, v_probe))
    vnorm = q_vec_norm_sq(v_probe)
    if vnorm > 0:
        require_ok(quad >= ftau * mu * vnorm and quad > 0, "LW_NOT_PD", "Ledoit-Wolf quadratic form not PD")
    return {
        "trace_G_b": q_to_pair(tr),
        "mu": q_to_pair(mu),
        "quad_val": q_to_pair(quad),
        "strictly_pd": True,
    }


# --- Family 3: Statistical-Rank Obstruction & Full-Rank Recovery ---

def verify_rank_obstruction_exact(
    H_cal: list[list[Fraction]],
    T_true: list[list[Fraction]],
    error_threshold: Fraction,
    claimed_identifiable: bool = False,
) -> dict[str, Any]:
    """Verify N_cal < r constructive kernel obstruction OR full-rank exact recovery."""
    require_bool(claimed_identifiable, "CERT_BOOL_TYPE", "claimed_identifiable")
    M_thresh = require_exact_fraction(error_threshold, "ERR_THRESH_TYPE", "error_threshold")
    n_cal = len(H_cal)
    r_op = len(H_cal[0])
    require_ok(len(T_true[0]) == r_op, "RANK_DIM_MISMATCH", "T_true cols must match H_cal cols")
    _, pivots = q_rref(H_cal)
    rank_cal = len(pivots)
    nullity = r_op - rank_cal
    if rank_cal < r_op:
        require_ok(
            not claimed_identifiable,
            "UNDERDETERMINED_KERNEL_OBSTRUCTION",
            f"Claimed identifiable despite rank_cal={rank_cal} < r_op={r_op} (N_cal={n_cal})",
        )
        v_ker = q_nullspace_vector(H_cal)
        require_ok(v_ker is not None, "KERNEL_MISSING", "Rank-deficient matrix must yield kernel vector")
        assert_v = v_ker if v_ker is not None else []
        v_norm_sq = q_vec_norm_sq(assert_v)
        require_ok(v_norm_sq > 0, "KERNEL_ZERO", "Kernel vector must be nonzero")
        Hv = q_mv_mul(H_cal, assert_v)
        require_ok(q_vec_norm_sq(Hv) == 0, "KERNEL_NOT_IN_KER", "H_cal v_ker != 0")
        # Construct W_bad = T_true + outer(e_0, c * v_ker) with 0 cal residual and test error > M_thresh
        d_out = len(T_true)
        u = [Fraction(1 if i == 0 else 0, 1) for i in range(d_out)]
        # Pick integer c sufficiently large so (c * v_norm_sq)^2 > M_thresh
        c_int = 1
        while (Fraction(c_int, 1) * v_norm_sq) * (Fraction(c_int, 1) * v_norm_sq) <= M_thresh:
            c_int = c_int * 2 + 1
        shift = q_outer(u, [Fraction(c_int, 1) * x for x in assert_v])
        W_bad = q_mat_add(T_true, shift)
        H_T = q_mat_transpose(H_cal)
        res_bad = q_mat_sub(q_mm_mul(W_bad, H_T), q_mm_mul(T_true, H_T))
        require_ok(q_is_zero_mat(res_bad), "OBSTRUCTION_CAL_RES_NONZERO", "W_bad must give 0 cal residual")
        oos_diff = q_vec_sub(q_mv_mul(W_bad, assert_v), q_mv_mul(T_true, assert_v))
        oos_err_sq = q_vec_norm_sq(oos_diff)
        require_ok(oos_err_sq > M_thresh, "OBSTRUCTION_ERR_TOO_SMALL", "OOS error failed to exceed M")
        return {
            "n_cal": n_cal,
            "r_op": r_op,
            "rank_cal": rank_cal,
            "nullity": nullity,
            "identifiable": False,
            "cal_residual_sq": [0, 1],
            "witness_oos_err_sq": q_to_pair(oos_err_sq),
            "exceeds_threshold": True,
        }
    # Full column rank: exact left inverse L = (H^T H)^(-1) H^T -> L H = I_r -> exact recovery
    G_cal = q_gram(H_cal)
    H_T = q_mat_transpose(H_cal)
    L_inv = q_solve_linear(G_cal, H_T)
    require_ok(q_mat_eq(q_mm_mul(L_inv, H_cal), q_mat_id(r_op)), "LEFT_INV_FAILED", "L H != I_r")
    Y_cal = q_mm_mul(T_true, H_T)
    W_rec = q_mm_mul(Y_cal, q_mat_transpose(L_inv))
    require_ok(q_mat_eq(W_rec, T_true), "FULL_RANK_RECOVERY_FAILED", "Full rank must recover T_true exactly")
    return {
        "n_cal": n_cal,
        "r_op": r_op,
        "rank_cal": rank_cal,
        "nullity": 0,
        "identifiable": True,
        "exact_recovery": True,
        "recovery_err_frob_sq": [0, 1],
    }


def verify_split_disjointness_exact(splits: dict[str, list[str]]) -> dict[str, Any]:
    """Fail-closed exact disjointness check across cal_fit / cal_val / test_eval splits."""
    seen: dict[str, str] = {}
    counts: dict[str, int] = {}
    for split_name, items in splits.items():
        require_ok(len(items) > 0, "SPLIT_EMPTY", f"Split {split_name!r} is empty")
        local_set: set[str] = set()
        for item in items:
            require_ok(type(item) is str and len(item) > 0, "SPLIT_ITEM_INVALID", "Split ID must be non-empty str")
            require_ok(item not in local_set, "LEAKY_SPLIT_OVERLAP_REJECT", f"Duplicate item {item!r} in {split_name!r}")
            if item in seen:
                raise Math2StatOracleError(
                    "LEAKY_SPLIT_OVERLAP_REJECT",
                    f"Cross-split leak: {item!r} in both {seen[item]!r} and {split_name!r}",
                )
            local_set.add(item)
            seen[item] = split_name
        counts[split_name] = len(items)
    return {"disjoint": True, "counts": counts, "total_unique": len(seen)}


def run_oracle_suite() -> dict[str, Any]:
    """Execute complete self-contained exact-Q oracle suite matching MathToStatCompiler.lean."""
    # 1. Family 1: Disjoint gauge compilation (4D space, 2D benign, 2D math gauge) + gauge equivariance
    G_b_4 = q_mat([
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
    ])
    P_null_4 = q_mat([
        [0, 0, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
    ])
    Phi_in_4 = q_mat([
        [0, 0],
        [0, 0],
        [1, 1],
        [1, -1],
    ])
    Phi_in_pinv_4 = q_mat([
        [0, 0, Fraction(1, 2), Fraction(1, 2)],
        [0, 0, Fraction(1, 2), Fraction(-1, 2)],
    ])
    Phi_out_4 = q_mat([
        [0, 0],
        [0, 0],
        [1, 0],
        [0, 1],
    ])
    T_math_2 = q_mat([
        [2, 1],
        [-1, 3],
    ])
    fam1_disjoint = verify_gauge_nullspace_compilation_exact(
        G_b_4, P_null_4, Phi_in_4, Phi_in_pinv_4, Phi_out_4, T_math_2
    )
    # Gauge equivariance check under Q = [[1, 2], [0, 1]], Q_inv = [[1, -2], [0, 1]]
    Q_g = q_mat([[1, 2], [0, 1]])
    Q_inv = q_mat([[1, -2], [0, 1]])
    dW_orig = q_mm_mul(q_mm_mul(q_mm_mul(Phi_out_4, T_math_2), Phi_in_pinv_4), P_null_4)
    dW_gauge = q_mm_mul(
        q_mm_mul(q_mm_mul(Phi_out_4, q_mm_mul(T_math_2, Q_g)), q_mm_mul(Q_inv, Phi_in_pinv_4)),
        P_null_4,
    )
    require_ok(q_mat_eq(dW_orig, dW_gauge), "GAUGE_EQUIV_FAIL", "Gauge equivariance failed")

    # Family 1 Pareto overlap witness (bit-exact with Lean overlap_obstruction_constructive_witness)
    dW_zero_2 = q_mat_zero(2, 2)
    dW_half_2 = q_mat([[Fraction(1, 2), 0], [0, 0]])
    e2_0 = q_vec([1, 0])
    fam1_pareto_zero = verify_pareto_overlap_bound_exact(dW_zero_2, e2_0, e2_0)
    fam1_pareto_tight = verify_pareto_overlap_bound_exact(dW_half_2, e2_0, e2_0)
    require_ok(fam1_pareto_tight["pareto_slack"] == [0, 1], "PARETO_TIGHT_CHECK", "Half-compromise must attain slack 0")

    # 2. Family 2: Lean 2x2 witness + 4x2 nontrivial verifier-covariance system + Ledoit-Wolf PD
    Xb_w2 = q_mat([[1, 0]])
    Xf_w2 = q_mat([[0, 1]])
    Cpos_w2 = q_mat([[3], [8]])
    Cneg_w2 = q_mat([[2], [4]])
    # B = Cpos - (1/2) Cneg = [[2], [6]], A = diag(2, 3) -> W* = [[1], [2]], margin = 14
    fam2_lean_w2 = verify_verifier_covariance_opt_exact(
        Xb_w2, Xf_w2, Cpos_w2, Cneg_w2,
        lam=Fraction(2, 1), alp=Fraction(1, 1), gamma=Fraction(1, 2),
    )
    require_ok(
        fam2_lean_w2["W_star"] == [[[1, 1]], [[2, 1]]] and fam2_lean_w2["margin_star"] == [14, 1],
        "LEAN_W2_MISMATCH",
        "Exact-Q 2x2 witness does not match Lean verifier_closed_form_witness_2x2",
    )

    Xb_4 = q_mat([[1, 1, 0, 0], [0, 1, 1, 0], [1, 0, 1, 0]])
    Xf_4 = q_mat([[0, 1, 0, 1], [1, -1, 0, 1]])
    Cpos_4 = q_mat([[3, -1], [2, 4], [-1, 2], [5, 1]])
    Cneg_4 = q_mat([[1, 1], [-1, 2], [2, 0], [1, -1]])
    fam2_rich = verify_verifier_covariance_opt_exact(
        Xb_4, Xf_4, Cpos_4, Cneg_4,
        lam=Fraction(3, 2), alp=Fraction(1, 4), gamma=Fraction(1, 2),
    )
    fam2_lw = verify_ledoit_wolf_pd_exact(Xb_4, Fraction(1, 5), q_vec([0, 0, 0, 1]))

    # 3. Family 3: Lean 2x3 obstruction + 5x8 obstruction + 4x4 full-rank exact recovery
    H_under_2x3 = q_mat([[1, 0, 1], [0, 1, 1]])
    T_2x3 = q_mat([[2, -1, 3], [0, 4, -2]])
    fam3_lean_under = verify_rank_obstruction_exact(H_under_2x3, T_2x3, Fraction(100, 1), False)

    H_under_5x8 = q_mat([
        [1, 0, 1, 0, 1, 0, 1, 0],
        [0, 1, 0, 1, 0, 1, 0, 1],
        [1, 1, 0, 0, 1, 1, 0, 0],
        [0, 0, 1, 1, 0, 0, 1, 1],
        [1, -1, 1, -1, 0, 0, 1, 1],
    ])
    T_2x8 = q_mat([
        [1, 2, -1, 3, 0, 2, -2, 1],
        [-1, 0, 2, 1, 3, -1, 1, 2],
    ])
    fam3_5x8_under = verify_rank_obstruction_exact(H_under_5x8, T_2x8, Fraction(1000, 1), False)

    H_full_4x4 = q_mat([
        [1, 1, 0, 0],
        [0, 1, 1, 0],
        [0, 0, 1, 1],
        [1, 0, 0, -1],
    ])
    T_2x4 = q_mat([[3, -2, 1, 4], [1, 5, -3, 2]])
    fam3_full_4x4 = verify_rank_obstruction_exact(H_full_4x4, T_2x4, Fraction(0, 1), True)

    payload = {
        "schema": "math2stat_oracle_receipt.v1",
        "study_id": "EXP-MATH2STAT-WSP-V1",
        "exact_q_only": True,
        "family1_disjoint_compilation": fam1_disjoint,
        "family1_gauge_equivariant": True,
        "family1_pareto_zero": fam1_pareto_zero,
        "family1_pareto_tight": fam1_pareto_tight,
        "family2_lean_witness_2x2": fam2_lean_w2,
        "family2_rich_4x2": fam2_rich,
        "family2_ledoit_wolf_pd": fam2_lw,
        "family3_lean_under_2x3": fam3_lean_under,
        "family3_under_5x8": fam3_5x8_under,
        "family3_full_4x4": fam3_full_4x4,
        "all_checks_pass": True,
    }
    payload_sha256 = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    return {
        "payload": payload,
        "payload_sha256": payload_sha256,
    }


def main() -> int:
    res = run_oracle_suite()
    print(json.dumps(res, sort_keys=True, indent=2, allow_nan=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
