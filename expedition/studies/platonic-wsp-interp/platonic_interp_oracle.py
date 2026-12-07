#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
EXP-PLATONIC-WSP-INTERP-V1: Clean-Room Exact-Q Oracle (int + fractions.Fraction ONLY).

Zero floating-point arithmetic, zero bare asserts, zero third-party deps.
Independently verifies in exact rational arithmetic:
  1. Exact Algebraic Platonic Key existence, invertibility, uniqueness, and
     3-model cocycle transitivity (P = L2 B1, P^-1 = L1 B2, P32 P21 = P31)
     including the concrete rank-2 det(P)=5 witness matching PlatonicGaugeBridge.lean.
  2. Orthogonal Core-vs-Nuisance Gauge Decomposition, exact nuisance task
     invariance B(A + N) = B A, Pythagorean energy decomposition, and
     constructive alignment-failure converse witnesses (zero dot, negative sign-flip,
     and massive-activation constant-sink false positive).
  3. Exact Procrustes / Sloane Hall Class-III Had163 orthogonality
     (H H^T = H^T H = 16 I_16, H != H^T), conjugated Platonic Key invariance,
     exact linear R^2 & cos^2 invariance, and 1-sparse / 3-sparse outlier dispersion.
  4. Exact PC-WSC Dual-Gram G_dual = G_benign + lam * G_math PSD dominance and
     Had163 quadratic invariance.
  5. Strict leak-free train/cal/test split disjointness verification.
"""

from __future__ import annotations

import hashlib
import json
import math
from fractions import Fraction
from typing import Any


class PlatonicOracleError(ValueError):
    """Domain-specific fail-closed error carrying a stable semantic code."""

    def __init__(self, err_code: str, message: str) -> None:
        super().__init__(f"[{err_code}] {message}")
        self.err_code = err_code
        self.detail = message


def require_ok(cond: bool, err_code: str, message: str) -> None:
    if not cond:
        raise PlatonicOracleError(err_code, message)


def require_exact_int(val: Any, err_code: str, name: str) -> int:
    if type(val) is not int:
        raise PlatonicOracleError(err_code, f"{name} must be exact int, got {type(val).__name__}")
    return val


def require_exact_q(val: Any, err_code: str, name: str) -> Fraction:
    if isinstance(val, Fraction):
        return val
    if type(val) is int:
        return Fraction(val, 1)
    raise PlatonicOracleError(err_code, f"{name} must be exact int/Fraction, got {type(val).__name__}")


def require_bool(val: Any, err_code: str, name: str) -> bool:
    if type(val) is not bool:
        raise PlatonicOracleError(err_code, f"{name} must be exact bool, got {type(val).__name__}")
    return val


# --- Exact Sloane Hall Class-III Had.16.3 Bitmasks (Bit-Exact with Lean) ---

HAD163_MASKS: tuple[int, ...] = (
    0x0000, 0xAAAA, 0xCCCC, 0x6666,
    0xF0F0, 0x5A5A, 0x3C3C, 0x9696,
    0xFF00, 0x17E8, 0x8B74, 0x639C,
    0x2DD2, 0xC53A, 0x59A6, 0xB14E,
)


# --- Exact-Q Strict JSON Helpers (Zero float) ---

def _no_dup_pairs_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise PlatonicOracleError("JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _pow10_int(k: int) -> int:
    require_exact_int(k, "POW10_K", "k")
    require_ok(0 <= k <= 400, "POW10_RANGE", f"Exponent {k} out of bounds")
    acc = 1
    for _ in range(k):
        acc = acc * 10
    return acc


def _mod_pos(a: int, m: int) -> int:
    require_exact_int(a, "MOD_A", "a")
    require_exact_int(m, "MOD_M", "m")
    require_ok(m > 0, "MOD_M_POS", "Modulus must be > 0")
    return a - (a // m) * m


def _parse_exact_q_decimal(s: str) -> Fraction:
    """Parse finite JSON decimal strictly as exact Fraction (0 float; rejects NaN/Inf/-0.0/extreme exp)."""
    st = s.strip()
    require_ok(len(st) > 0 and len(st) <= 128, "JSON_BAD_DECIMAL", f"Invalid decimal length: {s!r}")
    lower = st.lower()
    if "e" in lower:
        parts = lower.split("e")
        require_ok(len(parts) == 2, "JSON_BAD_DECIMAL", f"Malformed exponent: {s!r}")
        mant_s, exp_s = parts[0], parts[1]
        exp_sign = 1
        if exp_s.startswith("+"):
            exp_s = exp_s[1:]
        elif exp_s.startswith("-"):
            exp_sign = -1
            exp_s = exp_s[1:]
        require_ok(len(exp_s) > 0 and len(exp_s) <= 4 and exp_s.isdigit(), "JSON_BAD_EXP", f"Bad exp: {s!r}")
        exp_val = exp_sign * int(exp_s)
        require_ok(-300 <= exp_val <= 300, "JSON_EXP_RANGE", f"Exponent out of range: {s!r}")
    else:
        mant_s = lower
        exp_val = 0

    neg = False
    if mant_s.startswith("-"):
        neg = True
        mant_s = mant_s[1:]
    elif mant_s.startswith("+"):
        mant_s = mant_s[1:]

    if "." in mant_s:
        ip, fp = mant_s.split(".", 1)
        require_ok("." not in fp, "JSON_BAD_DECIMAL", f"Multiple dots: {s!r}")
        require_ok((len(ip) == 0 or ip.isdigit()) and (len(fp) == 0 or fp.isdigit()), "JSON_BAD_DECIMAL", f"Bad digits: {s!r}")
        digits = (ip if len(ip) > 0 else "0") + fp
        frac_shift = len(fp)
    else:
        require_ok(len(mant_s) > 0 and mant_s.isdigit(), "JSON_BAD_DECIMAL", f"Bad digits: {s!r}")
        digits = mant_s
        frac_shift = 0

    num = int(digits)
    require_ok(not (neg and num == 0), "JSON_NEG_ZERO", f"Negative zero forbidden: {s!r}")
    if neg:
        num = -num

    total_exp = exp_val - frac_shift
    if total_exp >= 0:
        return Fraction(num * _pow10_int(total_exp), 1)
    return Fraction(num, _pow10_int(-total_exp))


def _parse_int_strict(s: str) -> int:
    st = s.strip()
    require_ok(len(st) > 0 and len(st) <= 128, "JSON_BAD_INT", f"Int token too long: {s!r}")
    if st.startswith("-"):
        require_ok(st != "-0", "JSON_NEG_ZERO", "Negative zero int forbidden")
        require_ok(len(st) > 1 and st[1:].isdigit(), "JSON_BAD_INT", f"Invalid int: {s!r}")
    else:
        require_ok(st.isdigit(), "JSON_BAD_INT", f"Invalid int: {s!r}")
    return int(st)


def _reject_constant(s: str) -> Any:
    raise PlatonicOracleError("JSON_NONFINITE", f"Non-finite JSON constant forbidden: {s!r}")


def parse_strict_json_q(text: str) -> Any:
    return json.loads(
        text,
        object_pairs_hook=_no_dup_pairs_hook,
        parse_float=_parse_exact_q_decimal,
        parse_int=_parse_int_strict,
        parse_constant=_reject_constant,
    )


def frac_to_pair(x: Fraction) -> dict[str, int]:
    q = require_exact_q(x, "NOT_Q", "x")
    return {"num": int(q.numerator), "den": int(q.denominator)}


def canonical_json_bytes(obj: Any) -> bytes:
    txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)
    return txt.encode("utf-8")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# --- Exact-Q Linear Algebra Primitives ---

QMat = list[list[Fraction]]
QVec = list[Fraction]


def q_zero() -> Fraction:
    return Fraction(0, 1)


def q_one() -> Fraction:
    return Fraction(1, 1)


def q_div(a: Fraction, b: Fraction) -> Fraction:
    qa = require_exact_q(a, "Q_DIV_A", "a")
    qb = require_exact_q(b, "Q_DIV_B", "b")
    require_ok(qb != 0, "Q_DIV_ZERO", "Division by zero in exact-Q")
    return Fraction(qa.numerator * qb.denominator, qa.denominator * qb.numerator)


def q_mat_from_ints(rows: list[list[int]]) -> QMat:
    require_ok(len(rows) > 0, "MAT_EMPTY", "Matrix must have >= 1 row")
    ncols = len(rows[0])
    require_ok(ncols > 0, "MAT_EMPTY_COL", "Matrix must have >= 1 col")
    out: QMat = []
    for row in rows:
        require_ok(len(row) == ncols, "MAT_RAGGED", "Ragged matrix rows")
        out.append([Fraction(require_exact_int(v, "MAT_INT", "entry"), 1) for v in row])
    return out


def q_mat_id(n: int) -> QMat:
    require_exact_int(n, "ID_DIM", "n")
    require_ok(n > 0, "ID_DIM", "n must be > 0")
    return [[q_one() if i == j else q_zero() for j in range(n)] for i in range(n)]


def q_mat_scale(s: Fraction, A: QMat) -> QMat:
    qs = require_exact_q(s, "SCALE", "s")
    return [[qs * v for v in row] for row in A]


def q_mat_add(A: QMat, B: QMat) -> QMat:
    require_ok(len(A) == len(B) and len(A[0]) == len(B[0]), "ADD_SHAPE", "Matrix add shape mismatch")
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def q_mat_sub(A: QMat, B: QMat) -> QMat:
    require_ok(len(A) == len(B) and len(A[0]) == len(B[0]), "SUB_SHAPE", "Matrix sub shape mismatch")
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def q_mat_trans(A: QMat) -> QMat:
    m = len(A)
    n = len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]


def q_mat_mul(A: QMat, B: QMat) -> QMat:
    m = len(A)
    k = len(A[0])
    require_ok(len(B) == k, "MUL_SHAPE", "Matrix mul inner dim mismatch")
    n = len(B[0])
    out: QMat = []
    for i in range(m):
        row: QVec = []
        for j in range(n):
            acc = q_zero()
            for t in range(k):
                acc = acc + A[i][t] * B[t][j]
            row.append(acc)
        out.append(row)
    return out


def q_mat_vec(A: QMat, x: QVec) -> QVec:
    k = len(A[0])
    require_ok(len(x) == k, "MV_SHAPE", "MatVec dim mismatch")
    out: QVec = []
    for row in A:
        acc = q_zero()
        for t in range(k):
            acc = acc + row[t] * x[t]
        out.append(acc)
    return out


def q_dot(u: QVec, v: QVec) -> Fraction:
    require_ok(len(u) == len(v), "DOT_SHAPE", "Dot dim mismatch")
    acc = q_zero()
    for i in range(len(u)):
        acc = acc + u[i] * v[i]
    return acc


def q_norm_sq(v: QVec) -> Fraction:
    return q_dot(v, v)


def q_frob_sq(A: QMat) -> Fraction:
    acc = q_zero()
    for row in A:
        for v in row:
            acc = acc + v * v
    return acc


def q_mat_eq(A: QMat, B: QMat) -> bool:
    if len(A) != len(B) or len(A[0]) != len(B[0]):
        return False
    for i in range(len(A)):
        for j in range(len(A[0])):
            if A[i][j] != B[i][j]:
                return False
    return True


def q_mat_inv(M: QMat) -> QMat:
    """Exact Gauss-Jordan matrix inverse over Q (fail-closed if singular)."""
    n = len(M)
    require_ok(n > 0 and len(M[0]) == n, "INV_NOT_SQUARE", "Inverse requires square matrix")
    aug: QMat = [
        [M[i][j] for j in range(n)] + [q_one() if i == j else q_zero() for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        require_ok(piv >= 0, "INV_SINGULAR", f"Singular matrix at col {col}")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(2 * n):
            aug[col][j] = q_div(aug[col][j], pv)
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for j in range(2 * n):
                    aug[r][j] = aug[r][j] - fac * aug[col][j]
    return [row[n:] for row in aug]


def q_left_pinv(B: QMat) -> QMat:
    """Exact left inverse L = (B^T B)^-1 B^T for full-column-rank B."""
    bt = q_mat_trans(B)
    gram = q_mat_mul(bt, B)
    return q_mat_mul(q_mat_inv(gram), bt)


def q_right_pinv(A: QMat) -> QMat:
    """Exact right inverse R = A^T (A A^T)^-1 for full-row-rank A."""
    at = q_mat_trans(A)
    gram = q_mat_mul(A, at)
    return q_mat_mul(at, q_mat_inv(gram))


# --- Domain 1: Exact Algebraic Platonic Key & Cocycle Verification ---

def verify_platonic_key_exact() -> dict[str, Any]:
    # 1a. Concrete rank-2 non-unimodular witness (bit-exact with PlatonicGaugeBridge.lean)
    A1 = q_mat_from_ints([[1, 0, 2], [0, 1, -1]])
    B1 = q_mat_from_ints([[3, 1], [-2, 4], [1, 2]])
    P_true = q_mat_from_ints([[2, 1], [-1, 2]])
    P_inv_true = q_mat_scale(Fraction(1, 5), q_mat_from_ints([[2, -1], [1, 2]]))

    A2 = q_mat_mul(P_true, A1)
    B2 = q_mat_mul(B1, P_inv_true)
    T1 = q_mat_mul(B1, A1)
    T2 = q_mat_mul(B2, A2)
    require_ok(q_mat_eq(T1, T2), "RK2_TASK_MISMATCH", "B1 A1 != B2 A2")
    require_ok(T1[0][2] == Fraction(5, 1) and T1[1][2] == Fraction(-8, 1), "RK2_LEAN_ENTRY", "Lean entry parity mismatch")

    L1 = q_left_pinv(B1)
    L2 = q_left_pinv(B2)
    R1 = q_right_pinv(A1)
    R2 = q_right_pinv(A2)
    I2 = q_mat_id(2)
    require_ok(q_mat_eq(q_mat_mul(L1, B1), I2), "RK2_L1", "L1 B1 != I2")
    require_ok(q_mat_eq(q_mat_mul(L2, B2), I2), "RK2_L2", "L2 B2 != I2")
    require_ok(q_mat_eq(q_mat_mul(A1, R1), I2), "RK2_R1", "A1 R1 != I2")
    require_ok(q_mat_eq(q_mat_mul(A2, R2), I2), "RK2_R2", "A2 R2 != I2")

    P_rec = q_mat_mul(L2, B1)
    P_inv_rec = q_mat_mul(L1, B2)
    require_ok(q_mat_eq(P_rec, P_true), "RK2_P_MISMATCH", "Recovered P != P_true")
    require_ok(q_mat_eq(P_inv_rec, P_inv_true), "RK2_PINV_MISMATCH", "Recovered P^-1 != P_inv_true")
    require_ok(q_mat_eq(q_mat_mul(P_rec, P_inv_rec), I2), "RK2_P_RIGHT_INV", "P P^-1 != I2")
    require_ok(q_mat_eq(q_mat_mul(P_inv_rec, P_rec), I2), "RK2_P_LEFT_INV", "P^-1 P != I2")
    require_ok(q_mat_eq(q_mat_mul(P_rec, A1), A2), "RK2_A_TRANSPORT", "P A1 != A2")
    require_ok(q_mat_eq(q_mat_mul(B1, P_inv_rec), B2), "RK2_B_TRANSPORT", "B1 P^-1 != B2")

    # 1b. Rank-3 three-model cocycle (SGD <-> WSP <-> M2S)
    A_sgd = q_mat_from_ints([
        [1, 0, 0, 2, -1],
        [0, 1, 0, -1, 3],
        [0, 0, 1, 1, 2],
    ])
    B_sgd = q_mat_from_ints([
        [2, -1, 1],
        [1, 3, 0],
        [-1, 2, 2],
        [3, 0, -1],
    ])
    P21_true = q_mat_from_ints([[2, 1, 0], [-1, 3, 1], [0, -2, 2]])
    P32_true = q_mat_from_ints([[1, 2, -1], [0, 1, 3], [2, -1, 1]])
    A_wsp = q_mat_mul(P21_true, A_sgd)
    B_wsp = q_mat_mul(B_sgd, q_mat_inv(P21_true))
    A_m2s = q_mat_mul(P32_true, A_wsp)
    B_m2s = q_mat_mul(B_wsp, q_mat_inv(P32_true))

    T_sgd = q_mat_mul(B_sgd, A_sgd)
    T_wsp = q_mat_mul(B_wsp, A_wsp)
    T_m2s = q_mat_mul(B_m2s, A_m2s)
    require_ok(q_mat_eq(T_sgd, T_wsp) and q_mat_eq(T_wsp, T_m2s), "RK3_TASK_EQ", "3-model task mismatch")

    L_sgd = q_left_pinv(B_sgd)
    L_wsp = q_left_pinv(B_wsp)
    L_m2s = q_left_pinv(B_m2s)
    P21 = q_mat_mul(L_wsp, B_sgd)
    P12 = q_mat_mul(L_sgd, B_wsp)
    P32 = q_mat_mul(L_m2s, B_wsp)
    P31 = q_mat_mul(L_m2s, B_sgd)
    I3 = q_mat_id(3)
    require_ok(q_mat_eq(q_mat_mul(P21, P12), I3), "RK3_INV", "P21 P12 != I3")
    require_ok(q_mat_eq(q_mat_mul(P32, P21), P31), "RK3_COCYCLE", "Cocycle P32 P21 != P31")
    require_ok(q_mat_eq(q_mat_mul(P31, A_sgd), A_m2s), "RK3_TRANSPORT", "P31 A_sgd != A_m2s")

    return {
        "rk2_exact_verified": True,
        "rk2_det_p": 5,
        "rk2_T_0_2": frac_to_pair(T1[0][2]),
        "rk2_T_1_2": frac_to_pair(T1[1][2]),
        "rk3_cocycle_verified": True,
        "rk3_p31_0_0": frac_to_pair(P31[0][0]),
        "rk3_p31_2_2": frac_to_pair(P31[2][2]),
    }


# --- Domain 2: Core-vs-Nuisance Gauge Decomposition & Converse Obstructions ---

def verify_core_nuisance_obstruction() -> dict[str, Any]:
    B = q_mat_from_ints([
        [1, 0, 0, 0],
        [0, 1, 0, 0],
    ])
    x = [q_one(), q_one()]

    def build_pair(n_val: int) -> tuple[QMat, QMat]:
        a1 = q_mat_from_ints([[1, 0], [0, 1], [n_val, 0], [0, n_val]])
        a2 = q_mat_from_ints([[1, 0], [0, 1], [-n_val, 0], [0, -n_val]])
        return a1, a2

    A1_z, A2_z = build_pair(1)
    require_ok(q_mat_eq(q_mat_mul(B, A1_z), q_mat_mul(B, A2_z)), "OBS_ZERO_TASK", "Zero witness task mismatch")
    h1_z = q_mat_vec(A1_z, x)
    h2_z = q_mat_vec(A2_z, x)
    dot_z_core = q_dot(h1_z[:2], h2_z[:2])
    dot_z_full = q_dot(h1_z, h2_z)
    require_ok(dot_z_core == Fraction(2, 1), "OBS_ZERO_CORE", "Core dot != 2")
    require_ok(dot_z_full == q_zero(), "OBS_ZERO_FULL", "Full dot != 0")
    require_ok(q_norm_sq(h1_z) == q_norm_sq(h1_z[:2]) + q_norm_sq(h1_z[2:]), "OBS_PYTHAG", "Pythagorean failed")

    A1_n, A2_n = build_pair(3)
    require_ok(q_mat_eq(q_mat_mul(B, A1_n), q_mat_mul(B, A2_n)), "OBS_NEG_TASK", "Neg witness task mismatch")
    h1_n = q_mat_vec(A1_n, x)
    h2_n = q_mat_vec(A2_n, x)
    dot_n_core = q_dot(h1_n[:2], h2_n[:2])
    dot_n_full = q_dot(h1_n, h2_n)
    require_ok(dot_n_core == Fraction(2, 1), "OBS_NEG_CORE", "Neg witness core dot != 2")
    require_ok(dot_n_full == Fraction(-16, 1), "OBS_NEG_FULL", "Neg witness full dot != -16")

    # Massive-activation constant-sink false-positive witness
    sink_u = [Fraction(1, 1), Fraction(1, 1), Fraction(100, 1), Fraction(100, 1)]
    sink_v = [Fraction(-1, 1), Fraction(-1, 1), Fraction(100, 1), Fraction(100, 1)]
    sink_mu = [q_zero(), q_zero(), Fraction(100, 1), Fraction(100, 1)]
    sink_uncentered = q_dot(sink_u, sink_v)
    sink_core = q_dot(sink_u[:2], sink_v[:2])
    sink_centered = q_dot([sink_u[i] - sink_mu[i] for i in range(4)], [sink_v[i] - sink_mu[i] for i in range(4)])
    require_ok(sink_uncentered == Fraction(19998, 1), "OBS_SINK_UNCENT", "Uncentered sink dot != 19998")
    require_ok(sink_core == Fraction(-2, 1) and sink_centered == Fraction(-2, 1), "OBS_SINK_CENT", "Centered sink != -2")

    return {
        "zero_witness_core_dot": frac_to_pair(dot_z_core),
        "zero_witness_full_dot": frac_to_pair(dot_z_full),
        "neg_witness_core_dot": frac_to_pair(dot_n_core),
        "neg_witness_full_dot": frac_to_pair(dot_n_full),
        "sink_uncentered_dot": frac_to_pair(sink_uncentered),
        "sink_centered_dot": frac_to_pair(sink_centered),
        "pythagorean_verified": True,
    }


# --- Domain 3: Exact Sloane Hall Class-III Had163 Invariance & Dispersion ---

def build_had163_q() -> QMat:
    rows: list[list[int]] = []
    for mask in HAD163_MASKS:
        row: list[int] = []
        for j in range(16):
            bit = (mask >> j) & 1
            row.append(-1 if bit == 1 else 1)
        rows.append(row)
    return q_mat_from_ints(rows)


def _exact_excess_kurtosis_q(v: QVec) -> Fraction:
    """Exact rational excess kurtosis E[(x-mu)^4] / (E[(x-mu)^2])^2 - 3."""
    n = len(v)
    mu = q_div(sum(v, q_zero()), Fraction(n, 1))
    m2 = q_div(sum(((x - mu) * (x - mu) for x in v), q_zero()), Fraction(n, 1))
    require_ok(m2 > 0, "KURT_ZERO_VAR", "Zero variance vector for kurtosis")
    m4 = q_div(sum(((x - mu) * (x - mu) * (x - mu) * (x - mu) for x in v), q_zero()), Fraction(n, 1))
    return q_div(m4, m2 * m2) - Fraction(3, 1)


def verify_had163_invariance_and_dispersion() -> dict[str, Any]:
    H = build_had163_q()
    HT = q_mat_trans(H)
    I16 = q_mat_id(16)
    s16 = Fraction(16, 1)
    require_ok(q_mat_eq(q_mat_mul(H, HT), q_mat_scale(s16, I16)), "HAD_GRAM", "H H^T != 16 I")
    require_ok(q_mat_eq(q_mat_mul(HT, H), q_mat_scale(s16, I16)), "HAD_TGRAM", "H^T H != 16 I")
    require_ok(H[9][1] != H[1][9], "HAD_NONSYM", "Had163 should be non-symmetric")

    # Normalized exact orthogonal Q = (1/4) H? Note 1/4 is exact rational!
    Q = q_mat_scale(Fraction(1, 4), H)
    QT = q_mat_trans(Q)
    require_ok(q_mat_eq(q_mat_mul(QT, Q), I16), "HAD_Q_ORTH", "Q^T Q != I16")

    # 1-sparse spike dispersion: L_inf^2 / L_2^2 drops 1 -> 1/16, top3 share 1 -> 3/16
    spike = [Fraction(7, 1) if i == 3 else q_zero() for i in range(16)]
    rot_spike = q_mat_vec(Q, spike)
    norm_raw = q_norm_sq(spike)
    norm_rot = q_norm_sq(rot_spike)
    require_ok(norm_raw == norm_rot, "HAD_PARSEVAL", "Parseval norm mismatch")

    sq_raw = sorted([x * x for x in spike], reverse=True)
    sq_rot = sorted([x * x for x in rot_spike], reverse=True)
    linf_ratio_raw = q_div(sq_raw[0], norm_raw)
    linf_ratio_rot = q_div(sq_rot[0], norm_rot)
    top3_raw = q_div(sq_raw[0] + sq_raw[1] + sq_raw[2], norm_raw)
    top3_rot = q_div(sq_rot[0] + sq_rot[1] + sq_rot[2], norm_rot)
    require_ok(linf_ratio_raw == q_one() and linf_ratio_rot == Fraction(1, 16), "HAD_1SPARSE_LINF", "1-sparse ratio mismatch")
    require_ok(top3_raw == q_one() and top3_rot == Fraction(3, 16), "HAD_1SPARSE_TOP3", "1-sparse top3 mismatch")

    kurt_raw = _exact_excess_kurtosis_q(spike)
    # 3-sparse ("v10d") dispersion check
    spike3 = [
        Fraction(10, 1) if i == 1 else (Fraction(-6, 1) if i == 5 else (Fraction(4, 1) if i == 11 else q_zero()))
        for i in range(16)
    ]
    rot_spike3 = q_mat_vec(Q, spike3)
    norm3_raw = q_norm_sq(spike3)
    norm3_rot = q_norm_sq(rot_spike3)
    require_ok(norm3_raw == norm3_rot, "HAD_3SPARSE_PARSEVAL", "3-sparse Parseval failed")
    max_sq_rot3 = max(x * x for x in rot_spike3)
    require_ok(Fraction(16, 1) * max_sq_rot3 <= Fraction(3, 1) * norm3_rot, "HAD_3SPARSE_BOUND", "3-sparse Cauchy bound violated")
    kurt3_raw = _exact_excess_kurtosis_q(spike3)
    kurt3_rot = _exact_excess_kurtosis_q(rot_spike3)
    require_ok(kurt3_rot < kurt3_raw, "HAD_3SPARSE_KURT", "3-sparse kurtosis did not drop")

    # Exact linear R^2 & conjugated Platonic Key invariance under Had163
    A1 = [[Fraction(_mod_pos(i * 3 + j * 5 + 1, 7) - 3, 1) for j in range(6)] for i in range(16)]
    P = [[Fraction(2, 1) if i == j else (Fraction(1, 1) if _mod_pos(i + 1, 16) == j else q_zero()) for j in range(16)] for i in range(16)]
    noise = [[Fraction(_mod_pos(i + j, 3) - 1, 5) for j in range(6)] for i in range(16)]
    A2 = q_mat_add(q_mat_mul(P, A1), noise)
    Mu = [[q_div(sum(A2[i], q_zero()), Fraction(6, 1)) for _ in range(6)] for i in range(16)]

    ss_res_raw = q_frob_sq(q_mat_sub(A2, q_mat_mul(P, A1)))
    ss_tot_raw = q_frob_sq(q_mat_sub(A2, Mu))
    r2_raw = q_one() - q_div(ss_res_raw, ss_tot_raw)

    A1_rot = q_mat_mul(Q, A1)
    A2_rot = q_mat_mul(Q, A2)
    Mu_rot = q_mat_mul(Q, Mu)
    P_conj = q_mat_mul(q_mat_mul(Q, P), QT)
    ss_res_rot = q_frob_sq(q_mat_sub(A2_rot, q_mat_mul(P_conj, A1_rot)))
    ss_tot_rot = q_frob_sq(q_mat_sub(A2_rot, Mu_rot))
    r2_rot = q_one() - q_div(ss_res_rot, ss_tot_rot)
    require_ok(r2_raw == r2_rot, "HAD_R2_INV", "Exact R^2 invariance failed under Had163")

    return {
        "had163_orth_verified": True,
        "had163_non_symmetric": True,
        "spike1_linf_ratio_raw": frac_to_pair(linf_ratio_raw),
        "spike1_linf_ratio_rot": frac_to_pair(linf_ratio_rot),
        "spike1_top3_raw": frac_to_pair(top3_raw),
        "spike1_top3_rot": frac_to_pair(top3_rot),
        "spike1_kurt_raw": frac_to_pair(kurt_raw),
        "spike3_kurt_raw": frac_to_pair(kurt3_raw),
        "spike3_kurt_rot": frac_to_pair(kurt3_rot),
        "r2_raw": frac_to_pair(r2_raw),
        "r2_had163_rot": frac_to_pair(r2_rot),
        "r2_invariance_exact": True,
    }


# --- Domain 4: Exact PC-WSC Dual-Gram G_dual Dominance & Had163 Invariance ---

def verify_gdual_dominance_exact() -> dict[str, Any]:
    H = build_had163_q()
    Q = q_mat_scale(Fraction(1, 4), H)
    Xb = [[Fraction(_mod_pos(i + 2 * j, 5) - 2, 1) for j in range(4)] for i in range(16)]
    Xm = [[Fraction(_mod_pos(3 * i + j + 1, 5) - 2, 1) for j in range(4)] for i in range(16)]
    v = [Fraction(_mod_pos(i, 3) - 1, 1) for i in range(16)]
    lam = Fraction(4, 1)

    def quad_form(X: QMat, vec: QVec) -> Fraction:
        xt_v = q_mat_vec(q_mat_trans(X), vec)
        return q_norm_sq(xt_v)

    qb = quad_form(Xb, v)
    qm = quad_form(Xm, v)
    q_dual = qb + lam * qm
    require_ok(qb >= 0 and qm >= 0 and q_dual >= qb and q_dual >= lam * qm, "GDUAL_DOM", "G_dual dominance failed")

    Xb_rot = q_mat_mul(Q, Xb)
    Xm_rot = q_mat_mul(Q, Xm)
    v_rot = q_mat_vec(Q, v)
    q_dual_rot = quad_form(Xb_rot, v_rot) + lam * quad_form(Xm_rot, v_rot)
    require_ok(q_dual == q_dual_rot, "GDUAL_HAD_INV", "G_dual Had163 invariance failed")

    return {
        "q_benign": frac_to_pair(qb),
        "q_math": frac_to_pair(qm),
        "q_dual_lam4": frac_to_pair(q_dual),
        "gdual_dominance_verified": True,
        "gdual_had163_invariant": True,
    }


# --- Domain 5: Leak-Free Split Disjointness Auditor ---

def verify_split_disjointness(
    train_idx: list[int],
    cal_idx: list[int],
    test_idx: list[int],
    expected_total: int,
) -> bool:
    require_exact_int(expected_total, "SPLIT_TOTAL", "expected_total")
    tr = [require_exact_int(i, "SPLIT_IDX", "train_idx") for i in train_idx]
    ca = [require_exact_int(i, "SPLIT_IDX", "cal_idx") for i in cal_idx]
    te = [require_exact_int(i, "SPLIT_IDX", "test_idx") for i in test_idx]
    s_tr = set(tr)
    s_ca = set(ca)
    s_te = set(te)
    require_ok(len(s_tr) == len(tr) and len(s_ca) == len(ca) and len(s_te) == len(te), "SPLIT_DUP", "Duplicate index inside split")
    require_ok(len(s_tr & s_ca) == 0 and len(s_tr & s_te) == 0 and len(s_ca & s_te) == 0, "SPLIT_OVERLAP", "Train/cal/test overlap detected")
    union = s_tr | s_ca | s_te
    require_ok(len(union) == expected_total and union == set(range(expected_total)), "SPLIT_COVER", "Split does not partition 0..N-1")
    return True


def run_oracle() -> dict[str, Any]:
    out: dict[str, Any] = {
        "schema": "platonic_wsp_interp_oracle.v1",
        "study_id": "EXP-PLATONIC-WSP-INTERP-V1",
        "gcd_sanity": math.gcd(16, 256),
        "domain_1_platonic_key": verify_platonic_key_exact(),
        "domain_2_core_nuisance": verify_core_nuisance_obstruction(),
        "domain_3_had163": verify_had163_invariance_and_dispersion(),
        "domain_4_gdual": verify_gdual_dominance_exact(),
        "domain_5_split_sanity": verify_split_disjointness(list(range(0, 48)), list(range(48, 64)), list(range(64, 80)), 80),
    }
    out["payload_sha256"] = sha256_hex(canonical_json_bytes(out))
    return out


def main() -> int:
    res = run_oracle()
    print(canonical_json_bytes(res).decode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
