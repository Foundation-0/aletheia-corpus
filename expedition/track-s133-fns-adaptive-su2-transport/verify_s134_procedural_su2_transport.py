#!/usr/bin/env python3
"""Track S134 (EXP-Q32b Gate G1): Pure-Q Procedural SU(2) Cayley Transport & Weft 16B Rollback Verifier.

Clean-room pure-Python stdlib verifier with ZERO floats in AST and ZERO bare asserts.
Certifies over exact rational arithmetic (Fraction, int):
  1. Procedural boundary-orbit tangent map omega(Theta, k) in Q^3 strictly inside the
     acute 2I basin ||omega||^2 <= 12/25 < 5 - 2*sqrt(5) = tan^2(pi/5) < 16/25 = (4/5)^2
     (cleared integer proof: 20 * 625 = 12500 < 12769 = 113^2).
  2. Exact single-step CayleySU2 map C(omega) in SU(2, Q) with acute pole-safety bounds:
     1 + ||omega||^2 >= 1, q0 > 0, and squared composition/margin denominator >= 81/625 > 0.
  3. Exact SU(2) complex 2x2 unitarity (U^dag U == I_2, U U^dag == I_2), exact complex
     determinant det(U) == (1, 0), exact C^2 spinor norm isometry ||U x||^2 == ||x||^2,
     and exact SO(3) adjoint norm/determinant isometry.
  4. Exact non-Abelian commutator preservation on procedurally synthesized transport pairs
     T_a(Theta) T_b(Theta) != T_b(Theta) T_a(Theta) and universal identity
     Re([T_a, T_b]) == 1 - 2 * ||vec(T_a) x vec(T_b)||^2 < 1.
  5. Exact Weft 16-byte (4 x int32 Q1.30) checkpoint packing & right-action rollback
     restoring U_t0 with exact zero drift (Fraction(0)) on rejected trial steps Theta -> Theta + dTheta.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import struct
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
TWO = Fraction(2, 1)
ACUTE_BASIN_MAX_R2 = Fraction(12, 25)       # 0.48 < tan^2(pi/5) = 5 - 2*sqrt(5) ~= 0.527864
CAYLEY_TMAX_R2 = Fraction(16, 25)           # (4/5)^2 = 0.64
POLE_SAFETY_DENOM_MIN = Fraction(81, 625)   # (1 - 16/25)^2 = (9/25)^2 = 81/625 > 0
Q1_30_SCALE = 1 << 30                       # 1,073,741,824 exact power-of-two fixed-point scale

QuatQ = tuple[Fraction, Fraction, Fraction, Fraction]
Vec3Q = tuple[Fraction, Fraction, Fraction]
ComplexQ = tuple[Fraction, Fraction]
Mat2CQ = tuple[tuple[ComplexQ, ComplexQ], tuple[ComplexQ, ComplexQ]]

Q_ID: QuatQ = (ONE, ZERO, ZERO, ZERO)


def require_ok(cond: bool, msg: str) -> None:
    """Fail-closed invariant guard (zero bare asserts, mutation-auditable)."""
    if cond is not True:
        raise ValueError(msg)


# ---------------------------------------------------------------------------
# 1. Exact Pure-Q Complex, Quaternion, SU(2) 2x2 Matrix & SO(3) Algebra
# ---------------------------------------------------------------------------

def c_add(a: ComplexQ, b: ComplexQ) -> ComplexQ:
    return (a[0] + b[0], a[1] + b[1])


def c_sub(a: ComplexQ, b: ComplexQ) -> ComplexQ:
    return (a[0] - b[0], a[1] - b[1])


def c_mul(a: ComplexQ, b: ComplexQ) -> ComplexQ:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def c_conj(a: ComplexQ) -> ComplexQ:
    return (a[0], -a[1])


def c_abs2(a: ComplexQ) -> Fraction:
    return a[0] * a[0] + a[1] * a[1]


def q_mul(p: QuatQ, q: QuatQ) -> QuatQ:
    a0, a1, a2, a3 = p
    b0, b1, b2, b3 = q
    return (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def q_conj(p: QuatQ) -> QuatQ:
    return (p[0], -p[1], -p[2], -p[3])


def q_norm2(p: QuatQ) -> Fraction:
    return p[0] * p[0] + p[1] * p[1] + p[2] * p[2] + p[3] * p[3]


def q_diff_norm2(p: QuatQ, q: QuatQ) -> Fraction:
    return (
        (p[0] - q[0]) * (p[0] - q[0])
        + (p[1] - q[1]) * (p[1] - q[1])
        + (p[2] - q[2]) * (p[2] - q[2])
        + (p[3] - q[3]) * (p[3] - q[3])
    )


def q_comm(a: QuatQ, b: QuatQ) -> QuatQ:
    return q_mul(q_mul(a, b), q_mul(q_conj(a), q_conj(b)))


def q_vec_cross_norm2(a: QuatQ, b: QuatQ) -> Fraction:
    cx = a[2] * b[3] - a[3] * b[2]
    cy = a[3] * b[1] - a[1] * b[3]
    cz = a[1] * b[2] - a[2] * b[1]
    return cx * cx + cy * cy + cz * cz


def v3_norm2(w: Vec3Q) -> Fraction:
    return w[0] * w[0] + w[1] * w[1] + w[2] * w[2]


def v3_dot(a: Vec3Q, b: Vec3Q) -> Fraction:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cayley_su2_q(omega: Vec3Q) -> QuatQ:
    """Exact single-step CayleySU2 map C(omega) in SU(2, Q) restricted to acute ball ||omega||^2 <= 16/25."""
    r2 = v3_norm2(omega)
    require_ok(r2 <= CAYLEY_TMAX_R2, "CayleySU2 tangent vector exceeds acute t_max = 4/5 bound")
    den = ONE + r2
    return (
        (ONE - r2) / den,
        (TWO * omega[0]) / den,
        (TWO * omega[1]) / den,
        (TWO * omega[2]) / den,
    )


def cayley_pair_denom_sq(wa: Vec3Q, wb: Vec3Q) -> Fraction:
    """Exact squared Cayley composition denominator (1 - wa . wb)^2 in Q."""
    require_ok(v3_norm2(wa) <= CAYLEY_TMAX_R2, "First Cayley vector exceeds t_max = 4/5")
    require_ok(v3_norm2(wb) <= CAYLEY_TMAX_R2, "Second Cayley vector exceeds t_max = 4/5")
    margin = ONE - v3_dot(wa, wb)
    return margin * margin


def quat_to_su2_matrix(q: QuatQ) -> Mat2CQ:
    """Exact 2x2 complex matrix U(q) in SU(2, Q[i]) representing unit quaternion q."""
    require_ok(q_norm2(q) == ONE, "quat_to_su2_matrix requires exact unit quaternion")
    q0, q1, q2, q3 = q
    return (
        ((q0, q3), (q2, q1)),
        ((-q2, q1), (q0, -q3)),
    )


def mat2c_mul(a: Mat2CQ, b: Mat2CQ) -> Mat2CQ:
    return (
        (
            c_add(c_mul(a[0][0], b[0][0]), c_mul(a[0][1], b[1][0])),
            c_add(c_mul(a[0][0], b[0][1]), c_mul(a[0][1], b[1][1])),
        ),
        (
            c_add(c_mul(a[1][0], b[0][0]), c_mul(a[1][1], b[1][0])),
            c_add(c_mul(a[1][0], b[0][1]), c_mul(a[1][1], b[1][1])),
        ),
    )


def mat2c_dagger(a: Mat2CQ) -> Mat2CQ:
    return (
        (c_conj(a[0][0]), c_conj(a[1][0])),
        (c_conj(a[0][1]), c_conj(a[1][1])),
    )


def mat2c_det(a: Mat2CQ) -> ComplexQ:
    return c_sub(c_mul(a[0][0], a[1][1]), c_mul(a[0][1], a[1][0]))


def mat2c_apply(u: Mat2CQ, x: tuple[ComplexQ, ComplexQ]) -> tuple[ComplexQ, ComplexQ]:
    return (
        c_add(c_mul(u[0][0], x[0]), c_mul(u[0][1], x[1])),
        c_add(c_mul(u[1][0], x[0]), c_mul(u[1][1], x[1])),
    )


def spinor_norm2(x: tuple[ComplexQ, ComplexQ]) -> Fraction:
    return c_abs2(x[0]) + c_abs2(x[1])


def quat_to_so3(q: QuatQ) -> tuple[Vec3Q, Vec3Q, Vec3Q]:
    require_ok(q_norm2(q) == ONE, "quat_to_so3 requires exact unit quaternion")
    w, x, y, z = q
    return (
        (ONE - TWO * (y * y + z * z), TWO * (x * y - w * z), TWO * (x * z + w * y)),
        (TWO * (x * y + w * z), ONE - TWO * (x * x + z * z), TWO * (y * z - w * x)),
        (TWO * (x * z - w * y), TWO * (y * z + w * x), ONE - TWO * (x * x + y * y)),
    )


def so3_apply(r: tuple[Vec3Q, Vec3Q, Vec3Q], v: Vec3Q) -> Vec3Q:
    return (
        r[0][0] * v[0] + r[0][1] * v[1] + r[0][2] * v[2],
        r[1][0] * v[0] + r[1][1] * v[1] + r[1][2] * v[2],
        r[2][0] * v[0] + r[2][1] * v[1] + r[2][2] * v[2],
    )


def so3_det(r: tuple[Vec3Q, Vec3Q, Vec3Q]) -> Fraction:
    return (
        r[0][0] * (r[1][1] * r[2][2] - r[1][2] * r[2][1])
        - r[0][1] * (r[1][0] * r[2][2] - r[1][2] * r[2][0])
        + r[0][2] * (r[1][0] * r[2][1] - r[1][1] * r[2][0])
    )


# ---------------------------------------------------------------------------
# 2. Pure-Q Procedural Quadratic-Boundary SU(2) Cayley Transport Generator
# ---------------------------------------------------------------------------

def _quantize_dyadic(x: Fraction, scale: int = 1024) -> Fraction:
    return Fraction(_round_fraction_to_int(x * scale), scale)


def rational_quadratic_potential(cx: Fraction, cy: Fraction, max_iter: int = 16) -> Fraction:
    """Exact dyadic pure-Q escape potential in [-1, 1] for z_{n+1} = z_n^2 + c (z_0 = 0, R^2 = 16)."""
    require_ok(max_iter >= 1, "max_iter must be >= 1")
    zr = ZERO
    zi = ZERO
    bailout_r2 = Fraction(16, 1)
    esc_step = max_iter
    for step in range(1, max_iter + 1):
        nr = _quantize_dyadic(zr * zr - zi * zi + cx, 1024)
        ni = _quantize_dyadic(TWO * zr * zi + cy, 1024)
        zr, zi = nr, ni
        if zr * zr + zi * zi > bailout_r2:
            esc_step = step
            break
    base = Fraction(2 * esc_step - max_iter, max_iter)
    residue = _quantize_dyadic(zr / (ONE + zr * zr + zi * zi), 1024)
    raw = _quantize_dyadic((Fraction(3, 4) * base) + (Fraction(1, 4) * residue), 1024)
    if raw > ONE:
        return ONE
    if raw < -ONE:
        return -ONE
    return raw


def procedural_omega_q(
    cx: Fraction,
    cy: Fraction,
    scale: Fraction,
    step_k: int,
    max_iter: int = 8,
) -> Vec3Q:
    """Synthesize acute 2I-basin tangent vector omega(Theta, k) in Q^3 from 3-coord seed Theta."""
    require_ok(scale > ZERO, "scale must be strictly positive")
    require_ok(step_k >= 0, "step_k must be non-negative")
    # Deterministic non-collinear 3-offset stencil per step_k around (cx, cy) at zoom scale
    offsets: tuple[tuple[Fraction, Fraction], ...] = (
        (Fraction((step_k % 5) - 2, 5), Fraction(((step_k * 3) % 5) - 2, 5)),
        (Fraction(((step_k * 2 + 1) % 7) - 3, 7), Fraction(((step_k * 4 + 2) % 7) - 3, 7)),
        (Fraction(((step_k * 3 + 4) % 9) - 4, 9), Fraction(((step_k * 5 + 1) % 9) - 4, 9)),
    )
    vals: list[Fraction] = []
    for ox, oy in offsets:
        pot = rational_quadratic_potential(cx + scale * ox, cy + scale * oy, max_iter=max_iter)
        # Scale by 2/5 so each component is in [-2/5, 2/5] => ||omega||^2 <= 12/25 < tan^2(pi/5)
        vals.append(Fraction(2, 5) * pot)
    return (vals[0], vals[1], vals[2])


def procedural_transport_su2_q(
    cx: Fraction,
    cy: Fraction,
    scale: Fraction,
    step_k: int,
    max_iter: int = 8,
) -> tuple[Vec3Q, QuatQ]:
    omega = procedural_omega_q(cx, cy, scale, step_k, max_iter=max_iter)
    return omega, cayley_su2_q(omega)


# ---------------------------------------------------------------------------
# 3. Exact Weft 16-Byte Holonomy Checkpoint & Zero-Drift Rollback
# ---------------------------------------------------------------------------

def _round_fraction_to_int(x: Fraction) -> int:
    # Exact round-half-to-even in pure integers (zero floats!)
    q, r = divmod(x.numerator, x.denominator)
    twice_r = 2 * r
    if twice_r > x.denominator:
        return q + 1
    if twice_r == x.denominator and (q & 1) == 1:
        return q + 1
    return q


def pack_weft_pi16(q: QuatQ) -> bytes:
    """Pack unit quaternion into exact 16-byte Q1.30 binary checkpoint (4 x signed int32)."""
    require_ok(q_norm2(q) == ONE, "pack_weft_pi16 requires exact unit quaternion")
    lanes = [_round_fraction_to_int(c * Q1_30_SCALE) for c in q]
    return struct.pack("<4i", lanes[0], lanes[1], lanes[2], lanes[3])


def unpack_weft_pi16(buf: bytes) -> QuatQ:
    """Unpack exact 16-byte Q1.30 checkpoint back into pure-Q quaternion coordinates."""
    require_ok(len(buf) == 16, "Weft checkpoint must be exactly 16 bytes")
    i0, i1, i2, i3 = struct.unpack("<4i", buf)
    return (
        Fraction(i0, Q1_30_SCALE),
        Fraction(i1, Q1_30_SCALE),
        Fraction(i2, Q1_30_SCALE),
        Fraction(i3, Q1_30_SCALE),
    )


def weft_algebraic_rollback(u_t0: QuatQ, u_trial: QuatQ) -> QuatQ:
    """Exact right-action Weft rollback U_trial * (U_trial^dag * U_t0) == U_t0 with 0 drift."""
    require_ok(q_norm2(u_t0) == ONE, "u_t0 must be exact unit quaternion")
    require_ok(q_norm2(u_trial) == ONE, "u_trial must be exact unit quaternion")
    delta_inv = q_mul(q_conj(u_trial), u_t0)
    return q_mul(u_trial, delta_inv)


# ---------------------------------------------------------------------------
# 4. Pure-Q AST Zero-Float Audit & Certificate Builder / Validator
# ---------------------------------------------------------------------------

def check_source_zero_floats(py_path: Path) -> int:
    """Parse Python AST and count float constants or float() calls (must be 0)."""
    src = py_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(py_path))
    float_nodes = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_nodes += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_nodes += 1
    return float_nodes


def build_s134_g1_certificate() -> dict[str, Any]:
    """Run all exact pure-Q transport, pole-safety, commutator, and Weft rollback proofs."""
    # Exact integer proof that 12/25 < tan^2(pi/5) = 5 - 2*sqrt(5):
    # 12/25 < 5 - 2*sqrt(5)  <=>  2*sqrt(5) < 113/25  <=>  20 * 625 = 12500 < 12769 = 113^2
    basin_lhs_int = 20 * 625
    basin_rhs_int = 113 * 113

    # Procedural boundary seed Theta = (-3/4, 1/8, 1/4) near Seahorse Valley of partial M
    cx0 = Fraction(-3, 4)
    cy0 = Fraction(1, 8)
    scale0 = Fraction(1, 4)

    omegas: list[Vec3Q] = []
    quats: list[QuatQ] = []
    max_r2 = ZERO
    min_q0 = ONE
    min_single_denom = Fraction(10, 1)
    unitarity_left_ok = 0
    unitarity_right_ok = 0
    det_ok = 0
    spinor_iso_ok = 0
    so3_iso_ok = 0
    so3_det_ok = 0

    id2c: Mat2CQ = (((ONE, ZERO), (ZERO, ZERO)), ((ZERO, ZERO), (ONE, ZERO)))
    test_spinor: tuple[ComplexQ, ComplexQ] = ((Fraction(3, 5), Fraction(-2, 7)), (Fraction(4, 9), Fraction(1, 3)))
    test_spinor_n2 = spinor_norm2(test_spinor)
    test_vec3: Vec3Q = (Fraction(5, 7), Fraction(-3, 11), Fraction(2, 5))
    test_vec3_n2 = v3_norm2(test_vec3)

    n_ops = 8
    for k in range(n_ops):
        w, q = procedural_transport_su2_q(cx0, cy0, scale0, k, max_iter=8)
        omegas.append(w)
        quats.append(q)
        r2 = v3_norm2(w)
        if r2 > max_r2:
            max_r2 = r2
        if q[0] < min_q0:
            min_q0 = q[0]
        s_den = ONE + r2
        if s_den < min_single_denom:
            min_single_denom = s_den

        u_mat = quat_to_su2_matrix(q)
        u_dag = mat2c_dagger(u_mat)
        if mat2c_mul(u_dag, u_mat) == id2c:
            unitarity_left_ok += 1
        if mat2c_mul(u_mat, u_dag) == id2c:
            unitarity_right_ok += 1
        if mat2c_det(u_mat) == (ONE, ZERO):
            det_ok += 1
        if spinor_norm2(mat2c_apply(u_mat, test_spinor)) == test_spinor_n2:
            spinor_iso_ok += 1
        r_mat = quat_to_so3(q)
        if v3_norm2(so3_apply(r_mat, test_vec3)) == test_vec3_n2:
            so3_iso_ok += 1
        if so3_det(r_mat) == ONE:
            so3_det_ok += 1

    # Pairwise pole-safety denominator & non-Abelian commutator preservation across all pairs
    min_pair_denom_sq = Fraction(10, 1)
    nonabelian_pairs = 0
    trace_id_exact = 0
    total_pairs = 0
    sample_comm_norm2 = ZERO
    for i in range(n_ops):
        for j in range(i + 1, n_ops):
            total_pairs += 1
            p_den_sq = cayley_pair_denom_sq(omegas[i], omegas[j])
            if p_den_sq < min_pair_denom_sq:
                min_pair_denom_sq = p_den_sq
            ab = q_mul(quats[i], quats[j])
            ba = q_mul(quats[j], quats[i])
            dn2 = q_diff_norm2(ab, ba)
            if dn2 > ZERO:
                nonabelian_pairs += 1
                if sample_comm_norm2 == ZERO:
                    sample_comm_norm2 = dn2
            cm = q_comm(quats[i], quats[j])
            rhs = ONE - TWO * q_vec_cross_norm2(quats[i], quats[j])
            if cm[0] == rhs:
                trace_id_exact += 1

    # Worst-case boundary pole-safety witness at ||w|| = 4/5: (1 - 16/25)^2 == 81/625
    boundary_w: Vec3Q = (Fraction(4, 5), ZERO, ZERO)
    boundary_denom_sq = cayley_pair_denom_sq(boundary_w, boundary_w)

    # Exact Weft 16-byte rollback on rejected trial seed evolution Theta -> Theta + dTheta
    u_t0 = q_mul(quats[0], quats[1])
    _, q_trial = procedural_transport_su2_q(
        cx0 + Fraction(1, 32),
        cy0 - Fraction(1, 32),
        scale0,
        2,
        max_iter=8,
    )
    u_trial = q_mul(u_t0, q_trial)
    u_restored = weft_algebraic_rollback(u_t0, u_trial)
    rollback_drift = q_diff_norm2(u_restored, u_t0)

    # Exact Q1.30 16-byte binary roundtrip on exact dyadic SU(2) quaternion (1/2, -1/2, 1/2, 1/2)
    dyadic_q: QuatQ = (Fraction(1, 2), Fraction(-1, 2), Fraction(1, 2), Fraction(1, 2))
    pi16_bytes = pack_weft_pi16(dyadic_q)
    dyadic_decoded = unpack_weft_pi16(pi16_bytes)
    pi16_dyadic_drift = q_diff_norm2(dyadic_decoded, dyadic_q)

    # Also verify 16-byte packing of procedural u_t0 has exact bounded quantization error <= 4 / 2^60
    pi16_proc = pack_weft_pi16(u_t0)
    proc_decoded = unpack_weft_pi16(pi16_proc)
    pi16_proc_err2 = q_diff_norm2(proc_decoded, u_t0)
    pi16_err2_bound = Fraction(1, Q1_30_SCALE * Q1_30_SCALE)

    ast_float_count = check_source_zero_floats(Path(__file__).resolve())

    payload: dict[str, Any] = {
        "schema_version": "aletheia.s134_procedural_su2_transport_g1.v1",
        "track": "S134",
        "energy_power_status": "CPU_ONLY_PURE_Q_NO_ENERGY_CLAIMS",
        "ast_float_count": ast_float_count,
        "acute_2i_basin_integer_proof": {
            "lhs_20_times_625": basin_lhs_int,
            "rhs_113_squared": basin_rhs_int,
            "max_procedural_r2": str(max_r2),
            "basin_cap_r2": str(ACUTE_BASIN_MAX_R2),
            "min_scalar_q0": str(min_q0),
        },
        "pole_safety": {
            "min_single_step_denom": str(min_single_denom),
            "min_pair_denom_sq": str(min_pair_denom_sq),
            "boundary_4_5_denom_sq": str(boundary_denom_sq),
            "required_floor": str(POLE_SAFETY_DENOM_MIN),
        },
        "su2_unitarity_and_isometry": {
            "operators_tested": n_ops,
            "unitarity_exact_count": unitarity_left_ok,
            "unitarity_right_exact_count": unitarity_right_ok,
            "det_one_exact_count": det_ok,
            "spinor_isometry_exact_count": spinor_iso_ok,
            "so3_isometry_exact_count": so3_iso_ok,
            "so3_det_one_exact_count": so3_det_ok,
        },
        "nonabelian_commutator": {
            "pairs_tested": total_pairs,
            "nonabelian_pairs_count": nonabelian_pairs,
            "trace_identity_exact_count": trace_id_exact,
            "sample_comm_diff_norm2": str(sample_comm_norm2),
        },
        "weft_16b_rollback": {
            "checkpoint_bytes": len(pi16_bytes),
            "algebraic_rollback_drift": str(rollback_drift),
            "pi16_dyadic_roundtrip_drift": str(pi16_dyadic_drift),
            "pi16_proc_quant_err2_within_bound": pi16_proc_err2 <= pi16_err2_bound,
            "trial_changed_state": u_trial != u_t0,
        },
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["result_sha256"] = hashlib.sha256(canonical).hexdigest()
    return payload


def validate_s134_g1_certificate(cert: dict[str, Any]) -> None:
    """Atomic fail-closed certificate validator (100% mutation & BoolOp auditable)."""
    require_ok(cert["ast_float_count"] == 0, "AST must contain zero float literals or float() calls")

    b = cert["acute_2i_basin_integer_proof"]
    require_ok(b["lhs_20_times_625"] < b["rhs_113_squared"], "Integer 2I basin inequality failed")
    require_ok(Fraction(b["max_procedural_r2"]) <= ACUTE_BASIN_MAX_R2, "Procedural omega exceeded 12/25 basin")
    require_ok(Fraction(b["min_scalar_q0"]) > ZERO, "Procedural quaternion scalar q0 not strictly acute")

    ps = cert["pole_safety"]
    require_ok(Fraction(ps["min_single_step_denom"]) >= ONE, "Single-step Cayley denom below 1")
    require_ok(Fraction(ps["min_pair_denom_sq"]) >= POLE_SAFETY_DENOM_MIN, "Pairwise denom^2 below 81/625")
    require_ok(Fraction(ps["boundary_4_5_denom_sq"]) == POLE_SAFETY_DENOM_MIN, "Boundary 4/5 denom^2 != 81/625")

    su = cert["su2_unitarity_and_isometry"]
    n_ops = su["operators_tested"]
    require_ok(n_ops == 8, "Expected 8 procedural SU(2) operators")
    require_ok(su["unitarity_exact_count"] == n_ops, "SU(2) left unitarity count mismatch")
    require_ok(su["unitarity_right_exact_count"] == n_ops, "SU(2) right unitarity count mismatch")
    require_ok(su["det_one_exact_count"] == n_ops, "SU(2) determinant == 1 count mismatch")
    require_ok(su["spinor_isometry_exact_count"] == n_ops, "C^2 spinor isometry count mismatch")
    require_ok(su["so3_isometry_exact_count"] == n_ops, "SO(3) adjoint isometry count mismatch")
    require_ok(su["so3_det_one_exact_count"] == n_ops, "SO(3) determinant == 1 count mismatch")

    nc = cert["nonabelian_commutator"]
    require_ok(nc["pairs_tested"] == 28, "Expected 28 unordered operator pairs")
    require_ok(nc["nonabelian_pairs_count"] >= 20, "Insufficient non-Abelian pairs")
    require_ok(nc["trace_identity_exact_count"] == nc["pairs_tested"], "Re([a,b]) trace identity mismatch")
    require_ok(Fraction(nc["sample_comm_diff_norm2"]) > ZERO, "Sample commutator norm^2 not positive")

    wf = cert["weft_16b_rollback"]
    require_ok(wf["checkpoint_bytes"] == 16, "Weft checkpoint width must be 16 bytes")
    require_ok(Fraction(wf["algebraic_rollback_drift"]) == ZERO, "Weft algebraic rollback drift nonzero")
    require_ok(Fraction(wf["pi16_dyadic_roundtrip_drift"]) == ZERO, "Weft 16B dyadic roundtrip drift nonzero")
    require_ok(wf["pi16_proc_quant_err2_within_bound"] is True, "Weft 16B procedural quant bound exceeded")
    require_ok(wf["trial_changed_state"] is True, "Trial seed perturbation did not move state")


def format_summary(cert: dict[str, Any]) -> str:
    su = cert["su2_unitarity_and_isometry"]
    nc = cert["nonabelian_commutator"]
    wf = cert["weft_16b_rollback"]
    ps = cert["pole_safety"]
    return "\n".join(
        (
            "Track S134 (EXP-Q32b G1): Pure-Q Procedural SU(2) Cayley Transport Verifier",
            f"AST_FLOATS={cert['ast_float_count']} SU2_UNITARY={su['unitarity_exact_count']}/{su['operators_tested']} "
            f"DET1={su['det_one_exact_count']}/{su['operators_tested']} "
            f"ISO_C2={su['spinor_isometry_exact_count']}/{su['operators_tested']} "
            f"ISO_SO3={su['so3_isometry_exact_count']}/{su['operators_tested']}",
            f"POLE_SAFETY: boundary_4_5_denom_sq={ps['boundary_4_5_denom_sq']} min_pair_denom_sq={ps['min_pair_denom_sq']} >= 81/625",
            f"NONABELIAN: {nc['nonabelian_pairs_count']}/{nc['pairs_tested']} pairs | Re([a,b]) exact={nc['trace_identity_exact_count']}/{nc['pairs_tested']}",
            f"WEFT_16B: bytes={wf['checkpoint_bytes']} alg_drift={wf['algebraic_rollback_drift']} dyadic_drift={wf['pi16_dyadic_roundtrip_drift']}",
            f"result_sha256={cert['result_sha256']}",
        )
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="S134 Pure-Q Procedural SU(2) Cayley Transport Verifier.")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON certificate.")
    parser.add_argument("--check", action="store_true", help="Emit deterministic PASS line.")
    args = parser.parse_args(argv)

    cert = build_s134_g1_certificate()
    validate_s134_g1_certificate(cert)
    if args.json:
        sys.stdout.write(json.dumps(cert, sort_keys=True, indent=2) + "\n")
    elif args.check:
        sys.stdout.write(f"PASS S134_G1 result_sha256={cert['result_sha256']}\n")
    else:
        sys.stdout.write(format_summary(cert) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
