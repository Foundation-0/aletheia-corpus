#!/usr/bin/env python3
"""Track S155 (EXP-Q29c / Wave-13 Portal 144): Pure-Q/Z Algebraic Lowering &
Self-Bound Live Receipt Verifier for Zero-dGPU HoloSphere-V3 AVX-512 VNNI.

Strict Hygiene & Pure-Q Guarantees:
  - Pure Python 3 stdlib, CPU-only, ZERO external dependencies.
  - ZERO float literals, ZERO ast.Div ('/'), ZERO math.* calls outside {gcd, isqrt},
    ZERO non-2-arg or str/float Fraction(...), ZERO bare assert statements.
  - Strict Owner Laptop Energy Policy: validates energy_power_status ==
    UNCONTROLLED_LAPTOP_NOT_CLAIMED and rejects any mJ/tok, RAPL, or Watt
    telemetry key/value anywhere in the live receipt JSON.
  - Fail-closed --check validates both pure-Q/Z operator proofs and on-disk
    s155_zero_dgpu_woodbury_results.json (including dynamic Law-4 gate recomputation).
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import hmac
import json
from fractions import Fraction
from pathlib import Path
from typing import Any

SCHEMA_VERSION = "aletheia.s155_verifier_certificate.v1"
RECEIPT_SCHEMA = "aletheia.s155_zero_dgpu_woodbury_lowering.v1"
ENERGY_POLICY_STATUS = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
PINNED_SILIKERNELS_C_SHA256 = "73019680c8399aa734e22fc1121c2a3577e42af1c85d4909a215b7ba7890352f"
PINNED_PREREG_W13_SHA256 = "a3db34dbfd54fb4b081483b614f1a409434a35d009e84c09f7daa8d3deefa3cd"

ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
TWO = Fraction(2, 1)

HEX_DIGITS = frozenset("0123456789abcdef")
FORBIDDEN_ENERGY_TOKENS = ("mj/tok", "mj_per_tok", "rapl_mj", "power_draw_w", "nvml_w")

QuatQ = tuple[Fraction, Fraction, Fraction, Fraction]
Mat2Q = tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]
Vec2Q = tuple[Fraction, Fraction]


def require_ok(cond: bool, msg: str) -> None:
    """Fail-closed runtime invariant guard (zero bare asserts)."""
    if cond is not True:
        raise ValueError(msg)


def q_div(a: Fraction, b: Fraction) -> Fraction:
    """Exact rational division a / b without Python ast.Div ('/')."""
    require_ok(b != ZERO, "Rational division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def parse_q_str(text: Any, label: str) -> Fraction:
    """Parse canonical 'num/den' string into exact reduced Fraction (zero float/1-arg Fraction)."""
    require_ok(isinstance(text, str), f"{label} must be a string")
    parts = text.split("/")
    require_ok(len(parts) == 2, f"{label} must have 'num/den' format")
    num = int(parts[0], 10)
    den = int(parts[1], 10)
    require_ok(den >= 1, f"{label} denominator must be >= 1")
    return Fraction(num, den)


def is_hex64(value: Any) -> bool:
    """Return True iff value is a 64-character lowercase hex SHA-256 string."""
    if not isinstance(value, str):
        return False
    if len(value) != 64:
        return False
    for ch in value:
        if ch not in HEX_DIGITS:
            return False
    return True


def assert_no_floats_or_energy_claims(obj: Any) -> None:
    """Recursively reject runtime floats and forbidden laptop energy telemetry tokens."""
    require_ok(not isinstance(obj, float), "Runtime float forbidden in pure-Q payload")
    if isinstance(obj, str):
        low = obj.lower()
        for tok in FORBIDDEN_ENERGY_TOKENS:
            require_ok(tok not in low, f"Forbidden laptop energy token {tok!r} in payload")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_floats_or_energy_claims(k)
            assert_no_floats_or_energy_claims(v)
    elif isinstance(obj, (list, tuple)):
        for item in obj:
            assert_no_floats_or_energy_claims(item)


def canonical_sha256(obj: dict[str, Any], exclude_key: str) -> str:
    assert_no_floats_or_energy_claims(obj)
    payload = {k: v for k, v in obj.items() if k != exclude_key}
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


# =============================================================================
# Hardened AST Zero-Float / Zero-Div / Zero-Log Guard
# =============================================================================

def check_source_zero_floats_and_logs(py_path: Path) -> int:
    """Parse Python AST and count forbidden float/div/math/Fraction(str|1-arg) constructs (must be 0)."""
    src = py_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(py_path))
    forbidden_names = frozenset(("float", "log", "log2", "log10", "sqrt", "complex"))
    allowed_math = frozenset(("gcd", "isqrt"))
    bad_nodes = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                bad_nodes += 1
        elif isinstance(node, ast.Div):
            bad_nodes += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module == "math":
                for alias in node.names:
                    if alias.name not in allowed_math:
                        bad_nodes += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name):
                if fn.id in forbidden_names:
                    bad_nodes += 1
                elif fn.id == "Fraction":
                    if len(node.args) != 2:
                        bad_nodes += 1
                    elif len(node.keywords) != 0:
                        bad_nodes += 1
                    else:
                        for arg in node.args:
                            if isinstance(arg, ast.Constant):
                                if isinstance(arg.value, (str, float)):
                                    bad_nodes += 1
            elif isinstance(fn, ast.Attribute):
                if fn.attr in forbidden_names:
                    bad_nodes += 1
                elif isinstance(fn.value, ast.Name):
                    if fn.value.id == "math":
                        if fn.attr not in allowed_math:
                            bad_nodes += 1
                    elif fn.attr == "Fraction":
                        bad_nodes += 1
    return bad_nodes


# =============================================================================
# Pure-Q/Z Operator Primitives (Woodbury, CayleySU2, A_16 VPDPBUSD & SECDED, Weft)
# =============================================================================

def mat2_vec2(m: Mat2Q, v: Vec2Q) -> Vec2Q:
    return (
        m[0][0] * v[0] + m[0][1] * v[1],
        m[1][0] * v[0] + m[1][1] * v[1],
    )


def mat2_add(a: Mat2Q, b: Mat2Q) -> Mat2Q:
    return (
        (a[0][0] + b[0][0], a[0][1] + b[0][1]),
        (a[1][0] + b[1][0], a[1][1] + b[1][1]),
    )


def mat2_scale(c: Fraction, m: Mat2Q) -> Mat2Q:
    return (
        (c * m[0][0], c * m[0][1]),
        (c * m[1][0], c * m[1][1]),
    )


def outer2(u: Vec2Q, v: Vec2Q) -> Mat2Q:
    return (
        (u[0] * v[0], u[0] * v[1]),
        (u[1] * v[0], u[1] * v[1]),
    )


def gated_deltanet_step_q(
    s_prev: Mat2Q,
    k_vec: Vec2Q,
    y_vec: Vec2Q,
    gamma: Fraction,
    eta: Fraction,
) -> Mat2Q:
    """Single-step GatedDeltaNet / HoloSphere S_fast recurrence: S_t = gamma*S_{t-1} + eta*(y_t - S_{t-1} k_t) k_t^T."""
    require_ok(gamma > ZERO, "gamma must be > 0")
    require_ok(eta > ZERO, "eta must be > 0")
    pred = mat2_vec2(s_prev, k_vec)
    err = (y_vec[0] - pred[0], y_vec[1] - pred[1])
    return mat2_add(mat2_scale(gamma, s_prev), mat2_scale(eta, outer2(err, k_vec)))


def q_mul(a: QuatQ, b: QuatQ) -> QuatQ:
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def q_conj(a: QuatQ) -> QuatQ:
    return (a[0], -a[1], -a[2], -a[3])


def q_norm2(a: QuatQ) -> Fraction:
    return a[0] * a[0] + a[1] * a[1] + a[2] * a[2] + a[3] * a[3]


def cayley_su2_q(wx: Fraction, wy: Fraction, wz: Fraction) -> QuatQ:
    """Exact SFU-free rational CayleySU2 map C(w) = ((1 - ||w||^2) + 2w) / (1 + ||w||^2) in S^3(Q)."""
    w2 = wx * wx + wy * wy + wz * wz
    den = ONE + w2
    return (
        q_div(ONE - w2, den),
        q_div(TWO * wx, den),
        q_div(TWO * wy, den),
        q_div(TWO * wz, den),
    )


def a16_secded_syndrome(w16: int) -> int:
    """Exact 5-bit [16, 11, 4] Extended Hamming A_16 syndrome on 16-bit LSB bit-plane."""
    require_ok(w16 >= 0, "w16 must be >= 0")
    require_ok(w16 < 65536, "w16 must be < 65536")
    p0 = (w16 & 0xFFFF).bit_count() & 1
    p1 = (w16 & 0xAAAA).bit_count() & 1
    p2 = (w16 & 0xCCCC).bit_count() & 1
    p3 = (w16 & 0xF0F0).bit_count() & 1
    p4 = (w16 & 0xFF00).bit_count() & 1
    return p0 | (p1 << 1) | (p2 << 2) | (p3 << 3) | (p4 << 4)


def a16_secded_decode(w16: int) -> tuple[int, str]:
    """Decode 16-bit A_16 LSB plane returning (repaired_w16, status in {'CLEAN', 'SEC_HEALED', 'DED_DETECTED'})."""
    syn = a16_secded_syndrome(w16)
    if syn == 0:
        return (w16, "CLEAN")
    if (syn & 1) == 1:
        pos = (syn >> 1) & 0xF
        return (w16 ^ (1 << pos), "SEC_HEALED")
    return (w16, "DED_DETECTED")


def vpdpbusd_bias_dot_exact(c_nibbles: tuple[int, ...], xq_s8: tuple[int, ...]) -> tuple[int, int]:
    """Verify exact A_16 VPDPBUSD +8 bias-shift equivalence: sum(c*x) == sum((c+8)*x) - 8*sum(x)."""
    require_ok(len(c_nibbles) == 32, "c_nibbles must have length 32")
    require_ok(len(xq_s8) == 32, "xq_s8 must have length 32")
    direct = 0
    unsigned_mac = 0
    sum_x = 0
    for c, x in zip(c_nibbles, xq_s8):
        require_ok(-8 <= c, "nibble c must be >= -8")
        require_ok(c <= 7, "nibble c must be <= 7")
        require_ok(-127 <= x, "xq must be >= -127")
        require_ok(x <= 127, "xq must be <= 127")
        direct += c * x
        unsigned_mac += (c + 8) * x
        sum_x += x
    return (direct, unsigned_mac - 8 * sum_x)


def compute_holosphere_v3_arena_bytes() -> dict[str, int]:
    """Exact closed-form byte budget of HoloSphere-V3 15M (D=512, H=16, L=6, d_ff=800, V=256)."""
    d_model, n_heads, n_layers, d_ff = 512, 16, 6, 800
    c_dim = 3 * n_heads
    w_omega_d = 3 * (d_model // 4)
    # 9 A_16 linear matrices per layer across 6 layers = 54 matrices
    layer_proj_dims = (
        (d_model, d_model),
        (d_model, d_model),
        (c_dim, d_model),
        (d_model, d_model),
        (w_omega_d, d_model),
        (d_model, d_model),
        (d_ff, d_model),
        (d_ff, d_model),
        (d_model, d_ff),
    )
    total_cw = 0
    a16_bytes = 0
    for out_d, in_d in layer_proj_dims:
        cw_layer = out_d * (in_d // 16)
        grp_layer = out_d * (in_d // 32)
        total_cw += n_layers * cw_layer
        a16_bytes += n_layers * (cw_layer * 8 + grp_layer * 2)
    conv_w_bytes = d_model * 4 * 4
    w_q_fast_bytes = n_layers * n_heads * 32 * 32 * 4
    omega_scale_bytes = n_layers * (d_model // 4) * 4
    weight_bytes = a16_bytes + conv_w_bytes + w_q_fast_bytes + omega_scale_bytes

    conv_ring_bytes = 4 * d_model * 4
    s_fast_bytes = n_layers * n_heads * 32 * 32 * 4
    u_state_bytes = n_layers * n_heads * 8 * 16  # 768 spinors x 16 B HoloSpherePiRollback16
    k_ring_bytes = n_layers * n_heads * 8 * 32 * 4
    v_ring_bytes = n_layers * n_heads * 8 * 32 * 4
    state_bytes = conv_ring_bytes + s_fast_bytes + u_state_bytes + k_ring_bytes + v_ring_bytes

    return {
        "total_a16_codewords": total_cw,
        "weight_bytes": weight_bytes,
        "state_bytes": state_bytes,
        "total_live_bytes": weight_bytes + state_bytes,
        "weft_total_holonomy_bytes": u_state_bytes,
    }


# =============================================================================
# Pure-Q/Z Lowering Analysis & Self-Bound Receipt Verification
# =============================================================================

def certify_algebraic_lowering() -> dict[str, Any]:
    # 1. Pillar A: S_fast Woodbury <-> OpenVINO #40302 GatedDeltaNet 2-step sequential vs chunked WY exact parity
    gamma = Fraction(9, 10)
    eta = Fraction(3, 20)
    s0: Mat2Q = ((Fraction(1, 5), Fraction(-1, 10)), (Fraction(3, 20), Fraction(2, 5)))
    k1: Vec2Q = (Fraction(3, 5), Fraction(4, 5))
    y1: Vec2Q = (Fraction(1, 2), Fraction(-1, 4))
    k2: Vec2Q = (Fraction(-4, 5), Fraction(3, 5))
    y2: Vec2Q = (Fraction(2, 3), Fraction(1, 3))

    s1_seq = gated_deltanet_step_q(s0, k1, y1, gamma, eta)
    s2_seq = gated_deltanet_step_q(s1_seq, k2, y2, gamma, eta)

    # Exact chunked rank-2 Woodbury / WY form:
    # e1 = y1 - S0 k1
    # e2 = y2 - S1 k2 = y2 - gamma*(S0 k2) - eta*(k1^T k2)*e1  (lower-triangular coupling!)
    # S2 = gamma^2 * S0 + gamma*eta*e1*k1^T + eta*e2*k2^T
    s0_k1 = mat2_vec2(s0, k1)
    e1: Vec2Q = (y1[0] - s0_k1[0], y1[1] - s0_k1[1])
    k1_dot_k2 = k1[0] * k2[0] + k1[1] * k2[1]
    s0_k2 = mat2_vec2(s0, k2)
    e2: Vec2Q = (
        y2[0] - gamma * s0_k2[0] - eta * k1_dot_k2 * e1[0],
        y2[1] - gamma * s0_k2[1] - eta * k1_dot_k2 * e1[1],
    )
    s2_wy = mat2_add(
        mat2_scale(gamma * gamma, s0),
        mat2_add(mat2_scale(gamma * eta, outer2(e1, k1)), mat2_scale(eta, outer2(e2, k2))),
    )
    woodbury_chunk_exact = s2_seq == s2_wy

    # 2. Pillar B (W13-OBS-3a): CayleySU2 norm preservation & non-Abelian obstruction vs Euclidean GatedDeltaNet
    u1 = cayley_su2_q(Fraction(1, 2), Fraction(1, 3), ZERO)
    u2 = cayley_su2_q(ZERO, Fraction(1, 4), Fraction(-1, 2))
    x_q: QuatQ = (Fraction(3, 5), Fraction(-4, 5), ZERO, ZERO)
    xt_q = q_mul(q_conj(u1), x_q)
    comm_12 = q_mul(u1, u2)
    comm_21 = q_mul(u2, u1)
    comm_diff: QuatQ = (
        comm_12[0] - comm_21[0],
        comm_12[1] - comm_21[1],
        comm_12[2] - comm_21[2],
        comm_12[3] - comm_21[3],
    )
    comm_norm2 = q_norm2(comm_diff)
    cayley_nonabelian_ok = (
        sum(
            (
                1 if q_norm2(u1) == ONE else 0,
                1 if q_norm2(u2) == ONE else 0,
                1 if q_norm2(xt_q) == q_norm2(x_q) else 0,
                1 if comm_norm2 > ZERO else 0,
            )
        )
        == 4
    )

    # 3. Pillar C (W13-OBS-3b): A_16 4.5 bpw, H_4 symmetry, VPDPBUSD +8 identity, & 16 SEC / 120 DED
    bpw_a16 = Fraction(16 * 4 + 8, 16)
    c_test = tuple(((i * 5 + 3) % 16) - 8 for i in range(32))
    x_test = tuple(((i * 19 + 7) % 255) - 127 for i in range(32))
    dot_direct, dot_vpdp = vpdpbusd_bias_dot_exact(c_test, x_test)
    max_group32_accum = 32 * 15 * 127

    # Construct valid codeword w16 = 0x0000 (clean) and test all 16 single-bit & 120 double-bit flips
    base_cw = 0x6996  # Check clean codeword: verify syndrome == 0
    base_clean = a16_secded_decode(base_cw) == (base_cw, "CLEAN")
    sec_healed = 0
    for b in range(16):
        repaired, st = a16_secded_decode(base_cw ^ (1 << b))
        if (repaired, st) == (base_cw, "SEC_HEALED"):
            sec_healed += 1
    ded_detected = 0
    for b1 in range(16):
        for b2 in range(b1 + 1, 16):
            _, st = a16_secded_decode(base_cw ^ (1 << b1) ^ (1 << b2))
            if st == "DED_DETECTED":
                ded_detected += 1

    # 4. Pillar D (W13-OBS-3c): Exact closed-form arena + Weft 16 B quaternion rollback identity
    arena = compute_holosphere_v3_arena_bytes()
    l3_share = Fraction(arena["total_live_bytes"], 24 * 1024 * 1024)
    u_clean = u1
    u_corrupt = q_mul(u2, u1)
    weft_delta = q_mul(u_clean, q_conj(u_corrupt))
    u_restored = q_mul(weft_delta, u_corrupt)
    weft_algebraic_exact = u_restored == u_clean

    algebra_checks = sum(
        (
            1 if woodbury_chunk_exact else 0,
            1 if cayley_nonabelian_ok else 0,
            1 if bpw_a16 == Fraction(9, 2) else 0,
            1 if dot_direct == dot_vpdp else 0,
            1 if max_group32_accum == 60960 else 0,
            1 if base_clean else 0,
            1 if sec_healed == 16 else 0,
            1 if ded_detected == 120 else 0,
            1 if arena["weight_bytes"] == 8837120 else 0,
            1 if arena["state_bytes"] == 610304 else 0,
            1 if arena["total_live_bytes"] == 9447424 else 0,
            1 if arena["total_a16_codewords"] == 936960 else 0,
            1 if weft_algebraic_exact else 0,
        )
    )

    return {
        "algebra_checks_ok": algebra_checks,
        "algebra_checks_total": 13,
        "woodbury_chunked_wy_exact": woodbury_chunk_exact,
        "cayley_commutator_norm2_q": f"{comm_norm2.numerator}/{comm_norm2.denominator}",
        "a16_bits_per_weight_q": f"{bpw_a16.numerator}/{bpw_a16.denominator}",
        "vpdpbusd_test_dot_exact": dot_direct,
        "vpdpbusd_max_group32_accum": max_group32_accum,
        "secded_sec_healed_count": sec_healed,
        "secded_ded_detected_count": ded_detected,
        "arena_bytes": arena,
        "l3_24mib_share_q": f"{l3_share.numerator}/{l3_share.denominator}",
        "weft_algebraic_zero_drift": weft_algebraic_exact,
        "lowering_bridge_grades": {
            "s_fast_woodbury_vs_openvino_40302_gated_delta_net": "EXACT_SHARED_OPERATOR",
            "cayley_su2_spinor_frame_vs_euclidean_gated_delta_net": "PROVABLE_OBSTRUCTION",
            "a16_4_5bpw_vpdpbusd_secded_vs_openvino_40303_40308_unprotected": "PROVABLE_OBSTRUCTION",
            "weft_16b_o1_rollback_vs_openvino_40308_inkling2_unrolled_kv": "EXACT_ISOMORPHISM_ON_HOLONOMY__O1_VS_OT_OBSTRUCTION",
        },
    }


def validate_live_receipt(receipt: dict[str, Any]) -> dict[str, Any]:
    """Fail-closed validation of s155_zero_dgpu_woodbury_results.json with dynamic Law-4 grading."""
    assert_no_floats_or_energy_claims(receipt)
    require_ok(receipt["schema_version"] == RECEIPT_SCHEMA, "Receipt schema_version mismatch")
    require_ok(receipt["energy_power_status"] == ENERGY_POLICY_STATUS, "Energy policy status mismatch")
    require_ok(receipt["compute_mode"] == "CPU_ONLY_ZERO_DGPU", "Compute mode must be CPU_ONLY_ZERO_DGPU")
    require_ok(is_hex64(receipt["prereg_w13_sha256"]), "prereg_w13_sha256 must be 64-hex")
    require_ok(receipt["prereg_w13_sha256"] == PINNED_PREREG_W13_SHA256, "prereg_w13_sha256 mismatch")

    src = receipt["silikernels_source"]
    require_ok(is_hex64(src["sha256"]), "silikernels_source.sha256 must be 64-hex")
    require_ok(src["sha256"] == PINNED_SILIKERNELS_C_SHA256, "silikernels_source.sha256 mismatch")
    require_ok(src["gcc_warnings"] == 0, "gcc_warnings must be 0")
    require_ok(src["isa_vpdpbusd_count"] >= 1, "isa_vpdpbusd_count must be >= 1")
    require_ok(src["isa_vpopcntq_count"] >= 1, "isa_vpopcntq_count must be >= 1")

    expected_arena = compute_holosphere_v3_arena_bytes()
    ar = receipt["arena_and_a16_geometry"]
    require_ok(ar["weight_bytes"] == expected_arena["weight_bytes"], "weight_bytes mismatch")
    require_ok(ar["state_bytes"] == expected_arena["state_bytes"], "state_bytes mismatch")
    require_ok(ar["total_live_bytes"] == expected_arena["total_live_bytes"], "total_live_bytes mismatch")
    require_ok(ar["total_a16_codewords"] == expected_arena["total_a16_codewords"], "total_a16_codewords mismatch")
    require_ok(ar["weft_per_spinor_bytes"] == 16, "weft_per_spinor_bytes must be 16")
    require_ok(ar["weft_total_holonomy_bytes"] == expected_arena["weft_total_holonomy_bytes"], "weft_total_holonomy_bytes mismatch")
    require_ok(ar["pack_syndrome_errors"] == 0, "pack_syndrome_errors must be 0")
    require_ok(ar["runtime_syndrome_faults"] == 0, "runtime_syndrome_faults must be 0")
    require_ok(ar["secded_16sec_120ded_pass"] is True, "secded_16sec_120ded_pass must be True")

    par = receipt["live_parity_and_weft_rollback"]
    require_ok(par["c11_avx512_logits_fnv1a64"] == par["c11_scalar_logits_fnv1a64"], "AVX-512 vs scalar FNV-1a mismatch")
    require_ok(par["greedy_tokens_c11"] == par["greedy_tokens_pytorch_qact"], "C11 vs PyTorch greedy tokens mismatch")
    logit_diff = parse_q_str(par["max_abs_logit_diff_c11_vs_pytorch_qact_q"], "max_abs_logit_diff_c11_vs_pytorch_qact_q")
    corrupt_diff = parse_q_str(par["weft_injected_ded_corrupted_logit_diff_q"], "weft_injected_ded_corrupted_logit_diff_q")
    rb_logit_diff = parse_q_str(par["weft_rollback_max_abs_logit_diff_q"], "weft_rollback_max_abs_logit_diff_q")
    rb_hidden_diff = parse_q_str(par["weft_rollback_max_abs_hidden_diff_q"], "weft_rollback_max_abs_hidden_diff_q")
    require_ok(logit_diff < Fraction(1, 10000), "Logit parity diff exceeds 1e-4")
    require_ok(corrupt_diff > Fraction(1, 1000), "Injected DED fault perturbation too small")
    require_ok(rb_logit_diff == ZERO, "Weft rollback logit drift must be 0/1")
    require_ok(rb_hidden_diff == ZERO, "Weft rollback hidden drift must be 0/1")
    require_ok(par["weft_rollback_greedy_match_count"] == 8, "Weft rollback must match all 8 greedy tokens")

    benches = receipt["live_benchmarks"]
    sp_1t_fp32 = parse_q_str(benches["single_stream_1t_vs_pytorch_fp32_steelman"]["median_speedup_q"], "1t_fp32_speedup")
    sp_1t_qact = parse_q_str(benches["single_stream_1t_vs_pytorch_qact_parity"]["median_speedup_q"], "1t_qact_speedup")
    sp_8t_fp32 = parse_q_str(benches["multithread_8t_vs_pytorch_fp32_steelman"]["median_speedup_q"], "8t_fp32_speedup")
    require_ok(benches["single_stream_1t_vs_pytorch_fp32_steelman"]["triples_cand_beats_both_ctl"] == 6, "1T FP32 must win 6/6 triples")
    require_ok(benches["single_stream_1t_vs_pytorch_qact_parity"]["triples_cand_beats_both_ctl"] == 6, "1T qact must win 6/6 triples")
    require_ok(benches["multithread_8t_vs_pytorch_fp32_steelman"]["triples_cand_beats_both_ctl"] == 6, "8T FP32 must win 6/6 triples")

    # Dynamic Law-4 gate recomputation (refuses forged verdicts!)
    derived_1t_4x = (sp_1t_fp32 >= Fraction(4, 1)) if sp_1t_qact >= Fraction(4, 1) else False
    derived_verdict = (
        "CONFIRMED_COMPUTE_AND_PARITY_GATES__ENERGY_SUBGATE_POLICY_SUSPENDED"
        if derived_1t_4x
        else "FALSIFIED"
    )
    gates = receipt["gates"]
    require_ok(gates["g_speedup_ge_4x_single_stream_1t"] is derived_1t_4x, "g_speedup_ge_4x_single_stream_1t mismatch")
    require_ok(gates["g_logit_parity_lt_1e4"] is True, "g_logit_parity_lt_1e4 must be True")
    require_ok(gates["g_secded_zero_syndromes_and_selftest"] is True, "g_secded_zero_syndromes_and_selftest must be True")
    require_ok(gates["g_weft_16b_zero_drift_rollback"] is True, "g_weft_16b_zero_drift_rollback must be True")
    require_ok(gates["g_energy_rapl_subgate"] == "POLICY_SUSPENDED_UNCONTROLLED_LAPTOP", "g_energy_rapl_subgate mismatch")
    require_ok(gates["overall_verdict"] == derived_verdict, "overall_verdict does not match dynamic Law-4 derivation")

    exp_sha = canonical_sha256(receipt, "receipt_sha256")
    got_sha = str(receipt.get("receipt_sha256", ""))
    require_ok(hmac.compare_digest(got_sha, exp_sha), "Receipt receipt_sha256 mismatch")

    return {
        "receipt_sha256": exp_sha,
        "speedup_1t_vs_pytorch_fp32_steelman_q": f"{sp_1t_fp32.numerator}/{sp_1t_fp32.denominator}",
        "speedup_1t_vs_pytorch_qact_parity_q": f"{sp_1t_qact.numerator}/{sp_1t_qact.denominator}",
        "speedup_8t_vs_pytorch_fp32_steelman_q": f"{sp_8t_fp32.numerator}/{sp_8t_fp32.denominator}",
        "logit_parity_diff_q": f"{logit_diff.numerator}/{logit_diff.denominator}",
        "weft_rollback_drift_q": "0/1",
        "g_speedup_ge_4x_single_stream_1t_steelman": derived_1t_4x,
        "g_speedup_ge_4x_single_stream_1t_exact_parity": sp_1t_qact >= Fraction(4, 1),
        "g_speedup_ge_4x_multithread_8t_steelman": sp_8t_fp32 >= Fraction(4, 1),
        "literal_prereg_w13_verdict": derived_verdict,
    }


def validate_verifier_certificate(cert: dict[str, Any]) -> None:
    """Fail-closed validation of the generated S155 verifier certificate."""
    require_ok(cert["ast_float_div_and_log_count"] == 0, "Verifier source AST must contain zero floats, ast.Div, or forbidden math calls")
    alg = cert["algebraic_lowering"]
    require_ok(alg["algebra_checks_ok"] == alg["algebra_checks_total"], "Algebraic lowering check failure")
    exp_sha = canonical_sha256(cert, "result_sha256")
    got_sha = str(cert.get("result_sha256", ""))
    require_ok(hmac.compare_digest(got_sha, exp_sha), "Verifier certificate result_sha256 mismatch")


def build_verifier_certificate(receipt_path: Path) -> dict[str, Any]:
    require_ok(receipt_path.is_file(), f"Missing live receipt file: {receipt_path}")
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    live_summary = validate_live_receipt(receipt)
    alg = certify_algebraic_lowering()
    ast_bad = check_source_zero_floats_and_logs(Path(__file__).resolve())

    cert: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "track_id": "S155",
        "experiment_id": "EXP-Q29c",
        "energy_power_status": ENERGY_POLICY_STATUS,
        "ast_float_div_and_log_count": ast_bad,
        "algebraic_lowering": alg,
        "live_receipt_summary": live_summary,
    }
    cert["result_sha256"] = canonical_sha256(cert, "result_sha256")
    validate_verifier_certificate(cert)
    return cert


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Pure-Q/Z Verifier for Track S155 (EXP-Q29c Zero-dGPU Woodbury Lowering).")
    mode_grp = parser.add_mutually_exclusive_group()
    mode_grp.add_argument("--json", action="store_true", help="Emit canonical verifier certificate JSON.")
    mode_grp.add_argument("--check", action="store_true", help="Validate algebra + on-disk live receipt and emit PASS line.")
    parser.add_argument(
        "--receipt",
        type=Path,
        default=Path(__file__).resolve().parent.joinpath("s155_zero_dgpu_woodbury_results.json"),
        help="Path to s155_zero_dgpu_woodbury_results.json.",
    )
    args = parser.parse_args(argv)
    cert = build_verifier_certificate(args.receipt)
    if args.json:
        print(json.dumps(cert, sort_keys=True, indent=2))
    else:
        print(
            f"PASS S155_ZERO_DGPU_WOODBURY_LOWERING "
            f"algebra={cert['algebraic_lowering']['algebra_checks_ok']}/{cert['algebraic_lowering']['algebra_checks_total']} "
            f"verdict={cert['live_receipt_summary']['literal_prereg_w13_verdict']} "
            f"receipt_sha256={cert['live_receipt_summary']['receipt_sha256']} "
            f"result_sha256={cert['result_sha256']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
