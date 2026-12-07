#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Pure-stdlib exact-Q rational oracle for pcwsc (ZERO float, ZERO bare asserts).

Uses only strict Python integers, fractions.Fraction, and exact integer math
primitives (math.{gcd, isqrt, lcm, comb, factorial}). Never uses float,
ast.Div, ast.Mod, f-string format specs, import aliases, non-constant/negative
powers, or bare assert statements.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from math import comb, factorial, gcd, isqrt, lcm
import sys
from typing import Any

SCALE_DENOM = 10000
MAX_SHRINKAGE_SCALED = 5000  # 0.50 upper bound on Ledoit-Wolf shrinkage alpha
MAX_RATIONAL_STR_LEN = 256
MAX_RATIONAL_EXP = 200

HAD163_MASKS: tuple[int, ...] = (
    0x0000, 0xAAAA, 0xCCCC, 0x6666,
    0xF0F0, 0x5A5A, 0x3C3C, 0x9696,
    0xFF00, 0x17E8, 0x8B74, 0x639C,
    0x2DD2, 0xC53A, 0x59A6, 0xB14E,
)


class OracleError(RuntimeError):
    """Fail-closed exact-Q oracle error (immune to python -O)."""


def require(cond: bool, code: str, msg: str) -> None:
    if cond is not True:
        raise OracleError(f"[{code}] {msg}")


def require_strict_int(val: Any, name: str) -> int:
    require(type(val) is int, "NON_STRICT_INT", f"{name} must be strict int, got {type(val).__name__}")
    return val


def require_nonneg_int(val: Any, name: str) -> int:
    v = require_strict_int(val, name)
    require(v >= 0, "NEGATIVE_INT", f"{name} must be >= 0, got {v}")
    return v


def require_pos_int(val: Any, name: str) -> int:
    v = require_strict_int(val, name)
    require(v > 0, "NONPOS_INT", f"{name} must be > 0, got {v}")
    return v


def require_fraction(val: Any, name: str) -> Fraction:
    if type(val) is Fraction:
        return val
    if type(val) is int:
        return Fraction(val, 1)
    raise OracleError(f"[NON_RATIONAL] {name} must be Fraction or strict int, got {type(val).__name__}")


def q_div(a: Fraction, b: Fraction) -> Fraction:
    """Exact rational division without ast.Div."""
    ra = require_fraction(a, "a")
    rb = require_fraction(b, "b")
    require(rb != 0, "ZERO_DIV", "Exact rational division by zero")
    return Fraction(ra.numerator * rb.denominator, ra.denominator * rb.numerator)


def reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    """Fail-closed JSON object_pairs_hook rejecting duplicate object keys."""
    out: dict[str, Any] = {}
    for k, v in pairs:
        require(type(k) is str, "JSON_KEY_TYPE", "JSON key must be str")
        require(k not in out, "JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def reject_json_constant(token: str) -> Any:
    """Fail-closed JSON parse_constant hook rejecting NaN/Infinity/-Infinity."""
    raise OracleError(f"[JSON_NONFINITE_CONST] Disallowed JSON constant: {token!r}")


def parse_exact_rational_str(text: str) -> Fraction:
    """Parse exact integer, bounded decimal, or p/q string into Fraction without float."""
    require(type(text) is str, "BAD_RAT_STR", "Expected str")
    s = text.strip()
    require(0 < len(s) <= MAX_RATIONAL_STR_LEN and s.isascii(), "BAD_RAT_STR", f"Invalid rational token: {text!r}")
    low = s.lower()
    require(
        low not in {"nan", "+nan", "-nan", "inf", "+inf", "-inf", "infinity", "+infinity", "-infinity"},
        "JSON_NONFINITE_CONST",
        f"Non-finite rational token: {text!r}",
    )
    if "/" in s:
        parts = s.split("/")
        require(len(parts) == 2, "BAD_RAT_STR", f"Malformed fraction: {text!r}")
        p0 = parts[0].strip()
        p1 = parts[1].strip()
        require(len(p0) > 0 and len(p1) > 0, "BAD_RAT_STR", f"Empty fraction part: {text!r}")
        num_digits = p0[1:] if p0.startswith(("-", "+")) else p0
        den_digits = p1[1:] if p1.startswith(("-", "+")) else p1
        require(num_digits.isascii() and num_digits.isdigit(), "BAD_RAT_STR", f"Invalid numerator: {text!r}")
        require(den_digits.isascii() and den_digits.isdigit(), "BAD_RAT_STR", f"Invalid denominator: {text!r}")
        num = int(p0)
        den = int(p1)
        require(den != 0, "ZERO_DIV", f"Zero denominator in fraction: {text!r}")
        val = Fraction(num, den)
    else:
        if "e" in low:
            e_parts = low.split("e")
            require(len(e_parts) == 2 and len(e_parts[1]) > 0, "BAD_RAT_STR", f"Malformed exponent: {text!r}")
            exp_s = e_parts[1]
            exp_digits = exp_s[1:] if exp_s.startswith(("-", "+")) else exp_s
            require(exp_digits.isascii() and exp_digits.isdigit(), "BAD_RAT_STR", f"Invalid exponent: {text!r}")
            exp_val = int(exp_s)
            require(-MAX_RATIONAL_EXP <= exp_val <= MAX_RATIONAL_EXP, "BAD_RAT_EXP", f"Exponent out of bounds: {text!r}")
        val = Fraction(s)
    require(not (s.startswith("-") and val == 0), "JSON_NEG_ZERO", f"Negative zero token: {text!r}")
    return val


def format_q(val: Fraction) -> str:
    r = require_fraction(val, "val")
    return f"{r.numerator}/{r.denominator}"


def scaled_ceil_int(val: Fraction, scale: int = SCALE_DENOM) -> int:
    """Exact ceil(val * scale) for non-negative rational val."""
    r = require_fraction(val, "val")
    s = require_pos_int(scale, "scale")
    require(r >= 0, "NEGATIVE_RAT", "Expected non-negative rational")
    num = r.numerator * s
    den = r.denominator
    return (num + den - 1) // den


def scaled_floor_int(val: Fraction, scale: int = SCALE_DENOM) -> int:
    """Exact floor(val * scale) for non-negative rational val."""
    r = require_fraction(val, "val")
    s = require_pos_int(scale, "scale")
    require(r >= 0, "NEGATIVE_RAT", "Expected non-negative rational")
    return (r.numerator * s) // r.denominator


def canonical_json_bytes(obj: Any) -> bytes:
    """Serialize canonical LF-terminated JSON rejecting NaN/Infinity."""
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)
    return (text + "\n").encode("utf-8")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def digest_words_u32(hex_digest: str) -> tuple[int, int, int, int]:
    """Extract 4 big-endian 32-bit unsigned words from the prefix of a 64-hex SHA-256 digest."""
    require(type(hex_digest) is str and len(hex_digest) == 64 and hex_digest.isascii(), "BAD_SHA256", "Expected 64-hex SHA-256")
    for ch in hex_digest:
        require(ch in "0123456789abcdef", "BAD_SHA256", f"Non-lowercase-hex char in digest: {ch!r}")
    w0 = int(hex_digest[0:8], 16)
    w1 = int(hex_digest[8:16], 16)
    w2 = int(hex_digest[16:24], 16)
    w3 = int(hex_digest[24:32], 16)
    return (w0, w1, w2, w3)


def build_had163_int() -> list[list[int]]:
    """Construct the exact 16x16 integer Sloane Had.16.3 matrix (+/-1 entries, H H^T = 16 I)."""
    mat: list[list[int]] = []
    for mask in HAD163_MASKS:
        row: list[int] = []
        for col in range(16):
            bit = (mask >> col) & 1
            row.append(-1 if bit == 1 else 1)
        mat.append(row)
    return mat


def verify_had163_orthogonality() -> dict[str, Any]:
    """Verify H * H^T = 16 * I_16 and exact Parseval energy conservation over Z."""
    h = build_had163_int()
    require(len(h) == 16, "HAD_DIM", "Expected 16 rows")
    for i in range(16):
        require(len(h[i]) == 16, "HAD_DIM", "Expected 16 cols")
        for j in range(16):
            dot = 0
            for k in range(16):
                dot += h[i][k] * h[j][k]
            expected = 16 if i == j else 0
            require(dot == expected, "HAD_ORTH_FAIL", f"H H^T [{i},{j}] = {dot} != {expected}")
    vec = [k + 1 for k in range(16)]
    orig_norm_sq = sum(v * v for v in vec)
    rot_vec = [sum(h[i][k] * vec[k] for k in range(16)) for i in range(16)]
    rot_norm_sq = sum(v * v for v in rot_vec)
    require(rot_norm_sq == 16 * orig_norm_sq, "HAD_PARSEVAL_FAIL", "Parseval identity failed")
    return {
        "had163_orthogonal": True,
        "had163_parseval_exact": True,
        "parseval_ratio_num": rot_norm_sq,
        "parseval_ratio_den": orig_norm_sq,
        "gcd_sanity": gcd(rot_norm_sq, orig_norm_sq),
        "isqrt_16": isqrt(16),
        "lcm_16_16": lcm(16, 16),
        "comb_16_2": comb(16, 2),
        "fact_4": factorial(4),
    }


def exact_layer_bits(
    out_features: int,
    in_features: int,
    bits: int,
    scale_bits: int = 16,
    side_bits: int = 0,
) -> int:
    """Exact total stored bits for a mid-riser quantized linear weight with per-row FP16 scale."""
    m = require_pos_int(out_features, "out_features")
    k = require_pos_int(in_features, "in_features")
    b = require_pos_int(bits, "bits")
    require(b in (2, 3, 16), "BAD_BITS", f"Unsupported bitwidth {b}")
    sb = require_nonneg_int(scale_bits, "scale_bits")
    ex = require_nonneg_int(side_bits, "side_bits")
    if b == 16:
        return m * k * 16 + m * ex
    return m * (k * b + sb + ex)


def exact_target_bit_budget(
    layer_shapes: list[tuple[int, int]],
    target_bits: int,
    max_scale_bits: int = 16,
) -> int:
    """Compute nominal preregistered bit-budget cap strictly from target layer shapes and bitwidth.

    Independently derived from the declared architecture and target bitwidth
    (zero extra side metadata allowed), never copied from actual emitted bits.
    """
    require(type(layer_shapes) is list and len(layer_shapes) > 0, "BAD_SHAPES", "layer_shapes must be non-empty list")
    tb = require_pos_int(target_bits, "target_bits")
    require(tb in (2, 3, 16), "BAD_BITS", f"Unsupported target_bits {tb}")
    sb = require_nonneg_int(max_scale_bits, "max_scale_bits")
    cap = 0
    for idx, shp in enumerate(layer_shapes):
        require(type(shp) is tuple and len(shp) == 2, "BAD_SHAPE_PAIR", f"Bad shape at {idx}")
        m = require_pos_int(shp[0], f"shape[{idx}][0]")
        k = require_pos_int(shp[1], f"shape[{idx}][1]")
        cap += exact_layer_bits(m, k, tb, scale_bits=sb, side_bits=0)
    return cap


def exact_effective_bpw(
    total_bits: int,
    total_weights: int,
) -> Fraction:
    """Exact rational effective bits per weight."""
    tb = require_nonneg_int(total_bits, "total_bits")
    tw = require_pos_int(total_weights, "total_weights")
    return Fraction(tb, tw)


def q_telescopic_bounds_scaled(
    lambdas_s: list[int],
    eps_s: list[int],
    scale_d: int = SCALE_DENOM,
) -> list[int]:
    """Exact integer-ceiling telescopic drift bounds matching Pure-Init Lean `telescopicBounds`.

    Recurrence:
      B_0 = 0
      B_{k+1} = ceil((lam_k * B_k) / scale_d) + eps_k
    """
    n = len(lambdas_s)
    require(n > 0 and len(eps_s) == n, "TRAJ_LEN", "lambdas and epsilons must be non-empty equal length")
    s = require_pos_int(scale_d, "scale_d")
    bounds: list[int] = []
    cur = 0
    for idx in range(n):
        lam = require_nonneg_int(lambdas_s[idx], f"lam[{idx}]")
        eps = require_nonneg_int(eps_s[idx], f"eps[{idx}]")
        cur = ((lam * cur) + s - 1) // s + eps
        bounds.append(cur)
    return bounds


def q_telescopic_exact(lambdas: list[Fraction], epsilons: list[Fraction]) -> list[Fraction]:
    """Exact rational telescopic recursion D_{k+1} = lam_k * D_k + eps_k."""
    n = len(lambdas)
    require(n > 0 and len(epsilons) == n, "TRAJ_LEN", "Mismatched lengths")
    out: list[Fraction] = []
    cur = Fraction(0, 1)
    for idx in range(n):
        lam = require_fraction(lambdas[idx], f"lam[{idx}]")
        eps = require_fraction(epsilons[idx], f"eps[{idx}]")
        require(lam >= 0 and eps >= 0, "NEG_PARAM", "Negative telescopic parameter")
        cur = lam * cur + eps
        out.append(cur)
    return out


def q_telescopic_closed_form(lambdas: list[Fraction], epsilons: list[Fraction]) -> list[Fraction]:
    """Exact rational closed-form suffix-product telescopic sum."""
    n = len(lambdas)
    require(n > 0 and len(epsilons) == n, "TRAJ_LEN", "Mismatched lengths")
    lams = [require_fraction(v, "lam") for v in lambdas]
    eps = [require_fraction(v, "eps") for v in epsilons]
    out: list[Fraction] = []
    for k in range(n):
        total = Fraction(0, 1)
        for j in range(k + 1):
            prod = Fraction(1, 1)
            for t in range(j + 1, k + 1):
                prod = prod * lams[t]
            total = total + eps[j] * prod
        out.append(total)
    return out


def q_evaluate_apriori_certificate(
    mode: str,
    n_cal: int,
    k_max: int,
    shrinkage_scaled: int,
    lambdas_s: list[int],
    eps_s: list[int],
    cal_rms_s: list[int],
    apriori_budget_s: int,
    cone_bound_s: int,
    cone_budget_s: int,
    total_compiled_bits: int,
    expected_bit_budget: int,
    scale_d: int = SCALE_DENOM,
) -> dict[str, Any]:
    """Strictly calibration-only exact-Q evaluation of a compiled model certificate.

    NEVER accepts evaluation activations or evaluation metrics.
    """
    require(
        mode in ("fp16", "rtn", "dual-static", "dual-seq", "null-rand-orth"),
        "BAD_MODE",
        f"Unsupported mode: {mode!r}",
    )
    nc = require_pos_int(n_cal, "n_cal")
    km = require_pos_int(k_max, "k_max")
    sh = require_nonneg_int(shrinkage_scaled, "shrinkage_scaled")
    sd = require_pos_int(scale_d, "scale_d")
    require(sh <= MAX_SHRINKAGE_SCALED, "BAD_SHRINKAGE", f"Shrinkage scaled {sh} > {MAX_SHRINKAGE_SCALED}")
    bud = require_pos_int(apriori_budget_s, "apriori_budget_s")
    cb = require_nonneg_int(cone_bound_s, "cone_bound_s")
    cbud = require_pos_int(cone_budget_s, "cone_budget_s")
    tbits = require_pos_int(total_compiled_bits, "total_compiled_bits")
    ebud = require_pos_int(expected_bit_budget, "expected_bit_budget")

    n_layers = len(lambdas_s)
    require(
        n_layers > 0 and len(eps_s) == n_layers and len(cal_rms_s) == n_layers,
        "CERT_LEN_MISMATCH",
        "Layer arrays must be non-empty and identical length",
    )
    cal_vals = [require_nonneg_int(v, f"cal[{i}]") for i, v in enumerate(cal_rms_s)]
    bounds_s = q_telescopic_bounds_scaled(lambdas_s, eps_s, scale_d=sd)

    # Cross-check exact rational telescopic recursion vs closed form
    exact_rec = q_telescopic_exact(
        [Fraction(v, sd) for v in lambdas_s],
        [Fraction(v, sd) for v in eps_s],
    )
    exact_closed = q_telescopic_closed_form(
        [Fraction(v, sd) for v in lambdas_s],
        [Fraction(v, sd) for v in eps_s],
    )
    require(exact_rec == exact_closed, "TELESCOPIC_IDENTITY_FAIL", "Closed form disagreed with recursion")
    for idx in range(n_layers):
        require(
            Fraction(bounds_s[idx], sd) >= exact_rec[idx],
            "CEIL_SOUNDNESS_FAIL",
            f"Integer ceiling bound below exact rational at layer {idx}",
        )

    cal_all_le = all(cal_vals[i] <= bounds_s[i] for i in range(n_layers))
    budget_ok = bounds_s[-1] <= bud
    cone_ok = cb <= cbud
    bits_ok = tbits <= ebud

    # Exact Wishart effective-dimension sample-sufficiency condition:
    # For sequential drift absorption ("dual-seq"), require N_cal * S >= (S - alpha_S) * K_max.
    wishart_threshold = (sd - sh) * km
    wishart_lhs = nc * sd
    if mode == "dual-seq":
        wishart_ok = wishart_lhs >= wishart_threshold
    else:
        wishart_ok = True

    overfit_obstruction = (mode == "dual-seq") and (not wishart_ok)
    apriori_accepted = cal_all_le and budget_ok and wishart_ok and cone_ok and bits_ok

    return {
        "depth_l": n_layers,
        "scale_denom": sd,
        "computed_bounds_scaled": bounds_s,
        "final_bound_scaled": bounds_s[-1],
        "apriori_budget_rms_scaled": bud,
        "cal_all_layers_le": cal_all_le,
        "budget_ok": budget_ok,
        "wishart_lhs": wishart_lhs,
        "wishart_threshold": wishart_threshold,
        "wishart_ok": wishart_ok,
        "overfit_obstruction": overfit_obstruction,
        "cone_bound_scaled": cb,
        "cone_budget_scaled": cbud,
        "cone_ok": cone_ok,
        "bits_ok": bits_ok,
        "apriori_accepted": apriori_accepted,
        "exact_final_bound_q": format_q(exact_rec[-1]),
    }


def run_exact_q_oracle_suite() -> dict[str, Any]:
    """Deterministic self-verification suite for the exact-Q oracle."""
    had = verify_had163_orthogonality()
    # Test 1: Wishart-safe post-transition sequential cert (accepted)
    safe_eval = q_evaluate_apriori_certificate(
        mode="dual-seq",
        n_cal=256,
        k_max=128,
        shrinkage_scaled=1500,
        lambdas_s=[10500, 10400, 10300, 10200],
        eps_s=[450, 420, 400, 380],
        cal_rms_s=[400, 810, 1200, 1550],
        apriori_budget_s=2500,
        cone_bound_s=1200,
        cone_budget_s=2500,
        total_compiled_bits=106496,
        expected_bit_budget=114688,
    )
    require(safe_eval["apriori_accepted"] is True, "ORACLE_SAFE_FAIL", "Expected safe cert acceptance")
    require(safe_eval["overfit_obstruction"] is False, "ORACLE_SAFE_OVF", "Unexpected overfit flag")

    # Test 2: Under-determined N_cal < (1-alpha)*K triggers OVERFIT_OBSTRUCTION (rejected a priori)
    ovf_eval = q_evaluate_apriori_certificate(
        mode="dual-seq",
        n_cal=64,
        k_max=128,
        shrinkage_scaled=1500,
        lambdas_s=[12000, 12000, 12000, 12000],
        eps_s=[900, 950, 1000, 1050],
        cal_rms_s=[700, 1500, 2600, 3900],
        apriori_budget_s=2500,
        cone_bound_s=3100,
        cone_budget_s=2500,
        total_compiled_bits=106496,
        expected_bit_budget=114688,
    )
    require(ovf_eval["apriori_accepted"] is False, "ORACLE_OVF_FAIL", "Expected overfit cert rejection")
    require(ovf_eval["overfit_obstruction"] is True, "ORACLE_OVF_FLAG", "Expected overfit_obstruction=True")

    # Test 3: Non-tautological falsification checks (bits_ok, cal_all_layers_le, cone_ok)
    bad_bits = q_evaluate_apriori_certificate(
        mode="dual-seq",
        n_cal=256,
        k_max=128,
        shrinkage_scaled=1500,
        lambdas_s=[10500, 10400, 10300, 10200],
        eps_s=[450, 420, 400, 380],
        cal_rms_s=[400, 810, 1200, 1550],
        apriori_budget_s=2500,
        cone_bound_s=1200,
        cone_budget_s=2500,
        total_compiled_bits=120000,
        expected_bit_budget=114688,
    )
    require(bad_bits["bits_ok"] is False and bad_bits["apriori_accepted"] is False, "ORACLE_BITS_FAIL", "bits_ok must fail closed")

    bad_cal = q_evaluate_apriori_certificate(
        mode="dual-seq",
        n_cal=256,
        k_max=128,
        shrinkage_scaled=1500,
        lambdas_s=[10500, 10400, 10300, 10200],
        eps_s=[450, 420, 400, 380],
        cal_rms_s=[400, 9999, 1200, 1550],
        apriori_budget_s=2500,
        cone_bound_s=1200,
        cone_budget_s=2500,
        total_compiled_bits=106496,
        expected_bit_budget=114688,
    )
    require(bad_cal["cal_all_layers_le"] is False and bad_cal["apriori_accepted"] is False, "ORACLE_CAL_FAIL", "cal_all_layers_le must fail closed")

    bad_cone = q_evaluate_apriori_certificate(
        mode="dual-seq",
        n_cal=256,
        k_max=128,
        shrinkage_scaled=1500,
        lambdas_s=[10500, 10400, 10300, 10200],
        eps_s=[450, 420, 400, 380],
        cal_rms_s=[400, 810, 1200, 1550],
        apriori_budget_s=2500,
        cone_bound_s=2600,
        cone_budget_s=2500,
        total_compiled_bits=106496,
        expected_bit_budget=114688,
    )
    require(bad_cone["cone_ok"] is False and bad_cone["apriori_accepted"] is False, "ORACLE_CONE_FAIL", "cone_ok must fail closed")

    b3 = exact_layer_bits(64, 128, 3, scale_bits=16, side_bits=0)
    cap3 = exact_target_bit_budget([(64, 128)], target_bits=3, max_scale_bits=16)
    require(b3 == cap3, "ORACLE_CAP_FAIL", "Target bit cap mismatch")
    bpw3 = exact_effective_bpw(b3, 64 * 128)
    require(bpw3 == Fraction(25, 8), "ORACLE_BPW_FAIL", f"Expected 25/8 bpw, got {bpw3}")

    out: dict[str, Any] = {
        "schema": "pcwsc_exact_q_oracle.v2",
        "had163": had,
        "safe_cert_accepted": safe_eval["apriori_accepted"],
        "overfit_cert_rejected": not ovf_eval["apriori_accepted"],
        "overfit_obstruction_detected": ovf_eval["overfit_obstruction"],
        "non_tautological_bits_rejected": not bad_bits["apriori_accepted"],
        "non_tautological_cal_rejected": not bad_cal["apriori_accepted"],
        "non_tautological_cone_rejected": not bad_cone["apriori_accepted"],
        "sample_3bit_bpw_q": format_q(bpw3),
    }
    out["payload_sha256"] = sha256_hex(canonical_json_bytes(out))
    return out


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="pcwsc exact-Q rational oracle self-check")
    parser.add_argument("--selftest", action="store_true", help="Run deterministic exact-Q suite")
    parser.parse_args(argv)
    res = run_exact_q_oracle_suite()
    sys.stdout.write(canonical_json_bytes(res).decode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
