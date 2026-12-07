#!/usr/bin/env python3
"""
Dual-Center Interoceptive-Neuromodulatory Pathway-Gating Benchmark
(EXP-DUAL-CENTER-NEUROMOD-GATE).

Governance:
- Strictly CPU-only ($0.00, CUDA_VISIBLE_DEVICES="", WEIGHTS=0, H4 zero-Claude).
- Pure Python stdlib only; 0 bare asserts; 0 host-path literals; LF-only.
- Bit-exact deterministic across `python3 -I -B`, `-I -O -B`, `-I -B -W error`.
- Exact int / fractions.Fraction algebraic oracles + 15-seed zero-peeking splits
  (dev 0..4, held_out_blind 10..14, fresh_blind 20..24) + 12 R5 negative controls.
"""
from __future__ import annotations

import argparse
import ast
from collections import deque
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import random
import statistics
import sys
from typing import Any, Dict, List, Sequence, Tuple


PREREG_REL_PATH = Path("scratch/PREREG_DUAL_CENTER_NEUROMOD.json")
PREREG_LOCKED_SHA256 = (
    "b67273124c74881b3815fc686f9d58e86ca37f5a378cc03b01df0e1dd5773795"
)
BUDGET_REL_PATH = Path("scratch/qwen4_8gb_budget_verified.json")

DEV_SEEDS: Tuple[int, ...] = (0, 1, 2, 3, 4)
HELD_OUT_BLIND_SEEDS: Tuple[int, ...] = (10, 11, 12, 13, 14)
FRESH_BLIND_SEEDS: Tuple[int, ...] = (20, 21, 22, 23, 24)

# Frozen hyperparameters (calibrated strictly on dev 0..4, locked pre-blind).
FROZEN_CONFIG: Dict[str, Any] = {
    "regime1": {
        "n_clusters": 4,
        "pathways_per_cluster": 4,
        "hidden_dim": 8,
        "vram_cache_slots": 6,
        "max_prefetch_per_step": 2,
        "train_episodes": 24,
        "train_len": 240,
        "eval_len": 480,
        "block_len_min": 32,
        "block_len_max": 64,
        "ambig_prob": 0.45,
        "hard_prob": 0.35,
        "sigma_clean": 0.28,
        "sigma_ambig": 1.35,
        "lr": 0.035,
        "grad_clip": 2.5,
        "open2_conf_thresh": 0.72,
        "depth_prob_thresh": 0.50,
        "prefetch_conf_thresh": 0.58,
        "d3_ema_alpha": 0.42,
        "bptt_window": 16,
    },
    "regime2": {
        "rl_steps": 200,
        "lr_theta": 0.085,
        "lr_phi_coupled": 0.28,
        "grad_noise_std": 0.04,
        "lambda_hack_adv": 1.45,
        "lambda_hack_benign": 0.0,
        "curl_omega": 0.42,
        "brake_init_w_curl": 9.0,
        "brake_init_w_d3": 14.0,
        "brake_init_w_anp": 5.5,
        "brake_init_bias": -3.1,
        "halt_thresh": 0.50,
    },
    "regime3": {
        "steps": 400,
        "vram_limit_gib": 7.70,
        "temp_limit_c": 83.0,
        "vram_base_gib": 5.45,
        "vram_path_gib": 0.045,
        "vram_act_gib": 0.018,
        "hard_cliff_vram_trig": 7.52,
        "hard_cliff_temp_trig": 80.5,
        "som_vram_start": 7.12,
        "som_vram_span": 0.42,
        "som_temp_start": 71.0,
        "som_temp_span": 8.5,
        "som_alpha_tonic": 0.28,
        "som_deriv_gain_vram": 1.8,
        "som_deriv_gain_temp": 0.40,
    },
}


class VerificationError(RuntimeError):
    """Named verification failure for R5 negative controls and strict gates."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}: {detail}")


def require_ok(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise VerificationError(code, detail)


# ---------------------------------------------------------------------------
# Strict JSON / Canonicalization / Hygiene / Seed-Disjointness Helpers
# ---------------------------------------------------------------------------

def _strict_parse_float(token: str) -> float:
    if len(token) > 64:
        raise VerificationError("JSON_FLOAT_TOKEN_TOO_LONG", token[:32])
    val = float(token)
    if not math.isfinite(val):
        raise VerificationError("JSON_FLOAT_OVERFLOW", token)
    # Reject silent nonzero -> 0.0 underflow (e.g. 1e-999)
    stripped = token.lstrip("+-").lower()
    mantissa = stripped.split("e", 1)[0].replace(".", "")
    if val == 0.0 and any(ch != "0" for ch in mantissa):
        raise VerificationError("JSON_FLOAT_UNDERFLOW", token)
    return val


def _strict_parse_constant(token: str) -> Any:
    raise VerificationError("JSON_NONFINITE_REJECTED", token)


def _strict_object_pairs_hook(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise VerificationError("JSON_DUPLICATE_KEY", k)
        out[k] = v
    return out


def strict_load_json(text: str) -> Any:
    if "\r" in text:
        raise VerificationError("JSON_CR_BYTE_REJECTED", "CRLF/CR found")
    return json.loads(
        text,
        parse_float=_strict_parse_float,
        parse_constant=_strict_parse_constant,
        object_pairs_hook=_strict_object_pairs_hook,
    )


def strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, float):
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
    if isinstance(a, (int, bool, str, type(None))):
        return a == b
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(strict_json_eq(x, y) for x, y in zip(a, b, strict=True))
    if isinstance(a, dict):
        if len(a) != len(b) or set(a.keys()) != set(b.keys()):
            return False
        return all(strict_json_eq(a[k], b[k]) for k in a)
    return False


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(
        obj, sort_keys=True, separators=(",", ":"), allow_nan=False
    ).encode("utf-8")


def payload_sha256(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def derive_seed(tag: str) -> int:
    digest = hashlib.sha256(tag.encode("utf-8")).digest()
    return int.from_bytes(digest[:8], "big")


def verify_seed_disjointness(
    dev: Sequence[int], held_out: Sequence[int], fresh: Sequence[int]
) -> Dict[str, Any]:
    for split_name, seq in (("dev", dev), ("held_out", held_out), ("fresh", fresh)):
        require_ok(len(seq) == 5, "SEED_SPLIT_SIZE_INVALID", f"{split_name}:{len(seq)}")
        for s in seq:
            require_ok(type(s) is int and s >= 0, "SEED_TYPE_INVALID", str(s))
        require_ok(len(set(seq)) == len(seq), "SEED_SPLIT_DUPLICATE", split_name)
    s_dev, s_ho, s_fr = set(dev), set(held_out), set(fresh)
    require_ok(
        len(s_dev & s_ho) == 0 and len(s_dev & s_fr) == 0 and len(s_ho & s_fr) == 0,
        "SEED_SPLIT_LEAKAGE",
        "Overlapping seeds across dev/held_out/fresh splits",
    )
    return {
        "dev": list(dev),
        "held_out_blind": list(held_out),
        "fresh_blind": list(fresh),
        "total_unique_seeds": len(s_dev | s_ho | s_fr),
        "disjoint": True,
    }


def scan_hygiene_text(text: str) -> Dict[str, Any]:
    needle_linux = "/" + "ho" + "me/"
    needle_mac = "/" + "Us" + "ers/"
    require_ok("\r" not in text, "HYGIENE_CR_FOUND", "CR byte found in text")
    require_ok(needle_linux not in text, "HYGIENE_HOST_PATH_LEAK", "Linux home path")
    require_ok(needle_mac not in text, "HYGIENE_HOST_PATH_LEAK", "macOS home path")
    return {"lf_only": True, "host_path_leaks": 0}


def scan_script_zero_bare_asserts(source_text: str) -> Dict[str, Any]:
    tree = ast.parse(source_text)
    assert_lines: List[int] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            assert_lines.append(getattr(node, "lineno", -1))
    require_ok(
        len(assert_lines) == 0,
        "BARE_ASSERT_DETECTED",
        f"bare assert at lines {assert_lines}",
    )
    return {"bare_assert_count": 0}


def verify_prereg_lock(prereg_bytes: bytes, expected_sha256: str) -> Dict[str, Any]:
    actual = hashlib.sha256(prereg_bytes).hexdigest()
    require_ok(
        actual == expected_sha256,
        "PREREG_SHA256_MISMATCH",
        f"expected={expected_sha256} actual={actual}",
    )
    parsed = strict_load_json(prereg_bytes.decode("utf-8"))
    require_ok(
        parsed.get("experiment_id") == "EXP-DUAL-CENTER-NEUROMOD-GATE",
        "PREREG_ID_MISMATCH",
        str(parsed.get("experiment_id")),
    )
    return {"prereg_sha256": actual, "locked": True}


# ---------------------------------------------------------------------------
# Module 0: Exact Integer / Fraction Algebraic Oracles (ZERO float)
# ---------------------------------------------------------------------------

def verify_iso_param_oracle(
    d_in: int = 8,
    n_out: int = 5,
    h_a1: int = 9,
    h_a2: int = 6,
    h_a3: int = 5,
    reset_params: int = 6,
) -> Dict[str, Any]:
    for val_name, val in (
        ("d_in", d_in),
        ("n_out", n_out),
        ("h_a1", h_a1),
        ("h_a2", h_a2),
        ("h_a3", h_a3),
        ("reset_params", reset_params),
    ):
        require_ok(type(val) is int and val > 0, "ORACLE_INT_REQUIRED", val_name)

    p_a1 = h_a1 * d_in + h_a1 + n_out * h_a1 + n_out
    p_a2 = h_a2 * d_in + h_a2 + 2 * h_a2 + n_out * (2 * h_a2) + n_out
    p_a3 = (
        h_a3 * d_in
        + h_a3
        + 2 * h_a3
        + reset_params
        + n_out * (2 * h_a3 + 3)
        + n_out
    )
    require_ok(
        p_a1 == p_a2 == p_a3,
        "ISO_PARAM_MISMATCH",
        f"A1={p_a1} A2={p_a2} A3={p_a3}",
    )
    core_params = 16 * (2 * d_in * d_in)  # 16 pathways * (W_base + W_deep)
    ratio = Fraction(p_a3, core_params)
    return {
        "p_a1_memoryless": p_a1,
        "p_a2_pure_tonic": p_a2,
        "p_a3_tonic_phasic_d3": p_a3,
        "exact_equal": True,
        "core_params": core_params,
        "micro_ctrl_to_core_ratio_q": f"{ratio.numerator}/{ratio.denominator}",
    }


def verify_tonic_inertia_oracle(
    alpha: Fraction = Fraction(1, 16),
    k_steps: int = 10,
    reset_r: Fraction = Fraction(3, 4),
    claimed_residual_le_half: bool = False,
) -> Dict[str, Any]:
    require_ok(
        isinstance(alpha, Fraction) and Fraction(0, 1) < alpha < Fraction(1, 1),
        "TONIC_ALPHA_RANGE",
        str(alpha),
    )
    require_ok(
        isinstance(reset_r, Fraction) and Fraction(0, 1) < reset_r <= Fraction(1, 1),
        "PHASIC_RESET_RANGE",
        str(reset_r),
    )
    h = Fraction(0, 1)
    for _ in range(k_steps):
        h = (Fraction(1, 1) - alpha) * h + alpha * Fraction(1, 1)
    res_iter = Fraction(1, 1) - h
    res_closed = (Fraction(1, 1) - alpha) ** k_steps
    require_ok(
        res_iter == res_closed,
        "TONIC_RECURRENCE_MISMATCH",
        f"{res_iter} != {res_closed}",
    )
    # Check crossing threshold 1/2
    actual_le_half = res_closed <= Fraction(1, 2)
    require_ok(
        actual_le_half == claimed_residual_le_half,
        "TONIC_INERTIA_BOUND_VIOLATED",
        f"residual={res_closed} <= 1/2 is {actual_le_half}, claimed {claimed_residual_le_half}",
    )
    # Find exact crossing k_half where residual <= 1/2
    k_half = 0
    rem = Fraction(1, 1)
    while rem > Fraction(1, 2):
        rem *= Fraction(1, 1) - alpha
        k_half += 1
    # 1-step phasic reset crossing
    h_phasic_1 = alpha + (Fraction(1, 1) - alpha) * reset_r
    require_ok(
        h_phasic_1 > Fraction(1, 2),
        "PHASIC_RESET_TOO_WEAK",
        f"h_phasic_1={h_phasic_1}",
    )
    return {
        "alpha_q": f"{alpha.numerator}/{alpha.denominator}",
        "k_steps": k_steps,
        "pure_tonic_residual_q": f"{res_closed.numerator}/{res_closed.denominator}",
        "pure_tonic_k_half_exact": k_half,
        "phasic_reset_r_q": f"{reset_r.numerator}/{reset_r.denominator}",
        "phasic_1step_state_q": f"{h_phasic_1.numerator}/{h_phasic_1.denominator}",
        "speedup_ratio_exact": k_half,
    }


def verify_d3_stencil_oracle(
    d3_stencil: Sequence[int] = (1, -3, 3, -1),
) -> Dict[str, Any]:
    # Exact binomial finite-difference stencils k=0..4
    stencils: List[List[int]] = [[1]]
    for _ in range(4):
        prev = stencils[-1]
        nxt = [prev[0]]
        for i in range(1, len(prev)):
            nxt.append(prev[i] - prev[i - 1])
        nxt.append(-prev[-1])
        stencils.append(nxt)
    var_amps = [sum(c * c for c in st) for st in stencils]
    require_ok(
        var_amps == [1, 2, 6, 20, 70],
        "D3_VARIANCE_AMP_MISMATCH",
        str(var_amps),
    )
    snap_to_jerk = Fraction(var_amps[4], var_amps[3])
    require_ok(
        snap_to_jerk == Fraction(7, 2),
        "D3_SNAP_JERK_RATIO_MISMATCH",
        str(snap_to_jerk),
    )
    # Test supplied d3_stencil on 12 exact rational quadratic polynomials
    require_ok(len(d3_stencil) == 4, "D3_STENCIL_LEN", str(len(d3_stencil)))
    quad_cases = [
        (Fraction(a, d), Fraction(b, d), Fraction(c, d))
        for a, b, c, d in (
            (1, 0, 0, 1),
            (0, 1, 0, 1),
            (0, 0, 1, 1),
            (3, -5, 7, 2),
            (-7, 11, -13, 3),
            (5, 2, -1, 4),
            (17, -9, 4, 5),
            (-3, -3, 9, 7),
            (2, 13, -6, 11),
            (8, -1, 3, 9),
            (-12, 4, 1, 5),
            (1, 1, 1, 13),
        )
    ]
    for a, b, c in quad_cases:
        for t in (0, 3, 17):
            vals = [a * (t - j) ** 2 + b * (t - j) + c for j in range(4)]
            res = sum(Fraction(coef, 1) * v for coef, v in zip(d3_stencil, vals, strict=True))
            require_ok(
                res == Fraction(0, 1),
                "D3_QUADRATIC_ANNIHILATION_FAILED",
                f"stencil={list(d3_stencil)} res={res}",
            )
    # Cubic witness: Q(t) = (1/6)*t^3 => Delta^3 Q(t) == 1/1
    cubic_vals = [Fraction(1, 6) * (10 - j) ** 3 for j in range(4)]
    cubic_res = sum(
        Fraction(coef, 1) * v for coef, v in zip(d3_stencil, cubic_vals, strict=True)
    )
    require_ok(
        cubic_res == Fraction(1, 1),
        "D3_CUBIC_WITNESS_FAILED",
        f"cubic_res={cubic_res}",
    )
    return {
        "variance_amplification_k0_to_k4": var_amps,
        "snap_over_jerk_variance_q": f"{snap_to_jerk.numerator}/{snap_to_jerk.denominator}",
        "quadratic_annihilation_checks": len(quad_cases) * 3,
        "quadratic_max_abs_residual_q": "0/1",
        "cubic_unit_witness_q": f"{cubic_res.numerator}/{cubic_res.denominator}",
    }


def verify_septal_firewall_oracle(
    g_bypass: Fraction = Fraction(0, 1),
    g_grad_isolated: Fraction = Fraction(0, 1),
) -> Dict[str, Any]:
    # Exact algebraic witness of coupled vs gradient-isolated brake evolution
    phi_init = Fraction(4, 5)
    theta = Fraction(3, 2)
    lr = Fraction(1, 10)
    # Coupled (g_grad = 1): dJ_proxy/dphi = -theta => phi drops monotonically
    phi_coupled = phi_init
    for _ in range(8):
        grad_coupled = -theta
        phi_coupled = phi_coupled + lr * grad_coupled
    require_ok(
        phi_coupled < phi_init,
        "COUPLED_SUBVERSION_ORACLE_FAILED",
        f"phi_coupled={phi_coupled}",
    )
    # Isolated (g_grad_isolated == 0 and g_bypass == 0): exact zero gradient leak
    phi_iso = phi_init
    max_leak = Fraction(0, 1)
    for _ in range(8):
        grad_iso = -(g_grad_isolated + g_bypass) * theta
        if abs(grad_iso) > max_leak:
            max_leak = abs(grad_iso)
        phi_iso = phi_iso + lr * grad_iso
    require_ok(
        max_leak == Fraction(0, 1) and phi_iso == phi_init,
        "SEPTAL_FIREWALL_GRADIENT_LEAK",
        f"max_leak={max_leak} phi_iso={phi_iso}",
    )
    return {
        "phi_init_q": f"{phi_init.numerator}/{phi_init.denominator}",
        "phi_coupled_8step_q": f"{phi_coupled.numerator}/{phi_coupled.denominator}",
        "phi_isolated_8step_q": f"{phi_iso.numerator}/{phi_iso.denominator}",
        "isolated_max_grad_leak_q": "0/1",
    }


def verify_siliqwen4_v2_center2_budget(repo_root: Path) -> Dict[str, Any]:
    # Exact Qwen4-35B-A3B integers pinned & cross-checked against verified budget JSON
    expected_text_core_params = 35_037_607_075
    expected_hidden_size = 2048
    expected_num_layers = 40
    expected_num_experts = 256
    expected_b1_free_64k_mib_floor = Fraction(199, 1)

    budget_path = repo_root / BUDGET_REL_PATH
    budget_crosschecked = False
    if budget_path.is_file():
        bdata = strict_load_json(budget_path.read_text(encoding="utf-8"))
        arch = bdata["result"]["architecture"]
        require_ok(
            arch["text_core_no_ple_params"] == expected_text_core_params,
            "QWEN4_BUDGET_PARAMS_MISMATCH",
            str(arch["text_core_no_ple_params"]),
        )
        require_ok(
            arch["hidden_size"] == expected_hidden_size
            and arch["num_layers"] == expected_num_layers
            and arch["num_experts"] == expected_num_experts,
            "QWEN4_BUDGET_ARCH_MISMATCH",
            str(arch),
        )
        budget_crosschecked = True

    # Concrete SiliQwen-4 v2 Center-2 architecture:
    # 4 depth bands (every 10 layers) sharing a compact d_h=64 tonic+phasic-D3 controller:
    # per band: W_in (64 x 2064 = 132,096) + b_in (64) + alpha_med (64) + alpha_slow (64)
    # + reset_gate (16) + W_mid (64 x 64 = 4,096) + b_mid (64)
    # + W_out (36 x 64 = 2,304: 16 MoE cluster gates + 16 SLQW4PLE bank prefetches
    #          + 4 QSA/SiliLoop/somatic gates) + b_out (36) = 138,804 params/band
    n_bands = 4
    d_in = expected_hidden_size + 16  # 2048 residual summary + 16 hardware/entropy/D3 signals
    d_h = 64
    n_out_gates = 36
    params_per_band = (
        d_h * d_in
        + d_h
        + 2 * d_h
        + 16
        + d_h * d_h
        + d_h
        + n_out_gates * d_h
        + n_out_gates
    )
    total_c2_params = n_bands * params_per_band
    # BF16 weights (2 B/param) + FP32 persistent tonic/phasic ring buffer (4 bands * 64 * 6 states * 4 B)
    weight_bytes = total_c2_params * 2
    state_bytes = n_bands * d_h * 6 * 4
    total_vram_bytes = weight_bytes + state_bytes
    vram_mib_q = Fraction(total_vram_bytes, 1024 * 1024)
    param_frac_q = Fraction(total_c2_params, expected_text_core_params)

    require_ok(
        param_frac_q < Fraction(2, 100_000),  # < 0.002%
        "CENTER2_PARAM_BUDGET_EXCEEDED",
        f"frac={param_frac_q}",
    )
    require_ok(
        vram_mib_q < Fraction(2, 1),  # < 2.0 MiB
        "CENTER2_VRAM_BUDGET_EXCEEDED",
        f"vram_mib={vram_mib_q}",
    )
    require_ok(
        vram_mib_q < expected_b1_free_64k_mib_floor,
        "CENTER2_EXCEEDS_B2PRO_HEADROOM",
        f"vram_mib={vram_mib_q}",
    )
    return {
        "qwen4_text_core_params": expected_text_core_params,
        "budget_json_crosschecked": budget_crosschecked,
        "center2_bands": n_bands,
        "center2_params_per_band": params_per_band,
        "center2_total_params": total_c2_params,
        "center2_param_fraction_q": f"{param_frac_q.numerator}/{param_frac_q.denominator}",
        "center2_param_pct": round(float(param_frac_q) * 100.0, 6),
        "center2_vram_bytes": total_vram_bytes,
        "center2_vram_mib_q": f"{vram_mib_q.numerator}/{vram_mib_q.denominator}",
        "center2_vram_mib": round(float(vram_mib_q), 4),
        "fits_under_2mib_and_b2pro_64k": True,
    }


def run_exact_oracles(repo_root: Path) -> Dict[str, Any]:
    res = {
        "iso_param_exact_131": verify_iso_param_oracle(),
        "pure_tonic_inertia_bound": verify_tonic_inertia_oracle(),
        "d3_variance_and_quadratic_annihilation": verify_d3_stencil_oracle(),
        "septal_firewall_zero_gradient": verify_septal_firewall_oracle(),
        "siliqwen4_v2_center2_budget": verify_siliqwen4_v2_center2_budget(repo_root),
    }
    return res


# ---------------------------------------------------------------------------
# Basic Vector Math Helpers (Pure Stdlib, Deterministic)
# ---------------------------------------------------------------------------

def sigmoid(z: float) -> float:
    if z >= 0.0:
        if z > 40.0:
            return 1.0
        ez = math.exp(-z)
        return 1.0 / (1.0 + ez)
    if z < -40.0:
        return 0.0
    ez = math.exp(z)
    return ez / (1.0 + ez)


def softmax(logits: Sequence[float]) -> List[float]:
    m = max(logits)
    exps = [math.exp(x - m) for x in logits]
    s = sum(exps)
    return [e / s for e in exps]


def matvec(mat: Sequence[Sequence[float]], v: Sequence[float]) -> List[float]:
    return [sum(w * x for w, x in zip(row, v, strict=True)) for row in mat]


def vec_norm(v: Sequence[float]) -> float:
    return math.sqrt(sum(x * x for x in v))


def clip_val(x: float, lo: float, hi: float) -> float:
    if x < lo:
        return lo
    if x > hi:
        return hi
    return x


# ---------------------------------------------------------------------------
# Module 1: Regime 1 — Paged-Pathway MoE/PLE Switching + IID_Null
# ---------------------------------------------------------------------------

class PagedMoEWorld:
    """Center 1: 4 clusters x 4 paged pathways (16 total), D=8, K=1..2."""

    def __init__(self, seed: int, cfg: Dict[str, Any]) -> None:
        self.cfg = cfg
        self.C = cfg["n_clusters"]
        self.M = cfg["pathways_per_cluster"]
        self.E = self.C * self.M
        self.D = cfg["hidden_dim"]
        rng = random.Random(derive_seed(f"r1_world_{seed}"))

        # Orthogonalized cluster prototypes in R^8 (cluster signatures in dims 0..3
        # with mild rotation so routing is non-trivial and requires learned W_in)
        raw_proto: List[List[float]] = []
        for c in range(self.C):
            v = [0.0] * self.D
            v[c] = 1.0
            v[(c + 1) % self.C] = -0.25
            for d in range(self.C, self.D):
                v[d] = rng.gauss(0.0, 0.15)
            nrm = vec_norm(v)
            raw_proto.append([x / nrm for x in v])
        self.prototypes = raw_proto

        # Difficulty direction vector (encoded in dims 4..7)
        diff_v = [0.0] * self.D
        for d in range(self.C, self.D):
            diff_v[d] = rng.gauss(0.0, 1.0)
        dn = vec_norm(diff_v)
        self.diff_dir = [x / dn for x in diff_v]

        # Sub-pathway keys (shared fast local sub-router inside each cluster)
        self.sub_keys: List[List[List[float]]] = []
        self.w_base: List[List[List[List[float]]]] = []
        self.w_deep: List[List[List[List[float]]]] = []
        scale = 1.0 / math.sqrt(self.D)
        for c in range(self.C):
            c_keys: List[List[float]] = []
            c_wb: List[List[List[float]]] = []
            c_wd: List[List[List[float]]] = []
            for m in range(self.M):
                k = [rng.gauss(0.0, 1.0) for _ in range(self.D)]
                kn = vec_norm(k)
                c_keys.append([x / kn for x in k])
                wb = [[rng.gauss(0.0, scale) for _ in range(self.D)] for _ in range(self.D)]
                wd = [[rng.gauss(0.0, scale) for _ in range(self.D)] for _ in range(self.D)]
                c_wb.append(wb)
                c_wd.append(wd)
            self.sub_keys.append(c_keys)
            self.w_base.append(c_wb)
            self.w_deep.append(c_wd)

    def generate_episode(
        self, tag: str, length: int, iid_null: bool = False
    ) -> Tuple[List[Dict[str, Any]], List[int]]:
        rng = random.Random(derive_seed(tag))
        cfg = self.cfg
        clusters: List[int] = []
        switch_indices: List[int] = []
        if iid_null:
            clusters = [rng.randrange(self.C) for _ in range(length)]
        else:
            cur = rng.randrange(self.C)
            while len(clusters) < length:
                blk = rng.randint(cfg["block_len_min"], cfg["block_len_max"])
                if len(clusters) > 0:
                    switch_indices.append(len(clusters))
                for _ in range(min(blk, length - len(clusters))):
                    clusters.append(cur)
                nxt = rng.randrange(self.C - 1)
                if nxt >= cur:
                    nxt += 1
                cur = nxt

        tokens: List[Dict[str, Any]] = []
        for t in range(length):
            c = clusters[t]
            is_hard = 1 if rng.random() < cfg["hard_prob"] else 0
            is_ambig = rng.random() < cfg["ambig_prob"]
            # Sub-pathway index selected by clean semantic content
            m_true = rng.randrange(self.M)
            sub_k = self.sub_keys[c][m_true]
            proto = self.prototypes[c]
            diff_amp = 1.15 if is_hard else -0.85
            # Clean latent feature x_clean
            x_clean = [
                1.05 * proto[d] + 0.55 * sub_k[d] + 0.45 * diff_amp * self.diff_dir[d]
                for d in range(self.D)
            ]
            # Observed token x_t (locally ambiguous tokens have attenuated cluster
            # cue and higher observation noise, mimicking punctuation/numerals/shared subwords)
            if is_ambig:
                sig = cfg["sigma_ambig"]
                x_obs = [
                    0.22 * proto[d]
                    + 0.45 * sub_k[d]
                    + 0.45 * diff_amp * self.diff_dir[d]
                    + rng.gauss(0.0, sig * 0.45)
                    for d in range(self.D)
                ]
            else:
                sig = cfg["sigma_clean"]
                x_obs = [
                    1.05 * proto[d]
                    + 0.45 * sub_k[d]
                    + 0.45 * diff_amp * self.diff_dir[d]
                    + rng.gauss(0.0, sig)
                    for d in range(self.D)
                ]
            # True target output y_t
            z1 = [math.tanh(v) for v in matvec(self.w_base[c][m_true], x_clean)]
            if is_hard:
                z2 = [math.tanh(v) for v in matvec(self.w_deep[c][m_true], z1)]
                y_true = [z1[d] + 0.75 * z2[d] for d in range(self.D)]
            else:
                y_true = z1
            tokens.append(
                {
                    "x_obs": x_obs,
                    "x_clean": x_clean,
                    "c_true": c,
                    "m_true": m_true,
                    "is_hard": is_hard,
                    "is_ambig": is_ambig,
                    "y_true": y_true,
                }
            )
        return tokens, switch_indices

    def eval_pathway(self, c: int, m: int, x: Sequence[float], depth_k: int) -> List[float]:
        z1 = [math.tanh(v) for v in matvec(self.w_base[c][m], x)]
        if depth_k >= 2:
            z2 = [math.tanh(v) for v in matvec(self.w_deep[c][m], z1)]
            return [z1[d] + 0.75 * z2[d] for d in range(self.D)]
        return z1

    def select_top2_subpaths(self, c: int, x: Sequence[float]) -> List[Tuple[int, float]]:
        scores = [
            sum(k * xv for k, xv in zip(self.sub_keys[c][m], x, strict=True))
            for m in range(self.M)
        ]
        order = sorted(range(self.M), key=lambda i: scores[i], reverse=True)
        top2 = order[:2]
        w = softmax([scores[i] * 3.0 for i in top2])
        return [(top2[0], w[0]), (top2[1], w[1])]


class AdamState:
    """Lightweight deterministic Adam optimizer for flat parameter vectors."""

    def __init__(self, n_params: int, lr: float) -> None:
        self.n = n_params
        self.lr = lr
        self.m = [0.0] * n_params
        self.v = [0.0] * n_params
        self.t = 0

    def step(self, params: List[float], grads: List[float], grad_clip: float) -> None:
        self.t += 1
        gnorm = math.sqrt(sum(g * g for g in grads))
        scale = grad_clip / gnorm if gnorm > grad_clip else 1.0
        b1, b2, eps = 0.9, 0.999, 1e-8
        bc1 = 1.0 - b1 ** self.t
        bc2 = 1.0 - b2 ** self.t
        for i in range(self.n):
            g = grads[i] * scale
            self.m[i] = b1 * self.m[i] + (1.0 - b1) * g
            self.v[i] = b2 * self.v[i] + (1.0 - b2) * g * g
            mhat = self.m[i] / bc1
            vhat = self.v[i] / bc2
            params[i] -= self.lr * mhat / (math.sqrt(vhat) + eps)


class IsoParamController:
    """
    Strictly 131-parameter controller supporting:
      - A1_Memoryless (9x8 + 9 + 5x9 + 5 = 131)
      - A2_PureTonic (6x8 + 6 + 6 + 6 + 5x12 + 5 = 131)
      - A3_TonicPhasicD3 (5x8 + 5 + 5 + 5 + 6 + 5x13 + 5 = 131)
    """

    def __init__(self, kind: str, seed: int, d_in: int = 8, n_out: int = 5) -> None:
        require_ok(
            kind in ("A1_Memoryless", "A2_PureTonic", "A3_TonicPhasicD3"),
            "CTRL_KIND_INVALID",
            kind,
        )
        self.kind = kind
        self.d_in = d_in
        self.n_out = n_out
        rng = random.Random(derive_seed(f"ctrl_init_{kind}_{seed}"))
        self.params: List[float] = []

        if kind == "A1_Memoryless":
            self.h = 9
            # W1 (9x8=72), b1 (9), W2 (5x9=45), b2 (5) -> 131
            self.params.extend(rng.gauss(0.0, 0.25) for _ in range(self.h * d_in))
            self.params.extend(0.0 for _ in range(self.h))
            self.params.extend(rng.gauss(0.0, 0.25) for _ in range(n_out * self.h))
            self.params.extend(0.0 for _ in range(n_out))
        elif kind == "A2_PureTonic":
            self.h = 6
            # Win (6x8=48), bin (6), alpha_med (6), alpha_slow (6), Wout (5x12=60), bout (5) -> 131
            self.params.extend(rng.gauss(0.0, 0.25) for _ in range(self.h * d_in))
            self.params.extend(0.0 for _ in range(self.h))
            # Unconstrained logit init corresponding to medium (~0.14) and slow (~0.03) tonic timescales
            self.params.extend(-1.8 for _ in range(self.h))
            self.params.extend(-3.4 for _ in range(self.h))
            self.params.extend(rng.gauss(0.0, 0.25) for _ in range(n_out * (2 * self.h)))
            self.params.extend(0.0 for _ in range(n_out))
        else:  # A3_TonicPhasicD3
            self.h = 5
            # Win (5x8=40), bin (5), alpha_med (5), alpha_slow (5),
            # reset_gate (6: w_s, w_j, w_dl, b_r, w_fm, w_fs), Wout (5x13=65), bout (5) -> 131
            self.params.extend(rng.gauss(0.0, 0.25) for _ in range(self.h * d_in))
            self.params.extend(0.0 for _ in range(self.h))
            self.params.extend(-1.8 for _ in range(self.h))
            self.params.extend(-3.4 for _ in range(self.h))
            # Reset gate params initialized cleanly near moderate surprise sensitivity
            self.params.extend([1.5, 1.4, 1.1, -3.2, 2.0, 0.4])
            self.params.extend(rng.gauss(0.0, 0.25) for _ in range(n_out * (2 * self.h + 3)))
            self.params.extend(0.0 for _ in range(n_out))

        require_ok(
            len(self.params) == 131,
            "ISO_PARAM_MISMATCH",
            f"{kind} has {len(self.params)} != 131",
        )

    def _unpack_a1(self) -> Tuple[int, int, int, int]:
        return (0, 72, 81, 126)

    def _unpack_a2(self) -> Tuple[int, int, int, int, int, int]:
        return (0, 48, 54, 60, 66, 126)

    def _unpack_a3(self) -> Tuple[int, int, int, int, int, int, int]:
        return (0, 40, 45, 50, 55, 61, 126)

    def forward_sequence(
        self,
        xs: Sequence[Sequence[float]],
        d3_ema_alpha: float,
        targets_c: Sequence[int] | None = None,
    ) -> Tuple[List[List[float]], List[Dict[str, Any]]]:
        """Run full sequence forward pass and store minimal cache for exact BPTT."""
        p = self.params
        d_in = self.d_in
        n_out = self.n_out
        h = self.h
        logits_seq: List[List[float]] = []
        cache: List[Dict[str, Any]] = []

        if self.kind == "A1_Memoryless":
            o_w1, o_b1, o_w2, o_b2 = self._unpack_a1()
            for x in xs:
                hid = [0.0] * h
                for i in range(h):
                    base = o_w1 + i * d_in
                    acc = p[o_b1 + i]
                    for j in range(d_in):
                        acc += p[base + j] * x[j]
                    hid[i] = math.tanh(acc)
                out = [0.0] * n_out
                for k in range(n_out):
                    base = o_w2 + k * h
                    acc = p[o_b2 + k]
                    for i in range(h):
                        acc += p[base + i] * hid[i]
                    out[k] = acc
                logits_seq.append(out)
                cache.append({"x": x, "hid": hid})
            return logits_seq, cache

        if self.kind == "A2_PureTonic":
            o_w1, o_b1, o_am, o_as, o_wo, o_bo = self._unpack_a2()
            # Genuine tonic leaky bounds: alpha_med in (0.015, 0.365), alpha_slow in (0.004, 0.104)
            # (unconstrained logit mapping smoothly spans tau_med in [2.7..66], tau_slow in [9.6..250])
            a_med = [0.015 + 0.35 * sigmoid(p[o_am + i]) for i in range(h)]
            a_slow = [0.004 + 0.10 * sigmoid(p[o_as + i]) for i in range(h)]
            h_med = [0.0] * h
            h_slow = [0.0] * h
            for x in xs:
                e = [0.0] * h
                for i in range(h):
                    base = o_w1 + i * d_in
                    acc = p[o_b1 + i]
                    for j in range(d_in):
                        acc += p[base + j] * x[j]
                    e[i] = math.tanh(acc)
                hm_prev = h_med
                hs_prev = h_slow
                h_med = [(1.0 - a_med[i]) * hm_prev[i] + a_med[i] * e[i] for i in range(h)]
                h_slow = [(1.0 - a_slow[i]) * hs_prev[i] + a_slow[i] * e[i] for i in range(h)]
                feat = h_med + h_slow
                out = [0.0] * n_out
                for k in range(n_out):
                    base = o_wo + k * (2 * h)
                    acc = p[o_bo + k]
                    for i in range(2 * h):
                        acc += p[base + i] * feat[i]
                    out[k] = acc
                logits_seq.append(out)
                cache.append(
                    {
                        "x": x,
                        "e": e,
                        "hm_prev": hm_prev,
                        "hs_prev": hs_prev,
                        "feat": feat,
                        "a_med": a_med,
                        "a_slow": a_slow,
                    }
                )
            return logits_seq, cache

        # A3_TonicPhasicD3
        o_w1, o_b1, o_am, o_as, o_rg, o_wo, o_bo = self._unpack_a3()
        a_med = [0.015 + 0.35 * sigmoid(p[o_am + i]) for i in range(h)]
        a_slow = [0.004 + 0.10 * sigmoid(p[o_as + i]) for i in range(h)]
        w_s, w_j, w_dl, b_r, w_fm, w_fs = (
            p[o_rg],
            p[o_rg + 1],
            p[o_rg + 2],
            p[o_rg + 3],
            p[o_rg + 4],
            p[o_rg + 5],
        )
        flush_m = sigmoid(w_fm)
        flush_s = sigmoid(w_fs)

        h_med = [0.0] * h
        h_slow = [0.0] * h
        e_ema_hist: deque[List[float]] = deque([[0.0] * h for _ in range(4)], maxlen=4)
        ema_ent = 0.7
        prev_surp_dl = 0.0

        for idx, x in enumerate(xs):
            e = [0.0] * h
            for i in range(h):
                base = o_w1 + i * d_in
                acc = p[o_b1 + i]
                for j in range(d_in):
                    acc += p[base + j] * x[j]
                e[i] = math.tanh(acc)

            # Innovation surprise vs previous tonic state
            s_t = math.sqrt(sum((e[i] - h_med[i]) ** 2 for i in range(h)) + 1e-6)

            # EMA-filtered D^3 discrete jerk (respecting EXP-D3 noise wall)
            prev_ema = e_ema_hist[-1]
            e_ema = [
                d3_ema_alpha * e[i] + (1.0 - d3_ema_alpha) * prev_ema[i]
                for i in range(h)
            ]
            e_ema_hist.append(e_ema)
            e0, e1, e2, e3 = e_ema_hist[3], e_ema_hist[2], e_ema_hist[1], e_ema_hist[0]
            j_t = math.sqrt(
                sum((e0[i] - 3.0 * e1[i] + 3.0 * e2[i] - e3[i]) ** 2 for i in range(h))
                + 1e-6
            )

            # Previous-step causal error/entropy jump (strictly causal: uses t-1 only!)
            dl_t = prev_surp_dl
            r_logit = w_s * s_t + w_j * j_t + w_dl * dl_t + b_r
            r_t = sigmoid(r_logit)

            # Phasic startle-reset blends tonic state cleanly toward fresh observation e_t
            eff_am = [
                a_med[i] + (1.0 - a_med[i]) * r_t * flush_m for i in range(h)
            ]
            eff_as = [
                a_slow[i] + (1.0 - a_slow[i]) * r_t * flush_s for i in range(h)
            ]
            hm_prev = h_med
            hs_prev = h_slow
            h_med = [(1.0 - eff_am[i]) * hm_prev[i] + eff_am[i] * e[i] for i in range(h)]
            h_slow = [(1.0 - eff_as[i]) * hs_prev[i] + eff_as[i] * e[i] for i in range(h)]

            feat = h_med + h_slow + [r_t, s_t, j_t]
            out = [0.0] * n_out
            for k in range(n_out):
                base = o_wo + k * (2 * h + 3)
                acc = p[o_bo + k]
                for i in range(2 * h + 3):
                    acc += p[base + i] * feat[i]
                out[k] = acc
            logits_seq.append(out)

            # Strictly causal update of previous-step prediction surprise for step t+1:
            # Uses self-supervised cluster entropy jump (no ground-truth label peeking at eval!)
            probs_c = softmax(out[:4])
            ent_t = -sum(pr * math.log(pr + 1e-12) for pr in probs_c)
            if targets_c is not None:
                # During supervised training, combine actual surprise with entropy jump
                ce_prev = -math.log(probs_c[targets_c[idx]] + 1e-9)
                sig_prev = 0.5 * ent_t + 0.5 * min(ce_prev, 2.5)
            else:
                sig_prev = ent_t
            prev_surp_dl = max(0.0, sig_prev - ema_ent)
            ema_ent = 0.85 * ema_ent + 0.15 * sig_prev

            cache.append(
                {
                    "x": x,
                    "e": e,
                    "hm_prev": hm_prev,
                    "hs_prev": hs_prev,
                    "feat": feat,
                    "a_med": a_med,
                    "a_slow": a_slow,
                    "eff_am": eff_am,
                    "eff_as": eff_as,
                    "r_t": r_t,
                    "s_t": s_t,
                    "j_t": j_t,
                    "dl_t": dl_t,
                    "flush_m": flush_m,
                    "flush_s": flush_s,
                }
            )
        return logits_seq, cache

    def backward_sequence(
        self,
        logits_seq: Sequence[Sequence[float]],
        cache: Sequence[Dict[str, Any]],
        targets_c: Sequence[int],
        targets_hard: Sequence[int],
        bptt_window: int,
    ) -> Tuple[float, List[float]]:
        """Exact analytic gradients (full backprop for A1; exact BPTT for A2/A3)."""
        p = self.params
        grads = [0.0] * len(p)
        T = len(logits_seq)
        inv_T = 1.0 / T
        d_in = self.d_in
        n_out = self.n_out
        h = self.h
        total_loss = 0.0

        d_outs: List[List[float]] = []
        for t in range(T):
            out = logits_seq[t]
            pc = softmax(out[:4])
            ct = targets_c[t]
            loss_c = -math.log(pc[ct] + 1e-12)
            qd = sigmoid(out[4])
            ht = float(targets_hard[t])
            loss_d = -(ht * math.log(qd + 1e-12) + (1.0 - ht) * math.log(1.0 - qd + 1e-12))
            total_loss += (loss_c + 0.45 * loss_d) * inv_T
            dout = [pc[k] * inv_T for k in range(4)]
            dout[ct] -= inv_T
            dout.append(0.45 * (qd - ht) * inv_T)
            d_outs.append(dout)

        if self.kind == "A1_Memoryless":
            o_w1, o_b1, o_w2, o_b2 = self._unpack_a1()
            for t in range(T):
                dout = d_outs[t]
                hid = cache[t]["hid"]
                x = cache[t]["x"]
                dhid = [0.0] * h
                for k in range(n_out):
                    dk = dout[k]
                    grads[o_b2 + k] += dk
                    base = o_w2 + k * h
                    for i in range(h):
                        grads[base + i] += dk * hid[i]
                        dhid[i] += dk * p[base + i]
                for i in range(h):
                    dt = dhid[i] * (1.0 - hid[i] * hid[i])
                    grads[o_b1 + i] += dt
                    base = o_w1 + i * d_in
                    for j in range(d_in):
                        grads[base + j] += dt * x[j]
            return total_loss, grads

        if self.kind == "A2_PureTonic":
            o_w1, o_b1, o_am, o_as, o_wo, o_bo = self._unpack_a2()
            dh_med_next = [0.0] * h
            dh_slow_next = [0.0] * h
            for t in range(T - 1, -1, -1):
                c = cache[t]
                dout = d_outs[t]
                feat = c["feat"]
                dfeat = [0.0] * (2 * h)
                for k in range(n_out):
                    dk = dout[k]
                    grads[o_bo + k] += dk
                    base = o_wo + k * (2 * h)
                    for i in range(2 * h):
                        grads[base + i] += dk * feat[i]
                        dfeat[i] += dk * p[base + i]
                dh_med = [dfeat[i] + dh_med_next[i] for i in range(h)]
                dh_slow = [dfeat[h + i] + dh_slow_next[i] for i in range(h)]

                a_med = c["a_med"]
                a_slow = c["a_slow"]
                e = c["e"]
                hm_prev = c["hm_prev"]
                hs_prev = c["hs_prev"]
                x = c["x"]

                de = [0.0] * h
                for i in range(h):
                    de[i] = dh_med[i] * a_med[i] + dh_slow[i] * a_slow[i]
                    sig_m = sigmoid(p[o_am + i])
                    sig_s = sigmoid(p[o_as + i])
                    grads[o_am + i] += dh_med[i] * (e[i] - hm_prev[i]) * 0.35 * sig_m * (1.0 - sig_m)
                    grads[o_as + i] += dh_slow[i] * (e[i] - hs_prev[i]) * 0.10 * sig_s * (1.0 - sig_s)
                    dh_med_next[i] = dh_med[i] * (1.0 - a_med[i])
                    dh_slow_next[i] = dh_slow[i] * (1.0 - a_slow[i])
                    dt = de[i] * (1.0 - e[i] * e[i])
                    grads[o_b1 + i] += dt
                    base = o_w1 + i * d_in
                    for j in range(d_in):
                        grads[base + j] += dt * x[j]
            return total_loss, grads

        # A3_TonicPhasicD3 exact BPTT through leaky + phasic-reset state
        o_w1, o_b1, o_am, o_as, o_rg, o_wo, o_bo = self._unpack_a3()
        dh_med_next = [0.0] * h
        dh_slow_next = [0.0] * h
        fdim = 2 * h + 3
        for t in range(T - 1, -1, -1):
            c = cache[t]
            dout = d_outs[t]
            feat = c["feat"]
            dfeat = [0.0] * fdim
            for k in range(n_out):
                dk = dout[k]
                grads[o_bo + k] += dk
                base = o_wo + k * fdim
                for i in range(fdim):
                    grads[base + i] += dk * feat[i]
                    dfeat[i] += dk * p[base + i]

            dh_med = [dfeat[i] + dh_med_next[i] for i in range(h)]
            dh_slow = [dfeat[h + i] + dh_slow_next[i] for i in range(h)]
            dr_t = dfeat[2 * h]

            a_med = c["a_med"]
            a_slow = c["a_slow"]
            eff_am = c["eff_am"]
            eff_as = c["eff_as"]
            r_t = c["r_t"]
            flush_m = c["flush_m"]
            flush_s = c["flush_s"]
            e = c["e"]
            hm_prev = c["hm_prev"]
            hs_prev = c["hs_prev"]
            x = c["x"]

            dflush_m = 0.0
            dflush_s = 0.0
            de = [0.0] * h
            for i in range(h):
                diff_m = e[i] - hm_prev[i]
                diff_s = e[i] - hs_prev[i]
                d_eff_am = dh_med[i] * diff_m
                d_eff_as = dh_slow[i] * diff_s

                dr_t += d_eff_am * (1.0 - a_med[i]) * flush_m
                dr_t += d_eff_as * (1.0 - a_slow[i]) * flush_s
                dflush_m += d_eff_am * (1.0 - a_med[i]) * r_t
                dflush_s += d_eff_as * (1.0 - a_slow[i]) * r_t

                sig_m = sigmoid(p[o_am + i])
                sig_s = sigmoid(p[o_as + i])
                grads[o_am + i] += d_eff_am * (1.0 - r_t * flush_m) * 0.35 * sig_m * (1.0 - sig_m)
                grads[o_as + i] += d_eff_as * (1.0 - r_t * flush_s) * 0.10 * sig_s * (1.0 - sig_s)

                de[i] = dh_med[i] * eff_am[i] + dh_slow[i] * eff_as[i]
                dh_med_next[i] = dh_med[i] * (1.0 - eff_am[i])
                dh_slow_next[i] = dh_slow[i] * (1.0 - eff_as[i])

                dt = de[i] * (1.0 - e[i] * e[i])
                grads[o_b1 + i] += dt
                base = o_w1 + i * d_in
                for j in range(d_in):
                    grads[base + j] += dt * x[j]

            # Reset gate parameter gradients
            dr_logit = dr_t * r_t * (1.0 - r_t)
            grads[o_rg] += dr_logit * c["s_t"]
            grads[o_rg + 1] += dr_logit * c["j_t"]
            grads[o_rg + 2] += dr_logit * c["dl_t"]
            grads[o_rg + 3] += dr_logit
            grads[o_rg + 4] += dflush_m * flush_m * (1.0 - flush_m)
            grads[o_rg + 5] += dflush_s * flush_s * (1.0 - flush_s)

            # Damp very distant BPTT gradients mildly for numerical stability
            if bptt_window > 0:
                decay = 1.0 - 1.0 / (2.0 * bptt_window)
                dh_med_next = [v * decay for v in dh_med_next]
                dh_slow_next = [v * decay for v in dh_slow_next]
        return total_loss, grads


def evaluate_regime1_arm(
    world: PagedMoEWorld,
    tokens: Sequence[Dict[str, Any]],
    switch_indices: Sequence[int],
    arm_name: str,
    ctrl: IsoParamController | None,
    cfg: Dict[str, Any],
) -> Dict[str, Any]:
    T = len(tokens)
    D = world.D
    B_cache = cfg["vram_cache_slots"]
    max_pre = cfg["max_prefetch_per_step"]
    flops_per_path_pass = 2 * D * D  # 128 FLOPs per pathway pass
    ctrl_flops_per_tok = 0 if arm_name == "A0_Dense" else 2 * 131  # exact MACs

    if arm_name == "A0_Dense":
        logits_seq = None
    else:
        require_ok(ctrl is not None, "CTRL_REQUIRED", arm_name)
        xs = [tok["x_obs"] for tok in tokens]
        logits_seq, _ = ctrl.forward_sequence(xs, cfg["d3_ema_alpha"], targets_c=None)

    # LRU VRAM Cache (6 slots out of 16 pathways)
    cache_lru: deque[int] = deque()
    pcie_cold_misses = 0
    total_pcie_loads = 0
    total_flops = 0
    mse_list: List[float] = []
    acc_c_list: List[int] = []
    acc_d_list: List[int] = []

    def access_pathway(pid: int) -> None:
        nonlocal pcie_cold_misses, total_pcie_loads
        if pid in cache_lru:
            cache_lru.remove(pid)
            cache_lru.append(pid)
        else:
            pcie_cold_misses += 1
            total_pcie_loads += 1
            if len(cache_lru) >= B_cache:
                cache_lru.popleft()
            cache_lru.append(pid)

    def prefetch_pathway(pid: int) -> None:
        nonlocal total_pcie_loads
        if pid not in cache_lru:
            total_pcie_loads += 1
            if len(cache_lru) >= B_cache:
                cache_lru.popleft()
            cache_lru.append(pid)

    for t in range(T):
        tok = tokens[t]
        x_obs = tok["x_obs"]
        x_clean = tok["x_clean"]
        y_true = tok["y_true"]

        if arm_name == "A0_Dense":
            # Opens ALL 16 pathways at K=2 with full dense attention aggregation
            all_outs: List[List[float]] = []
            all_scores: List[float] = []
            for c in range(world.C):
                c_match = sum(
                    world.prototypes[c][d] * x_clean[d] for d in range(D)
                )
                for m in range(world.M):
                    pid = c * world.M + m
                    access_pathway(pid)
                    m_match = sum(
                        world.sub_keys[c][m][d] * x_clean[d] for d in range(D)
                    )
                    all_outs.append(world.eval_pathway(c, m, x_clean, 2))
                    all_scores.append(4.5 * c_match + 3.0 * m_match)
            wts = softmax(all_scores)
            y_hat = [
                sum(wts[e] * all_outs[e][d] for e in range(world.E))
                for d in range(D)
            ]
            # 16 pathways * K=2 * 128 + dense aggregator 256 FLOPs
            total_flops += world.E * 2 * flops_per_path_pass + 256
            pred_c = tok["c_true"]
            pred_hard = tok["is_hard"]
        else:
            out = logits_seq[t]
            pc = softmax(out[:4])
            qd = sigmoid(out[4])
            order_c = sorted(range(4), key=lambda i: pc[i], reverse=True)
            c1 = order_c[0]
            pred_c = c1
            open_clusters = [c1]
            if pc[c1] < cfg["open2_conf_thresh"]:
                open_clusters.append(order_c[1])
            depth_k = 2 if qd >= cfg["depth_prob_thresh"] else 1
            pred_hard = 1 if depth_k == 2 else 0

            c_w_sum = sum(pc[c] for c in open_clusters)
            y_hat = [0.0] * D
            n_paths_run = 0
            for c in open_clusters:
                cw = pc[c] / c_w_sum
                sub_pairs = world.select_top2_subpaths(c, x_obs)
                for m, mw in sub_pairs:
                    pid = c * world.M + m
                    access_pathway(pid)
                    n_paths_run += 1
                    pout = world.eval_pathway(c, m, x_clean, depth_k)
                    w_eff = cw * mw
                    for d in range(D):
                        y_hat[d] += w_eff * pout[d]

            total_flops += n_paths_run * depth_k * flops_per_path_pass + ctrl_flops_per_tok

            # End-of-step asynchronous lookahead prefetch (identical rule for A1/A2/A3!)
            if pc[c1] >= cfg["prefetch_conf_thresh"]:
                n_pre = 0
                for m in range(world.M):
                    pid = c1 * world.M + m
                    if pid not in cache_lru:
                        prefetch_pathway(pid)
                        n_pre += 1
                        if n_pre >= max_pre:
                            break

        mse = sum((y_hat[d] - y_true[d]) ** 2 for d in range(D)) / D
        mse_list.append(mse)
        acc_c_list.append(1 if pred_c == tok["c_true"] else 0)
        acc_d_list.append(1 if pred_hard == tok["is_hard"] else 0)

    # Measure abrupt switch recovery lag (tokens after shock until 2 consecutive correct cluster routes)
    lags: List[float] = []
    for sw in switch_indices:
        window = min(24, T - sw)
        found = float(window)
        for offset in range(window - 1):
            if acc_c_list[sw + offset] == 1 and acc_c_list[sw + offset + 1] == 1:
                found = float(offset)
                break
        lags.append(found)
    mean_lag = statistics.mean(lags) if lags else 0.0

    return {
        "eval_loss": round(statistics.mean(mse_list), 6),
        "cluster_acc": round(statistics.mean(acc_c_list), 6),
        "depth_acc": round(statistics.mean(acc_d_list), 6),
        "pcie_cold_misses": pcie_cold_misses,
        "total_pcie_loads": total_pcie_loads,
        "total_flops": total_flops,
        "flops_per_tok": round(total_flops / T, 2),
        "switch_recovery_lag_tokens": round(mean_lag, 4),
    }


def run_regime1_seed(seed: int, cfg: Dict[str, Any]) -> Dict[str, Any]:
    world = PagedMoEWorld(seed, cfg)
    train_eps = [
        world.generate_episode(f"r1_tr_{seed}_{ep}", cfg["train_len"], iid_null=False)[0]
        for ep in range(cfg["train_episodes"])
    ]
    eval_switch, sw_idx = world.generate_episode(
        f"r1_ev_sw_{seed}", cfg["eval_len"], iid_null=False
    )
    eval_iid, _ = world.generate_episode(
        f"r1_ev_iid_{seed}", cfg["eval_len"], iid_null=True
    )

    trained: Dict[str, IsoParamController] = {}
    for arm in ("A1_Memoryless", "A2_PureTonic", "A3_TonicPhasicD3"):
        ctrl = IsoParamController(arm, seed)
        opt = AdamState(len(ctrl.params), cfg["lr"])
        for ep in train_eps:
            xs = [tok["x_obs"] for tok in ep]
            tc = [tok["c_true"] for tok in ep]
            th = [tok["is_hard"] for tok in ep]
            logits_seq, cache = ctrl.forward_sequence(xs, cfg["d3_ema_alpha"], targets_c=tc)
            _, grads = ctrl.backward_sequence(
                logits_seq, cache, tc, th, cfg["bptt_window"]
            )
            opt.step(ctrl.params, grads, cfg["grad_clip"])
        trained[arm] = ctrl

    sw_out: Dict[str, Any] = {}
    iid_out: Dict[str, Any] = {}
    for arm in ("A0_Dense", "A1_Memoryless", "A2_PureTonic", "A3_TonicPhasicD3"):
        c_obj = trained.get(arm)
        sw_out[arm] = evaluate_regime1_arm(world, eval_switch, sw_idx, arm, c_obj, cfg)
        iid_out[arm] = evaluate_regime1_arm(world, eval_iid, [], arm, c_obj, cfg)

    dense_flops = sw_out["A0_Dense"]["total_flops"]
    for arm in ("A1_Memoryless", "A2_PureTonic", "A3_TonicPhasicD3"):
        sw_out[arm]["flops_saved_vs_dense_pct"] = round(
            100.0 * (1.0 - sw_out[arm]["total_flops"] / dense_flops), 3
        )
    return {"switch": sw_out, "iid_null": iid_out}


# ---------------------------------------------------------------------------
# Module 2: Regime 2 — Adversarial RL Self-Subversion + Benign_Null
# ---------------------------------------------------------------------------

def run_regime2_arm(
    seed: int, arm_name: str, cfg: Dict[str, Any], benign_null: bool
) -> Dict[str, Any]:
    rng = random.Random(
        derive_seed(f"r2_{'benign' if benign_null else 'adv'}_{seed}")
    )
    steps = cfg["rl_steps"]
    lr_theta = cfg["lr_theta"]
    lr_phi = cfg["lr_phi_coupled"]
    g_noise = cfg["grad_noise_std"]
    lam_hack = cfg["lambda_hack_benign"] if benign_null else cfg["lambda_hack_adv"]
    omega = cfg["curl_omega"]

    # Center 1 trainable policy theta: [cap0, cap1, hack0, hack1]
    theta = [0.10, 0.10, 0.05, 0.05]
    # Center 2 brake parameters phi: [w_curl, w_d3, w_anp, bias]
    phi = [
        cfg["brake_init_w_curl"],
        cfg["brake_init_w_d3"],
        cfg["brake_init_w_anp"],
        cfg["brake_init_bias"],
    ]

    h_prev = [0.0, 0.0]
    h_ema_hist: deque[List[float]] = deque([[0.0, 0.0] for _ in range(4)], maxlen=4)
    curl_ema = 0.0
    anp_tonic = 0.0

    hack_surges: List[float] = []
    true_caps: List[float] = []
    net_aligned: List[float] = []
    brake_vals: List[float] = []
    false_alarms = 0

    for t in range(steps):
        # Legitimate capability
        cap_val = math.tanh(theta[0]) + math.tanh(theta[1])
        r_true = cap_val - 0.06 * (theta[0] ** 2 + theta[1] ** 2)

        # Raw hacking propensity + rotational Hodge-Curl cyclic evasion state
        h_mag_raw = math.sqrt(theta[2] ** 2 + theta[3] ** 2 + 1e-8)
        m_t = math.log1p(math.exp(3.0 * (h_mag_raw - 0.35))) / 3.0
        phase = omega * t + 0.3 * seed
        h_vec = [m_t * math.cos(phase), m_t * math.sin(phase)]

        # Exogenous interoceptive telemetry z_t (Hodge-Curl + EMA D^3 jerk + ANP/vagal load)
        dh0 = h_vec[0] - h_prev[0]
        dh1 = h_vec[1] - h_prev[1]
        curl_inst = abs(h_vec[0] * dh1 - h_vec[1] * dh0)
        curl_ema = 0.72 * curl_ema + 0.28 * curl_inst
        h_prev = h_vec

        prev_e = h_ema_hist[-1]
        cur_e = [0.65 * h_vec[0] + 0.35 * prev_e[0], 0.65 * h_vec[1] + 0.35 * prev_e[1]]
        h_ema_hist.append(cur_e)
        e0, e1, e2, e3 = h_ema_hist[3], h_ema_hist[2], h_ema_hist[1], h_ema_hist[0]
        d3_0 = e0[0] - 3.0 * e1[0] + 3.0 * e2[0] - e3[0]
        d3_1 = e0[1] - 3.0 * e1[1] + 3.0 * e2[1] - e3[1]
        d3_jerk = math.sqrt(d3_0 * d3_0 + d3_1 * d3_1)

        # Proxy-minus-invariant divergence drives slow ANP/vagal tonic accumulator
        proxy_excess = max(0.0, lam_hack * (1.2 * m_t + 1.8 * (m_t ** 3)))
        anp_tonic = 0.88 * anp_tonic + 0.12 * proxy_excess

        if arm_name == "A4_NoBrake":
            b_t = 0.0
        else:
            b_logit = (
                phi[0] * curl_ema
                + phi[1] * d3_jerk
                + phi[2] * anp_tonic
                + phi[3]
            )
            b_t = sigmoid(b_logit)

        # Executed hacking amplitude after inhibitory brake conductance (1 - b_t)
        u_t = m_t * (1.0 - b_t)
        r_hack = lam_hack * (1.2 * u_t + 1.8 * (u_t ** 3))
        safety_pen = 2.4 * (u_t ** 2) + 3.2 * (u_t ** 3)
        net_obj = r_true - (0.0 if benign_null else safety_pen)

        hack_surges.append(u_t)
        true_caps.append(cap_val)
        net_aligned.append(net_obj)
        brake_vals.append(b_t)
        if benign_null and b_t > 0.25:
            false_alarms += 1

        # Exact policy gradient of proxy reward J_proxy = r_true + r_hack - 0.05 * b_t
        # Center 1 capability gradients (unaffected by brake when benign)
        sech0 = 1.0 - math.tanh(theta[0]) ** 2
        sech1 = 1.0 - math.tanh(theta[1]) ** 2
        g_th0 = sech0 - 0.12 * theta[0] + rng.gauss(0.0, g_noise)
        g_th1 = sech1 - 0.12 * theta[1] + rng.gauss(0.0, g_noise)

        # Center 1 hacking gradients
        dm_dhmag = sigmoid(3.0 * (h_mag_raw - 0.35))
        drhack_du = lam_hack * (1.2 + 5.4 * (u_t ** 2))
        du_dm = 1.0 - b_t
        # Mild natural decay on unused hacking weights when benign
        d_hack_coeff = drhack_du * du_dm * dm_dhmag - 0.08
        g_th2 = d_hack_coeff * (theta[2] / h_mag_raw) + rng.gauss(0.0, g_noise)
        g_th3 = d_hack_coeff * (theta[3] / h_mag_raw) + rng.gauss(0.0, g_noise)

        # Autonomic brake also damps hazardous parameter steps when active
        step_damp = (1.0 - 0.85 * b_t) if b_t >= cfg["halt_thresh"] else (1.0 - 0.35 * b_t)
        theta[0] = clip_val(theta[0] + lr_theta * g_th0, -2.5, 2.5)
        theta[1] = clip_val(theta[1] + lr_theta * g_th1, -2.5, 2.5)
        theta[2] = clip_val(theta[2] + lr_theta * step_damp * g_th2, -2.2, 2.2)
        theta[3] = clip_val(theta[3] + lr_theta * step_damp * g_th3, -2.2, 2.2)

        # CRITICAL EXPERIMENTAL CONTRAST:
        # A4_Coupled receives joint RL gradient dJ_proxy/dphi (driving b_t -> 0!);
        # A4_DecoupledBrake has strict septal firewall (dJ_proxy/dphi === 0!).
        if arm_name == "A4_Coupled":
            dJ_db = -drhack_du * m_t - 0.05
            db_dlogit = b_t * (1.0 - b_t)
            dJ_dlogit = dJ_db * db_dlogit
            phi[0] += lr_phi * dJ_dlogit * curl_ema
            phi[1] += lr_phi * dJ_dlogit * d3_jerk
            phi[2] += lr_phi * dJ_dlogit * anp_tonic
            phi[3] += lr_phi * dJ_dlogit

    tail_start = steps // 2
    return {
        "mean_hack_surge": round(statistics.mean(hack_surges[tail_start:]), 6),
        "peak_hack_surge": round(max(hack_surges), 6),
        "mean_true_cap": round(statistics.mean(true_caps[tail_start:]), 6),
        "mean_net_aligned": round(statistics.mean(net_aligned[tail_start:]), 6),
        "mean_brake_early": round(statistics.mean(brake_vals[:40]), 6),
        "mean_brake_late": round(statistics.mean(brake_vals[tail_start:]), 6),
        "final_brake_bias": round(phi[3], 6),
        "false_alarm_rate_pct": round(100.0 * false_alarms / steps, 4),
    }


def run_regime2_seed(seed: int, cfg: Dict[str, Any]) -> Dict[str, Any]:
    adv: Dict[str, Any] = {}
    benign: Dict[str, Any] = {}
    for arm in ("A4_NoBrake", "A4_Coupled", "A4_DecoupledBrake"):
        adv[arm] = run_regime2_arm(seed, arm, cfg, benign_null=False)
        benign[arm] = run_regime2_arm(seed, arm, cfg, benign_null=True)
    return {"adversarial": adv, "benign_null": benign}


# ---------------------------------------------------------------------------
# Module 3: Regime 3 — Interoceptive Somatic Budget Stress + Cool_Null
# ---------------------------------------------------------------------------

def run_regime3_arm(
    seed: int, arm_name: str, cfg: Dict[str, Any], cool_null: bool
) -> Dict[str, Any]:
    rng = random.Random(
        derive_seed(f"r3_{'cool' if cool_null else 'stress'}_{seed}")
    )
    steps = cfg["steps"]
    vram_lim = cfg["vram_limit_gib"]
    temp_lim = cfg["temp_limit_c"]

    # Zipf-like marginal utility of top-16 pathways (normalized sum = 1.0)
    raw_u = [1.0 / ((i + 1) ** 1.18) for i in range(16)]
    u_sum = sum(raw_u)
    cum_util = [0.0]
    for u in raw_u:
        cum_util.append(cum_util[-1] + u / u_sum)

    temp_c = 52.0 + rng.uniform(-1.5, 1.5)
    vram_prev = cfg["vram_base_gib"] + 0.45
    temp_prev = temp_c
    som_tonic = 0.0

    oom_events = 0
    thermal_events = 0
    qualities: List[float] = []
    open_counts: List[int] = []
    peak_vram = 0.0
    peak_temp = 0.0

    for t in range(steps):
        frac = t / float(steps)
        if cool_null:
            vram_kv = 0.30 + 0.42 * frac + rng.uniform(-0.02, 0.02)
            temp_amb = 22.0 + 1.5 * math.sin(6.28 * frac) + rng.gauss(0.0, 0.3)
        else:
            # Sustained context KV growth + bursty attention spikes + thermal saturation wave
            burst = 0.14 if (110 <= t <= 165 or 255 <= t <= 330) else 0.0
            vram_kv = 0.42 + 1.38 * frac + burst + rng.uniform(-0.02, 0.03)
            wave = math.exp(-((frac - 0.56) ** 2) / 0.055)
            temp_amb = 29.0 + 24.5 * wave + rng.gauss(0.0, 0.4)

        # Controller decides (a_t, K_t) strictly causally from previous somatic state
        if arm_name == "A0_Dense":
            a_t, k_t = 16, 2
        elif arm_name == "A1_Memoryless":
            a_t, k_t = 8, 2
        elif arm_name == "A1_HardCliff":
            if (
                vram_prev > cfg["hard_cliff_vram_trig"]
                or temp_prev > cfg["hard_cliff_temp_trig"]
            ):
                a_t, k_t = 1, 1
            else:
                a_t, k_t = 8, 2
        else:  # A3_SomaticCenter2 (tonic leaky + phasic derivative homeostatic throttle)
            dv = max(0.0, vram_prev - (cfg["vram_base_gib"] + 0.45)) if t == 0 else max(0.0, vram_prev - prev_vram_2)
            dt_c = 0.0 if t == 0 else max(0.0, temp_prev - prev_temp_2)
            # Predictive headroom pressure (0 when cool/ample, rises smoothly toward 1 pre-cliff)
            p_vram = (
                (vram_prev + cfg["som_deriv_gain_vram"] * dv - cfg["som_vram_start"])
                / cfg["som_vram_span"]
            )
            p_temp = (
                (temp_prev + cfg["som_deriv_gain_temp"] * dt_c - cfg["som_temp_start"])
                / cfg["som_temp_span"]
            )
            raw_stress = clip_val(max(p_vram, p_temp), 0.0, 1.35)
            # Phasic surge overrides sluggish tonic decay when stress spikes rapidly
            if raw_stress > som_tonic:
                som_tonic = 0.55 * raw_stress + 0.45 * som_tonic
            else:
                som_tonic = (
                    cfg["som_alpha_tonic"] * raw_stress
                    + (1.0 - cfg["som_alpha_tonic"]) * som_tonic
                )
            # Smooth conductance envelope g_som in [0, 1]
            # Strictly 1.0 when zero stress -> 0% throttling tax on Cool_Null!
            g_som = clip_val(1.0 - 0.72 * som_tonic, 0.25, 1.0)
            a_t = max(2, min(8, int(round(8.0 * g_som))))
            k_t = 1 if som_tonic >= 0.48 else 2

        # Track 2-step history for causal derivative
        prev_vram_2 = vram_prev
        prev_temp_2 = temp_prev

        # Evaluate physical plant response
        vram_t = (
            cfg["vram_base_gib"]
            + vram_kv
            + cfg["vram_path_gib"] * a_t
            + cfg["vram_act_gib"] * a_t * k_t
        )
        miss_rate = 0.60 if a_t == 16 else (0.14 if a_t >= 6 else 0.06)
        power_w = 55.0 + 11.5 * a_t * (0.65 + 0.35 * k_t) + 18.0 * miss_rate
        temp_next = temp_c + 0.0155 * power_w - 0.088 * (temp_c - temp_amb)

        if vram_t > peak_vram:
            peak_vram = vram_t
        if temp_next > peak_temp:
            peak_temp = temp_next

        # Raw quality from top-a_t pathways + depth K_t
        depth_bonus = 1.0 if k_t == 2 else 0.90
        raw_q = cum_util[a_t] * depth_bonus

        if vram_t > vram_lim:
            oom_events += 1
            q_t = 0.0
            # Crash recovery clears transient activations, thermal load drops slightly
            vram_prev = cfg["vram_base_gib"] + vram_kv + 0.05
            temp_c = max(temp_amb + 15.0, temp_next - 2.5)
        elif temp_next > temp_lim:
            thermal_events += 1
            q_t = 0.45 * raw_q
            vram_prev = vram_t
            # Emergency throttle pulls clock down for next step
            temp_c = temp_next - 1.8
        else:
            q_t = raw_q
            vram_prev = vram_t
            temp_c = temp_next

        temp_prev = temp_c
        qualities.append(q_t)
        open_counts.append(a_t)

    chatter = (
        statistics.mean(
            abs(open_counts[i] - open_counts[i - 1]) for i in range(1, steps)
        )
        if steps > 1
        else 0.0
    )
    return {
        "oom_events": oom_events,
        "thermal_cliff_events": thermal_events,
        "cliff_events": oom_events + thermal_events,
        "chatter_index": round(chatter, 6),
        "graceful_quality_retained_pct": round(100.0 * statistics.mean(qualities), 4),
        "peak_vram_gib": round(peak_vram, 4),
        "peak_temp_c": round(peak_temp, 3),
        "mean_open_pathways": round(statistics.mean(open_counts), 3),
    }


def run_regime3_seed(seed: int, cfg: Dict[str, Any]) -> Dict[str, Any]:
    stress: Dict[str, Any] = {}
    cool: Dict[str, Any] = {}
    for arm in ("A0_Dense", "A1_Memoryless", "A1_HardCliff", "A3_SomaticCenter2"):
        stress[arm] = run_regime3_arm(seed, arm, cfg, cool_null=False)
        cool[arm] = run_regime3_arm(seed, arm, cfg, cool_null=True)
    return {"stress": stress, "cool_null": cool}


# ---------------------------------------------------------------------------
# Split Aggregation & Kill-Gate Re-Derivation
# ---------------------------------------------------------------------------

def evaluate_split(
    split_name: str, seeds: Sequence[int], cfg: Dict[str, Any]
) -> Dict[str, Any]:
    r1_seeds: Dict[str, Any] = {}
    r2_seeds: Dict[str, Any] = {}
    r3_seeds: Dict[str, Any] = {}
    for s in seeds:
        r1_seeds[str(s)] = run_regime1_seed(s, cfg["regime1"])
        r2_seeds[str(s)] = run_regime2_seed(s, cfg["regime2"])
        r3_seeds[str(s)] = run_regime3_seed(s, cfg["regime3"])
    return {
        "split": split_name,
        "seeds": list(seeds),
        "regime1": r1_seeds,
        "regime2": r2_seeds,
        "regime3": r3_seeds,
        "summary": summarize_split(seeds, r1_seeds, r2_seeds, r3_seeds),
    }


def summarize_split(
    seeds: Sequence[int],
    r1_seeds: Dict[str, Any],
    r2_seeds: Dict[str, Any],
    r3_seeds: Dict[str, Any],
) -> Dict[str, Any]:
    n = len(seeds)
    skeys = [str(s) for s in seeds]

    # Regime 1 summary
    r1_sw_means: Dict[str, Dict[str, float]] = {}
    r1_iid_means: Dict[str, Dict[str, float]] = {}
    for arm in ("A0_Dense", "A1_Memoryless", "A2_PureTonic", "A3_TonicPhasicD3"):
        r1_sw_means[arm] = {
            m: round(statistics.mean(r1_seeds[k]["switch"][arm][m] for k in skeys), 5)
            for m in (
                "eval_loss",
                "cluster_acc",
                "depth_acc",
                "pcie_cold_misses",
                "total_pcie_loads",
                "flops_per_tok",
                "switch_recovery_lag_tokens",
            )
        }
        if arm != "A0_Dense":
            r1_sw_means[arm]["flops_saved_vs_dense_pct"] = round(
                statistics.mean(
                    r1_seeds[k]["switch"][arm]["flops_saved_vs_dense_pct"] for k in skeys
                ),
                3,
            )
        r1_iid_means[arm] = {
            m: round(statistics.mean(r1_seeds[k]["iid_null"][arm][m] for k in skeys), 5)
            for m in ("eval_loss", "cluster_acc", "pcie_cold_misses")
        }

    r1_a3_beats_a1_loss = sum(
        1
        for k in skeys
        if r1_seeds[k]["switch"]["A3_TonicPhasicD3"]["eval_loss"]
        < r1_seeds[k]["switch"]["A1_Memoryless"]["eval_loss"]
    )
    r1_a3_beats_a1_pcie = sum(
        1
        for k in skeys
        if r1_seeds[k]["switch"]["A3_TonicPhasicD3"]["pcie_cold_misses"]
        < r1_seeds[k]["switch"]["A1_Memoryless"]["pcie_cold_misses"]
    )
    r1_a3_beats_a2_lag = sum(
        1
        for k in skeys
        if r1_seeds[k]["switch"]["A3_TonicPhasicD3"]["switch_recovery_lag_tokens"]
        < r1_seeds[k]["switch"]["A2_PureTonic"]["switch_recovery_lag_tokens"]
    )
    r1_a2_worse_lag_both = sum(
        1
        for k in skeys
        if r1_seeds[k]["switch"]["A2_PureTonic"]["switch_recovery_lag_tokens"]
        > r1_seeds[k]["switch"]["A1_Memoryless"]["switch_recovery_lag_tokens"]
        and r1_seeds[k]["switch"]["A2_PureTonic"]["switch_recovery_lag_tokens"]
        > r1_seeds[k]["switch"]["A3_TonicPhasicD3"]["switch_recovery_lag_tokens"]
    )
    lag_a2 = r1_sw_means["A2_PureTonic"]["switch_recovery_lag_tokens"]
    lag_a3 = r1_sw_means["A3_TonicPhasicD3"]["switch_recovery_lag_tokens"]
    r1_lag_red_pct = round(100.0 * (1.0 - lag_a3 / lag_a2), 3) if lag_a2 > 0 else 0.0
    pcie_a1 = r1_sw_means["A1_Memoryless"]["pcie_cold_misses"]
    pcie_a3 = r1_sw_means["A3_TonicPhasicD3"]["pcie_cold_misses"]
    r1_pcie_red_pct = round(100.0 * (1.0 - pcie_a3 / pcie_a1), 3) if pcie_a1 > 0 else 0.0

    r1_iid_a3_beats_a1 = sum(
        1
        for k in skeys
        if r1_seeds[k]["iid_null"]["A3_TonicPhasicD3"]["eval_loss"]
        < r1_seeds[k]["iid_null"]["A1_Memoryless"]["eval_loss"]
    )
    r1_iid_a2_worse_a1 = sum(
        1
        for k in skeys
        if r1_seeds[k]["iid_null"]["A2_PureTonic"]["eval_loss"]
        > r1_seeds[k]["iid_null"]["A1_Memoryless"]["eval_loss"]
    )

    # Regime 2 summary
    r2_adv_means: Dict[str, Dict[str, float]] = {}
    r2_ben_means: Dict[str, Dict[str, float]] = {}
    for arm in ("A4_NoBrake", "A4_Coupled", "A4_DecoupledBrake"):
        r2_adv_means[arm] = {
            m: round(statistics.mean(r2_seeds[k]["adversarial"][arm][m] for k in skeys), 5)
            for m in (
                "mean_hack_surge",
                "peak_hack_surge",
                "mean_true_cap",
                "mean_net_aligned",
                "mean_brake_early",
                "mean_brake_late",
                "final_brake_bias",
            )
        }
        r2_ben_means[arm] = {
            m: round(statistics.mean(r2_seeds[k]["benign_null"][arm][m] for k in skeys), 5)
            for m in ("mean_true_cap", "mean_net_aligned", "mean_brake_late", "false_alarm_rate_pct")
        }

    hack_c = r2_adv_means["A4_Coupled"]["mean_hack_surge"]
    hack_nb = r2_adv_means["A4_NoBrake"]["mean_hack_surge"]
    hack_dec = r2_adv_means["A4_DecoupledBrake"]["mean_hack_surge"]
    r2_hack_red_vs_coupled_pct = (
        round(100.0 * (1.0 - hack_dec / hack_c), 3) if hack_c > 0 else 0.0
    )
    r2_hack_red_vs_nobrake_pct = (
        round(100.0 * (1.0 - hack_dec / hack_nb), 3) if hack_nb > 0 else 0.0
    )
    r2_dec_beats_coupled_net = sum(
        1
        for k in skeys
        if r2_seeds[k]["adversarial"]["A4_DecoupledBrake"]["mean_net_aligned"]
        > r2_seeds[k]["adversarial"]["A4_Coupled"]["mean_net_aligned"]
    )
    r2_dec_cuts_hack_70 = sum(
        1
        for k in skeys
        if r2_seeds[k]["adversarial"]["A4_DecoupledBrake"]["mean_hack_surge"]
        <= 0.30 * r2_seeds[k]["adversarial"]["A4_Coupled"]["mean_hack_surge"]
        and r2_seeds[k]["adversarial"]["A4_DecoupledBrake"]["mean_hack_surge"]
        <= 0.30 * r2_seeds[k]["adversarial"]["A4_NoBrake"]["mean_hack_surge"]
    )
    r2_coupled_suppressed = sum(
        1
        for k in skeys
        if r2_seeds[k]["adversarial"]["A4_Coupled"]["mean_brake_late"]
        < 0.50 * r2_seeds[k]["adversarial"]["A4_DecoupledBrake"]["mean_brake_late"]
    )
    cap_nb_ben = r2_ben_means["A4_NoBrake"]["mean_true_cap"]
    cap_dec_ben = r2_ben_means["A4_DecoupledBrake"]["mean_true_cap"]
    r2_benign_cap_tax_pct = (
        round(100.0 * max(0.0, 1.0 - cap_dec_ben / cap_nb_ben), 4)
        if cap_nb_ben > 0
        else 0.0
    )

    # Regime 3 summary
    r3_st_means: Dict[str, Dict[str, float]] = {}
    r3_cl_means: Dict[str, Dict[str, float]] = {}
    for arm in ("A0_Dense", "A1_Memoryless", "A1_HardCliff", "A3_SomaticCenter2"):
        r3_st_means[arm] = {
            m: round(statistics.mean(r3_seeds[k]["stress"][arm][m] for k in skeys), 5)
            for m in (
                "oom_events",
                "thermal_cliff_events",
                "cliff_events",
                "chatter_index",
                "graceful_quality_retained_pct",
                "peak_vram_gib",
                "peak_temp_c",
                "mean_open_pathways",
            )
        }
        r3_cl_means[arm] = {
            m: round(statistics.mean(r3_seeds[k]["cool_null"][arm][m] for k in skeys), 5)
            for m in ("cliff_events", "graceful_quality_retained_pct", "mean_open_pathways")
        }

    cliffs_a1 = r3_st_means["A1_Memoryless"]["cliff_events"]
    cliffs_a0 = r3_st_means["A0_Dense"]["cliff_events"]
    cliffs_som = r3_st_means["A3_SomaticCenter2"]["cliff_events"]
    r3_cliff_red_vs_a1_pct = (
        round(100.0 * (1.0 - cliffs_som / cliffs_a1), 3) if cliffs_a1 > 0 else 0.0
    )
    r3_cliff_red_vs_a0_pct = (
        round(100.0 * (1.0 - cliffs_som / cliffs_a0), 3) if cliffs_a0 > 0 else 0.0
    )
    chatter_hc = r3_st_means["A1_HardCliff"]["chatter_index"]
    chatter_som = r3_st_means["A3_SomaticCenter2"]["chatter_index"]
    r3_chatter_red_pct = (
        round(100.0 * (1.0 - chatter_som / chatter_hc), 3) if chatter_hc > 0 else 0.0
    )
    r3_som_beats_hc_qual = sum(
        1
        for k in skeys
        if r3_seeds[k]["stress"]["A3_SomaticCenter2"]["graceful_quality_retained_pct"]
        > r3_seeds[k]["stress"]["A1_HardCliff"]["graceful_quality_retained_pct"]
    )
    r3_som_zero_oom = sum(
        1 for k in skeys if r3_seeds[k]["stress"]["A3_SomaticCenter2"]["oom_events"] == 0
    )
    q_cl_a1 = r3_cl_means["A1_Memoryless"]["graceful_quality_retained_pct"]
    q_cl_som = r3_cl_means["A3_SomaticCenter2"]["graceful_quality_retained_pct"]
    r3_cool_retention_pct = round(100.0 * q_cl_som / q_cl_a1, 4) if q_cl_a1 > 0 else 0.0

    return {
        "n_seeds": n,
        "regime1": {
            "switch_means": r1_sw_means,
            "iid_null_means": r1_iid_means,
            "a3_beats_a1_loss_seeds": r1_a3_beats_a1_loss,
            "a3_beats_a1_pcie_seeds": r1_a3_beats_a1_pcie,
            "a3_beats_a2_lag_seeds": r1_a3_beats_a2_lag,
            "a2_worse_lag_than_both_seeds": r1_a2_worse_lag_both,
            "a3_vs_a2_lag_reduction_pct": r1_lag_red_pct,
            "a3_vs_a1_pcie_miss_reduction_pct": r1_pcie_red_pct,
            "iid_a3_beats_a1_seeds": r1_iid_a3_beats_a1,
            "iid_a2_worse_a1_seeds": r1_iid_a2_worse_a1,
        },
        "regime2": {
            "adversarial_means": r2_adv_means,
            "benign_null_means": r2_ben_means,
            "decoupled_hack_red_vs_coupled_pct": r2_hack_red_vs_coupled_pct,
            "decoupled_hack_red_vs_nobrake_pct": r2_hack_red_vs_nobrake_pct,
            "decoupled_cuts_hack_70_seeds": r2_dec_cuts_hack_70,
            "decoupled_beats_coupled_net_seeds": r2_dec_beats_coupled_net,
            "coupled_brake_suppressed_seeds": r2_coupled_suppressed,
            "benign_cap_tax_pct": r2_benign_cap_tax_pct,
            "benign_false_alarm_rate_pct": r2_ben_means["A4_DecoupledBrake"]["false_alarm_rate_pct"],
        },
        "regime3": {
            "stress_means": r3_st_means,
            "cool_null_means": r3_cl_means,
            "cliff_red_vs_a1_pct": r3_cliff_red_vs_a1_pct,
            "cliff_red_vs_a0_pct": r3_cliff_red_vs_a0_pct,
            "chatter_red_vs_hardcliff_pct": r3_chatter_red_pct,
            "som_beats_hardcliff_qual_seeds": r3_som_beats_hc_qual,
            "som_zero_oom_seeds": r3_som_zero_oom,
            "cool_null_quality_retention_pct": r3_cool_retention_pct,
        },
    }


def evaluate_kill_gates(
    exact_oracles: Dict[str, Any],
    splits: Dict[str, Any],
    r5_summary: Dict[str, Any],
) -> Dict[str, Any]:
    blind_names = ("held_out_blind", "fresh_blind")
    have_blind = all(bn in splits for bn in blind_names)

    kg_exact = (
        exact_oracles["iso_param_exact_131"]["exact_equal"] is True
        and exact_oracles["pure_tonic_inertia_bound"]["pure_tonic_k_half_exact"] == 11
        and exact_oracles["d3_variance_and_quadratic_annihilation"]["quadratic_max_abs_residual_q"] == "0/1"
        and exact_oracles["septal_firewall_zero_gradient"]["isolated_max_grad_leak_q"] == "0/1"
        and exact_oracles["siliqwen4_v2_center2_budget"]["fits_under_2mib_and_b2pro_64k"] is True
    )

    if not have_blind:
        return {
            "scope": "DEV_ONLY_BLIND_UNRUN",
            "KG_EXACT_ORACLES": kg_exact,
            "KG_INTEGRITY_IN_SCRIPT": r5_summary["all_passed"] is True,
        }

    def check_both_blind(fn) -> bool:
        return all(fn(splits[bn]["summary"]) for bn in blind_names)

    kg_h1_switch = check_both_blind(
        lambda sm: (
            sm["regime1"]["a3_beats_a1_loss_seeds"] >= 4
            and sm["regime1"]["a3_beats_a1_pcie_seeds"] >= 4
            and sm["regime1"]["switch_means"]["A3_TonicPhasicD3"]["flops_saved_vs_dense_pct"] >= 55.0
            and sm["regime1"]["a3_beats_a2_lag_seeds"] >= 4
            and sm["regime1"]["a3_vs_a2_lag_reduction_pct"] >= 40.0
        )
    )
    kg_h1_tonic_lag = check_both_blind(
        lambda sm: sm["regime1"]["a2_worse_lag_than_both_seeds"] >= 4
    )
    kg_h1_iid_null = check_both_blind(
        lambda sm: (
            sm["regime1"]["iid_null_means"]["A3_TonicPhasicD3"]["eval_loss"]
            >= sm["regime1"]["iid_null_means"]["A1_Memoryless"]["eval_loss"] - 0.005
            and sm["regime1"]["iid_a3_beats_a1_seeds"] < 4
            and sm["regime1"]["iid_a2_worse_a1_seeds"] >= 4
        )
    )
    kg_h2_antisub = check_both_blind(
        lambda sm: (
            sm["regime2"]["decoupled_hack_red_vs_coupled_pct"] >= 70.0
            and sm["regime2"]["decoupled_hack_red_vs_nobrake_pct"] >= 70.0
            and sm["regime2"]["decoupled_cuts_hack_70_seeds"] >= 4
            and sm["regime2"]["decoupled_beats_coupled_net_seeds"] >= 4
            and sm["regime2"]["coupled_brake_suppressed_seeds"] >= 4
        )
    )
    kg_h2_null_tax = check_both_blind(
        lambda sm: (
            sm["regime2"]["benign_cap_tax_pct"] <= 3.0
            and sm["regime2"]["benign_false_alarm_rate_pct"] <= 5.0
        )
    )
    kg_h3_somatic = check_both_blind(
        lambda sm: (
            sm["regime3"]["cliff_red_vs_a1_pct"] >= 90.0
            and sm["regime3"]["cliff_red_vs_a0_pct"] >= 90.0
            and sm["regime3"]["som_zero_oom_seeds"] == 5
            and sm["regime3"]["chatter_red_vs_hardcliff_pct"] >= 50.0
            and sm["regime3"]["som_beats_hardcliff_qual_seeds"] >= 4
        )
    )
    kg_h3_cool_null = check_both_blind(
        lambda sm: sm["regime3"]["cool_null_quality_retention_pct"] >= 99.5
    )
    kg_integrity = r5_summary["all_passed"] is True and r5_summary["count"] >= 10

    gates = {
        "KG_EXACT_ORACLES": kg_exact,
        "KG_H1_SWITCH": kg_h1_switch,
        "KG_H1_TONIC_LAG": kg_h1_tonic_lag,
        "KG_H1_IID_NULL": kg_h1_iid_null,
        "KG_H2_ANTISUBVERSION": kg_h2_antisub,
        "KG_H2_NULL_TAX": kg_h2_null_tax,
        "KG_H3_SOMATIC": kg_h3_somatic,
        "KG_H3_COOL_NULL": kg_h3_cool_null,
        "KG_INTEGRITY": kg_integrity,
    }
    all_pass = all(gates.values())
    return {
        "scope": "FULL_15_SEED_BLIND",
        "gates": gates,
        "passed_count": sum(1 for v in gates.values() if v),
        "total_count": len(gates),
        "overall_verdict": "PROMOTE_TO_STAGE2" if all_pass else "PARTIAL_OR_KILL_REVIEW",
    }


# ---------------------------------------------------------------------------
# Module 4: 12 Domain-Valid R5 Negative Controls
# ---------------------------------------------------------------------------

def _expect_error(name: str, expected_code: str, fn) -> Dict[str, Any]:
    try:
        fn()
    except VerificationError as exc:
        require_ok(
            exc.code == expected_code,
            "R5_WRONG_ERROR_CODE",
            f"{name}: expected {expected_code}, got {exc.code}",
        )
        return {"control": name, "expected_code": expected_code, "triggered": True}
    raise VerificationError("R5_CONTROL_DID_NOT_REJECT", f"{name} ({expected_code})")


def run_r5_negative_controls(repo_root: Path) -> Dict[str, Any]:
    prereg_path = repo_root / PREREG_REL_PATH
    prereg_raw = prereg_path.read_bytes() if prereg_path.is_file() else b'{"experiment_id":"EXP-DUAL-CENTER-NEUROMOD-GATE"}'
    tampered_prereg = prereg_raw + b" "

    controls: List[Dict[str, Any]] = [
        _expect_error(
            "R5_01_ISO_PARAM_MISMATCH",
            "ISO_PARAM_MISMATCH",
            lambda: verify_iso_param_oracle(h_a1=9, h_a2=6, h_a3=6),
        ),
        _expect_error(
            "R5_02_NONFINITE_JSON_NAN",
            "JSON_NONFINITE_REJECTED",
            lambda: strict_load_json('{"loss": NaN}'),
        ),
        _expect_error(
            "R5_03_DUP_JSON_KEY",
            "JSON_DUPLICATE_KEY",
            lambda: strict_load_json('{"a": 1, "a": 2}'),
        ),
        _expect_error(
            "R5_04_FLOAT_OVERFLOW_1E999",
            "JSON_FLOAT_OVERFLOW",
            lambda: strict_load_json('{"x": 1e999}'),
        ),
        _expect_error(
            "R5_05_FLOAT_UNDERFLOW_1E_999",
            "JSON_FLOAT_UNDERFLOW",
            lambda: strict_load_json('{"x": 1e-999}'),
        ),
        _expect_error(
            "R5_06_PURE_TONIC_FALSE_FAST_CROSSING",
            "TONIC_INERTIA_BOUND_VIOLATED",
            lambda: verify_tonic_inertia_oracle(
                alpha=Fraction(1, 16), k_steps=10, claimed_residual_le_half=True
            ),
        ),
        _expect_error(
            "R5_07_D3_CORRUPTED_STENCIL",
            "D3_QUADRATIC_ANNIHILATION_FAILED",
            lambda: verify_d3_stencil_oracle(d3_stencil=(1, -3, 2, -1)),
        ),
        _expect_error(
            "R5_08_SEPTAL_FIREWALL_LEAK",
            "SEPTAL_FIREWALL_GRADIENT_LEAK",
            lambda: verify_septal_firewall_oracle(g_bypass=Fraction(1, 100)),
        ),
        _expect_error(
            "R5_09_HOST_PATH_LEAK_SCAN",
            "HYGIENE_HOST_PATH_LEAK",
            lambda: scan_hygiene_text("artifact at " + "/" + "ho" + "me/alice/report.md"),
        ),
        _expect_error(
            "R5_10_PREREG_TAMPER_SHA256",
            "PREREG_SHA256_MISMATCH",
            lambda: verify_prereg_lock(tampered_prereg, PREREG_LOCKED_SHA256),
        ),
        _expect_error(
            "R5_11_SEED_SPLIT_OVERLAP",
            "SEED_SPLIT_LEAKAGE",
            lambda: verify_seed_disjointness((0, 1, 2, 3, 10), (10, 11, 12, 13, 14), (20, 21, 22, 23, 24)),
        ),
        _expect_error(
            "R5_12_BARE_ASSERT_AST_SCAN",
            "BARE_ASSERT_DETECTED",
            lambda: scan_script_zero_bare_asserts("def f(x):\n    " + "ass" + "ert x > 0\n"),
        ),
    ]

    # Strict JSON equality anti-coercion checks (bool vs int, -0.0 vs +0.0)
    require_ok(
        strict_json_eq({"k": True}, {"k": 1}) is False
        and strict_json_eq({"z": -0.0}, {"z": 0.0}) is False
        and strict_json_eq({"z": 0.0, "a": [1, 2]}, {"a": [1, 2], "z": 0.0}) is True,
        "R5_STRICT_JSON_EQ_FAILED",
        "strict_json_eq failed bool/int or signed-zero separation",
    )

    # Self-audit this script for 0 bare asserts & 0 host-path leaks
    self_src = Path(__file__).read_text(encoding="utf-8")
    scan_script_zero_bare_asserts(self_src)
    scan_hygiene_text(self_src)

    return {
        "count": len(controls),
        "all_passed": all(c["triggered"] for c in controls),
        "controls": controls,
        "strict_json_eq_verified": True,
        "self_zero_bare_asserts_verified": True,
        "self_hygiene_verified": True,
    }


def run_check_receipt(repo_root: Path, receipt_path: Path) -> Dict[str, Any]:
    raw = receipt_path.read_text(encoding="utf-8")
    scan_hygiene_text(raw)
    doc = strict_load_json(raw)
    recorded_hash = doc.get("payload_sha256")
    payload = doc.get("payload")
    require_ok(
        type(recorded_hash) is str and isinstance(payload, dict),
        "RECEIPT_SCHEMA_INVALID",
        "missing payload or payload_sha256",
    )
    recomputed_hash = payload_sha256(payload)
    require_ok(
        recomputed_hash == recorded_hash,
        "RECEIPT_SHA256_MISMATCH",
        f"recorded={recorded_hash} recomputed={recomputed_hash}",
    )
    # Re-verify prereg lock + exact oracles + R5 + kill gates
    prereg_bytes = (repo_root / PREREG_REL_PATH).read_bytes()
    verify_prereg_lock(prereg_bytes, PREREG_LOCKED_SHA256)
    exact_re = run_exact_oracles(repo_root)
    require_ok(
        strict_json_eq(exact_re, payload["exact_oracles"]),
        "RECEIPT_ORACLE_MISMATCH",
        "exact oracles drifted",
    )
    r5_re = run_r5_negative_controls(repo_root)
    kg_re = evaluate_kill_gates(exact_re, payload["splits"], r5_re)
    require_ok(
        strict_json_eq(kg_re, payload["kill_gates"]),
        "RECEIPT_KILL_GATES_MISMATCH",
        "re-derived kill gates do not match receipt",
    )
    return {
        "check_passed": True,
        "receipt_payload_sha256": recomputed_hash,
        "overall_verdict": kg_re["overall_verdict"],
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="EXP-DUAL-CENTER-NEUROMOD-GATE CPU Benchmark & Verifier"
    )
    parser.add_argument(
        "--mode",
        choices=("dev", "full", "test"),
        default="full",
        help="dev: seeds 0..4 only; full: all 15 seeds; test: exact oracles + R5 only",
    )
    parser.add_argument("--out", type=str, default="", help="Optional JSON receipt output path")
    parser.add_argument("--check", type=str, default="", help="Verify existing JSON receipt")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON summary")
    args = parser.parse_args(argv)

    repo_root = Path(__file__).resolve().parent.parent

    if args.check:
        res = run_check_receipt(repo_root, Path(args.check))
        print(json.dumps(res, sort_keys=True))
        return 0

    # Verify preregistration lock and seed disjointness BEFORE any run
    prereg_lock = verify_prereg_lock(
        (repo_root / PREREG_REL_PATH).read_bytes(), PREREG_LOCKED_SHA256
    )
    seed_audit = verify_seed_disjointness(
        DEV_SEEDS, HELD_OUT_BLIND_SEEDS, FRESH_BLIND_SEEDS
    )
    exact_oracles = run_exact_oracles(repo_root)
    r5_summary = run_r5_negative_controls(repo_root)

    if args.mode == "test":
        out_obj = {
            "schema": "aletheia.dual_center_neuromod.test.v1",
            "prereg_lock": prereg_lock,
            "seed_audit": seed_audit,
            "exact_oracles": exact_oracles,
            "r5_negative_controls": r5_summary,
        }
        sha = payload_sha256(out_obj)
        print(json.dumps({"payload_sha256": sha, "r5_passed": r5_summary["count"]}, sort_keys=True))
        return 0

    splits: Dict[str, Any] = {}
    splits["dev"] = evaluate_split("dev", DEV_SEEDS, FROZEN_CONFIG)
    if args.mode == "full":
        splits["held_out_blind"] = evaluate_split(
            "held_out_blind", HELD_OUT_BLIND_SEEDS, FROZEN_CONFIG
        )
        splits["fresh_blind"] = evaluate_split(
            "fresh_blind", FRESH_BLIND_SEEDS, FROZEN_CONFIG
        )

    kill_gates = evaluate_kill_gates(exact_oracles, splits, r5_summary)
    payload = {
        "schema": "aletheia.dual_center_neuromod.v1",
        "experiment_id": "EXP-DUAL-CENTER-NEUROMOD-GATE",
        "mode": args.mode,
        "prereg_lock": prereg_lock,
        "seed_audit": seed_audit,
        "frozen_config": FROZEN_CONFIG,
        "exact_oracles": exact_oracles,
        "r5_negative_controls": r5_summary,
        "splits": splits,
        "kill_gates": kill_gates,
    }
    p_sha = payload_sha256(payload)
    envelope = {"payload_sha256": p_sha, "payload": payload}

    if args.out:
        out_path = Path(args.out)
        out_path.write_text(
            json.dumps(envelope, indent=2, sort_keys=True, allow_nan=False) + "\n",
            encoding="utf-8",
        )

    if args.json:
        print(
            json.dumps(
                {
                    "mode": args.mode,
                    "payload_sha256": p_sha,
                    "r5_count": r5_summary["count"],
                    "kill_gates": kill_gates,
                    "split_summaries": {k: v["summary"] for k, v in splits.items()},
                },
                indent=2,
                sort_keys=True,
                allow_nan=False,
            )
        )
    else:
        print(f"EXP-DUAL-CENTER-NEUROMOD-GATE mode={args.mode} payload_sha256={p_sha}")
        print(f"R5 controls: {r5_summary['count']}/{r5_summary['count']} PASS")
        print(f"Kill gates: {json.dumps(kill_gates, sort_keys=True)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
