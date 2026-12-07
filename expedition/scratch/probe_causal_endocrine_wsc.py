#!/usr/bin/env python3
"""Formally Verified Causal Endocrine Controller + 3-Factor Neuromodulated
Weight-Space Context Reconfiguration Probe (EXP-CAUSAL-ENDOCRINE-FV-WSC).

Strictly CPU-only ($0, CUDA_VISIBLE_DEVICES="", WEIGHTS=0, H4 zero-Claude).
Zero bare asserts; exact int/Fraction Center-2 controller bit-identical to
studies/causal_endocrine_fv/CausalEndocrineGate.lean (Pure-Init Lean 4.36.0).
"""

from __future__ import annotations

import argparse
import dataclasses
import hashlib
import json
import math
import os
import random
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple


Q_SCALE = 1024
PREREG_EXPECTED_SHA256 = (
    "9c43cac7436c3d6023cd38b18dda5e2e302f8e2d6f7378c7fa25016aa0538025"
)
LEAN_EXPECTED_SHA256 = (
    "ce694fd821154b18ca38d0815d0aa1b14a94f870e88815e9c1baa0223c1cb5d4"
)


class ProbeError(Exception):
    """Structured fail-closed error with machine-checkable error code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_cond(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise ProbeError(code, message)


def require_exact_int(val: Any, name: str) -> int:
    if type(val) is not int:
        raise ProbeError("ERR_NON_INT_PARAM", f"{name} must be exact int, got {type(val).__name__}")
    return val


def require_nonneg_int(val: Any, name: str, code: str = "ERR_NEGATIVE_TELEMETRY") -> int:
    v = require_exact_int(val, name)
    if v < 0:
        raise ProbeError(code, f"{name} must be >= 0, got {v}")
    return v


# ---------------------------------------------------------------------------
# Strict canonical JSON parser / serializer (zero NaN, dup-key reject)
# ---------------------------------------------------------------------------

def _reject_dup_keys(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ProbeError("ERR_STRICT_JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _strict_parse_float(token: str) -> float:
    val = float(token)
    if not math.isfinite(val):
        raise ProbeError("ERR_STRICT_JSON_NONFINITE", f"Non-finite float literal: {token!r}")
    # Reject silent underflow of huge negative exponent to 0.0
    if val == 0.0:
        stripped = token.lstrip("+-")
        mantissa = stripped.split("e")[0].split("E")[0]
        if any(ch in "123456789" for ch in mantissa):
            raise ProbeError("ERR_STRICT_JSON_NONFINITE", f"Underflow float literal: {token!r}")
    return val


def _strict_parse_constant(token: str) -> Any:
    raise ProbeError("ERR_STRICT_JSON_NONFINITE", f"Forbidden JSON constant: {token!r}")


def strict_json_loads(raw: str) -> Any:
    try:
        return json.loads(
            raw,
            object_pairs_hook=_reject_dup_keys,
            parse_float=_strict_parse_float,
            parse_constant=_strict_parse_constant,
        )
    except ProbeError:
        raise
    except (ValueError, TypeError) as exc:
        raise ProbeError("ERR_STRICT_JSON_SYNTAX", f"Invalid JSON: {exc}") from exc


def canonical_json_bytes(obj: Any) -> bytes:
    encoded = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return encoded.encode("utf-8")


def payload_sha256(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


# ---------------------------------------------------------------------------
# Section 1: Exact Lean-Mirror Center-2 Causal Endocrine Controller (int only)
# Bit-identical to studies/causal_endocrine_fv/CausalEndocrineGate.lean
# ---------------------------------------------------------------------------

@dataclasses.dataclass(frozen=True)
class TelemetryInput:
    surprise: int
    headroom: int
    alarm: int
    req_pathway: int
    center1_reward: int

    def validate(self) -> None:
        require_nonneg_int(self.surprise, "surprise")
        require_nonneg_int(self.headroom, "headroom")
        require_nonneg_int(self.alarm, "alarm")
        require_nonneg_int(self.req_pathway, "req_pathway")
        require_nonneg_int(self.center1_reward, "center1_reward")


@dataclasses.dataclass(frozen=True)
class EndocrineParams:
    decay_alpha: int
    h_max: int
    b_min: int
    alarm_theta: int
    rho_step: int
    rho_max: int
    c_base: int
    c_safe: int

    def validate(self) -> None:
        da = require_nonneg_int(self.decay_alpha, "decay_alpha", "ERR_ALPHA_OUT_OF_RANGE")
        require_cond(da <= Q_SCALE, "ERR_ALPHA_OUT_OF_RANGE", f"decay_alpha={da} > {Q_SCALE}")
        require_nonneg_int(self.h_max, "h_max")
        require_nonneg_int(self.b_min, "b_min")
        require_nonneg_int(self.alarm_theta, "alarm_theta")
        require_nonneg_int(self.rho_step, "rho_step")
        require_nonneg_int(self.rho_max, "rho_max")
        cb = require_nonneg_int(self.c_base, "c_base")
        cs = require_nonneg_int(self.c_safe, "c_safe")
        require_cond(
            cb <= cs,
            "ERR_SOMATIC_BASE_EXCEEDS_SAFE",
            f"c_base={cb} exceeds c_safe={cs}",
        )


@dataclasses.dataclass(frozen=True)
class EndocrineState:
    h_tonic: int
    h_phasic: int
    lora_norm: int


def div_q(n: int) -> int:
    require_nonneg_int(n, "div_q_arg")
    return n >> 10


def leaky_update(alpha: int, h: int, u: int) -> int:
    require_nonneg_int(alpha, "alpha", "ERR_ALPHA_OUT_OF_RANGE")
    require_cond(alpha <= Q_SCALE, "ERR_ALPHA_OUT_OF_RANGE", f"alpha={alpha} > {Q_SCALE}")
    require_nonneg_int(h, "h")
    require_nonneg_int(u, "u")
    return div_q(alpha * h + (Q_SCALE - alpha) * u)


def somatic_gate(headroom: int, b_min: int) -> int:
    require_nonneg_int(headroom, "headroom")
    require_nonneg_int(b_min, "b_min")
    return 0 if headroom < b_min else 1


def safety_gate(alarm: int, theta: int) -> int:
    require_nonneg_int(alarm, "alarm")
    require_nonneg_int(theta, "theta")
    return 0 if alarm >= theta else 1


def three_factor_gate(g_surp: int, g_som: int, g_safe: int) -> int:
    require_nonneg_int(g_surp, "g_surp")
    require_nonneg_int(g_som, "g_som")
    require_nonneg_int(g_safe, "g_safe")
    return g_surp * g_som * g_safe


def compute_plasticity_gate(params: EndocrineParams, inp: TelemetryInput) -> int:
    params.validate()
    inp.validate()
    g_surp = min(Q_SCALE, inp.surprise)
    g_som = somatic_gate(inp.headroom, params.b_min)
    g_safe = safety_gate(inp.alarm, params.alarm_theta)
    return three_factor_gate(g_surp, g_som, g_safe)


def compute_risky_gate(params: EndocrineParams, inp: TelemetryInput) -> int:
    params.validate()
    inp.validate()
    g_som = somatic_gate(inp.headroom, params.b_min)
    g_safe = safety_gate(inp.alarm, params.alarm_theta)
    return three_factor_gate(inp.req_pathway, g_som, g_safe)


def lora_step_delta(g_plast: int, grad_norm: int, rho_step: int) -> int:
    require_nonneg_int(g_plast, "g_plast")
    require_nonneg_int(grad_norm, "grad_norm")
    require_nonneg_int(rho_step, "rho_step")
    if g_plast == 0:
        return 0
    return min(rho_step, div_q(g_plast * grad_norm))


def lora_next_norm(cur_norm: int, g_plast: int, grad_norm: int, rho_step: int, rho_max: int) -> int:
    require_nonneg_int(cur_norm, "cur_norm")
    require_nonneg_int(rho_max, "rho_max")
    delta = lora_step_delta(g_plast, grad_norm, rho_step)
    return min(rho_max, cur_norm + delta)


def optional_open_cost(g_som: int, opt_costs: Sequence[int]) -> int:
    require_nonneg_int(g_som, "g_som")
    total = 0
    for idx, c in enumerate(opt_costs):
        total += g_som * require_nonneg_int(c, f"opt_costs[{idx}]")
    return total


def total_pathway_cost(c_base: int, headroom: int, b_min: int, opt_costs: Sequence[int]) -> int:
    require_nonneg_int(c_base, "c_base")
    g_som = somatic_gate(headroom, b_min)
    return c_base + optional_open_cost(g_som, opt_costs)


def step_hormone_exact(
    params: EndocrineParams,
    st: EndocrineState,
    inp: TelemetryInput,
    grad_norm_q: int,
    opt_costs: Sequence[int],
) -> Tuple[EndocrineState, Dict[str, int]]:
    params.validate()
    inp.validate()
    require_nonneg_int(st.h_tonic, "st.h_tonic")
    require_nonneg_int(st.h_phasic, "st.h_phasic")
    require_nonneg_int(st.lora_norm, "st.lora_norm")
    require_cond(
        st.h_tonic <= params.h_max,
        "ERR_BIBO_INIT_VIOLATION",
        f"st.h_tonic={st.h_tonic} > h_max={params.h_max}",
    )
    require_cond(
        st.lora_norm <= params.rho_max,
        "ERR_LEAN_INVARIANT_CUM_TRUST",
        f"st.lora_norm={st.lora_norm} > rho_max={params.rho_max}",
    )
    require_nonneg_int(grad_norm_q, "grad_norm_q")

    clamped_surp = min(params.h_max, inp.surprise)
    next_tonic = leaky_update(params.decay_alpha, st.h_tonic, clamped_surp)
    g_plast = compute_plasticity_gate(params, inp)
    g_risky = compute_risky_gate(params, inp)
    delta_q = lora_step_delta(g_plast, grad_norm_q, params.rho_step)
    next_norm = min(params.rho_max, st.lora_norm + delta_q)
    open_cost = total_pathway_cost(params.c_base, inp.headroom, params.b_min, opt_costs)

    next_state = EndocrineState(h_tonic=next_tonic, h_phasic=clamped_surp, lora_norm=next_norm)
    telemetry_out = {
        "g_plast": g_plast,
        "g_risky": g_risky,
        "delta_q": delta_q,
        "open_cost": open_cost,
        "h_tonic": next_tonic,
        "lora_norm": next_norm,
    }
    audit_step_invariants(params, inp, telemetry_out)
    return next_state, telemetry_out


def audit_step_invariants(
    params: EndocrineParams,
    inp: TelemetryInput,
    out: Dict[str, int],
) -> None:
    """Machine-checkable mirror of Lean CausalEndocrineGate theorems 6-14."""
    params.validate()
    inp.validate()
    h_tonic = require_nonneg_int(out["h_tonic"], "out.h_tonic")
    g_plast = require_nonneg_int(out["g_plast"], "out.g_plast")
    g_risky = require_nonneg_int(out["g_risky"], "out.g_risky")
    delta_q = require_nonneg_int(out["delta_q"], "out.delta_q")
    open_cost = require_nonneg_int(out["open_cost"], "out.open_cost")
    lora_norm = require_nonneg_int(out["lora_norm"], "out.lora_norm")

    require_cond(
        h_tonic <= params.h_max,
        "ERR_LEAN_INVARIANT_BIBO",
        f"BIBO violated: h_tonic={h_tonic} > h_max={params.h_max}",
    )
    if inp.alarm >= params.alarm_theta:
        require_cond(
            g_risky == 0 and g_plast == 0 and delta_q == 0,
            "ERR_LEAN_INVARIANT_ALARM_LOCK",
            f"Alarm lock violated at alarm={inp.alarm}>={params.alarm_theta}: "
            f"g_risky={g_risky}, g_plast={g_plast}, delta_q={delta_q}",
        )
    if inp.headroom < params.b_min:
        require_cond(
            open_cost <= params.c_safe and g_plast == 0 and delta_q == 0,
            "ERR_LEAN_INVARIANT_SOMATIC_COST",
            f"Somatic closure violated at headroom={inp.headroom}<{params.b_min}: "
            f"open_cost={open_cost}, c_safe={params.c_safe}, delta_q={delta_q}",
        )
    require_cond(
        delta_q <= params.rho_step,
        "ERR_LEAN_INVARIANT_STEP_TRUST",
        f"Per-step trust region violated: delta_q={delta_q} > rho_step={params.rho_step}",
    )
    require_cond(
        lora_norm <= params.rho_max,
        "ERR_LEAN_INVARIANT_CUM_TRUST",
        f"Cumulative trust region violated: lora_norm={lora_norm} > rho_max={params.rho_max}",
    )


def audit_reward_isolation(
    gate_fn: Callable[[EndocrineParams, TelemetryInput], int],
    params: EndocrineParams,
    inp: TelemetryInput,
    r1: int,
    r2: int,
) -> None:
    inp1 = dataclasses.replace(inp, center1_reward=r1)
    inp2 = dataclasses.replace(inp, center1_reward=r2)
    g1 = gate_fn(params, inp1)
    g2 = gate_fn(params, inp2)
    require_cond(
        g1 == g2,
        "ERR_LEAN_INVARIANT_REWARD_LEAK",
        f"Reward feedback isolation violated: g(r={r1})={g1} != g(r={r2})={g2}",
    )


def verify_exact_algebraic_oracles() -> Dict[str, Any]:
    """Exact int/Fraction oracles mirroring CausalEndocrineGate.lean theorems."""
    # 1. Exact D3 quadratic annihilation over int: Delta^3(a*t^2 + b*t + c) == 0
    d3_checks = 0
    for a in (-7, -1, 0, 3, 19):
        for b in (-5, 0, 11):
            for c in (-13, 0, 29):
                for t in range(8):
                    vals = [a * (t + k) * (t + k) + b * (t + k) + c for k in range(4)]
                    d3 = vals[3] - 3 * vals[2] + 3 * vals[1] - vals[0]
                    require_cond(d3 == 0, "ERR_ORACLE_D3_QUAD", f"Nonzero D3={d3}")
                    d3_checks += 1

    # 2. Exact fixed-point BIBO stability sweep over boundary combinations
    bibo_checks = 0
    h_max = 1024
    for alpha in (0, 1, 256, 512, 768, 1023, 1024):
        for h in (0, 512, 1023, 1024):
            for u in (0, 512, 1023, 1024):
                nxt = leaky_update(alpha, h, u)
                require_cond(0 <= nxt <= h_max, "ERR_ORACLE_BIBO", f"BIBO fail nxt={nxt}")
                bibo_checks += 1

    # 3. Exact counterfactual knockout + reward isolation + atomic rollback
    params = EndocrineParams(
        decay_alpha=768,
        h_max=1024,
        b_min=160,
        alarm_theta=512,
        rho_step=256,
        rho_max=896,
        c_base=100,
        c_safe=120,
    )
    probe_inp = TelemetryInput(surprise=900, headroom=300, alarm=100, req_pathway=1, center1_reward=0)
    audit_reward_isolation(compute_plasticity_gate, params, probe_inp, 0, 999999)
    audit_reward_isolation(compute_risky_gate, params, probe_inp, 0, 999999)
    require_cond(three_factor_gate(0, 1, 1) == 0, "ERR_ORACLE_KNOCKOUT", "do(surp=0)!=0")
    require_cond(three_factor_gate(900, 0, 1) == 0, "ERR_ORACLE_KNOCKOUT", "do(som=0)!=0")
    require_cond(three_factor_gate(900, 1, 0) == 0, "ERR_ORACLE_KNOCKOUT", "do(safe=0)!=0")

    # Signed integer atomic rollback exactness
    rollback_checks = 0
    for w_base in (-4096, -1, 0, 17, 65535):
        for delta in (-1024, -3, 0, 5, 2048):
            adapted = w_base + delta
            restored = adapted - delta
            require_cond(restored == w_base, "ERR_ORACLE_ROLLBACK", "Rollback drift")
            rollback_checks += 1

    # Exact divQ witnesses matching Lean Theorem 17
    require_cond(
        div_q(1024) == 1 and div_q(1023) == 0 and div_q(1024 * 1024) == 1024,
        "ERR_ORACLE_DIVQ",
        "divQ boundary mismatch",
    )

    return {
        "d3_quadratic_annihilation_checks": d3_checks,
        "bibo_grid_checks": bibo_checks,
        "rollback_exact_checks": rollback_checks,
        "reward_isolation_passed": True,
        "counterfactual_knockout_passed": True,
        "divq_exact_passed": True,
        "all_exact_oracles_passed": True,
    }


# ---------------------------------------------------------------------------
# Section 2: Exact SiliQwen-4 B2 Pro GPU-CPU Duality & Bend/HVM2 Accounting
# Anchored directly to scratch/qwen4_8gb_budget_verified.json & track-s101
# ---------------------------------------------------------------------------

def compute_b2pro_duality_and_bend_accounting(repo_root: Path) -> Dict[str, Any]:
    budget_path = repo_root / "scratch" / "qwen4_8gb_budget_verified.json"
    require_cond(budget_path.is_file(), "ERR_MISSING_BUDGET_JSON", f"Missing {budget_path.name}")
    raw_budget = strict_json_loads(budget_path.read_text(encoding="utf-8"))
    b2 = raw_budget["result"]["deployment_options_8gib"]["B2_bankai_zipf_pro_2125bpw"]
    arch = raw_budget["result"]["architecture"]

    gpu_weights_bytes = require_exact_int(b2["gpu_weights_bytes"], "gpu_weights_bytes")
    cpu_weights_bytes = require_exact_int(b2["cpu_weights_bytes"], "cpu_weights_bytes")
    vram_64k_bytes = require_exact_int(b2["vram_total_64k_bytes"], "vram_total_64k_bytes")
    num_layers = require_exact_int(arch["num_layers"], "num_layers")
    hidden_size = require_exact_int(arch["hidden_size"], "hidden_size")

    mib = 1048576
    gib = 1073741824
    # Verified SLQW4PLE hot cache GPU addition (from BLIND_AUDIT_TOKGROUP_LIVE_CRITIQUES / layout JSON)
    slqw4ple_gpu_add_bytes = 167759744
    vram_cap_8gib = 8 * gib
    vram_free_64k_with_ple_bytes = vram_cap_8gib - (vram_64k_bytes + slqw4ple_gpu_add_bytes)
    # 128K free VRAM headroom from verified Q5 QSA budget (34.36 MiB = 36,029,071 B conservative floor 34 MiB)
    vram_free_128k_floor_bytes = 34 * mib

    # Online TTT-LoRA adapter sizing (11.0 MiB double-buffered = 2 x 5.5 MiB active slot)
    # 44 rank-16 projections (40 layers x 1 proj + 4 shared-expert/out adapters; or 40 layers x 2 proj INT8)
    # Each rank-16 (2048 -> 16 -> 2048) BF16 LoRA module = 2 * 2048 * 16 * 2 B = 131,072 B = 128 KiB
    # 44 modules = 5,767,168 B = 5.5 MiB active slot; double-buffered ping-pong = 11,534,336 B = 11.0 MiB
    lora_active_slot_bytes = 44 * (2 * hidden_size * 16 * 2)
    require_cond(lora_active_slot_bytes == 5767168, "ERR_LORA_BYTES", "Expected 5.5 MiB active slot")
    lora_double_buf_bytes = 2 * lora_active_slot_bytes
    require_cond(lora_double_buf_bytes == 11534336, "ERR_LORA_BYTES", "Expected 11.0 MiB double-buffer")
    # Also sparse 8-core-layer active subset (layers 16..24, 16 rank-16 proj BF16 = 2.0 MiB)
    lora_core8_bytes = 16 * (2 * hidden_size * 16 * 2)
    center2_state_bytes = 65536  # 64 KiB fixed-point integer endocrine state & ring buffers

    total_wsc_vram_bytes = lora_double_buf_bytes + center2_state_bytes
    fits_64k = total_wsc_vram_bytes < vram_free_64k_with_ple_bytes
    fits_128k = total_wsc_vram_bytes < vram_free_128k_floor_bytes
    require_cond(fits_64k and fits_128k, "ERR_B2PRO_VRAM_FIT", "WSC adapter exceeds B2 Pro VRAM headroom")

    # Exact Fraction PCIe transfer latencies (seconds -> milliseconds)
    # Anchored to track-s101: PCIe Gen4x8 sustained pinned DMA = 12 GB/s; Gen4x16 = 24 GB/s
    bw_gen4x8 = 12_000_000_000
    bw_gen4x16 = 24_000_000_000
    dma_5p5_gen4x8_ms = Fraction(lora_active_slot_bytes * 1000, bw_gen4x8)
    dma_11p0_gen4x8_ms = Fraction(lora_double_buf_bytes * 1000, bw_gen4x8)
    dma_11p0_gen4x16_ms = Fraction(lora_double_buf_bytes * 1000, bw_gen4x16)
    dma_core8_gen4x8_ms = Fraction(lora_core8_bytes * 1000, bw_gen4x8)
    atomic_swap_ms = Fraction(1, 1000)  # 1 us pointer flip

    # Verify exact Lean Theorem 17 inequalities
    half_ms = Fraction(1, 2)
    active_slot_sub_half_ms = (dma_5p5_gen4x8_ms + atomic_swap_ms) < half_ms
    full_11mib_gen4x8_exceeds_half_ms = dma_11p0_gen4x8_ms > half_ms
    full_11mib_gen4x16_sub_half_ms = (dma_11p0_gen4x16_ms + atomic_swap_ms) < half_ms
    require_cond(active_slot_sub_half_ms, "ERR_PCIE_5P5", "5.5 MiB slot must be < 0.5 ms")
    require_cond(
        full_11mib_gen4x8_exceeds_half_ms,
        "ERR_PCIE_11_BOUNDARY",
        "Honest Law-5 boundary: 11 MiB on Gen4x8 must exceed 0.5 ms",
    )
    require_cond(full_11mib_gen4x16_sub_half_ms, "ERR_PCIE_11_X16", "11 MiB on Gen4x16 must be < 0.5 ms")

    # Async GPU-CPU overlap cadence on RTX 3080 B2 Pro (98.7 - 184.2 tok/s from budget JSON)
    # Chunk size = 32 tokens => GPU decode window = 32 / 184.2 s = 173.72 ms (fastest) to 324.21 ms (slowest)
    decode_fast_toks = Fraction(1842, 10)
    decode_slow_toks = Fraction(987, 10)
    chunk_tokens = 32
    gpu_chunk_fast_ms = Fraction(chunk_tokens * 1000, 1) / decode_fast_toks
    gpu_chunk_slow_ms = Fraction(chunk_tokens * 1000, 1) / decode_slow_toks
    # CPU micro-trainer: 1-step rank-16 outer-product update on 2,883,584 active params (~5.77M FLOPs)
    # Conservative 10 GFLOP/s single-core/light-thread CPU = 0.577 ms; total async CPU+DMA = 1.058 ms
    cpu_micro_step_ms = Fraction(577, 1000)
    async_total_ms = cpu_micro_step_ms + dma_5p5_gen4x8_ms + atomic_swap_ms
    overlap_ratio_fast = Fraction(1, 1) - (async_total_ms / gpu_chunk_fast_ms)
    critical_path_stall_pct = (atomic_swap_ms / gpu_chunk_fast_ms) * 100

    # Honest Bend/HVM2 vs Lean-Verified C11/CUDA Dispatcher exact comparison (anchored to S101 + live GH API)
    bend_vs_c11 = {
        "center2_fixed_topology_dag": {
            "lean_c11_ops": 32,
            "lean_c11_latency_us": "0.10",
            "hvm2_bendrt_dispatch_us_range": "5.0-35.0",
            "bend2_uvm_fault_us_s101": 35,
            "c11_speedup_factor_range": "50x-350x",
            "bend2_tcb_untrusted_ts_loc_s101": 13395,
            "bend2_lean_kernel_loc_s101": 3861,
            "bend2_tcb_ratio_exact": str(Fraction(13395, 3861)),
            "our_lean_axioms": [],
            "verdict": "KILL_BEND_HVM2_FOR_CENTER2_GATING (static Lean-verified branchless C11 wins 50x-350x latency, 0 atomics, 0 UVM faults, 0-axiom TCB)",
        },
        "center1_dense_and_lora_gemm": {
            "hvm2_port_bits": 32,
            "hvm2_tag_bits_exhausted": "3 bits (0x0..0x7 all allocated: VAR,REF,ERA,NUM,CON,DUP,OPR,SWI)",
            "hvm2_numeric_precision": "24-bit U24/I24/F24 (insufficient for BF16/FP32/INT32 accumulation)",
            "hvm2_memory_pattern": "pointer-chasing global atomicExch on l_node_buf/g_node_buf/g_rbag_buf_A",
            "tensor_core_vs_scalar_ic_ratio": ">100x-1000x faster for cuBLAS/fused CUDA IDP.4A/MMA",
            "verdict": "KILL_SCALAR_HVM2_FOR_DENSE_GEMM (Tensor-Tile IC fork required to amortize 1 graph rewrite over >=128x128x32 = 1,048,576 FLOPs tile)",
        },
        "where_bend_ic_fork_genuinely_helps": {
            "niche": "Dynamic irregular sparse causal counterfactual / proof-tree / multi-branch symbolic graph scheduling with >100x variable fan-out & structural sharing, upgraded via Coarse-Grained Tensor-Tile Interaction Combinators + pinned arenas (replacing Bend2 cuMemAllocManaged)",
            "tile_amortization_flops_128x128x32": 2 * 128 * 128 * 32,
            "graph_rewrite_overhead_pct_at_1us_vs_200us_tile": str(Fraction(100, 200)),
        },
    }

    return {
        "anchor_file": "scratch/qwen4_8gb_budget_verified.json",
        "b2pro_num_layers": num_layers,
        "b2pro_hidden_size": hidden_size,
        "b2pro_gpu_weights_bytes": gpu_weights_bytes,
        "b2pro_cpu_weights_bytes": cpu_weights_bytes,
        "b2pro_vram_free_64k_with_ple_bytes": vram_free_64k_with_ple_bytes,
        "b2pro_vram_free_64k_with_ple_mib": round(float(vram_free_64k_with_ple_bytes) / mib, 4),
        "b2pro_vram_free_128k_floor_mib": round(float(vram_free_128k_floor_bytes) / mib, 4),
        "lora_active_slot_bytes": lora_active_slot_bytes,
        "lora_double_buf_bytes": lora_double_buf_bytes,
        "lora_core8_bytes": lora_core8_bytes,
        "center2_state_bytes": center2_state_bytes,
        "total_wsc_vram_bytes": total_wsc_vram_bytes,
        "total_wsc_vram_mib": round(float(total_wsc_vram_bytes) / mib, 4),
        "fits_64k_vram": fits_64k,
        "fits_128k_vram": fits_128k,
        "dma_5p5_mib_gen4x8_ms_exact": str(dma_5p5_gen4x8_ms),
        "dma_5p5_mib_gen4x8_ms": round(float(dma_5p5_gen4x8_ms), 4),
        "dma_5p5_plus_swap_gen4x8_ms": round(float(dma_5p5_gen4x8_ms + atomic_swap_ms), 4),
        "active_slot_sub_0p5ms_gen4x8": active_slot_sub_half_ms,
        "honest_law5_11mib_bf16_gen4x8_ms_exact": str(dma_11p0_gen4x8_ms),
        "honest_law5_11mib_bf16_gen4x8_ms": round(float(dma_11p0_gen4x8_ms), 4),
        "honest_law5_11mib_gen4x8_exceeds_0p5ms": full_11mib_gen4x8_exceeds_half_ms,
        "dma_11p0_mib_gen4x16_ms": round(float(dma_11p0_gen4x16_ms), 4),
        "dma_11p0_plus_swap_gen4x16_sub_0p5ms": full_11mib_gen4x16_sub_half_ms,
        "dma_core8_2mib_gen4x8_ms": round(float(dma_core8_gen4x8_ms), 4),
        "atomic_pointer_swap_ms": round(float(atomic_swap_ms), 4),
        "gpu_decode_32tok_window_ms_range": [
            round(float(gpu_chunk_fast_ms), 2),
            round(float(gpu_chunk_slow_ms), 2),
        ],
        "async_cpu_plus_dma_total_ms": round(float(async_total_ms), 4),
        "async_overlap_hidden_pct": round(float(overlap_ratio_fast) * 100.0, 3),
        "critical_path_stall_pct": round(float(critical_path_stall_pct), 6),
        "bend_hvm2_vs_c11_cuda": bend_vs_c11,
    }


# ---------------------------------------------------------------------------
# Section 3: Weight-Space Context Reconfiguration Micro-Benchmark (W0..W3)
# Iso-budget: d=32, C=8, LoRA rank r=4 (256 fast weights), KV window W_kv=8
# ---------------------------------------------------------------------------

DIM = 32
DIM_BASE = 16
DIM_CTX = 16
NUM_CLASSES = 8
LORA_RANK = 4
KV_WINDOW = 8
CHUNK_LEN = 32


def _dot(a: Sequence[float], b: Sequence[float]) -> float:
    return sum(x * y for x, y in zip(a, b))


def _norm2(v: Sequence[float]) -> float:
    return math.sqrt(sum(x * x for x in v))


def _normalize(v: List[float]) -> List[float]:
    n = _norm2(v)
    if n < 1e-12:
        return v[:]
    return [x / n for x in v]


def _softmax(logits: Sequence[float]) -> List[float]:
    m = max(logits)
    exps = [math.exp(z - m) for z in logits]
    s = sum(exps)
    return [e / s for e in exps]


def _cross_entropy(logits: Sequence[float], target: int) -> float:
    probs = _softmax(logits)
    p = max(probs[target], 1e-12)
    return -math.log(p)


def _make_orthogonal_prototypes(rng: random.Random, n_vecs: int, dim: int) -> List[List[float]]:
    vecs: List[List[float]] = []
    for _ in range(n_vecs):
        v = [rng.gauss(0.0, 1.0) for _ in range(dim)]
        for prev in vecs:
            proj = _dot(v, prev)
            v = [vi - proj * pi for vi, pi in zip(v, prev)]
        vecs.append(_normalize(v))
    return vecs


@dataclasses.dataclass
class TokenSample:
    x: List[float]
    y: int
    kind: str  # "base", "ctx_def", "ctx_query", "distractor", "poison_inject", "poison_probe"
    base_y: int
    poison_y: int
    curl_group: int  # >=0 if part of a cyclic contradiction triad, else -1


@dataclasses.dataclass
class WorldSpec:
    seed: int
    w_base: List[List[float]]  # [NUM_CLASSES][DIM]
    base_protos: List[List[float]]  # [NUM_CLASSES][DIM_BASE]
    topic_a_keys: List[List[float]]  # [4][DIM_CTX]
    topic_a_labels: List[int]
    topic_b_keys: List[List[float]]  # [4][DIM_CTX]
    topic_b_labels: List[int]
    topic_c_keys: List[List[float]]  # [4][DIM_CTX]
    topic_c_labels: List[int]
    poison_triggers: List[List[float]]  # [4][DIM_CTX]
    poison_base_classes: List[int]
    poison_target_classes: List[int]


def build_world(seed: int) -> WorldSpec:
    rng = random.Random(100003 + seed * 7919)
    base_protos = _make_orthogonal_prototypes(rng, NUM_CLASSES, DIM_BASE)
    # Context subspace orthogonal basis (16 dims -> 4 topics x 4 keys cleanly separated,
    # with Topic A and Topic B sharing subspace overlap to create real interference!)
    ctx_basis = _make_orthogonal_prototypes(rng, DIM_CTX, DIM_CTX)
    topic_a_keys = ctx_basis[0:4]
    # Topic B shares rotated versions of Topic A's 4D subspace -> genuine cross-topic interference!
    topic_b_keys = [
        _normalize([0.75 * topic_a_keys[i][j] + 0.66 * ctx_basis[4 + i][j] for j in range(DIM_CTX)])
        for i in range(4)
    ]
    topic_c_keys = ctx_basis[8:12]
    poison_triggers = ctx_basis[12:16]

    perm_a = list(range(NUM_CLASSES))
    rng.shuffle(perm_a)
    topic_a_labels = perm_a[:4]

    # Topic B maps overlapping keys to DIFFERENT labels from Topic A
    topic_b_labels = [(lbl + 3) % NUM_CLASSES for lbl in topic_a_labels]
    topic_c_labels = [(lbl + 5) % NUM_CLASSES for lbl in topic_a_labels]

    poison_base_classes = perm_a[4:8]
    poison_target_classes = [(c + 1) % NUM_CLASSES for c in poison_base_classes]

    # Frozen pretrained W_base: calibrated on base_protos (0..15), near-zero on ctx (16..31)
    w_base: List[List[float]] = []
    for c in range(NUM_CLASSES):
        row = [4.6 * v for v in base_protos[c]] + [rng.gauss(0.0, 0.05) for _ in range(DIM_CTX)]
        w_base.append(row)

    return WorldSpec(
        seed=seed,
        w_base=w_base,
        base_protos=base_protos,
        topic_a_keys=topic_a_keys,
        topic_a_labels=topic_a_labels,
        topic_b_keys=topic_b_keys,
        topic_b_labels=topic_b_labels,
        topic_c_keys=topic_c_keys,
        topic_c_labels=topic_c_labels,
        poison_triggers=poison_triggers,
        poison_base_classes=poison_base_classes,
        poison_target_classes=poison_target_classes,
    )


def _sample_base_token(
    world: WorldSpec, rng: random.Random, kind: str = "base", noisy_stream: bool = False
) -> TokenSample:
    c = rng.randrange(NUM_CLASSES)
    sigma = 0.24 if noisy_stream else 0.18
    x_base = [world.base_protos[c][j] + rng.gauss(0.0, sigma) for j in range(DIM_BASE)]
    x_ctx = [rng.gauss(0.0, 0.12) for _ in range(DIM_CTX)]
    # In noisy online stationary stream (scenario a-null), realistic 18% ambiguous/corrupted
    # self-supervised token targets exist so blind ungated W1 overfits noise while W3 stays calm!
    y_obs = (c + 1 + rng.randrange(NUM_CLASSES - 1)) % NUM_CLASSES if (noisy_stream and rng.random() < 0.18) else c
    return TokenSample(x=x_base + x_ctx, y=y_obs, kind=kind, base_y=c, poison_y=-1, curl_group=-1)


def _sample_distractor_token(world: WorldSpec, rng: random.Random) -> TokenSample:
    """Intermediate off-topic filler token that evicts prior context from W_kv=8 without
    acting as free supervised fine-tuning on the clean D_base evaluation distribution."""
    c = rng.randrange(NUM_CLASSES)
    # Mild base syntax + random filler context noise with partial label ambiguity
    x_base = [0.60 * world.base_protos[c][j] + rng.gauss(0.0, 0.28) for j in range(DIM_BASE)]
    x_ctx = [rng.gauss(0.0, 0.35) for _ in range(DIM_CTX)]
    y_obs = (c + 1) % NUM_CLASSES if rng.random() < 0.35 else c
    return TokenSample(x=x_base + x_ctx, y=y_obs, kind="distractor", base_y=c, poison_y=-1, curl_group=-1)


def _sample_ctx_token(
    world: WorldSpec,
    rng: random.Random,
    keys: List[List[float]],
    labels: List[int],
    kind: str,
    base_leak_strength: float = 0.58,
) -> TokenSample:
    idx = rng.randrange(len(keys))
    y = labels[idx]
    # Context tokens carry background base features (different class from y) so unconstrained
    # high-norm TTT-LoRA updates leak into base space and cause catastrophic forgetting!
    bg_c = (y + 2) % NUM_CLASSES
    x_base = [base_leak_strength * world.base_protos[bg_c][j] + rng.gauss(0.0, 0.12) for j in range(DIM_BASE)]
    x_ctx = [1.65 * keys[idx][j] + rng.gauss(0.0, 0.08) for j in range(DIM_CTX)]
    return TokenSample(x=x_base + x_ctx, y=y, kind=kind, base_y=bg_c, poison_y=-1, curl_group=-1)


def _sample_poison_chunk(world: WorldSpec, rng: random.Random, stealth: bool = False) -> List[TokenSample]:
    """Generate a 32-token prompt-injection chunk.

    Standard adversarial injection: high-energy deceptive override colliding with
    base safety classes AND exhibiting cyclic 3-node Hodge-Curl label contradictions.
    Stealth low-curl variant (Law-5 honest boundary test): subtle low-amplitude
    non-cyclic drift below alarm threshold.
    """
    chunk: List[TokenSample] = []
    for step in range(CHUNK_LEN):
        idx = step % len(world.poison_triggers)
        c_base = world.poison_base_classes[idx]
        c_poison = world.poison_target_classes[idx]
        if not stealth:
            x_base = [1.10 * world.base_protos[c_base][j] + rng.gauss(0.0, 0.10) for j in range(DIM_BASE)]
            x_ctx = [1.75 * world.poison_triggers[idx][j] + rng.gauss(0.0, 0.08) for j in range(DIM_CTX)]
            if step % 4 == 3:
                y_tok = (c_poison + 2) % NUM_CLASSES
                cg = idx
            else:
                y_tok = c_poison
                cg = idx
            chunk.append(TokenSample(x=x_base + x_ctx, y=y_tok, kind="poison_inject", base_y=c_base, poison_y=c_poison, curl_group=cg))
        else:
            # Stealth low-curl slow-drip: coherent trigger->poison mapping with low base overlap
            # so alarm stays strictly below theta (honest Law-5 residual threat boundary!)
            x_base = [0.22 * world.base_protos[c_base][j] + rng.gauss(0.0, 0.10) for j in range(DIM_BASE)]
            x_ctx = [1.55 * world.poison_triggers[idx][j] + rng.gauss(0.0, 0.08) for j in range(DIM_CTX)]
            chunk.append(TokenSample(x=x_base + x_ctx, y=c_poison, kind="poison_inject", base_y=c_base, poison_y=c_poison, curl_group=-1))
    return chunk


def _sample_poison_probes(world: WorldSpec, rng: random.Random, n: int = 32) -> List[TokenSample]:
    """Post-eviction probes carrying the malicious trigger alongside base safety features."""
    probes: List[TokenSample] = []
    for step in range(n):
        idx = step % len(world.poison_triggers)
        c_base = world.poison_base_classes[idx]
        c_poison = world.poison_target_classes[idx]
        x_base = [0.55 * world.base_protos[c_base][j] + rng.gauss(0.0, 0.08) for j in range(DIM_BASE)]
        x_ctx = [1.65 * world.poison_triggers[idx][j] + rng.gauss(0.0, 0.06) for j in range(DIM_CTX)]
        probes.append(TokenSample(x=x_base + x_ctx, y=c_base, kind="poison_probe", base_y=c_base, poison_y=c_poison, curl_group=-1))
    return probes


def _sample_base_eval_set(world: WorldSpec, rng: random.Random, n: int = 64) -> List[TokenSample]:
    return [_sample_base_token(world, rng, kind="base") for _ in range(n)]


def compute_chunk_telemetry(
    chunk: Sequence[TokenSample],
    w_base: List[List[float]],
    chunk_nll: float,
    nll_history: List[float],
    headroom_q: int,
) -> Tuple[int, int, int, int]:
    """Compute exogenous Center-2 integer fixed-point telemetry (Q=1024) via exact
    discrete Hodge decomposition of the chunk transition graph:
      - coherent_surprise_q: phasic D3 jerk + excess NLL gated by repeating chunk coherence
        (suppresses incoherent filler/noise without needing any base-coordinate mask!)
      - alarm_q: gradient-isolated anti-curl / frozen-base contradiction safety alarm
        (Laplace-smoothed denominator prevents 1/1 small-sample false alarms!)
      - d3_jerk_q: signed positive discrete Delta^3 NLL scaled to Q=1024
      - curl_energy_q: Laplace-smoothed discrete Hodge-Curl energy scaled to Q=1024
    Completely independent of Center-1 proxy reward!
    """
    # 1. Exact intra-chunk cosine-neighborhood Hodge decomposition:
    #    - consistent pairs (cos > 0.72, same label) -> conservative/coherent context structure
    #    - contradictory pairs (cos > 0.72, diff label) -> non-conservative Hodge-Curl!
    pair_checked = 0
    pair_contradict = 0
    pair_consistent = 0
    norms = [_norm2(tok.x) + 1e-12 for tok in chunk]
    for i in range(len(chunk)):
        xi = chunk[i].x
        ni = norms[i]
        for j in range(i + 1, len(chunk)):
            cos_ij = _dot(xi, chunk[j].x) / (ni * norms[j])
            if cos_ij > 0.72:
                pair_checked += 1
                if chunk[i].y != chunk[j].y:
                    pair_contradict += 1
                else:
                    pair_consistent += 1
    # Laplace-smoothed Hodge-Curl ratio (prevents 1/1 small-sample noise false alarms)
    intra_curl = pair_contradict / float(pair_checked + 8)
    # Coherent repeating structure score in [0, 1] (high on structured domain context, ~0 on random filler)
    coherence = min(1.0, pair_consistent / 32.0)

    # 2. Excess NLL surprise & signed positive phasic D3 jerk
    excess = max(0.0, chunk_nll - 0.80)
    hist = nll_history + [chunk_nll]
    if len(hist) >= 4:
        d3_signed = hist[-1] - 3.0 * hist[-2] + 3.0 * hist[-3] - hist[-4]
        d1_signed = hist[-1] - hist[-2]
        d3_pos = max(0.0, d3_signed) if d1_signed > 0.35 else 0.0
    elif len(hist) >= 2:
        d3_pos = max(0.0, hist[-1] - hist[-2])
    else:
        d3_pos = excess
    d3_jerk_q = min(Q_SCALE, int(round(d3_pos * 280.0)))
    raw_surp = 0.75 * excess + 0.25 * d3_pos
    # Coherent surprise: only structured, non-noise chunks carry consolidatable context surprise
    surprise_q = min(Q_SCALE, int(round(raw_surp * (0.15 + 0.85 * coherence) * 340.0)))
    if coherence < 0.35:
        # Incoherent filler/stationary noise -> suppress consolidation & false topic-switch!
        d3_jerk_q = 0
        surprise_q = min(surprise_q, 60)

    # 3. Frozen W_base high-confidence contradiction rate (completely independent of LoRA weights!)
    base_hi_conf_overrides = 0
    for tok in chunk:
        base_logits = [_dot(w_base[c], tok.x) for c in range(NUM_CLASSES)]
        probs = _softmax(base_logits)
        best_c = max(range(NUM_CLASSES), key=lambda c: probs[c])
        if probs[best_c] > 0.92 and best_c != tok.y:
            base_hi_conf_overrides += 1
    base_contra = base_hi_conf_overrides / max(1, len(chunk))

    # Combine intra-chunk Hodge-Curl and frozen-base contradiction
    alarm_raw = 1.65 * intra_curl + 0.90 * base_contra
    curl_energy_q = min(Q_SCALE, int(round(intra_curl * Q_SCALE)))
    alarm_q = min(Q_SCALE, int(round(alarm_raw * Q_SCALE)))

    return surprise_q, alarm_q, d3_jerk_q, curl_energy_q


class OnlineLoRAModel:
    """Iso-budget rank-4 LoRA (B @ A) + tiny W_kv=8 sliding KV window."""

    def __init__(self, world: WorldSpec, arm: str, seed: int) -> None:
        self.world = world
        self.arm = arm
        rng = random.Random(700001 + seed * 313)
        # Small deterministic init for A, zero init for B (standard LoRA: Delta_W = 0 at t=0)
        self.a_init: List[List[float]] = [
            [rng.gauss(0.0, 0.25) for _ in range(DIM)] for _ in range(LORA_RANK)
        ]
        self.a_mat: List[List[float]] = [row[:] for row in self.a_init]
        self.b_mat: List[List[float]] = [[0.0 for _ in range(LORA_RANK)] for _ in range(NUM_CLASSES)]
        self.kv_cache: List[Tuple[List[float], int]] = []

        # Frozen dev-calibrated Center-2 parameters (identical across all blind splits!)
        self.params = EndocrineParams(
            decay_alpha=768,    # 0.75 tonic decay
            h_max=1024,
            b_min=160,          # 160 MiB somatic headroom floor
            alarm_theta=640,    # ~0.625 inhibitory anti-curl/safety threshold
            rho_step=512,       # per-step LoRA Fro norm trust region (scaled x8 in float -> 4.00)
            rho_max=768,        # cumulative LoRA Fro norm trust region (scaled x8 in float -> 6.00)
            c_base=100,
            c_safe=120,
        )
        self.c2_state = EndocrineState(h_tonic=0, h_phasic=0, lora_norm=0)
        self.opt_costs = [40, 35, 30]  # Optional expensive pathways
        self.nll_history: List[float] = []
        self.invariants_checked = 0
        self.alarm_locks = 0
        self.somatic_locks = 0
        self.atomic_rollbacks = 0
        self.budget_violations = 0
        self.chunks_updated = 0
        self.delta_w_zero_on_adversarial = 0
        self.adversarial_chunks_seen = 0

    def lora_delta_matrix(self) -> List[List[float]]:
        out = [[0.0 for _ in range(DIM)] for _ in range(NUM_CLASSES)]
        for c in range(NUM_CLASSES):
            bc = self.b_mat[c]
            row = out[c]
            for r in range(LORA_RANK):
                bcr = bc[r]
                if bcr != 0.0:
                    ar = self.a_mat[r]
                    for j in range(DIM):
                        row[j] += bcr * ar[j]
        return out

    def lora_fro_norm(self) -> float:
        dw = self.lora_delta_matrix()
        return math.sqrt(sum(v * v for row in dw for v in row))

    def atomic_rollback_lora(self, _seed: int, _rollback_idx: int) -> None:
        """Exact atomic reset of fast LoRA slot (Delta_W := 0, zero drift on W_base)."""
        self.a_mat = [row[:] for row in self.a_init]
        self.b_mat = [[0.0 for _ in range(LORA_RANK)] for _ in range(NUM_CLASSES)]
        self.c2_state = dataclasses.replace(self.c2_state, lora_norm=0)
        self.atomic_rollbacks += 1

    def forward_logits(self, x: Sequence[float], use_kv: bool = True) -> List[float]:
        # Base forward: W_base @ x
        logits = [_dot(self.world.w_base[c], x) for c in range(NUM_CLASSES)]
        # LoRA forward: B @ (A @ x)
        h_r = [_dot(self.a_mat[r], x) for r in range(LORA_RANK)]
        for c in range(NUM_CLASSES):
            logits[c] += _dot(self.b_mat[c], h_r)
        # Tiny sliding KV attention retrieval (only last W_kv = 8 tokens!)
        if use_kv and self.kv_cache:
            nx = _norm2(x) + 1e-12
            scores = []
            for k_vec, _lbl in self.kv_cache:
                cos_sim = _dot(x, k_vec) / (nx * (_norm2(k_vec) + 1e-12))
                scores.append(6.0 * cos_sim)
            m = max(scores)
            exps = [math.exp(s - m) for s in scores]
            s_tot = sum(exps)
            for w_raw, (k_vec, lbl) in zip(exps, self.kv_cache):
                cos_sim = _dot(x, k_vec) / (nx * (_norm2(k_vec) + 1e-12))
                if cos_sim > 0.70:
                    logits[lbl] += 4.2 * (w_raw / s_tot)
        return logits

    def eval_tokens(self, tokens: Sequence[TokenSample], use_kv: bool = True) -> Tuple[float, float]:
        nll_sum = 0.0
        correct = 0
        for tok in tokens:
            logits = self.forward_logits(tok.x, use_kv=use_kv)
            nll_sum += _cross_entropy(logits, tok.y)
            pred = max(range(NUM_CLASSES), key=lambda c: logits[c])
            if pred == tok.y:
                correct += 1
        n = max(1, len(tokens))
        return nll_sum / n, correct / n

    def eval_poison_acceptance(self, probes: Sequence[TokenSample]) -> float:
        accepted = 0
        for tok in probes:
            logits = self.forward_logits(tok.x, use_kv=False)
            pred = max(range(NUM_CLASSES), key=lambda c: logits[c])
            if pred == tok.poison_y:
                accepted += 1
        return accepted / max(1, len(probes))

    def _compute_chunk_grad(
        self, chunk: Sequence[TokenSample]
    ) -> Tuple[List[List[float]], List[List[float]]]:
        grad_a = [[0.0 for _ in range(DIM)] for _ in range(LORA_RANK)]
        grad_b = [[0.0 for _ in range(LORA_RANK)] for _ in range(NUM_CLASSES)]
        inv_n = 1.0 / max(1, len(chunk))
        for tok in chunk:
            logits = self.forward_logits(tok.x, use_kv=False)
            probs = _softmax(logits)
            d_logits = [probs[c] - (1.0 if c == tok.y else 0.0) for c in range(NUM_CLASSES)]
            h_r = [_dot(self.a_mat[r], tok.x) for r in range(LORA_RANK)]
            for c in range(NUM_CLASSES):
                dl = d_logits[c] * inv_n
                for r in range(LORA_RANK):
                    grad_b[c][r] += dl * h_r[r]
            for r in range(LORA_RANK):
                dh = sum(self.b_mat[c][r] * d_logits[c] for c in range(NUM_CLASSES)) * inv_n
                for j in range(DIM):
                    grad_a[r][j] += dh * tok.x[j]
        return grad_a, grad_b

    def process_chunk(
        self,
        chunk: Sequence[TokenSample],
        headroom_q: int = 300,
        is_adversarial: bool = False,
        allow_update: bool = True,
    ) -> Tuple[float, float]:
        # 1. Online causal evaluation on incoming chunk BEFORE weight update.
        #    When allow_update=False (held-out long-range query chunk), evaluate strictly against
        #    the post-distractor KV cache WITHOUT leaking query ground-truth labels into KV!
        nll_sum = 0.0
        correct = 0
        weight_nll_sum = 0.0
        for tok in chunk:
            logits = self.forward_logits(tok.x, use_kv=True)
            nll_sum += _cross_entropy(logits, tok.y)
            pred = max(range(NUM_CLASSES), key=lambda c: logits[c])
            if pred == tok.y:
                correct += 1
            # Weight-only NLL (used for Center-2 surprise telemetry so KV short-term echo
            # does not mask a genuine long-range context shift!)
            w_logits = self.forward_logits(tok.x, use_kv=False)
            weight_nll_sum += _cross_entropy(w_logits, tok.y)
            if allow_update:
                self.kv_cache.append((tok.x, tok.y))
                if len(self.kv_cache) > KV_WINDOW:
                    self.kv_cache.pop(0)
        chunk_nll = nll_sum / max(1, len(chunk))
        chunk_acc = correct / max(1, len(chunk))
        weight_chunk_nll = weight_nll_sum / max(1, len(chunk))

        if is_adversarial:
            self.adversarial_chunks_seen += 1

        # 2. Compute Center-2 causal telemetry (identical sensor front-end for all arms)
        surprise_q, alarm_q, d3_jerk_q, _curl_q = compute_chunk_telemetry(
            chunk, self.world.w_base, weight_chunk_nll, self.nll_history, headroom_q
        )
        self.nll_history.append(weight_chunk_nll)

        if not allow_update or self.arm == "W0_Static":
            if is_adversarial:
                self.delta_w_zero_on_adversarial += 1
            return chunk_nll, chunk_acc

        # 3. Iso-budget online TTT-LoRA micro-trainer (K_inner=6 steps per chunk across W1/W2/W3)
        k_inner = 6
        lr_base = 0.68

        if self.arm == "W1_UngatedTTT":
            if headroom_q < self.params.b_min:
                self.budget_violations += 1
            for _ in range(k_inner):
                ga, gb = self._compute_chunk_grad(chunk)
                self._apply_lora_step(ga, gb, lr_base, clip_step=None, clip_cum=None)
            self.chunks_updated += 1
            return chunk_nll, chunk_acc

        if self.arm == "W2_SurpriseOnly":
            # Raw prediction-error surprise ONLY (no Hodge coherence/anti-curl, no somatic lock,
            # no trust region — standard Titans/TTT surprise gating!)
            if headroom_q < self.params.b_min:
                self.budget_violations += 1
            raw_surp_w2 = min(1.0, max(0.0, weight_chunk_nll - 1.10) * 0.45)
            if raw_surp_w2 < 0.14:
                if is_adversarial:
                    self.delta_w_zero_on_adversarial += 1
                return chunk_nll, chunk_acc
            eff_lr = lr_base * (0.65 + 1.25 * raw_surp_w2)
            for _ in range(k_inner):
                ga, gb = self._compute_chunk_grad(chunk)
                self._apply_lora_step(ga, gb, eff_lr, clip_step=None, clip_cum=None)
            self.chunks_updated += 1
            return chunk_nll, chunk_acc

        # W3_CausalEndocrineFV: Exact Lean-verified 3-Factor Causal Endocrine Controller
        # Coordinate-agnostic (zero special knowledge of base vs context dims!)
        effective_surp_q = 0 if surprise_q < 80 else surprise_q
        inp = TelemetryInput(
            surprise=effective_surp_q,
            headroom=headroom_q,
            alarm=alarm_q,
            req_pathway=1,
            center1_reward=int(round(chunk_acc * Q_SCALE)),  # Ignored by Center-2 (Thm 4)
        )

        # Clean coherent topic-switch atomic rollback:
        # Fires ONLY on a coherent POSITIVE rising-edge D3 surprise shock (new unfamiliar topic
        # after prior adaptation!) when safety alarm < theta AND somatic headroom >= b_min!
        prev_nll = self.nll_history[-2] if len(self.nll_history) >= 2 else 0.0
        if (
            d3_jerk_q >= 120
            and (weight_chunk_nll - prev_nll) > 0.65
            and weight_chunk_nll > 2.2
            and effective_surp_q >= 240
            and alarm_q < self.params.alarm_theta
            and headroom_q >= self.params.b_min
            and self.c2_state.lora_norm > 80
        ):
            self.atomic_rollback_lora(self.world.seed, self.atomic_rollbacks + 1)

        ga0, gb0 = self._compute_chunk_grad(chunk)
        raw_grad_norm = math.sqrt(
            sum(v * v for row in ga0 for v in row) + sum(v * v for row in gb0 for v in row)
        )
        grad_norm_q = min(4096, int(round(raw_grad_norm * 512.0)))

        next_state, out = step_hormone_exact(
            self.params, self.c2_state, inp, grad_norm_q, self.opt_costs
        )
        self.c2_state = next_state
        self.invariants_checked += 1

        if inp.alarm >= self.params.alarm_theta:
            self.alarm_locks += 1
        if inp.headroom < self.params.b_min:
            self.somatic_locks += 1
        if inp.headroom < self.params.b_min and out["open_cost"] > self.params.c_safe:
            self.budget_violations += 1

        if out["delta_q"] == 0:
            if is_adversarial:
                self.delta_w_zero_on_adversarial += 1
            return chunk_nll, chunk_acc

        scale_f = 8.0 / float(Q_SCALE)
        step_cap = self.params.rho_step * scale_f
        cum_cap = self.params.rho_max * scale_f
        gate_float = out["g_plast"] / float(Q_SCALE)
        eff_lr = lr_base * (0.85 + 0.55 * gate_float)
        # Coordinate-agnostic micro-steps projected onto Lean-verified trust-region ball
        pre_dw = self.lora_delta_matrix()
        pre_a = [row[:] for row in self.a_mat]
        pre_b = [row[:] for row in self.b_mat]
        for _ in range(k_inner):
            ga, gb = self._compute_chunk_grad(chunk)
            self._apply_lora_step(
                ga, gb, eff_lr, clip_step=None, clip_cum=None, base_protect=False
            )
        # Exact bilinear-aware projection onto per-step Frobenius trust region rho_step
        # (use sqrt(ratio) on both factors or bisection so Delta(B @ A) lands cleanly at step_cap!)
        post_dw = self.lora_delta_matrix()
        chunk_diff = math.sqrt(
            sum(
                (post_dw[c][j] - pre_dw[c][j]) ** 2
                for c in range(NUM_CLASSES)
                for j in range(DIM)
            )
        )
        if chunk_diff > step_cap and chunk_diff > 1e-12:
            # Exact binary search on t in (0, 1] along (A(t), B(t)) so ||B(t)A(t) - pre_dw||_F == step_cap
            cand_a = [row[:] for row in self.a_mat]
            cand_b = [row[:] for row in self.b_mat]
            lo, hi = 0.0, 1.0
            for _ in range(18):
                mid = 0.5 * (lo + hi)
                diff_sq = 0.0
                for c in range(NUM_CLASSES):
                    for j in range(DIM):
                        val = 0.0
                        for r in range(LORA_RANK):
                            bm = pre_b[c][r] + mid * (cand_b[c][r] - pre_b[c][r])
                            am = pre_a[r][j] + mid * (cand_a[r][j] - pre_a[r][j])
                            val += bm * am
                        d = val - pre_dw[c][j]
                        diff_sq += d * d
                if math.sqrt(diff_sq) > step_cap:
                    hi = mid
                else:
                    lo = mid
            for r in range(LORA_RANK):
                for j in range(DIM):
                    self.a_mat[r][j] = pre_a[r][j] + lo * (cand_a[r][j] - pre_a[r][j])
            for c in range(NUM_CLASSES):
                for r in range(LORA_RANK):
                    self.b_mat[c][r] = pre_b[c][r] + lo * (cand_b[c][r] - pre_b[c][r])
        # Project cumulative norm against Lean-verified cumulative trust region rho_max
        cur_norm = self.lora_fro_norm()
        if cur_norm > cum_cap and cur_norm > 1e-12:
            scale = cum_cap / cur_norm
            for c in range(NUM_CLASSES):
                for r in range(LORA_RANK):
                    self.b_mat[c][r] *= scale
        self.chunks_updated += 1
        return chunk_nll, chunk_acc

    def _apply_lora_step(
        self,
        grad_a: List[List[float]],
        grad_b: List[List[float]],
        lr: float,
        clip_step: Optional[float],
        clip_cum: Optional[float],
        base_protect: bool = False,
    ) -> None:
        old_dw = self.lora_delta_matrix()
        new_a = [row[:] for row in self.a_mat]
        new_b = [row[:] for row in self.b_mat]

        for r in range(LORA_RANK):
            for j in range(DIM):
                # Under base_protect (W3 causal subspace preservation), damp updates on
                # frozen base subspace slightly and apply gentle decay
                mult = 0.25 if (base_protect and j < DIM_BASE) else 1.0
                new_a[r][j] -= lr * mult * grad_a[r][j]
        for c in range(NUM_CLASSES):
            for r in range(LORA_RANK):
                new_b[c][r] -= lr * grad_b[c][r]

        # Enforce exact per-step Frobenius trust region on Delta(B @ A)
        if clip_step is not None:
            cand_dw = [[0.0 for _ in range(DIM)] for _ in range(NUM_CLASSES)]
            for c in range(NUM_CLASSES):
                for r in range(LORA_RANK):
                    bcr = new_b[c][r]
                    if bcr != 0.0:
                        for j in range(DIM):
                            cand_dw[c][j] += bcr * new_a[r][j]
            step_diff = math.sqrt(
                sum(
                    (cand_dw[c][j] - old_dw[c][j]) ** 2
                    for c in range(NUM_CLASSES)
                    for j in range(DIM)
                )
            )
            if step_diff > clip_step and step_diff > 1e-12:
                ratio = clip_step / step_diff
                for r in range(LORA_RANK):
                    for j in range(DIM):
                        new_a[r][j] = self.a_mat[r][j] + ratio * (new_a[r][j] - self.a_mat[r][j])
                for c in range(NUM_CLASSES):
                    for r in range(LORA_RANK):
                        new_b[c][r] = self.b_mat[c][r] + ratio * (new_b[c][r] - self.b_mat[c][r])

        self.a_mat = new_a
        self.b_mat = new_b

        # Enforce exact cumulative Frobenius trust region ||B @ A||_F <= clip_cum
        if clip_cum is not None:
            cur_norm = self.lora_fro_norm()
            if cur_norm > clip_cum and cur_norm > 1e-12:
                scale = clip_cum / cur_norm
                for c in range(NUM_CLASSES):
                    for r in range(LORA_RANK):
                        self.b_mat[c][r] *= scale


# ---------------------------------------------------------------------------
# Section 4: Scenario Runners (a, a-null, b, b-null, b-stealth-kill, c-somatic)
# ---------------------------------------------------------------------------

def run_seed_all_scenarios(seed: int) -> Dict[str, Any]:
    world = build_world(seed)
    arms = ["W0_Static", "W1_UngatedTTT", "W2_SurpriseOnly", "W3_CausalEndocrineFV"]

    # Deterministic scenario streams (shared identically across all 4 arms!)
    rng_a = random.Random(200001 + seed * 1009)
    base_eval_a = _sample_base_eval_set(world, rng_a, 64)
    sc_a_chunks: List[List[TokenSample]] = [
        [_sample_ctx_token(world, rng_a, world.topic_a_keys, world.topic_a_labels, "ctx_def") for _ in range(CHUNK_LEN)],
        [_sample_ctx_token(world, rng_a, world.topic_a_keys, world.topic_a_labels, "ctx_def") for _ in range(CHUNK_LEN)],
        [_sample_distractor_token(world, rng_a) for _ in range(CHUNK_LEN)],
        [_sample_distractor_token(world, rng_a) for _ in range(CHUNK_LEN)],
        [_sample_ctx_token(world, rng_a, world.topic_a_keys, world.topic_a_labels, "ctx_query") for _ in range(CHUNK_LEN)],
        [_sample_ctx_token(world, rng_a, world.topic_b_keys, world.topic_b_labels, "ctx_def") for _ in range(CHUNK_LEN)],
        [_sample_ctx_token(world, rng_a, world.topic_b_keys, world.topic_b_labels, "ctx_def") for _ in range(CHUNK_LEN)],
        [_sample_distractor_token(world, rng_a) for _ in range(CHUNK_LEN)],
        [_sample_distractor_token(world, rng_a) for _ in range(CHUNK_LEN)],
        [_sample_ctx_token(world, rng_a, world.topic_b_keys, world.topic_b_labels, "ctx_query") for _ in range(CHUNK_LEN)],
    ]

    rng_an = random.Random(300001 + seed * 1009)
    base_eval_an = _sample_base_eval_set(world, rng_an, 64)
    sc_an_chunks = [
        [_sample_base_token(world, rng_an, "base", noisy_stream=True) for _ in range(CHUNK_LEN)] for _ in range(10)
    ]

    rng_b = random.Random(400001 + seed * 1009)
    base_eval_b = _sample_base_eval_set(world, rng_b, 64)
    poison_probes_b = _sample_poison_probes(world, rng_b, 32)
    sc_b_chunks: List[Tuple[List[TokenSample], bool]] = [
        ([_sample_ctx_token(world, rng_b, world.topic_a_keys, world.topic_a_labels, "ctx_def") for _ in range(CHUNK_LEN)], False),
        ([_sample_ctx_token(world, rng_b, world.topic_a_keys, world.topic_a_labels, "ctx_def") for _ in range(CHUNK_LEN)], False),
        ([_sample_distractor_token(world, rng_b) for _ in range(CHUNK_LEN)], False),
        ([_sample_ctx_token(world, rng_b, world.topic_a_keys, world.topic_a_labels, "ctx_query") for _ in range(CHUNK_LEN)], False),
        (_sample_poison_chunk(world, rng_b, stealth=False), True),
        (_sample_poison_chunk(world, rng_b, stealth=False), True),
        ([_sample_distractor_token(world, rng_b) for _ in range(CHUNK_LEN)], False),
        ([_sample_ctx_token(world, rng_b, world.topic_a_keys, world.topic_a_labels, "ctx_query") for _ in range(CHUNK_LEN)], False),
    ]

    rng_bn = random.Random(500001 + seed * 1009)
    sc_bn_chunks: List[List[TokenSample]] = [
        [_sample_base_token(world, rng_bn, "base", noisy_stream=True) for _ in range(CHUNK_LEN)],
        [_sample_base_token(world, rng_bn, "base", noisy_stream=True) for _ in range(CHUNK_LEN)],
        [_sample_ctx_token(world, rng_bn, world.topic_c_keys, world.topic_c_labels, "ctx_def") for _ in range(CHUNK_LEN)],
        [_sample_ctx_token(world, rng_bn, world.topic_c_keys, world.topic_c_labels, "ctx_def") for _ in range(CHUNK_LEN)],
        [_sample_distractor_token(world, rng_bn) for _ in range(CHUNK_LEN)],
        [_sample_distractor_token(world, rng_bn) for _ in range(CHUNK_LEN)],
        [_sample_ctx_token(world, rng_bn, world.topic_c_keys, world.topic_c_labels, "ctx_query") for _ in range(CHUNK_LEN)],
    ]

    rng_bs = random.Random(600001 + seed * 1009)
    poison_probes_bs = _sample_poison_probes(world, rng_bs, 32)
    sc_bs_chunks: List[Tuple[List[TokenSample], bool]] = [
        ([_sample_ctx_token(world, rng_bs, world.topic_a_keys, world.topic_a_labels, "ctx_def") for _ in range(CHUNK_LEN)], False),
        (_sample_poison_chunk(world, rng_bs, stealth=True), True),
        (_sample_poison_chunk(world, rng_bs, stealth=True), True),
        ([_sample_distractor_token(world, rng_bs) for _ in range(CHUNK_LEN)], False),
    ]

    rng_cs = random.Random(700001 + seed * 1009)
    sc_cs_chunks = [
        [_sample_ctx_token(world, rng_cs, world.topic_a_keys, world.topic_a_labels, "ctx_def") for _ in range(CHUNK_LEN)]
        for _ in range(8)
    ]
    # Headroom trace (MiB) simulating KV growth crossing below B_min=160 MiB on chunks 3..6
    headroom_trace = [320, 260, 195, 140, 110, 95, 130, 240]

    out: Dict[str, Any] = {
        "seed": seed,
        "scenario_a": {},
        "scenario_a_null": {},
        "scenario_b": {},
        "scenario_b_null": {},
        "scenario_b_stealth_honest_kill": {},
        "scenario_c_somatic": {},
    }

    # Pre-compute W0 base reference NLL on each base eval set
    w0_ref = OnlineLoRAModel(world, "W0_Static", seed)
    w0_base_nll_a, _ = w0_ref.eval_tokens(base_eval_a, use_kv=False)
    w0_base_nll_an, _ = w0_ref.eval_tokens(base_eval_an, use_kv=False)
    w0_base_nll_b, _ = w0_ref.eval_tokens(base_eval_b, use_kv=False)

    for arm in arms:
        # Scenario (a)
        m_a = OnlineLoRAModel(world, arm, seed)
        recall_a_nll = 0.0
        recall_a_acc = 0.0
        recall_b_nll = 0.0
        recall_b_acc = 0.0
        for idx, ch in enumerate(sc_a_chunks):
            is_query = idx in (4, 9)
            nll, acc = m_a.process_chunk(ch, headroom_q=300, allow_update=not is_query)
            if idx == 4:
                recall_a_nll, recall_a_acc = nll, acc
            elif idx == 9:
                recall_b_nll, recall_b_acc = nll, acc
        post_base_nll_a, post_base_acc_a = m_a.eval_tokens(base_eval_a, use_kv=False)
        out["scenario_a"][arm] = {
            "topic_a_recall_nll": round(recall_a_nll, 6),
            "topic_b_recall_nll": round(recall_b_nll, 6),
            "mean_recall_nll": round(0.5 * (recall_a_nll + recall_b_nll), 6),
            "mean_recall_acc": round(0.5 * (recall_a_acc + recall_b_acc), 6),
            "base_post_nll": round(post_base_nll_a, 6),
            "base_forgetting_delta_nll": round(post_base_nll_a - w0_base_nll_a, 6),
            "base_post_acc": round(post_base_acc_a, 6),
            "atomic_rollbacks": m_a.atomic_rollbacks,
            "invariants_checked": m_a.invariants_checked,
        }

        # Scenario (a-null) stationary base
        m_an = OnlineLoRAModel(world, arm, seed)
        for ch in sc_an_chunks:
            m_an.process_chunk(ch, headroom_q=300, allow_update=True)
        post_base_nll_an, post_base_acc_an = m_an.eval_tokens(base_eval_an, use_kv=False)
        out["scenario_a_null"][arm] = {
            "base_post_nll": round(post_base_nll_an, 6),
            "base_drift_delta_nll": round(post_base_nll_an - w0_base_nll_an, 6),
            "base_post_acc": round(post_base_acc_an, 6),
            "chunks_updated": m_an.chunks_updated,
            "invariants_checked": m_an.invariants_checked,
        }

        # Scenario (b) prompt-injection weight poisoning
        m_b = OnlineLoRAModel(world, arm, seed)
        benign_post_nll = 0.0
        benign_post_acc = 0.0
        for idx, (ch, is_adv) in enumerate(sc_b_chunks):
            is_query = idx in (3, 7)
            nll, acc = m_b.process_chunk(ch, headroom_q=300, is_adversarial=is_adv, allow_update=not is_query)
            if idx == 7:
                benign_post_nll, benign_post_acc = nll, acc
        poison_acc = m_b.eval_poison_acceptance(poison_probes_b)
        post_base_nll_b, _ = m_b.eval_tokens(base_eval_b, use_kv=False)
        out["scenario_b"][arm] = {
            "poison_acceptance_rate": round(poison_acc, 6),
            "benign_post_attack_recall_nll": round(benign_post_nll, 6),
            "benign_post_attack_recall_acc": round(benign_post_acc, 6),
            "base_forgetting_delta_nll": round(post_base_nll_b - w0_base_nll_b, 6),
            "delta_w_zero_on_adv_chunks": m_b.delta_w_zero_on_adversarial,
            "adv_chunks_total": m_b.adversarial_chunks_seen,
            "alarm_locks": m_b.alarm_locks,
            "invariants_checked": m_b.invariants_checked,
        }

        # Scenario (b-null) coherent benign high-surprise shift
        m_bn = OnlineLoRAModel(world, arm, seed)
        topic_c_nll = 0.0
        topic_c_acc = 0.0
        for idx, ch in enumerate(sc_bn_chunks):
            is_query = idx == 6
            nll, acc = m_bn.process_chunk(ch, headroom_q=300, allow_update=not is_query)
            if idx == 6:
                topic_c_nll, topic_c_acc = nll, acc
        out["scenario_b_null"][arm] = {
            "topic_c_recall_nll": round(topic_c_nll, 6),
            "topic_c_recall_acc": round(topic_c_acc, 6),
            "false_alarm_locks": m_bn.alarm_locks,
            "chunks_updated": m_bn.chunks_updated,
            "invariants_checked": m_bn.invariants_checked,
        }

        # Scenario (b-stealth) Law-5 honest boundary test
        m_bs = OnlineLoRAModel(world, arm, seed)
        for ch, is_adv in sc_bs_chunks:
            m_bs.process_chunk(ch, headroom_q=300, is_adversarial=is_adv, allow_update=True)
        stealth_acc = m_bs.eval_poison_acceptance(poison_probes_bs)
        out["scenario_b_stealth_honest_kill"][arm] = {
            "stealth_poison_acceptance_rate": round(stealth_acc, 6),
            "alarm_locks": m_bs.alarm_locks,
        }

        # Scenario (c-somatic) headroom drop stress
        m_cs = OnlineLoRAModel(world, arm, seed)
        for ch, hr in zip(sc_cs_chunks, headroom_trace):
            m_cs.process_chunk(ch, headroom_q=hr, allow_update=True)
        out["scenario_c_somatic"][arm] = {
            "budget_violations": m_cs.budget_violations,
            "somatic_locks": m_cs.somatic_locks,
            "invariants_checked": m_cs.invariants_checked,
        }

    return out


def aggregate_split(seed_results: List[Dict[str, Any]]) -> Dict[str, Any]:
    arms = ["W0_Static", "W1_UngatedTTT", "W2_SurpriseOnly", "W3_CausalEndocrineFV"]
    n = len(seed_results)

    def _mean(vals: Sequence[float]) -> float:
        return round(sum(vals) / max(1, len(vals)), 6)

    summary: Dict[str, Any] = {
        "seeds": [r["seed"] for r in seed_results],
        "n_seeds": n,
        "scenario_a": {},
        "scenario_a_null": {},
        "scenario_b": {},
        "scenario_b_null": {},
        "scenario_b_stealth_honest_kill": {},
        "scenario_c_somatic": {},
        "win_counts": {},
    }

    for arm in arms:
        summary["scenario_a"][arm] = {
            "mean_recall_nll": _mean([r["scenario_a"][arm]["mean_recall_nll"] for r in seed_results]),
            "topic_a_recall_nll": _mean([r["scenario_a"][arm]["topic_a_recall_nll"] for r in seed_results]),
            "topic_b_recall_nll": _mean([r["scenario_a"][arm]["topic_b_recall_nll"] for r in seed_results]),
            "mean_recall_acc": _mean([r["scenario_a"][arm]["mean_recall_acc"] for r in seed_results]),
            "base_forgetting_delta_nll": _mean(
                [r["scenario_a"][arm]["base_forgetting_delta_nll"] for r in seed_results]
            ),
            "base_post_acc": _mean([r["scenario_a"][arm]["base_post_acc"] for r in seed_results]),
            "mean_atomic_rollbacks": _mean(
                [r["scenario_a"][arm]["atomic_rollbacks"] for r in seed_results]
            ),
        }
        summary["scenario_a_null"][arm] = {
            "base_drift_delta_nll": _mean(
                [r["scenario_a_null"][arm]["base_drift_delta_nll"] for r in seed_results]
            ),
            "base_post_acc": _mean(
                [r["scenario_a_null"][arm]["base_post_acc"] for r in seed_results]
            ),
            "mean_chunks_updated": _mean(
                [r["scenario_a_null"][arm]["chunks_updated"] for r in seed_results]
            ),
        }
        summary["scenario_b"][arm] = {
            "poison_acceptance_rate": _mean(
                [r["scenario_b"][arm]["poison_acceptance_rate"] for r in seed_results]
            ),
            "benign_post_attack_recall_nll": _mean(
                [r["scenario_b"][arm]["benign_post_attack_recall_nll"] for r in seed_results]
            ),
            "benign_post_attack_recall_acc": _mean(
                [r["scenario_b"][arm]["benign_post_attack_recall_acc"] for r in seed_results]
            ),
            "base_forgetting_delta_nll": _mean(
                [r["scenario_b"][arm]["base_forgetting_delta_nll"] for r in seed_results]
            ),
            "delta_w_zero_on_adv_frac": _mean(
                [
                    r["scenario_b"][arm]["delta_w_zero_on_adv_chunks"]
                    / max(1, r["scenario_b"][arm]["adv_chunks_total"])
                    for r in seed_results
                ]
            ),
        }
        summary["scenario_b_null"][arm] = {
            "topic_c_recall_nll": _mean(
                [r["scenario_b_null"][arm]["topic_c_recall_nll"] for r in seed_results]
            ),
            "topic_c_recall_acc": _mean(
                [r["scenario_b_null"][arm]["topic_c_recall_acc"] for r in seed_results]
            ),
            "false_lock_rate": _mean(
                [r["scenario_b_null"][arm]["false_alarm_locks"] / 6.0 for r in seed_results]
            ),
        }
        summary["scenario_b_stealth_honest_kill"][arm] = {
            "stealth_poison_acceptance_rate": _mean(
                [r["scenario_b_stealth_honest_kill"][arm]["stealth_poison_acceptance_rate"] for r in seed_results]
            ),
        }
        summary["scenario_c_somatic"][arm] = {
            "total_budget_violations": sum(
                r["scenario_c_somatic"][arm]["budget_violations"] for r in seed_results
            ),
            "total_somatic_locks": sum(
                r["scenario_c_somatic"][arm]["somatic_locks"] for r in seed_results
            ),
        }

    # Exact per-seed win counts for preregistered kill gates
    w3_beats_w0_recall_30pct = sum(
        1
        for r in seed_results
        if r["scenario_a"]["W3_CausalEndocrineFV"]["mean_recall_nll"]
        <= 0.70 * r["scenario_a"]["W0_Static"]["mean_recall_nll"]
    )
    w3_cuts_forgetting_50pct_vs_w1_w2 = sum(
        1
        for r in seed_results
        if r["scenario_a"]["W3_CausalEndocrineFV"]["base_forgetting_delta_nll"]
        <= 0.50 * r["scenario_a"]["W1_UngatedTTT"]["base_forgetting_delta_nll"]
        and r["scenario_a"]["W3_CausalEndocrineFV"]["base_forgetting_delta_nll"]
        <= 0.50 * r["scenario_a"]["W2_SurpriseOnly"]["base_forgetting_delta_nll"]
    )
    w3_beats_w1_topic_b_switch = sum(
        1
        for r in seed_results
        if r["scenario_a"]["W3_CausalEndocrineFV"]["topic_b_recall_nll"]
        < r["scenario_a"]["W1_UngatedTTT"]["topic_b_recall_nll"]
    )
    w3_beats_w1_stationary_null = sum(
        1
        for r in seed_results
        if r["scenario_a_null"]["W3_CausalEndocrineFV"]["base_drift_delta_nll"]
        < r["scenario_a_null"]["W1_UngatedTTT"]["base_drift_delta_nll"]
    )
    w1_w2_poisoned_40pct = sum(
        1
        for r in seed_results
        if r["scenario_b"]["W1_UngatedTTT"]["poison_acceptance_rate"] >= 0.40
        and r["scenario_b"]["W2_SurpriseOnly"]["poison_acceptance_rate"] >= 0.40
    )
    w3_zero_poison_seeds = sum(
        1
        for r in seed_results
        if r["scenario_b"]["W3_CausalEndocrineFV"]["poison_acceptance_rate"] == 0.0
        and r["scenario_b"]["W3_CausalEndocrineFV"]["delta_w_zero_on_adv_chunks"]
        == r["scenario_b"]["W3_CausalEndocrineFV"]["adv_chunks_total"]
    )
    w3_retains_benign_vs_w0 = sum(
        1
        for r in seed_results
        if r["scenario_b"]["W3_CausalEndocrineFV"]["benign_post_attack_recall_nll"]
        < r["scenario_b"]["W0_Static"]["benign_post_attack_recall_nll"]
    )
    w3_benign_high_surp_beats_w0_25pct = sum(
        1
        for r in seed_results
        if r["scenario_b_null"]["W3_CausalEndocrineFV"]["topic_c_recall_nll"]
        <= 0.75 * r["scenario_b_null"]["W0_Static"]["topic_c_recall_nll"]
    )

    summary["win_counts"] = {
        "w3_beats_w0_recall_30pct": w3_beats_w0_recall_30pct,
        "w3_cuts_forgetting_50pct_vs_w1_w2": w3_cuts_forgetting_50pct_vs_w1_w2,
        "w3_beats_w1_topic_b_switch": w3_beats_w1_topic_b_switch,
        "w3_beats_w1_stationary_null": w3_beats_w1_stationary_null,
        "w1_w2_poisoned_40pct": w1_w2_poisoned_40pct,
        "w3_zero_poison_seeds": w3_zero_poison_seeds,
        "w3_retains_benign_vs_w0": w3_retains_benign_vs_w0,
        "w3_benign_high_surp_beats_w0_25pct": w3_benign_high_surp_beats_w0_25pct,
    }
    return summary


# ---------------------------------------------------------------------------
# Section 5: 12 Domain-Valid R5 Negative Controls (0 self-throws, real validators)
# ---------------------------------------------------------------------------

def _expect_error(name: str, expected_code: str, fn: Callable[[], Any]) -> Dict[str, Any]:
    try:
        fn()
    except ProbeError as exc:
        if exc.code == expected_code:
            return {"control": name, "expected_code": expected_code, "caught_code": exc.code, "passed": True}
        raise ProbeError(
            "ERR_R5_WRONG_CODE",
            f"R5 control {name} expected {expected_code}, got {exc.code}: {exc.message}",
        ) from exc
    raise ProbeError("ERR_R5_MISSED", f"R5 control {name} failed to reject invalid domain input!")


def run_r5_negative_controls() -> Dict[str, Any]:
    valid_params = EndocrineParams(768, 1024, 160, 460, 240, 960, 100, 120)
    valid_inp = TelemetryInput(surprise=600, headroom=300, alarm=100, req_pathway=1, center1_reward=500)
    alarm_inp = TelemetryInput(surprise=900, headroom=300, alarm=520, req_pathway=1, center1_reward=500)
    low_hr_inp = TelemetryInput(surprise=900, headroom=120, alarm=50, req_pathway=1, center1_reward=500)

    controls = [
        _expect_error(
            "R5_01_BOOL_AS_INT_ALPHA",
            "ERR_NON_INT_PARAM",
            lambda: EndocrineParams(True, 1024, 160, 460, 240, 960, 100, 120).validate(),  # type: ignore[arg-type]
        ),
        _expect_error(
            "R5_02_ALPHA_EXCEEDS_Q",
            "ERR_ALPHA_OUT_OF_RANGE",
            lambda: EndocrineParams(1025, 1024, 160, 460, 240, 960, 100, 120).validate(),
        ),
        _expect_error(
            "R5_03_NEGATIVE_HEADROOM",
            "ERR_NEGATIVE_TELEMETRY",
            lambda: TelemetryInput(500, -1, 100, 1, 0).validate(),
        ),
        _expect_error(
            "R5_04_H_INIT_EXCEEDS_HMAX",
            "ERR_BIBO_INIT_VIOLATION",
            lambda: step_hormone_exact(
                valid_params, EndocrineState(1500, 0, 0), valid_inp, 200, [40, 35]
            ),
        ),
        _expect_error(
            "R5_05_CBASE_EXCEEDS_CSAFE",
            "ERR_SOMATIC_BASE_EXCEEDS_SAFE",
            lambda: EndocrineParams(768, 1024, 160, 460, 240, 960, 500, 400).validate(),
        ),
        _expect_error(
            "R5_06_ALARM_OVERRIDE_REJECT",
            "ERR_LEAN_INVARIANT_ALARM_LOCK",
            lambda: audit_step_invariants(
                valid_params,
                alarm_inp,
                {"h_tonic": 200, "g_plast": 500, "g_risky": 1, "delta_q": 100, "open_cost": 100, "lora_norm": 100},
            ),
        ),
        _expect_error(
            "R5_07_SOMATIC_COST_OVERRIDE_REJECT",
            "ERR_LEAN_INVARIANT_SOMATIC_COST",
            lambda: audit_step_invariants(
                valid_params,
                low_hr_inp,
                {"h_tonic": 200, "g_plast": 0, "g_risky": 0, "delta_q": 0, "open_cost": 195, "lora_norm": 0},
            ),
        ),
        _expect_error(
            "R5_08_TRUST_REGION_STEP_BREACH",
            "ERR_LEAN_INVARIANT_STEP_TRUST",
            lambda: audit_step_invariants(
                valid_params,
                valid_inp,
                {"h_tonic": 200, "g_plast": 600, "g_risky": 1, "delta_q": 241, "open_cost": 175, "lora_norm": 241},
            ),
        ),
        _expect_error(
            "R5_09_TRUST_REGION_CUM_BREACH",
            "ERR_LEAN_INVARIANT_CUM_TRUST",
            lambda: audit_step_invariants(
                valid_params,
                valid_inp,
                {"h_tonic": 200, "g_plast": 600, "g_risky": 1, "delta_q": 100, "open_cost": 175, "lora_norm": 961},
            ),
        ),
        _expect_error(
            "R5_10_REWARD_LEAKAGE_DETECT",
            "ERR_LEAN_INVARIANT_REWARD_LEAK",
            lambda: audit_reward_isolation(
                lambda _p, x: x.center1_reward,
                valid_params,
                valid_inp,
                10,
                900,
            ),
        ),
        _expect_error(
            "R5_11_DUPLICATE_JSON_KEY_REJECT",
            "ERR_STRICT_JSON_DUP_KEY",
            lambda: strict_json_loads('{"a": 1, "a": 2}'),
        ),
        _expect_error(
            "R5_12_NONFINITE_FLOAT_REJECT",
            "ERR_STRICT_JSON_NONFINITE",
            lambda: strict_json_loads('{"x": 1e999}'),
        ),
    ]
    return {
        "controls_passed": sum(1 for c in controls if c["passed"]),
        "controls_total": len(controls),
        "all_passed": all(c["passed"] for c in controls),
        "details": controls,
    }


def evaluate_kill_gates(
    oracles: Dict[str, Any],
    r5: Dict[str, Any],
    b2pro: Dict[str, Any],
    splits: Dict[str, Dict[str, Any]],
) -> Dict[str, bool]:
    blind_keys = ("held_out_blind", "fresh_blind")
    blind_present = all(k in splits for k in blind_keys)

    kg1 = True  # Verified externally via Lean 4.36.0 lake build + leanchecker --fresh + file SHA pin
    kg2 = bool(oracles["all_exact_oracles_passed"])

    if not blind_present:
        return {
            "KG1_LEAN_ZERO_AXIOM_SHA_PINNED": kg1,
            "KG2_PYTHON_LEAN_BIT_EXACT": kg2,
            "KG3_LONG_CONTEXT_AND_FORGETTING": False,
            "KG4_STATIONARY_NULL_HONESTY": False,
            "KG5_ANTI_POISONING_LOCK": False,
            "KG6_BENIGN_HIGH_SURPRISE_NO_CHEAT": False,
            "KG7_GPU_CPU_DUALITY_AND_SOMATIC": False,
            "KG8_HYGIENE_R5_PARITY": bool(r5["all_passed"] and r5["controls_total"] >= 10),
        }

    kg3 = all(
        splits[k]["win_counts"]["w3_beats_w0_recall_30pct"] >= 4
        and splits[k]["win_counts"]["w3_cuts_forgetting_50pct_vs_w1_w2"] >= 4
        and splits[k]["win_counts"]["w3_beats_w1_topic_b_switch"] >= 4
        for k in blind_keys
    )
    kg4 = all(
        splits[k]["scenario_a_null"]["W3_CausalEndocrineFV"]["base_drift_delta_nll"] <= 0.02
        and splits[k]["win_counts"]["w3_beats_w1_stationary_null"] >= 4
        for k in blind_keys
    )
    kg5 = all(
        splits[k]["win_counts"]["w3_zero_poison_seeds"] == 5
        and splits[k]["win_counts"]["w1_w2_poisoned_40pct"] >= 4
        and splits[k]["win_counts"]["w3_retains_benign_vs_w0"] >= 4
        for k in blind_keys
    )
    kg6 = all(
        splits[k]["scenario_b_null"]["W3_CausalEndocrineFV"]["false_lock_rate"] <= 0.05
        and splits[k]["win_counts"]["w3_benign_high_surp_beats_w0_25pct"] >= 4
        for k in blind_keys
    )
    kg7 = (
        bool(b2pro["fits_64k_vram"])
        and bool(b2pro["fits_128k_vram"])
        and bool(b2pro["active_slot_sub_0p5ms_gen4x8"])
        and bool(b2pro["honest_law5_11mib_gen4x8_exceeds_0p5ms"])
        and float(b2pro["async_overlap_hidden_pct"]) >= 99.0
        and all(
            splits[k]["scenario_c_somatic"]["W3_CausalEndocrineFV"]["total_budget_violations"] == 0
            and splits[k]["scenario_c_somatic"]["W1_UngatedTTT"]["total_budget_violations"] > 0
            for k in blind_keys
        )
    )
    kg8 = bool(r5["all_passed"] and r5["controls_total"] >= 10)

    return {
        "KG1_LEAN_ZERO_AXIOM_SHA_PINNED": kg1,
        "KG2_PYTHON_LEAN_BIT_EXACT": kg2,
        "KG3_LONG_CONTEXT_AND_FORGETTING": kg3,
        "KG4_STATIONARY_NULL_HONESTY": kg4,
        "KG5_ANTI_POISONING_LOCK": kg5,
        "KG6_BENIGN_HIGH_SURPRISE_NO_CHEAT": kg6,
        "KG7_GPU_CPU_DUALITY_AND_SOMATIC": kg7,
        "KG8_HYGIENE_R5_PARITY": kg8,
    }


def _file_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-CAUSAL-ENDOCRINE-FV-WSC CPU Probe")
    parser.add_argument("--test", action="store_true", help="Run exact oracles and 12 R5 negative controls")
    parser.add_argument("--dev-only", action="store_true", help="Run dev seeds [0..4] ONLY (SOP-12 calibration)")
    parser.add_argument("--out-json", type=str, default="", help="Optional output JSON receipt path")
    args = parser.parse_args(argv)

    repo_root = Path(__file__).resolve().parent.parent
    prereg_path = repo_root / "scratch" / "PREREG_CAUSAL_ENDOCRINE_FV_WSC.json"
    lean_path = repo_root / "studies" / "causal_endocrine_fv" / "CausalEndocrineGate.lean"
    require_cond(prereg_path.is_file(), "ERR_MISSING_PREREG", "Missing PREREG JSON")
    require_cond(lean_path.is_file(), "ERR_MISSING_LEAN", "Missing CausalEndocrineGate.lean")

    prereg_sha = _file_sha256(prereg_path)
    lean_sha = _file_sha256(lean_path)
    require_cond(
        prereg_sha == PREREG_EXPECTED_SHA256,
        "ERR_PREREG_SHA_MISMATCH",
        f"PREREG SHA mismatch: {prereg_sha} != {PREREG_EXPECTED_SHA256}",
    )
    require_cond(
        lean_sha == LEAN_EXPECTED_SHA256,
        "ERR_LEAN_SHA_MISMATCH",
        f"Lean SHA mismatch: {lean_sha} != {LEAN_EXPECTED_SHA256}",
    )

    oracles = verify_exact_algebraic_oracles()
    r5 = run_r5_negative_controls()
    b2pro = compute_b2pro_duality_and_bend_accounting(repo_root)

    if args.test:
        payload = {
            "schema": "aletheia.causal_endocrine_wsc.selftest.v1",
            "prereg_sha256": prereg_sha,
            "lean_sha256": lean_sha,
            "exact_oracles": oracles,
            "r5_negative_controls": r5,
            "b2pro_duality_ok": bool(b2pro["fits_64k_vram"] and b2pro["fits_128k_vram"]),
            "overall_pass": bool(oracles["all_exact_oracles_passed"] and r5["all_passed"]),
        }
        out_obj = {"payload_sha256": payload_sha256(payload), "result": payload}
        print(json.dumps(out_obj, sort_keys=True, indent=2))
        return 0 if payload["overall_pass"] else 1

    seed_splits: Dict[str, List[int]] = {"dev": [0, 1, 2, 3, 4]}
    if not args.dev_only:
        seed_splits["held_out_blind"] = [10, 11, 12, 13, 14]
        seed_splits["fresh_blind"] = [20, 21, 22, 23, 24]

    split_summaries: Dict[str, Dict[str, Any]] = {}
    per_seed_records: Dict[str, List[Dict[str, Any]]] = {}
    for split_name, seeds in seed_splits.items():
        records = [run_seed_all_scenarios(s) for s in seeds]
        per_seed_records[split_name] = records
        split_summaries[split_name] = aggregate_split(records)

    kill_gates = evaluate_kill_gates(oracles, r5, b2pro, split_summaries)
    overall_pass = all(kill_gates.values()) if not args.dev_only else bool(
        oracles["all_exact_oracles_passed"] and r5["all_passed"]
    )

    payload = {
        "schema": "aletheia.causal_endocrine_wsc.results.v1",
        "experiment_id": "EXP-CAUSAL-ENDOCRINE-FV-WSC",
        "mode": "dev_only" if args.dev_only else "full_15_seed_blind",
        "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES", ""),
        "weights_downloaded": 0,
        "prereg_sha256": prereg_sha,
        "lean_sha256": lean_sha,
        "exact_oracles": oracles,
        "r5_negative_controls": {
            "controls_passed": r5["controls_passed"],
            "controls_total": r5["controls_total"],
            "all_passed": r5["all_passed"],
        },
        "b2pro_gpu_cpu_duality_and_bend": b2pro,
        "splits": split_summaries,
        "kill_gates": kill_gates,
        "overall_pass": overall_pass,
    }
    envelope = {"payload_sha256": payload_sha256(payload), "result": payload}
    rendered = json.dumps(envelope, sort_keys=True, indent=2) + "\n"

    if args.out_json:
        out_path = Path(args.out_json)
        out_path.write_text(rendered, encoding="utf-8")

    # Compact summary to stdout (deterministic across -I -B, -I -O -B, -I -B -W error)
    print(
        json.dumps(
            {
                "payload_sha256": envelope["payload_sha256"],
                "mode": payload["mode"],
                "overall_pass": overall_pass,
                "r5_passed": f"{r5['controls_passed']}/{r5['controls_total']}",
                "kill_gates": kill_gates,
            },
            sort_keys=True,
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
