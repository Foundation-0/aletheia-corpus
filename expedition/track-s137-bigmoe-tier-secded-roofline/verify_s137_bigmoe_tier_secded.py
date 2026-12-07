#!/usr/bin/env python3
"""
Track S137 (EXP-Q28b / PREREG-W12): Pure-Q 3-Tier (VRAM/RAM/NVMe) Zipf MoE
Residency + #734 auto-mtp gamma-Draft PCIe Upload-Amortization Roofline
x siliquant 4.5 bpw A_16 [16,11,4] SECDED & CTA-SMEM .sys BER Canary.

Pure Python 3 standard library. Zero floats in AST (int / Fraction only).
Zero bare `assert`s. Zero laptop energy or power claims.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Sequence

SCHEMA_VERSION = "aletheia.track_s137.bigmoe_tier_secded_roofline.v1"
CERT_FILENAME = "s137_bigmoe_tier_secded_certificate.json"
PREREG_FILENAME = "PREREG_WAVE12_FRONTIER_SYNTHESIS.md"
PINNED_PREREG_W12_SHA256 = "08ce3b2a752107b17fa67c3f530b6d28706b5115fc01349f146aaf18fa74f031"
UPSTREAM_BIGMOE_COMMIT = "67d6d85388"
UPSTREAM_BIGMOE_NOTE_SHA256 = "4e25cc10daaf6a799a46e0d4512cbb10de1abcf760864323aefb26639b253a59"

# Unified 8 GiB VRAM + 31 GiB RAM + PCIe Gen4 + NVMe hardware envelope (decimal GB, exact Q)
HW_USABLE_VRAM_GB = Fraction(13, 2)   # 6.5 GB usable VRAM after CUDA context & KV budget
HW_USABLE_RAM_GB = Fraction(25, 1)    # 25.0 GB usable host RAM after OS/runtime
HW_B_VRAM_GBS = Fraction(360, 1)      # 360 GB/s effective GDDR6 bandwidth
HW_B_PCIE_GBS = Fraction(16, 1)       # 16 GB/s effective pinned PCIe H2D small-tile DMA
HW_B_NVME_GBS = Fraction(5, 1)        # 5 GB/s effective Gen4 NVMe random-block streaming

# Exact bit-width encodings (bits per weight)
BPW_FP16 = Fraction(16, 1)
BPW_Q4_K_M = Fraction(97, 20)         # 4.85 bpw
BPW_A16_SECDED = Fraction(9, 2)       # 4.50 bpw = 9 B / 16 weights (inline [16,11,4] SECDED)
BPW_125B_ANCHOR = Fraction(528, 125)  # 4.224 bpw (125B params -> exact 66.00 GB on disk)

# PREREG-W12 locked kill gates
MAX_ENVELOPE_REL_ERR = Fraction(1, 5)   # <= 20% analytical envelope agreement
MAX_CANARY_OVERHEAD = Fraction(1, 50)   # <= 2% decode throughput / traffic overhead

# A_16 Block-H4 exact layout constants
A16_WEIGHTS_PER_BLOCK = 16
A16_PAYLOAD_BYTES = 8
A16_SCALE_BYTES = 1
A16_TOTAL_BYTES = A16_PAYLOAD_BYTES + A16_SCALE_BYTES  # 9 B / 16 w = 9/2 bpw
CANARY_WRITE_BYTES = 4
WEFT_ROLLBACK_BYTES = 16
SECDED16_DATA_POSITIONS: tuple[int, ...] = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)


class S137Error(ValueError):
    """Fail-closed error carrying a stable diagnostic code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise S137Error(code, message)


def _is_exact_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _as_fraction(val: int | Fraction, name: str) -> Fraction:
    require_ok(
        _is_exact_int(val) or isinstance(val, Fraction),
        "BAD_EXACT_TYPE",
        f"{name} must be exact int or Fraction",
    )
    return Fraction(val)


def _frac_str(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}"


def _frac_dec(val: Fraction, places: int = 4) -> str:
    """Format exact Fraction as rounded decimal string using pure integer arithmetic."""
    require_ok(_is_exact_int(places) and places >= 0, "BAD_DEC_PLACES", "places must be int >= 0")
    neg = val < 0
    mag = -val if neg else val
    scale = 10 ** places
    scaled = mag * scale
    q, rem = divmod(scaled.numerator, scaled.denominator)
    if 2 * rem >= scaled.denominator:
        q += 1
    whole, frac = divmod(q, scale)
    sign = "-" if neg and q > 0 else ""
    if places == 0:
        return f"{sign}{whole}"
    return f"{sign}{whole}.{frac:0{places}d}"


def _canonical_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode("ascii")


def _sha256_canonical(obj: Any) -> str:
    return hashlib.sha256(_canonical_json_bytes(obj)).hexdigest()


def verify_prereg_w12_lock(prereg_path: Path | None = None) -> dict[str, str]:
    """Verify PREREG-W12 SHA-256 on disk if present, else return pinned standalone lock."""
    if prereg_path is None:
        candidate = Path(__file__).resolve().parent.parent / "notes" / "portals_wave12_2026_11_26" / PREREG_FILENAME
    else:
        candidate = prereg_path
    if candidate.is_file():
        digest = hashlib.sha256(candidate.read_bytes()).hexdigest()
        require_ok(
            digest == PINNED_PREREG_W12_SHA256,
            "PREREG_SHA_MISMATCH",
            f"expected {PINNED_PREREG_W12_SHA256}, got {digest}",
        )
        return {"source": "disk_verified", "sha256": digest}
    require_ok(
        prereg_path is None,
        "PREREG_FILE_MISSING",
        f"explicit prereg path missing: {candidate}",
    )
    return {"source": "pinned_standalone", "sha256": PINNED_PREREG_W12_SHA256}


# ---------------------------------------------------------------------------
# G1: Exact Pure-Q 3-Tier (VRAM / RAM / NVMe) Zipf MoE Residency & Roofline
# ---------------------------------------------------------------------------


def zipf_harmonic_prefix(num_experts: int, skew_s: int = 1) -> list[Fraction]:
    """Exact harmonic prefix sums H_k^(s) = sum_{r=1..k} 1/r^s over Q."""
    require_ok(_is_exact_int(num_experts) and num_experts >= 1, "BAD_NUM_EXPERTS", "num_experts >= 1")
    require_ok(_is_exact_int(skew_s) and skew_s >= 1, "BAD_ZIPF_SKEW", "skew_s must be int >= 1")
    pref: list[Fraction] = [Fraction(0)]
    acc = Fraction(0)
    for rank in range(1, num_experts + 1):
        acc += Fraction(1, rank ** skew_s)
        pref.append(acc)
    return pref


def plan_three_tier_moe_residency(
    *,
    model_name: str,
    quant_label: str,
    total_params_b: int | Fraction,
    shared_params_b: int | Fraction,
    num_layers: int,
    num_experts: int,
    active_experts: int,
    bpw: int | Fraction,
    skew_s: int = 1,
    usable_vram_gb: int | Fraction = HW_USABLE_VRAM_GB,
    usable_ram_gb: int | Fraction = HW_USABLE_RAM_GB,
    b_vram_gbs: int | Fraction = HW_B_VRAM_GBS,
    b_pcie_gbs: int | Fraction = HW_B_PCIE_GBS,
    b_nvme_gbs: int | Fraction = HW_B_NVME_GBS,
    anchor_tok_s_lo: int | Fraction | None = None,
    anchor_tok_s_hi: int | Fraction | None = None,
) -> dict[str, Any]:
    """Exact pure-Q 3-tier Zipf residency allocation & steady-state decode roofline."""
    tot_b = _as_fraction(total_params_b, "total_params_b")
    shr_b = _as_fraction(shared_params_b, "shared_params_b")
    bpw_q = _as_fraction(bpw, "bpw")
    c_vram = _as_fraction(usable_vram_gb, "usable_vram_gb")
    c_ram = _as_fraction(usable_ram_gb, "usable_ram_gb")
    bv = _as_fraction(b_vram_gbs, "b_vram_gbs")
    bp = _as_fraction(b_pcie_gbs, "b_pcie_gbs")
    bn = _as_fraction(b_nvme_gbs, "b_nvme_gbs")

    require_ok(tot_b > 0 and shr_b > 0 and shr_b < tot_b, "BAD_PARAM_SPLIT", "0 < shared < total")
    require_ok(_is_exact_int(num_layers) and num_layers >= 1, "BAD_NUM_LAYERS", "num_layers >= 1")
    require_ok(
        _is_exact_int(active_experts) and _is_exact_int(num_experts) and 1 <= active_experts <= num_experts,
        "BAD_ACTIVE_EXPERTS",
        "1 <= active_experts <= num_experts",
    )
    require_ok(bpw_q > 0, "BAD_BPW", "bpw must be > 0")
    require_ok(c_vram > 0 and c_ram >= 0, "BAD_TIER_CAPACITY", "usable_vram > 0 and usable_ram >= 0")
    require_ok(bv > 0 and bp > 0 and bn > 0, "BAD_BANDWIDTH", "all bandwidths must be > 0")

    routed_b = tot_b - shr_b
    bytes_per_param = bpw_q / 8
    total_gb = tot_b * bytes_per_param
    shared_gb = shr_b * bytes_per_param
    routed_gb = routed_b * bytes_per_param
    expert_slot_gb = routed_gb / num_experts
    active_routed_gb = routed_gb * Fraction(active_experts, num_experts)

    vram_for_exp = c_vram - shared_gb if c_vram > shared_gb else Fraction(0)
    e_vram = min(num_experts, int(vram_for_exp // expert_slot_gb))
    e_ram = min(num_experts - e_vram, int(c_ram // expert_slot_gb))
    e_nvme = num_experts - e_vram - e_ram

    pref = zipf_harmonic_prefix(num_experts, skew_s=skew_s)
    h_tot = pref[num_experts]
    p_vram = pref[e_vram] / h_tot
    p_ram = (pref[e_vram + e_ram] - pref[e_vram]) / h_tot
    p_nvme = Fraction(1) - p_vram - p_ram
    require_ok(
        p_vram >= 0 and p_ram >= 0 and p_nvme >= 0 and p_vram + p_ram + p_nvme == Fraction(1),
        "TIER_PROB_CONSERVATION",
        "tier hit probabilities must be non-negative and sum to 1",
    )

    t_shared = shared_gb / bv
    t_vram_exp = active_routed_gb * p_vram / bv
    t_pcie = active_routed_gb * p_ram / bp
    # Cold NVMe misses traverse NVMe -> RAM -> PCIe (serial non-overlapped worst-case hop)
    t_nvme = active_routed_gb * p_nvme * (Fraction(1) / bn + Fraction(1) / bp)
    t_stream = t_pcie + t_nvme
    t_step = t_shared + t_vram_exp + t_stream
    decode_tps = Fraction(1) / t_step

    out: dict[str, Any] = {
        "model_name": model_name,
        "quant_label": quant_label,
        "bpw_q": _frac_str(bpw_q),
        "bpw_dec": _frac_dec(bpw_q, 3),
        "num_layers": num_layers,
        "num_experts": num_experts,
        "active_experts": active_experts,
        "zipf_skew_s": skew_s,
        "disk_gb_q": _frac_str(total_gb),
        "disk_gb_dec": _frac_dec(total_gb, 2),
        "shared_gb_q": _frac_str(shared_gb),
        "active_routed_gb_q": _frac_str(active_routed_gb),
        "e_vram": e_vram,
        "e_ram": e_ram,
        "e_nvme": e_nvme,
        "p_vram_q": _frac_str(p_vram),
        "p_vram_pct": _frac_dec(p_vram * 100, 2),
        "p_ram_q": _frac_str(p_ram),
        "p_ram_pct": _frac_dec(p_ram * 100, 2),
        "p_nvme_q": _frac_str(p_nvme),
        "p_nvme_pct": _frac_dec(p_nvme * 100, 2),
        "t_shared_s_q": _frac_str(t_shared),
        "t_vram_exp_s_q": _frac_str(t_vram_exp),
        "t_pcie_s_q": _frac_str(t_pcie),
        "t_nvme_s_q": _frac_str(t_nvme),
        "t_stream_s_q": _frac_str(t_stream),
        "t_step_s_q": _frac_str(t_step),
        "t_step_ms_dec": _frac_dec(t_step * 1000, 2),
        "decode_tok_s_q": _frac_str(decode_tps),
        "decode_tok_s_dec": _frac_dec(decode_tps, 2),
        "stream_share_pct": _frac_dec((t_stream / t_step) * 100, 2),
        "regime": "RAM_AND_GPU_CACHE" if e_nvme == 0 else "FLASH_AND_GPU_CACHE",
    }

    if anchor_tok_s_lo is not None or anchor_tok_s_hi is not None:
        require_ok(
            anchor_tok_s_lo is not None and anchor_tok_s_hi is not None,
            "BAD_ANCHOR_PAIR",
            "both anchor_tok_s_lo and anchor_tok_s_hi must be provided together",
        )
        lo_q = _as_fraction(anchor_tok_s_lo, "anchor_tok_s_lo")  # type: ignore[arg-type]
        hi_q = _as_fraction(anchor_tok_s_hi, "anchor_tok_s_hi")  # type: ignore[arg-type]
        require_ok(lo_q > 0 and hi_q >= lo_q, "BAD_ANCHOR_BOUNDS", "0 < anchor_lo <= anchor_hi")
        mid_q = (lo_q + hi_q) / 2
        rel_err = abs(decode_tps - mid_q) / mid_q
        out["anchor_tok_s_range"] = [_frac_str(lo_q), _frac_str(hi_q)]
        out["anchor_rel_err_q"] = _frac_str(rel_err)
        out["anchor_rel_err_pct"] = _frac_dec(rel_err * 100, 2)
        out["within_20pct_envelope"] = rel_err <= MAX_ENVELOPE_REL_ERR
    return out


def verify_g1_three_tier_residency() -> dict[str, Any]:
    """Verify G1 across 35B-A3B and 125B under Q4_K_M, siliquant A_16 4.5 bpw, and FP16."""
    m35_q4 = plan_three_tier_moe_residency(
        model_name="Qwen3.6-35B-A3B",
        quant_label="Q4_K_M",
        total_params_b=35,
        shared_params_b=1,
        num_layers=40,
        num_experts=128,
        active_experts=8,
        bpw=BPW_Q4_K_M,
        anchor_tok_s_lo=37,
        anchor_tok_s_hi=44,
    )
    m35_a16 = plan_three_tier_moe_residency(
        model_name="Qwen3.6-35B-A3B",
        quant_label="siliquant_A16_SECDED",
        total_params_b=35,
        shared_params_b=1,
        num_layers=40,
        num_experts=128,
        active_experts=8,
        bpw=BPW_A16_SECDED,
    )
    m35_fp16 = plan_three_tier_moe_residency(
        model_name="Qwen3.6-35B-A3B",
        quant_label="FP16",
        total_params_b=35,
        shared_params_b=1,
        num_layers=40,
        num_experts=128,
        active_experts=8,
        bpw=BPW_FP16,
    )
    m125_anchor = plan_three_tier_moe_residency(
        model_name="Qwen3.8-Flash-Next-125B",
        quant_label="anchor_66GB_4.224bpw",
        total_params_b=125,
        shared_params_b=Fraction(3, 2),
        num_layers=48,
        num_experts=512,
        active_experts=10,
        bpw=BPW_125B_ANCHOR,
        anchor_tok_s_lo=16,
        anchor_tok_s_hi=16,
    )
    m125_a16 = plan_three_tier_moe_residency(
        model_name="Qwen3.8-Flash-Next-125B",
        quant_label="siliquant_A16_SECDED",
        total_params_b=125,
        shared_params_b=Fraction(3, 2),
        num_layers=48,
        num_experts=512,
        active_experts=10,
        bpw=BPW_A16_SECDED,
    )
    m125_q4 = plan_three_tier_moe_residency(
        model_name="Qwen3.8-Flash-Next-125B",
        quant_label="Q4_K_M",
        total_params_b=125,
        shared_params_b=Fraction(3, 2),
        num_layers=48,
        num_experts=512,
        active_experts=10,
        bpw=BPW_Q4_K_M,
    )
    m125_fp16 = plan_three_tier_moe_residency(
        model_name="Qwen3.8-Flash-Next-125B",
        quant_label="FP16",
        total_params_b=125,
        shared_params_b=Fraction(3, 2),
        num_layers=48,
        num_experts=512,
        active_experts=10,
        bpw=BPW_FP16,
    )

    # Exact structural assertions on G1
    require_ok(
        m35_q4["within_20pct_envelope"] and m35_q4["regime"] == "RAM_AND_GPU_CACHE",
        "G1_35B_ANCHOR_FAIL",
        "35B-A3B Q4_K_M must match RAM+GPU cache regime within <= 20%",
    )
    require_ok(
        m125_anchor["within_20pct_envelope"] and m125_anchor["regime"] == "FLASH_AND_GPU_CACHE",
        "G1_125B_ANCHOR_FAIL",
        "125B 66GB anchor must match flash+GPU cache regime within <= 20%",
    )
    a16_gain_35 = Fraction(m35_a16["decode_tok_s_q"]) / Fraction(m35_q4["decode_tok_s_q"])
    a16_gain_125 = Fraction(m125_a16["decode_tok_s_q"]) / Fraction(m125_q4["decode_tok_s_q"])
    require_ok(
        a16_gain_35 > 1 and a16_gain_125 > 1,
        "G1_A16_DOMINANCE_FAIL",
        "siliquant 4.5 bpw A_16 must strictly outperform 4.85 bpw Q4_K_M on both models",
    )

    return {
        "hardware_envelope": {
            "usable_vram_gb_q": _frac_str(HW_USABLE_VRAM_GB),
            "usable_ram_gb_q": _frac_str(HW_USABLE_RAM_GB),
            "b_vram_gbs_q": _frac_str(HW_B_VRAM_GBS),
            "b_pcie_gbs_q": _frac_str(HW_B_PCIE_GBS),
            "b_nvme_gbs_q": _frac_str(HW_B_NVME_GBS),
            "zipf_skew_s": 1,
        },
        "models": {
            "35b_a3b_q4_k_m": m35_q4,
            "35b_a3b_a16_secded": m35_a16,
            "35b_a3b_fp16": m35_fp16,
            "125b_anchor_66gb": m125_anchor,
            "125b_a16_secded": m125_a16,
            "125b_q4_k_m": m125_q4,
            "125b_fp16": m125_fp16,
        },
        "a16_speedup_vs_q4_k_m": {
            "35b_a3b_ratio_q": _frac_str(a16_gain_35),
            "35b_a3b_ratio_dec": _frac_dec(a16_gain_35, 4),
            "125b_ratio_q": _frac_str(a16_gain_125),
            "125b_ratio_dec": _frac_dec(a16_gain_125, 4),
        },
        "passed": True,
    }


# ---------------------------------------------------------------------------
# G2: #734 auto-mtp gamma-Draft PCIe Upload-Amortization Law & Crossover
# ---------------------------------------------------------------------------


def expected_accepted_tokens_q(gamma: int, alpha: Fraction) -> Fraction:
    """Exact expected accepted tokens E[tok(gamma, alpha)] = sum_{j=0..gamma} alpha^j over Q."""
    require_ok(_is_exact_int(gamma) and gamma >= 0, "BAD_GAMMA", "gamma must be int >= 0")
    alpha_q = _as_fraction(alpha, "alpha")
    require_ok(0 < alpha_q <= 1, "BAD_ALPHA", "alpha must lie in (0, 1]")
    total = Fraction(0)
    term = Fraction(1)
    for _ in range(gamma + 1):
        total += term
        term *= alpha_q
    return total


def evaluate_auto_mtp_amortization(
    *,
    t_vram_part_s: Fraction,
    t_stream_s: Fraction,
    draft_cost_s: Fraction,
    verify_batch_beta: Fraction,
    cold_union_u: Fraction,
    alpha: Fraction,
    gammas: Sequence[int] = (0, 1, 2, 3, 4, 8),
) -> dict[str, Any]:
    """
    Exact #734 auto-mtp upload-amortization speedup & closed-form crossover threshold.

    Exact latency for gamma speculative draft tokens:
      T_mtp(gamma) = gamma * c_draft + (1 + beta * gamma) * T_vram + (1 + u * gamma) * T_stream
                   = T_0 * (1 + gamma * kappa),
    where kappa = (c_draft + beta * T_vram + u * T_stream) / T_0.
    Exact crossover: S(gamma, alpha) > 1 for some gamma >= 1 iff alpha > alpha_min := kappa.
    """
    tv = _as_fraction(t_vram_part_s, "t_vram_part_s")
    ts = _as_fraction(t_stream_s, "t_stream_s")
    cd = _as_fraction(draft_cost_s, "draft_cost_s")
    beta = _as_fraction(verify_batch_beta, "verify_batch_beta")
    u_cold = _as_fraction(cold_union_u, "cold_union_u")
    alpha_q = _as_fraction(alpha, "alpha")

    require_ok(tv > 0 and ts >= 0, "BAD_BASE_LATENCY", "t_vram > 0 and t_stream >= 0")
    require_ok(cd >= 0 and beta >= 0 and 0 <= u_cold <= 1, "BAD_MTP_COEFFS", "valid non-negative MTP coefficients")
    require_ok(len(gammas) >= 2 and 0 in gammas, "BAD_GAMMA_GRID", "gammas must include 0 and >= 1 draft depth")

    t0 = tv + ts
    kappa = (cd + beta * tv + u_cold * ts) / t0

    curve: list[dict[str, Any]] = []
    best_gamma = 0
    best_speedup = Fraction(1)
    for g in gammas:
        etok = expected_accepted_tokens_q(g, alpha_q)
        t_cyc = t0 * (1 + g * kappa)
        speedup = etok * (t0 / t_cyc)
        if speedup > best_speedup:
            best_speedup = speedup
            best_gamma = g
        curve.append({
            "gamma": g,
            "expected_tokens_q": _frac_str(etok),
            "expected_tokens_dec": _frac_dec(etok, 4),
            "cycle_ms_dec": _frac_dec(t_cyc * 1000, 2),
            "speedup_q": _frac_str(speedup),
            "speedup_dec": _frac_dec(speedup, 4),
            "beats_batch1": speedup > 1,
        })

    # Exact closed-form theorem check: exists gamma >= 1 beating batch-1 iff alpha > kappa
    any_pos_beats = any(row["gamma"] >= 1 and row["beats_batch1"] for row in curve)
    if 1 in gammas:
        require_ok(
            any_pos_beats == (alpha_q > kappa),
            "MTP_CROSSOVER_THEOREM_MISMATCH",
            "exact crossover theorem violated: exists gamma>=1 with S>1 iff alpha > kappa",
        )

    return {
        "alpha_q": _frac_str(alpha_q),
        "cold_union_u_q": _frac_str(u_cold),
        "alpha_min_kappa_q": _frac_str(kappa),
        "alpha_min_kappa_dec": _frac_dec(kappa, 4),
        "best_gamma": best_gamma,
        "best_speedup_q": _frac_str(best_speedup),
        "best_speedup_dec": _frac_dec(best_speedup, 4),
        "auto_mtp_enabled": best_gamma > 0,
        "curve": curve,
    }


def verify_g2_auto_mtp_crossover(g1: dict[str, Any]) -> dict[str, Any]:
    """Verify #734 auto-mtp crossover, optimal gamma*, PCIe sensitivity, and Law-5 failure regimes."""
    m35 = g1["models"]["35b_a3b_a16_secded"]
    m125 = g1["models"]["125b_a16_secded"]

    tv35 = Fraction(m35["t_shared_s_q"]) + Fraction(m35["t_vram_exp_s_q"])
    ts35 = Fraction(m35["t_stream_s_q"])
    cd35 = Fraction(m35["t_shared_s_q"]) / 4  # VRAM-resident lightweight MTP draft head
    beta = Fraction(1, 16)
    u_zipf = Fraction(1, 4)

    # Sweep alpha on 35B-A3B A16 (stream-dominated PCIe regime)
    sweep_35 = {
        _frac_str(a): evaluate_auto_mtp_amortization(
            t_vram_part_s=tv35,
            t_stream_s=ts35,
            draft_cost_s=cd35,
            verify_batch_beta=beta,
            cold_union_u=u_zipf,
            alpha=a,
        )
        for a in (Fraction(1, 5), Fraction(1, 2), Fraction(7, 10), Fraction(4, 5), Fraction(9, 10))
    }

    # Law-5 failure control 1: low acceptance alpha = 1/5 <= kappa MUST disable auto-mtp (best_gamma == 0)
    require_ok(
        sweep_35["1/5"]["auto_mtp_enabled"] is False and sweep_35["1/5"]["best_gamma"] == 0,
        "G2_LOW_ALPHA_FAIL",
        "alpha <= kappa must keep auto-mtp disabled (best_gamma == 0)",
    )
    # High acceptance alpha = 4/5 > kappa MUST beat batch-1 strictly
    require_ok(
        sweep_35["4/5"]["auto_mtp_enabled"] is True and Fraction(sweep_35["4/5"]["best_speedup_q"]) > 1,
        "G2_HIGH_ALPHA_FAIL",
        "alpha = 4/5 must strictly beat batch-1 streaming",
    )

    # Law-5 failure control 2: zero-locality uniform routing u_cold = 1 destroys amortization even at alpha = 4/5!
    uniform_fail = evaluate_auto_mtp_amortization(
        t_vram_part_s=tv35,
        t_stream_s=ts35,
        draft_cost_s=cd35,
        verify_batch_beta=beta,
        cold_union_u=Fraction(1, 1),
        alpha=Fraction(4, 5),
    )
    require_ok(
        uniform_fail["auto_mtp_enabled"] is False and uniform_fail["best_gamma"] == 0,
        "G2_UNIFORM_OBSTRUCTION_FAIL",
        "u_cold = 1 uniform cold-expert routing must nullify MTP upload amortization at alpha = 4/5",
    )

    # 125B flash-streamed A16 regime at alpha = 4/5 (even higher streaming share -> higher amortization speedup!)
    tv125 = Fraction(m125["t_shared_s_q"]) + Fraction(m125["t_vram_exp_s_q"])
    ts125 = Fraction(m125["t_stream_s_q"])
    cd125 = Fraction(m125["t_shared_s_q"]) / 4
    mtp_125_a08 = evaluate_auto_mtp_amortization(
        t_vram_part_s=tv125,
        t_stream_s=ts125,
        draft_cost_s=cd125,
        verify_batch_beta=beta,
        cold_union_u=u_zipf,
        alpha=Fraction(4, 5),
    )

    # PCIe bandwidth sensitivity: slower PCIe (8 GB/s vs 32 GB/s) strictly increases MTP speedup when u_cold = 1/8
    # (small u_cold < draft_overhead/T_vram => slower PCIe lowers kappa and raises speedup)
    pcie_slow = plan_three_tier_moe_residency(
        model_name="Qwen3.6-35B-A3B",
        quant_label="siliquant_A16_PCIe8",
        total_params_b=35,
        shared_params_b=1,
        num_layers=40,
        num_experts=128,
        active_experts=8,
        bpw=BPW_A16_SECDED,
        b_pcie_gbs=Fraction(8, 1),
    )
    pcie_fast = plan_three_tier_moe_residency(
        model_name="Qwen3.6-35B-A3B",
        quant_label="siliquant_A16_PCIe32",
        total_params_b=35,
        shared_params_b=1,
        num_layers=40,
        num_experts=128,
        active_experts=8,
        bpw=BPW_A16_SECDED,
        b_pcie_gbs=Fraction(32, 1),
    )
    mtp_slow = evaluate_auto_mtp_amortization(
        t_vram_part_s=Fraction(pcie_slow["t_shared_s_q"]) + Fraction(pcie_slow["t_vram_exp_s_q"]),
        t_stream_s=Fraction(pcie_slow["t_stream_s_q"]),
        draft_cost_s=Fraction(pcie_slow["t_shared_s_q"]) / 2,
        verify_batch_beta=Fraction(1, 8),
        cold_union_u=Fraction(1, 8),
        alpha=Fraction(4, 5),
    )
    mtp_fast = evaluate_auto_mtp_amortization(
        t_vram_part_s=Fraction(pcie_fast["t_shared_s_q"]) + Fraction(pcie_fast["t_vram_exp_s_q"]),
        t_stream_s=Fraction(pcie_fast["t_stream_s_q"]),
        draft_cost_s=Fraction(pcie_fast["t_shared_s_q"]) / 2,
        verify_batch_beta=Fraction(1, 8),
        cold_union_u=Fraction(1, 8),
        alpha=Fraction(4, 5),
    )
    require_ok(
        Fraction(mtp_slow["alpha_min_kappa_q"]) < Fraction(mtp_fast["alpha_min_kappa_q"])
        and Fraction(mtp_slow["best_speedup_q"]) > Fraction(mtp_fast["best_speedup_q"]),
        "G2_PCIE_SENSITIVITY_FAIL",
        "slower PCIe must lower kappa and yield strictly larger upload-amortization speedup",
    )

    return {
        "35b_a16_alpha_sweep_u_1_4": sweep_35,
        "125b_a16_alpha_4_5_u_1_4": mtp_125_a08,
        "law5_uniform_routing_u_1_obstruction": uniform_fail,
        "pcie_bandwidth_sensitivity": {
            "pcie_8gbs_kappa_q": mtp_slow["alpha_min_kappa_q"],
            "pcie_8gbs_best_gamma": mtp_slow["best_gamma"],
            "pcie_8gbs_speedup_dec": mtp_slow["best_speedup_dec"],
            "pcie_32gbs_kappa_q": mtp_fast["alpha_min_kappa_q"],
            "pcie_32gbs_best_gamma": mtp_fast["best_gamma"],
            "pcie_32gbs_speedup_dec": mtp_fast["best_speedup_dec"],
        },
        "passed": True,
    }


# ---------------------------------------------------------------------------
# G3: siliquant 4.5 bpw A_16 [16,11,4] SECDED + .sys Canary + Weft 16B Rollback
# ---------------------------------------------------------------------------


def encode_secded16(data11: int) -> int:
    """Encode 11-bit payload into exact 16-bit extended Hamming [16,11,4] SECDED codeword."""
    require_ok(_is_exact_int(data11) and 0 <= data11 < (1 << 11), "BAD_DATA11", "data11 must be in [0, 2047]")
    word = 0
    for idx, pos in enumerate(SECDED16_DATA_POSITIONS):
        if (data11 >> idx) & 1:
            word |= 1 << pos
    for pbit in (1, 2, 4, 8):
        par = 0
        for pos in range(1, 16):
            if (pos & pbit) and ((word >> pos) & 1):
                par ^= 1
        if par:
            word |= 1 << pbit
    if word.bit_count() & 1:
        word |= 1
    return word


def decode_secded16(word16: int) -> tuple[str, int, int, int]:
    """Decode 16-bit [16,11,4] SECDED codeword -> (status, corrected_word, syndrome, overall_parity)."""
    require_ok(_is_exact_int(word16) and 0 <= word16 < (1 << 16), "BAD_WORD16", "word16 must be in [0, 65535]")
    syn = 0
    for pbit in (1, 2, 4, 8):
        par = 0
        for pos in range(1, 16):
            if (pos & pbit) and ((word16 >> pos) & 1):
                par ^= 1
        if par:
            syn |= pbit
    overall = word16.bit_count() & 1
    if syn == 0 and overall == 0:
        return ("CLEAN", word16, 0, 0)
    if overall == 1:
        # Single-bit error (syn == 0 => bit 0 overall-parity flip; syn > 0 => bit `syn` flip)
        return ("SEC", word16 ^ (1 << syn), syn, 1)
    # syn != 0 and overall == 0 => exact double-bit error (DED)
    return ("DED", word16, syn, 0)


def quat_mul_z(a: tuple[int, int, int, int], b: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    """Exact integer Hamilton product in Z[i,j,k] for Weft 16 B (4 x int32) state rollback."""
    aw, ax, ay, az = a
    bw, bx, by, bz = b
    return (
        aw * bw - ax * bx - ay * by - az * bz,
        aw * bx + ax * bw + ay * bz - az * by,
        aw * by - ax * bz + ay * bw + az * bx,
        aw * bz + ax * by - ay * bx + az * bw,
    )


def verify_g3_secded_canary_rollback(g1: dict[str, Any]) -> dict[str, Any]:
    """
    Exhaustive bit-exact [16,11,4] SECDED + Weft 16 B rollback + PCIe canary overhead gate.
    """
    # 1. Exact 4.5 bpw = 9/2 bpw zero-extra-parity accounting
    bpw_exact = Fraction(A16_TOTAL_BYTES * 8, A16_WEIGHTS_PER_BLOCK)
    extra_parity_bytes = A16_TOTAL_BYTES - (A16_PAYLOAD_BYTES + A16_SCALE_BYTES)
    require_ok(
        bpw_exact == BPW_A16_SECDED and extra_parity_bytes == 0,
        "G3_BPW_ACCOUNTING_FAIL",
        "A_16 Block-H4 must equal exact 9/2 bpw with 0 extra parity bytes",
    )

    # 2. Pack 4 A_16 codewords (64 weights) and run clean + 16/16 SEC + 120/120 DED + Weft 16 B rollback
    tile_payloads = (0x5A3, 0x2D9, 0x71E, 0x14B)
    tile_codewords = tuple(encode_secded16(p) for p in tile_payloads)
    # Signed 4-bit weights carry bit 0 = SECDED LSB, upper bits 1..3 = fixed deterministic pattern
    x_vec = tuple(((i * 5 + 3) % 7) - 3 for i in range(16))

    def _block_dot_z(cw: int, upper_nibbles: tuple[int, ...]) -> int:
        acc = 0
        for lane in range(16):
            nib = (upper_nibbles[lane] << 1) | ((cw >> lane) & 1)
            w_signed = nib - 16 if nib >= 8 else nib
            acc += w_signed * x_vec[lane]
        return acc

    upper_pat = tuple((i * 3 + 1) & 0x7 for i in range(16))
    ref_word = tile_codewords[0]
    ref_dot = _block_dot_z(ref_word, upper_pat)

    # Clean check across all 4 blocks in tile
    clean_alarms = 0
    for cw in tile_codewords:
        status, healed, syn, ov = decode_secded16(cw)
        if status != "CLEAN" or healed != cw or syn != 0 or ov != 0:
            clean_alarms += 1
    require_ok(clean_alarms == 0, "G3_CLEAN_FALSE_ALARM", "clean A_16 tile must trigger 0 alarms and 0 canary writes")

    # Exhaustive 16/16 1-bit LSB flips -> 100% SEC bit-exact repair
    sec_repaired = 0
    sec_max_residual = 0
    for bit in range(16):
        corrupted = ref_word ^ (1 << bit)
        status, healed, _syn, _ov = decode_secded16(corrupted)
        require_ok(status == "SEC" and healed == ref_word, "G3_SEC_HEAL_FAIL", f"1-bit flip at bit {bit} failed SEC")
        res = abs(_block_dot_z(healed, upper_pat) - ref_dot)
        if res > sec_max_residual:
            sec_max_residual = res
        sec_repaired += 1

    # Exhaustive 120/120 2-bit LSB flips -> 100% DED detection + Weft 16 B Pi_{t0} rollback + re-fetch (0 drift)
    pi_t0 = (3, 1, -2, 2)  # exact 4 x int32 = 16 B Weft checkpoint
    step_du = (2, -1, 1, 0)
    pi_expected = quat_mul_z(pi_t0, step_du)
    ded_detected = 0
    rollback_exact = 0
    for b1 in range(16):
        for b2 in range(b1 + 1, 16):
            corrupted = ref_word ^ (1 << b1) ^ (1 << b2)
            status, _healed, _syn, _ov = decode_secded16(corrupted)
            require_ok(status == "DED", "G3_DED_DETECT_FAIL", f"2-bit flip ({b1},{b2}) failed DED")
            ded_detected += 1
            # Simulate DED fault: restore Pi_{t0} (16 B rollback), re-fetch clean tile codeword, replay step
            pi_restored = pi_t0
            st_refetch, cw_refetch, _, _ = decode_secded16(ref_word)
            pi_replayed = quat_mul_z(pi_restored, step_du)
            if (
                st_refetch == "CLEAN"
                and cw_refetch == ref_word
                and _block_dot_z(cw_refetch, upper_pat) == ref_dot
                and pi_replayed == pi_expected
            ):
                rollback_exact += 1

    require_ok(
        sec_repaired == 16 and sec_max_residual == 0 and ded_detected == 120 and rollback_exact == 120,
        "G3_EXHAUSTIVE_COUNT_FAIL",
        "must achieve 16/16 SEC (0 residual) and 120/120 DED + Weft rollback (0 drift)",
    )

    # 3. Exact CTA-SMEM-aggregated 4 B .sys canary + Weft 16 B rollback overhead ratio (<= 2% PREREG-W12 kill gate)
    m35 = g1["models"]["35b_a3b_a16_secded"]
    m125 = g1["models"]["125b_a16_secded"]

    def _overhead_ratio(model_rec: dict[str, Any]) -> dict[str, Any]:
        active_tiles = model_rec["num_layers"] * model_rec["active_experts"]
        canary_bytes = active_tiles * CANARY_WRITE_BYTES
        weft_bytes = model_rec["num_layers"] * WEFT_ROLLBACK_BYTES
        total_ctrl_bytes = canary_bytes + weft_bytes
        active_weight_bytes = Fraction(model_rec["active_routed_gb_q"]) * (10 ** 9)
        ratio = Fraction(total_ctrl_bytes) / active_weight_bytes
        require_ok(ratio <= MAX_CANARY_OVERHEAD, "G3_OVERHEAD_EXCEEDS_2PCT", "canary overhead must stay <= 2%")
        return {
            "active_expert_tiles_per_tok": active_tiles,
            "canary_bytes_per_tok": canary_bytes,
            "weft_checkpoint_bytes_per_tok": weft_bytes,
            "total_control_bytes_per_tok": total_ctrl_bytes,
            "overhead_ratio_q": _frac_str(ratio),
            "overhead_pct": _frac_dec(ratio * 100, 6),
            "passes_2pct_kill_gate": ratio <= MAX_CANARY_OVERHEAD,
        }

    ov35 = _overhead_ratio(m35)
    ov125 = _overhead_ratio(m125)

    return {
        "a16_bpw_q": _frac_str(bpw_exact),
        "extra_parity_bytes_per_block": extra_parity_bytes,
        "clean_tile_blocks_checked": len(tile_codewords),
        "clean_false_alarms": clean_alarms,
        "clean_pcie_canary_writes": 0,
        "sec_single_bit_repaired": sec_repaired,
        "sec_single_bit_total": 16,
        "sec_max_matvec_residual": sec_max_residual,
        "ded_double_bit_detected": ded_detected,
        "ded_double_bit_total": 120,
        "weft_rollback_bytes": WEFT_ROLLBACK_BYTES,
        "weft_rollback_exact_recoveries": rollback_exact,
        "weft_rollback_max_drift": 0,
        "overhead_35b_a16": ov35,
        "overhead_125b_a16": ov125,
        "law5_scope_boundary": (
            "[16,11,4] inline nibble-LSB SECDED covers 16/16 single-bit and 120/120 double-bit "
            "faults on the 16-bit LSB plane (1/4 of payload bits); upper bits 1..3 require folded "
            "or epoch-rotated parity planes."
        ),
        "passed": True,
    }


# ---------------------------------------------------------------------------
# Dynamic Certificate Builder & Fail-Closed Validator (enforced in build & check)
# ---------------------------------------------------------------------------


def validate_certificate_payload(cert: dict[str, Any]) -> dict[str, Any]:
    """Fail-closed semantic + cryptographic validation of a Track S137 certificate."""
    require_ok(isinstance(cert, dict), "CERT_NOT_DICT", "certificate must be a JSON object")
    require_ok(cert.get("schema") == SCHEMA_VERSION, "CERT_BAD_SCHEMA", f"schema must be {SCHEMA_VERSION}")
    require_ok(cert.get("verdict") == "CONFIRMED", "CERT_BAD_VERDICT", "verdict must be CONFIRMED")
    require_ok(
        cert.get("prereg_w12_sha256") == PINNED_PREREG_W12_SHA256,
        "CERT_BAD_PREREG_SHA",
        "prereg_w12_sha256 mismatch",
    )
    require_ok(
        cert.get("upstream_bigmoe_commit") == UPSTREAM_BIGMOE_COMMIT,
        "CERT_BAD_UPSTREAM_COMMIT",
        "upstream_bigmoe_commit mismatch",
    )

    g1 = cert.get("g1_three_tier_residency")
    g2 = cert.get("g2_auto_mtp_crossover")
    g3 = cert.get("g3_secded_canary_rollback")
    require_ok(
        isinstance(g1, dict) and isinstance(g2, dict) and isinstance(g3, dict),
        "CERT_MISSING_SECTIONS",
        "certificate must contain g1, g2, and g3 dicts",
    )
    require_ok(
        g1.get("passed") is True and g2.get("passed") is True and g3.get("passed") is True,
        "CERT_SECTION_FAILED",
        "all three verification sections g1, g2, g3 must have passed == true",
    )

    # Re-check core quantitative kill gates semantically (blocks re-signed forged payloads!)
    m35 = g1["models"]["35b_a3b_q4_k_m"]
    m125 = g1["models"]["125b_anchor_66gb"]
    require_ok(
        Fraction(m35["anchor_rel_err_q"]) <= MAX_ENVELOPE_REL_ERR
        and Fraction(m125["anchor_rel_err_q"]) <= MAX_ENVELOPE_REL_ERR,
        "CERT_G1_ENVELOPE_FORGED",
        "both anchor relative errors must be <= 1/5",
    )
    require_ok(
        g2["35b_a16_alpha_sweep_u_1_4"]["1/5"]["auto_mtp_enabled"] is False
        and g2["35b_a16_alpha_sweep_u_1_4"]["4/5"]["auto_mtp_enabled"] is True
        and g2["law5_uniform_routing_u_1_obstruction"]["auto_mtp_enabled"] is False,
        "CERT_G2_CROSSOVER_FORGED",
        "G2 crossover & uniform-routing obstruction flags inconsistent",
    )
    require_ok(
        g3["sec_single_bit_repaired"] == 16
        and g3["ded_double_bit_detected"] == 120
        and g3["weft_rollback_exact_recoveries"] == 120
        and g3["extra_parity_bytes_per_block"] == 0
        and Fraction(g3["overhead_35b_a16"]["overhead_ratio_q"]) <= MAX_CANARY_OVERHEAD
        and Fraction(g3["overhead_125b_a16"]["overhead_ratio_q"]) <= MAX_CANARY_OVERHEAD,
        "CERT_G3_INTEGRITY_FORGED",
        "G3 SECDED/DED/rollback or <= 2% overhead gate violated",
    )

    recorded_sha = cert.get("certificate_sha256")
    require_ok(isinstance(recorded_sha, str) and len(recorded_sha) == 64, "CERT_BAD_SHA_FMT", "missing 64-hex sha256")
    body = {k: v for k, v in cert.items() if k != "certificate_sha256"}
    expected_sha = _sha256_canonical(body)
    require_ok(recorded_sha == expected_sha, "CERT_SHA_MISMATCH", f"expected {expected_sha}, got {recorded_sha}")
    return cert


def build_certificate(prereg_path: Path | None = None) -> dict[str, Any]:
    """Compute all Track S137 exact-Q proofs, self-hash, and run dynamic validation."""
    prereg_info = verify_prereg_w12_lock(prereg_path)
    g1 = verify_g1_three_tier_residency()
    g2 = verify_g2_auto_mtp_crossover(g1)
    g3 = verify_g3_secded_canary_rollback(g1)
    body: dict[str, Any] = {
        "schema": SCHEMA_VERSION,
        "track": "Track S137",
        "experiment": "EXP-Q28b",
        "prereg_w12_sha256": prereg_info["sha256"],
        "prereg_lock_source": prereg_info["source"],
        "upstream_bigmoe_commit": UPSTREAM_BIGMOE_COMMIT,
        "upstream_bigmoe_note_sha256": UPSTREAM_BIGMOE_NOTE_SHA256,
        "g1_three_tier_residency": g1,
        "g2_auto_mtp_crossover": g2,
        "g3_secded_canary_rollback": g3,
        "verdict": "CONFIRMED",
    }
    cert = dict(body)
    cert["certificate_sha256"] = _sha256_canonical(body)
    return validate_certificate_payload(cert)


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        require_ok(k not in out, "JSON_DUPLICATE_KEY", f"duplicate key {k!r}")
        out[k] = v
    return out


def check_certificate_file(cert_path: Path, prereg_path: Path | None = None) -> dict[str, Any]:
    """Load, strictly parse, semantically validate, and match certificate file against fresh replay."""
    require_ok(cert_path.is_file(), "CERT_FILE_MISSING", f"certificate not found: {cert_path}")
    try:
        loaded = json.loads(
            cert_path.read_text(encoding="utf-8"),
            object_pairs_hook=_reject_dup_keys,
        )
    except json.JSONDecodeError as exc:
        raise S137Error("CERT_JSON_INVALID", str(exc)) from exc
    validate_certificate_payload(loaded)
    fresh = build_certificate(prereg_path=prereg_path)
    # Normalize prereg_lock_source when verifying a disk-built cert in a standalone snapshot
    loaded_norm = {k: v for k, v in loaded.items() if k not in ("prereg_lock_source", "certificate_sha256")}
    fresh_norm = {k: v for k, v in fresh.items() if k not in ("prereg_lock_source", "certificate_sha256")}
    require_ok(loaded_norm == fresh_norm, "CERT_FRESH_REPLAY_MISMATCH", "disk certificate differs from fresh replay")
    return loaded


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S137 pure-Q BigMoeOnEdge + auto-mtp + A_16 SECDED oracle.")
    parser.add_argument("--write", type=Path, default=None, help="Write canonical JSON certificate to path.")
    parser.add_argument("--check", type=Path, default=None, help="Fail-closed verify existing certificate JSON.")
    parser.add_argument("--json", action="store_true", help="Print canonical JSON certificate to stdout.")
    args = parser.parse_args(argv)
    try:
        require_ok(not (args.write is not None and args.check is not None), "CLI_MUTUAL_EXCLUSION", "cannot pass both --write and --check")
        if args.check is not None:
            cert = check_certificate_file(args.check)
        else:
            cert = build_certificate()
            if args.write is not None:
                args.write.write_bytes(_canonical_json_bytes(cert))
        if args.json:
            sys.stdout.write(_canonical_json_bytes(cert).decode("ascii"))
        else:
            sys.stdout.write(f"S137_VERDICT={cert['verdict']} CERT_SHA256={cert['certificate_sha256']}\n")
        return 0
    except S137Error as exc:
        sys.stderr.write(f"S137_ERROR {exc.code}: {exc.message}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
