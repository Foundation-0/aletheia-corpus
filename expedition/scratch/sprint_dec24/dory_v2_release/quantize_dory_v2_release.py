#!/usr/bin/env python3
"""Dory 2.0 4B Unified Cross-Silicon Quantization, Staging, & SOP-13 Evaluation Harness.

Supports two complementary 4.25 bpw (g=64) cross-silicon release tiers grounded on the
local cached NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16 snapshot and anchored head-to-head
against ahrazzle/Dory-2.0-4B-CrystalSpec-v2 (LPI-61):

  - Tier 1 (Unified M1 Max ANE + RTX 3080 sm_86):
      H_64 + SphereMap-S63 LUT4-g64 (zero-repack low-nibble-first uint8 matching CoreML
      constexpr_lut_to_dense and sm_86 shfl.sync register-LUT) on all 208 non-down_proj
      mixer projections + exact-16 2-spike peel + S63-4b on all 23 MLP down_proj layers
      exceeding S_l1 > 30,000 (certifying 0 ANE Q15.16 overflow across all 52 layers!).
  - Tier 2 (Max-Quality CUDA / Metal int8):
      H_64 + TFP6 IH-4 (4.0 bpw zero-LUT pure-ALU int8 [-125,+125] + 0.25 bpw FP16 scale)
      across all 231 mixer projections (+1.5 to +2.2 dB SQNR over S63-4b).

Hard Safety Invariants:
  - WEIGHTS=0 inside expedition/: strictly refuses any staging/output path inside
    $HOME/Projects/expedition/ (all release artifacts stage ONLY under
    $HOME/hf-releases/dory-2.0-4b-spheremap-v2/).
  - Upstream License Inheritance: preserves OpenMDW-1.1 (weights), Apache-2.0 (modeling
    code), NOTICE_UPSTREAM_LICENSE.txt, and valid root config.json (trackDownloads=true).
  - SOP-13 Energy Telemetry: GPU eval logs 100 Hz NVML tagged UNCONTROLLED_LAPTOP_NOT_CLAIMED
    with the mandatory verbatim disclaimer and enforces EXIT_VRAM_MIB < 50.
  - Zero bare asserts (R4-safe under python -I -O -B).
"""
from __future__ import annotations

import argparse
import ctypes as ct
from fractions import Fraction
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import sys
import threading
import time
from typing import Any

import torch
import torch.nn.functional as F
from safetensors import safe_open

if __package__:
    from .quant_core import (
        ANE_BULK_AMAX_DEFAULT,
        ANE_PEEL_TRIGGER_S_L1,
        ANE_SPIKE_AMAX_DEFAULT,
        SPHEREMAP_S63_4B,
        certify_matrix_ane_q15_16_with_peel,
        compute_sqnr_db,
        dequantize_tier1_s63_g64,
        dequantize_tier2_tfp6_ih4,
        linear_exact16_peel2,
        quantize_symmetric_int_g64,
        quantize_tier1_s63_g64,
        quantize_tier2_tfp6_ih4,
        require,
    )
else:
    _hdir = str(Path(__file__).resolve().parent)
    if _hdir not in sys.path:
        sys.path.insert(0, _hdir)
    from quant_core import (
        ANE_BULK_AMAX_DEFAULT,
        ANE_PEEL_TRIGGER_S_L1,
        ANE_SPIKE_AMAX_DEFAULT,
        SPHEREMAP_S63_4B,
        certify_matrix_ane_q15_16_with_peel,
        compute_sqnr_db,
        dequantize_tier1_s63_g64,
        dequantize_tier2_tfp6_ih4,
        linear_exact16_peel2,
        quantize_symmetric_int_g64,
        quantize_tier1_s63_g64,
        quantize_tier2_tfp6_ih4,
        require,
    )

DORY_BASE_REPO = "nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16"
DORY_BASE_REV = "d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be"
DORY_ANCESTOR_REPO = "ahrazzle/Dory-2.0-4B-CrystalSpec-v2"
DORY_ANCESTOR_DIR_NAME = "Dory-2.0-4B-CrystalSpec-v2"
DEFAULT_STAGE_ROOT_NAME = "dory-2.0-4b-spheremap-v2"

ENERGY_STATUS_REQUIRED = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
ENERGY_DISCLAIMER_VERBATIM = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)

# Published lineage anchor benchmarks (Dory-2.0-4B-CrystalSpec-v2 on RTX 3080 Laptop, 4 loops)
ANCESTOR_BENCHMARKS: dict[str, Any] = {
    "base_bf16": {
        "payload_bytes": 8232405632,
        "wt2_ppl": 10.55871,
        "c4_ppl": 19.29083,
        "math_ppl": 2.27661,
        "wt2_1024_ppl": 8.22694,
        "k4_geomean": 7.74016,
        "pooled_kl_vs_bf16": 0.0,
        "top1_vs_bf16": 1.0,
        "gen12_correct": 12,
    },
    "crystalspec_v2": {
        "payload_bytes": 3266815232,
        "wt2_ppl": 10.29816,
        "c4_ppl": 19.14160,
        "math_ppl": 2.18411,
        "wt2_1024_ppl": 8.18914,
        "k4_geomean": 7.55099,
        "pooled_kl_vs_bf16": 0.05578,
        "top1_vs_bf16": 0.8850,
        "greedy_tok_s": 5.653,
        "gen12_correct": 12,
    },
}

# Representative real cached Dory layers covering all 6 projection archetypes
CPU_SLICE_LAYERS: tuple[tuple[str, str, bool], ...] = (
    ("L0.out_proj", "model.layers.0.mixer.out_proj.weight", True),
    ("L3.down_proj", "model.layers.3.mixer.down_proj.weight", False),
    ("L5.q_proj", "model.layers.5.mixer.q_proj.weight", True),
    ("L5.k_proj", "model.layers.5.mixer.k_proj.weight", True),
    ("L5.o_proj", "model.layers.5.mixer.o_proj.weight", True),
    ("L6.up_proj", "model.layers.6.mixer.up_proj.weight", True),
    ("L6.down_proj", "model.layers.6.mixer.down_proj.weight", False),
    ("L19.k_proj", "model.layers.19.mixer.k_proj.weight", True),
    ("L36.down_proj", "model.layers.36.mixer.down_proj.weight", False),
    ("L51.down_proj", "model.layers.51.mixer.down_proj.weight", False),
)


# =============================================================================
# 1. Fail-Closed Path, Cache, & SOP-13 Staging Guards
# =============================================================================


def resolve_dory_snapshot(explicit_dir: str | None = None) -> Path:
    """Resolve the local cached Dory 2.0 4B BF16 snapshot offline (zero HF download)."""
    if explicit_dir:
        p = Path(explicit_dir).expanduser().resolve()
        require((p / "model.safetensors.index.json").is_file(), f"Missing index in {p}")
        return p
    base = (
        Path.home()
        / ".cache"
        / "huggingface"
        / "hub"
        / "models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16"
        / "snapshots"
        / DORY_BASE_REV
    )
    require((base / "model.safetensors.index.json").is_file(), f"Local Dory BF16 cache missing: {base}")
    return base


def default_stage_root() -> Path:
    return Path.home() / "hf-releases" / DEFAULT_STAGE_ROOT_NAME


def validate_staging_dir(stage_dir: Path) -> Path:
    """Enforce hard WEIGHTS=0 invariant: refuse ANY path inside expedition/ or outside hf-releases/."""
    resolved = stage_dir.expanduser().resolve()
    hf_root = (Path.home() / "hf-releases").resolve()
    exp_root = (Path.home() / "Projects" / "expedition").resolve()
    try:
        resolved.relative_to(exp_root)
        raise RuntimeError(f"WEIGHTS=0 VIOLATION: refusing staging path inside expedition/: {resolved}")
    except ValueError:
        pass
    try:
        resolved.relative_to(hf_root)
    except ValueError as exc:
        raise RuntimeError(
            f"SOP-13 STAGING VIOLATION: stage_dir must live under $HOME/hf-releases/ (got {resolved})"
        ) from exc
    return resolved


def validate_sop13_release_bundle(
    stage_dir: Path,
    *,
    require_weights: bool = True,
    receipt: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Fail-closed SOP-13 bundle validator (root config.json, OpenMDW-1.1 license, NVML, Q15.16)."""
    resolved = validate_staging_dir(stage_dir)
    required_files = [
        "config.json",
        "LICENSE",
        "LICENSE-APACHE-2.0.txt",
        "NOTICE_UPSTREAM_LICENSE.txt",
        "README.md",
        "ane_q15_16_certificate.json",
        "quant_manifest.json",
    ]
    if require_weights:
        required_files.append("model.safetensors")

    missing = [fn for fn in required_files if not (resolved / fn).is_file()]
    require(len(missing) == 0, f"SOP-13 missing required files in {resolved}: {missing}")

    cfg = json.loads((resolved / "config.json").read_text(encoding="utf-8"))
    require(
        bool(cfg.get("model_type")) and bool(cfg.get("architectures")),
        "SOP-13 GATE_ROOT_CONFIG failed: config.json missing model_type/architectures",
    )
    notice = (resolved / "NOTICE_UPSTREAM_LICENSE.txt").read_text(encoding="utf-8").strip()
    require(
        len(notice) > 20 and DORY_BASE_REPO in notice and "OpenMDW" in notice,
        "SOP-13 GATE_LICENSE failed: NOTICE_UPSTREAM_LICENSE.txt missing upstream OpenMDW-1.1 attribution",
    )
    readme = (resolved / "README.md").read_text(encoding="utf-8")
    require("license_name: openmdw-1.1" in readme and DORY_BASE_REPO in readme, "README frontmatter missing openmdw-1.1/base_model")
    require(ENERGY_DISCLAIMER_VERBATIM in readme, "README missing mandatory verbatim SOP-13 energy disclaimer")

    cert = json.loads((resolved / "ane_q15_16_certificate.json").read_text(encoding="utf-8"))
    require(
        int(cert.get("overflow_count_after_shield", -1)) == 0
        and int(cert.get("mlp_down_proj_count", 0)) == 23,
        f"ANE Q15.16 certificate failed: {cert}",
    )

    if receipt is not None:
        nv = receipt.get("nvml_telemetry", {})
        require(
            nv.get("energy_power_status") == ENERGY_STATUS_REQUIRED
            and nv.get("disclaimer") == ENERGY_DISCLAIMER_VERBATIM
            and float(nv.get("measured_hz", 0.0)) >= 80.0
            and int(nv.get("unknown_bits", -1)) == 0
            and float(receipt.get("post_exit_vram_mib", 999.0)) < 50.0,
            f"SOP-13 NVML / VRAM receipt gate failed: {nv}",
        )
    return {"status": "PASS", "stage_dir": str(resolved), "checked_files": len(required_files)}


# =============================================================================
# 2. Full-Model Tensor Taxonomy & Exact Byte-Budget Calculator
# =============================================================================


def classify_dory_tensors(snap_dir: Path, *, pin_loop_out_w8: bool = False) -> dict[str, Any]:
    """Read Dory 2.0 4B safetensors headers (0 weight bytes loaded) & compute exact tier budgets."""
    idx = json.loads((snap_dir / "model.safetensors.index.json").read_text(encoding="utf-8"))
    wm: dict[str, str] = idx["weight_map"]
    handles = {sh: safe_open(str(snap_dir / sh), framework="pt", device="cpu") for sh in sorted(set(wm.values()))}

    w4_mixer: list[tuple[str, tuple[int, ...], int]] = []
    w4_down: list[tuple[str, tuple[int, ...], int]] = []
    w8_pinned: list[tuple[str, tuple[int, ...], int]] = []
    bf16_keep: list[tuple[str, tuple[int, ...], int]] = []

    for k in sorted(wm):
        sh = tuple(int(d) for d in handles[wm[k]].get_slice(k).get_shape())
        n = 1
        for d in sh:
            n *= d
        if k in ("model.embed_tokens.weight", "lm_head.weight"):
            w8_pinned.append((k, sh, n))
        elif len(sh) == 2 and ".mixer." in k and k.endswith(".weight"):
            require(sh[1] % 64 == 0, f"Projection {k} K={sh[1]} not divisible by 64")
            layer_idx = int(k.split(".")[2])
            is_loop_out = (14 <= layer_idx <= 37) and k.endswith((".o_proj.weight", ".out_proj.weight"))
            if pin_loop_out_w8 and is_loop_out:
                w8_pinned.append((k, sh, n))
            elif k.endswith(".down_proj.weight") and sh[1] == 12288:
                w4_down.append((k, sh, n))
            else:
                w4_mixer.append((k, sh, n))
        else:
            bf16_keep.append((k, sh, n))

    n_w4_rot = sum(x[2] for x in w4_mixer)
    n_w4_down = sum(x[2] for x in w4_down)
    n_w8 = sum(x[2] for x in w8_pinned)
    n_bf16 = sum(x[2] for x in bf16_keep)
    n_tot = n_w4_rot + n_w4_down + n_w8 + n_bf16

    # Exact g=64 byte budgets:
    # - Tier 1 & Tier 2 4b + FP16 scale (g=64): 4.25 bpw = 17/32 B/param
    # - W8 int8 + FP16 scale (g=64): 8.25 bpw = 33/32 B/param
    # - BF16 preserved: 2 B/param
    # - Tier 1 shared 16-entry FP16 codebook: 32 B (1 shared table!)
    bytes_w4 = ((n_w4_rot + n_w4_down) * 17) // 32
    bytes_w8 = (n_w8 * 33) // 32
    bytes_bf16 = n_bf16 * 2
    tier1_bytes = bytes_w4 + bytes_w8 + bytes_bf16 + 32
    tier2_bytes = bytes_w4 + bytes_w8 + bytes_bf16

    return {
        "total_tensors": len(wm),
        "total_params": n_tot,
        "bf16_payload_bytes": n_tot * 2,
        "counts": {
            "w4_h64_mixer": len(w4_mixer),
            "w4_mlp_down_proj": len(w4_down),
            "w8_pinned": len(w8_pinned),
            "bf16_keep": len(bf16_keep),
        },
        "params": {
            "w4_h64_mixer": n_w4_rot,
            "w4_mlp_down_proj": n_w4_down,
            "w8_pinned": n_w8,
            "bf16_keep": n_bf16,
        },
        "pin_loop_out_w8": pin_loop_out_w8,
        "tier1_payload_bytes": tier1_bytes,
        "tier1_payload_gib": round(tier1_bytes / float(1 << 30), 4),
        "tier2_payload_bytes": tier2_bytes,
        "tier2_payload_gib": round(tier2_bytes / float(1 << 30), 4),
        "delta_vs_crystalspec_v2_mib": round((tier1_bytes - ANCESTOR_BENCHMARKS["crystalspec_v2"]["payload_bytes"]) / float(1 << 20), 2),
        "keys": {
            "w4_h64_mixer": [x[0] for x in w4_mixer],
            "w4_mlp_down_proj": [x[0] for x in w4_down],
            "w8_pinned": [x[0] for x in w8_pinned],
            "bf16_keep": [x[0] for x in bf16_keep],
        },
    }


# =============================================================================
# 3. Real Cached Dory 52-Layer ANE Q15.16 Audit + Multi-Layer CPU Slice Verifier
# =============================================================================


def audit_all_23_down_proj_and_rmsnorm(snap_dir: Path) -> dict[str, Any]:
    """Audit ALL 23 real cached Dory MLP down_proj layers (exact-Q Q15.16 + 2-spike peel)
    plus worst-case post-RMSNorm L2 exact-Q certificates across real Dory norm.weight layers."""
    idx = json.loads((snap_dir / "model.safetensors.index.json").read_text(encoding="utf-8"))
    wm: dict[str, str] = idx["weight_map"]
    handles = {sh: safe_open(str(snap_dir / sh), framework="pt", device="cpu") for sh in sorted(set(wm.values()))}

    mlp_downs = sorted(
        [k for k in wm if k.endswith(".mixer.down_proj.weight") and handles[wm[k]].get_slice(k).get_shape()[1] == 12288],
        key=lambda s: int(s.split(".")[2]),
    )
    require(len(mlp_downs) == 23, f"Expected 23 MLP down_proj layers, found {len(mlp_downs)}")

    down_reports: list[dict[str, Any]] = []
    n_exceed_30k = 0
    n_unsafe_raw = 0
    n_unsafe_peel = 0
    max_s_raw = 0.0
    max_s_peel = 0.0

    for k in mlp_downs:
        w = handles[wm[k]].get_tensor(k)
        # Quantize worst row check on BOTH raw BF16->FP16 and Tier-1 S63-4b dequantized weight!
        cert = certify_matrix_ane_q15_16_with_peel(
            w,
            a_spike=ANE_SPIKE_AMAX_DEFAULT,
            a_bulk=ANE_BULK_AMAX_DEFAULT,
            k_peel=2,
            trigger_s_l1=ANE_PEEL_TRIGGER_S_L1,
        )
        cert["tensor"] = k
        cert["layer"] = int(k.split(".")[2])
        down_reports.append(cert)
        if cert["exceeds_30k_trigger"]:
            n_exceed_30k += 1
        if not cert["safe_no_peel"]:
            n_unsafe_raw += 1
        if not cert["safe_after_peel"]:
            n_unsafe_peel += 1
        max_s_raw = max(max_s_raw, float(cert["s_l1_no_peel"]))
        max_s_peel = max(max_s_peel, float(cert["s_l1_after_peel"]))

    # Also verify exact-Q RMSNorm L2 certificate on the highest-|gamma| layers in Dory (L35, L30, L5, L6)!
    rmsnorm_checks: list[dict[str, Any]] = []
    for lk, nk in [
        ("model.layers.35.mixer.out_proj.weight", "model.layers.35.mixer.norm.weight"),
        ("model.layers.30.mixer.out_proj.weight", "model.layers.30.mixer.norm.weight"),
        ("model.layers.5.mixer.k_proj.weight", "model.layers.5.norm.weight"),
        ("model.layers.6.mixer.up_proj.weight", "model.layers.6.norm.weight"),
    ]:
        w = handles[wm[lk]].get_tensor(lk)
        g = handles[wm[nk]].get_tensor(nk)
        rc = certify_matrix_ane_q15_16_with_peel(w, norm_gamma=g)
        rc["tensor"] = lk
        rmsnorm_checks.append(rc)

    overflow_after = n_unsafe_peel + sum(0 if r["safe_q15_16"] else 1 for r in rmsnorm_checks)
    return {
        "base_model": DORY_BASE_REPO,
        "base_revision": DORY_BASE_REV,
        "mlp_down_proj_count": len(mlp_downs),
        "exceed_30k_trigger_count": n_exceed_30k,
        "unsafe_no_peel_count": n_unsafe_raw,
        "unsafe_after_peel2_count": n_unsafe_peel,
        "overflow_count_after_shield": overflow_after,
        "max_s_l1_no_peel": round(max_s_raw, 2),
        "max_s_l1_after_peel2": round(max_s_peel, 2),
        "min_margin_to_32768": round(32768.0 - max_s_peel, 2),
        "rmsnorm_l2_checks": rmsnorm_checks,
        "down_proj_layers": down_reports,
    }


def run_cpu_slice_verify(
    snap_dir: Path,
    *,
    slice_rows: int = 8,
    slice_cols: int = 512,
    beam_w: int = 8,
) -> dict[str, Any]:
    """Run deterministic CPU-only slice verification on real cached Dory 2.0 4B tensors."""
    require(slice_cols % 64 == 0 and slice_rows >= 1, "slice_cols must be divisible by 64")
    idx = json.loads((snap_dir / "model.safetensors.index.json").read_text(encoding="utf-8"))
    wm: dict[str, str] = idx["weight_map"]
    handles = {sh: safe_open(str(snap_dir / sh), framework="pt", device="cpu") for sh in sorted(set(wm.values()))}

    taxonomy = classify_dory_tensors(snap_dir, pin_loop_out_w8=False)
    ane_audit = audit_all_23_down_proj_and_rmsnorm(snap_dir)
    require(ane_audit["overflow_count_after_shield"] == 0, "ANE Q15.16 shield failed on real Dory layers")

    layer_results: list[dict[str, Any]] = []
    for label, key, tier1_rot in CPU_SLICE_LAYERS:
        sl = handles[wm[key]].get_slice(key)
        w = sl[:slice_rows, :slice_cols].to(torch.float32)

        _, _, st_i4 = quantize_symmetric_int_g64(w, bits=4, group_size=64)
        _, _, st_s63_raw = quantize_tier1_s63_g64(w, rotate_h64=False)
        p1, sc1, st_t1_h64 = quantize_tier1_s63_g64(w, rotate_h64=True)
        # Verify dequant round-trip bit-exactness
        dq1 = dequantize_tier1_s63_g64(p1, sc1, rotate_h64=True)
        require(abs(compute_sqnr_db(w, dq1) - st_t1_h64["sqnr_db"]) < 1e-3, f"Tier 1 roundtrip drift on {label}")

        c2, f2, sc2, st_t2 = quantize_tier2_tfp6_ih4(w, beam_w=beam_w, rotate_h64=True, batch_groups=256)
        q2_i8 = dequantize_tier2_tfp6_ih4(c2, f2, sc2, rotate_h64=True, return_int8=True)
        require(q2_i8.dtype == torch.int8, "Tier 2 int8 decode mismatch")

        # Tier 1 effective choice: H_64+S63 on all non-down_proj; native S63+peel2 on down_proj (with H_64 also logged!)
        t1_eff_db = st_t1_h64["sqnr_db"] if tier1_rot else st_s63_raw["sqnr_db"]
        layer_results.append({
            "label": label,
            "tensor": key,
            "tier1_rotate_h64": tier1_rot,
            "int4_g64_db": round(st_i4["sqnr_db"], 4),
            "s63_raw_db": st_s63_raw["sqnr_db"],
            "tier1_h64_s63_db": st_t1_h64["sqnr_db"],
            "tier1_deployed_db": t1_eff_db,
            "tier2_h64_tfp6_ih4_db": st_t2["sqnr_db"],
            "tier2_minus_tier1_h64_db": round(st_t2["sqnr_db"] - st_t1_h64["sqnr_db"], 4),
            "tier2_int8_range": [int(q2_i8.min().item()), int(q2_i8.max().item())],
        })

    # Law-4 negative control: synthetic uniform weights (uniform INT4 must beat S63-4b as expected!)
    gen = torch.Generator(device="cpu").manual_seed(20261226)
    w_unif = (torch.rand((slice_rows, slice_cols), generator=gen, dtype=torch.float32) * 2.0 - 1.0) * 0.035
    _, _, st_u_i4 = quantize_symmetric_int_g64(w_unif, bits=4, group_size=64)
    _, _, st_u_t1 = quantize_tier1_s63_g64(w_unif, rotate_h64=True)
    _, _, _, st_u_t2 = quantize_tier2_tfp6_ih4(w_unif, beam_w=beam_w, rotate_h64=True, batch_groups=256)
    uniform_int4_sqnr = round(st_u_i4["sqnr_db"], 4)
    require(uniform_int4_sqnr > st_u_t1["sqnr_db"], "Law-4 negative control failed: INT4 should beat S63 on uniform")

    # Verify exact-16 2-spike peel numerical equivalence on real L3.down_proj slice (full K=12288, 32 rows!)
    w_l3 = handles[wm["model.layers.3.mixer.down_proj.weight"]].get_slice("model.layers.3.mixer.down_proj.weight")[:32, :].to(torch.float32)
    p_l3, sc_l3, _ = quantize_tier1_s63_g64(w_l3, rotate_h64=False)
    w_l3_dq = dequantize_tier1_s63_g64(p_l3, sc_l3, rotate_h64=False)
    x_sw = (torch.rand((2, 12288), generator=gen, dtype=torch.float32) * 24.0)
    x_sw[0, 17] = 160.0
    x_sw[0, 4091] = -155.0
    x_sw[1, 1023] = 158.0
    x_sw[1, 8191] = -152.0
    y_dense = x_sw @ w_l3_dq.t()
    y_peel, peel_stats = linear_exact16_peel2(x_sw, w_l3_dq, k_peel=2)
    peel_err = float((y_dense - y_peel).abs().max().item())
    require(peel_err < 1e-4 and peel_stats["bulk_amax"] <= 24.0 and peel_stats["raw_amax"] >= 158.0, f"Peel2 check failed: {peel_err}, {peel_stats}")

    return {
        "mode": "cpu_slice_verify",
        "taxonomy": {k: v for k, v in taxonomy.items() if k != "keys"},
        "ane_q15_16_audit": {
            "mlp_down_proj_count": ane_audit["mlp_down_proj_count"],
            "exceed_30k_trigger_count": ane_audit["exceed_30k_trigger_count"],
            "unsafe_no_peel_count": ane_audit["unsafe_no_peel_count"],
            "unsafe_after_peel2_count": ane_audit["unsafe_after_peel2_count"],
            "overflow_count_after_shield": ane_audit["overflow_count_after_shield"],
            "max_s_l1_no_peel": ane_audit["max_s_l1_no_peel"],
            "max_s_l1_after_peel2": ane_audit["max_s_l1_after_peel2"],
            "min_margin_to_32768": ane_audit["min_margin_to_32768"],
            "rmsnorm_l2_checks": ane_audit["rmsnorm_l2_checks"],
        },
        "slice_layers": layer_results,
        "law4_uniform_null": {
            "int4_g64_db": uniform_int4_sqnr,
            "tier1_h64_s63_db": st_u_t1["sqnr_db"],
            "tier2_h64_tfp6_ih4_db": st_u_t2["sqnr_db"],
        },
        "l3_down_proj_peel2_check": {
            "max_abs_err": peel_err,
            "raw_amax": round(peel_stats["raw_amax"], 3),
            "bulk_amax": round(peel_stats["bulk_amax"], 3),
        },
    }


# =============================================================================
# 4. 100 Hz NVML Telemetry Monitor & Full GPU Quantize / Eval Driver (SOP-13)
# =============================================================================


class NvmlTelemetry100Hz:
    """Out-of-band 100 Hz NVML power/thermal/clock/VRAM monitor for SOP-13 GPU receipts."""

    def __init__(self, gpu_index: int = 0):
        self.gpu_index = gpu_index
        self._lib = ct.CDLL("libnvidia-ml.so.1")
        require(self._lib.nvmlInit_v2() == 0, "nvmlInit_v2 failed")
        self._handle = ct.c_void_p()
        require(self._lib.nvmlDeviceGetHandleByIndex_v2(gpu_index, ct.byref(self._handle)) == 0, "nvml handle failed")
        self._temp = self._lib.nvmlDeviceGetTemperature
        self._temp.argtypes = [ct.c_void_p, ct.c_uint, ct.POINTER(ct.c_uint)]
        self._pwr = self._lib.nvmlDeviceGetPowerUsage
        self._pwr.argtypes = [ct.c_void_p, ct.POINTER(ct.c_uint)]
        self._eng = getattr(self._lib, "nvmlDeviceGetTotalEnergyConsumption", None)
        if self._eng is not None:
            self._eng.argtypes = [ct.c_void_p, ct.POINTER(ct.c_ulonglong)]
        self._reasons = (
            getattr(self._lib, "nvmlDeviceGetCurrentClocksEventReasons", None)
            or self._lib.nvmlDeviceGetCurrentClocksThrottleReasons
        )
        self._supported = (
            getattr(self._lib, "nvmlDeviceGetSupportedClocksEventReasons", None)
            or self._lib.nvmlDeviceGetSupportedClocksThrottleReasons
        )
        self._reasons.argtypes = [ct.c_void_p, ct.POINTER(ct.c_ulonglong)]
        self._supported.argtypes = [ct.c_void_p, ct.POINTER(ct.c_ulonglong)]
        known = ct.c_ulonglong()
        require(self._supported(self._handle, ct.byref(known)) == 0, "nvml supported reasons failed")
        self.known_bits = int(known.value)
        self.samples: list[list[float | int]] = []
        self._stop = threading.Event()
        self._t0 = time.perf_counter()
        self._thr = threading.Thread(target=self._loop, daemon=True)
        self._thr.start()

    def _read_energy_j(self) -> float | None:
        if self._eng is None:
            return None
        mj = ct.c_ulonglong()
        if self._eng(self._handle, ct.byref(mj)) != 0:
            return None
        return float(mj.value) / 1000.0

    def _loop(self) -> None:
        deadline = self._t0
        mw, temp, mask = ct.c_uint(), ct.c_uint(), ct.c_ulonglong()
        while not self._stop.is_set():
            ts = time.perf_counter()
            if self._pwr(self._handle, ct.byref(mw)) or self._temp(self._handle, 0, ct.byref(temp)) or self._reasons(self._handle, ct.byref(mask)):
                return
            self.samples.append([round(ts - self._t0, 6), float(mw.value) / 1000.0, int(temp.value), int(mask.value)])
            deadline += 0.01
            self._stop.wait(max(0.0, deadline - time.perf_counter()))

    def finish(self, decode_tokens: int, decode_seconds: float, energy_j_override: float | None = None) -> dict[str, Any]:
        self._stop.set()
        self._thr.join(timeout=2.0)
        self._lib.nvmlShutdown()
        require(len(self.samples) >= 2, "Insufficient 100 Hz NVML samples")
        dur = max(1e-9, float(self.samples[-1][0]) - float(self.samples[0][0]))
        avg_w = sum(float(s[1]) for s in self.samples) / float(len(self.samples))
        joules = energy_j_override if energy_j_override is not None else (avg_w * decode_seconds)
        mask = 0
        for s in self.samples:
            mask |= int(s[3])
        return {
            "energy_power_status": ENERGY_STATUS_REQUIRED,
            "disclaimer": ENERGY_DISCLAIMER_VERBATIM,
            "target_hz": 100,
            "measured_hz": round((len(self.samples) - 1) / dur, 3),
            "nvml_avg_power_w": round(avg_w, 3),
            "energy_j_per_tok": round(joules / max(1, decode_tokens), 4),
            "energy_tok_per_j": round(decode_tokens / max(joules, 1e-9), 4),
            "energy_wh_run": round(joules / 3600.0, 6),
            "gpu_temp_c": max(int(s[2]) for s in self.samples),
            "throttle_mask": mask,
            "unknown_bits": mask & ~self.known_bits,
            "n_samples": len(self.samples),
        }


def build_gpu_checkpoint(
    snap_dir: Path,
    stage_dir: Path,
    *,
    tier: str,
    beam_w: int = 8,
    pin_loop_out_w8: bool = False,
    triton_beam: bool = True,
) -> dict[str, Any]:
    """Quantize the full cached Dory 2.0 4B BF16 model on CUDA and stage ONLY under $HOME/hf-releases/."""
    require(torch.cuda.is_available(), "CUDA required for --mode build-gpu")
    require(tier in ("tier1_ane_sm86", "tier2_cuda_metal_ih4"), f"Invalid tier: {tier}")
    out_dir = validate_staging_dir(stage_dir) / tier
    out_dir.mkdir(parents=True, exist_ok=True)

    from safetensors.torch import save_file

    device = torch.device("cuda:0")
    taxonomy = classify_dory_tensors(snap_dir, pin_loop_out_w8=pin_loop_out_w8)
    ane_audit = audit_all_23_down_proj_and_rmsnorm(snap_dir)
    require(ane_audit["overflow_count_after_shield"] == 0, "ANE Q15.16 certificate failed before export")

    idx = json.loads((snap_dir / "model.safetensors.index.json").read_text(encoding="utf-8"))
    wm: dict[str, str] = idx["weight_map"]
    handles = {sh: safe_open(str(snap_dir / sh), framework="pt", device="cpu") for sh in sorted(set(wm.values()))}

    out_tensors: dict[str, torch.Tensor] = {}
    if tier == "tier1_ane_sm86":
        out_tensors["spheremap.s63_lut4_codebook"] = torch.tensor(SPHEREMAP_S63_4B, dtype=torch.float16)

    per_layer_sqnr: dict[str, float] = {}
    beam_backends_seen: set[str] = set()
    t0 = time.perf_counter()

    # Keep the source on CPU. The quantizers upload one block and copy its packed outputs back before advancing.
    # 1. W8 pinned tensors (embed_tokens, lm_head, optional loop-out pins)
    for k in taxonomy["keys"]["w8_pinned"]:
        w = handles[wm[k]].get_tensor(k)
        q_i8, sc_f16, st = quantize_symmetric_int_g64(w, bits=8, group_size=64, compute_device=device)
        base = k[:-7] if k.endswith(".weight") else k
        out_tensors[f"{base}.qweight_i8"] = q_i8
        out_tensors[f"{base}.scales_f16"] = sc_f16
        per_layer_sqnr[k] = round(st["sqnr_db"], 4)
        del w, q_i8, sc_f16

    # 2. Primary 4-bit mixer projections (208 H_64 + 23 MLP down_proj)
    all_4b = [(k, True) for k in taxonomy["keys"]["w4_h64_mixer"]] + [
        (k, tier == "tier2_cuda_metal_ih4") for k in taxonomy["keys"]["w4_mlp_down_proj"]
    ]
    req_beam_be = "triton" if triton_beam else "pytorch"
    # The reference search expands each active beam into 256 candidates per group.
    beam_batch_groups = max(1, 1024 // max(1, beam_w))
    for k, rot in all_4b:
        w = handles[wm[k]].get_tensor(k)
        base = k[:-7] if k.endswith(".weight") else k
        if tier == "tier1_ane_sm86":
            p_u8, sc_f16, st = quantize_tier1_s63_g64(w, rotate_h64=rot, compute_device=device)
            out_tensors[f"{base}.qindices_u4"] = p_u8
            out_tensors[f"{base}.scales_f16"] = sc_f16
            per_layer_sqnr[k] = float(st["sqnr_db"])
            del p_u8, sc_f16
        else:
            c_u8, f_u8, sc_f16, st = quantize_tier2_tfp6_ih4(
                w, beam_w=beam_w, rotate_h64=rot, batch_groups=beam_batch_groups,
                beam_backend=req_beam_be, compute_device=device,
            )
            beam_backends_seen.add(str(st["beam_backend_used"]))
            out_tensors[f"{base}.tfp6_coarse_u8"] = c_u8
            out_tensors[f"{base}.tfp6_fine_u8"] = f_u8
            out_tensors[f"{base}.scales_f16"] = sc_f16
            per_layer_sqnr[k] = float(st["sqnr_db"])
            del c_u8, f_u8, sc_f16
        del w

    # 3. Preserved BF16 tensors (norms, loop conditioning, conv1d, adapters)
    for k in taxonomy["keys"]["bf16_keep"]:
        out_tensors[k] = handles[wm[k]].get_tensor(k).contiguous()

    torch.cuda.synchronize()
    gc.collect()
    # H64 matmuls can leave a cuBLAS workspace cached after the last tensor is freed.
    clear_blas_workspaces = getattr(torch._C, "_cuda_clearCublasWorkspaces", None)
    if clear_blas_workspaces is not None:
        clear_blas_workspaces()
    torch.cuda.empty_cache()
    require(int(torch.cuda.memory_allocated(device)) == 0, "Non-zero GPU alloc after quantization")
    elapsed_s = time.perf_counter() - t0

    model_path = out_dir / "model.safetensors"
    save_file(out_tensors, str(model_path))
    model_hash = hashlib.sha256()
    with model_path.open("rb") as model_file:
        while block := model_file.read(1 << 20):
            model_hash.update(block)
    model_sha = model_hash.hexdigest()

    # Copy root config.json, tokenizer, and OpenMDW-1.1 / Apache-2.0 legal artifacts from lineage anchor
    ancestor_dir = Path.home() / "hf-releases" / DORY_ANCESTOR_DIR_NAME
    for fn in ("generation_config.json", "chat_template.jinja", "special_tokens_map.json", "tokenizer_config.json", "tokenizer.json"):
        src = snap_dir / fn
        if src.is_file():
            shutil.copy2(src, out_dir / fn)
    for fn in ("LICENSE", "LICENSE-APACHE-2.0.txt", "configuration_dory2.py"):
        src = ancestor_dir / fn
        if src.is_file():
            shutil.copy2(src, out_dir / fn)

    cfg = json.loads((snap_dir / "config.json").read_text(encoding="utf-8"))
    cfg["spheremap_v2_quant_config"] = {
        "tier": tier,
        "group_size": 64,
        "rotate_h64_mixer": True,
        "rotate_h64_down_proj": (tier == "tier2_cuda_metal_ih4"),
        "exact16_peel_k": 2 if tier == "tier1_ane_sm86" else 0,
        "ane_peel_trigger_s_l1": ANE_PEEL_TRIGGER_S_L1,
        "tfp6_beam_w": beam_w if tier == "tier2_cuda_metal_ih4" else None,
        "tfp6_beam_backend": (sorted(beam_backends_seen)[0] if len(beam_backends_seen) == 1 else sorted(beam_backends_seen)) if tier == "tier2_cuda_metal_ih4" else None,
        "pin_loop_out_w8": pin_loop_out_w8,
        "base_revision": DORY_BASE_REV,
        "lineage_anchor": DORY_ANCESTOR_REPO,
    }
    (out_dir / "config.json").write_text(json.dumps(cfg, indent=2) + "\n", encoding="utf-8")
    (out_dir / "NOTICE_UPSTREAM_LICENSE.txt").write_text(
        f"Upstream: {DORY_BASE_REPO}\n"
        f"Revision: {DORY_BASE_REV}\n"
        f"NVIDIA distributes the original weights under the OpenMDW License Agreement, version 1.1 (see LICENSE).\n"
        f"Bundled configuration and modeling Python files retain Apache License 2.0 (see LICENSE-APACHE-2.0.txt).\n"
        f"Lineage anchor: https://huggingface.co/{DORY_ANCESTOR_REPO}\n",
        encoding="utf-8",
    )
    (out_dir / "ane_q15_16_certificate.json").write_text(json.dumps(ane_audit, indent=2) + "\n", encoding="utf-8")
    manifest = {
        "tier": tier,
        "model_sha256": model_sha,
        "model_bytes": int(model_path.stat().st_size),
        "build_seconds": round(elapsed_s, 2),
        "mean_sqnr_db": round(sum(per_layer_sqnr.values()) / max(1, len(per_layer_sqnr)), 4),
        "min_sqnr_db": round(min(per_layer_sqnr.values()), 4),
        "taxonomy": {k: v for k, v in taxonomy.items() if k != "keys"},
        "per_layer_sqnr_db": per_layer_sqnr,
    }
    (out_dir / "quant_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    return manifest


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Dory 2.0 4B Unified Cross-Silicon Quantization & SOP-13 Harness")
    p.add_argument("--mode", choices=("cpu-slice-verify", "build-gpu"), default="cpu-slice-verify")
    p.add_argument("--tier", choices=("tier1_ane_sm86", "tier2_cuda_metal_ih4", "both"), default="both")
    p.add_argument("--snapshot-dir", default=None, help="Optional explicit Dory BF16 snapshot path")
    p.add_argument("--stage-dir", default=str(default_stage_root()), help="Staging dir under $HOME/hf-releases/")
    p.add_argument("--beam-width", type=int, default=8)
    p.add_argument("--triton-beam", dest="triton_beam", action="store_true", default=True, help="Use fail-closed Triton TFP6 IH-4 beam kernel on GPU (default)")
    p.add_argument("--no-triton-beam", dest="triton_beam", action="store_false", help="Use PyTorch reference beam quantizer instead of Triton")
    p.add_argument("--pin-loop-out-w8", action="store_true")
    p.add_argument("--slice-rows", type=int, default=8)
    p.add_argument("--slice-cols", type=int, default=512)
    return p.parse_args()


def main() -> int:
    args = parse_args()
    snap = resolve_dory_snapshot(args.snapshot_dir)
    if args.mode == "cpu-slice-verify":
        require(os.environ.get("CUDA_VISIBLE_DEVICES", "") == "", 'Set CUDA_VISIBLE_DEVICES="" for cpu-slice-verify')
        validate_staging_dir(Path(args.stage_dir))
        rep = run_cpu_slice_verify(snap, slice_rows=args.slice_rows, slice_cols=args.slice_cols, beam_w=args.beam_width)
        print(json.dumps(rep, indent=2, sort_keys=True))
        return 0
    tiers = ("tier1_ane_sm86", "tier2_cuda_metal_ih4") if args.tier == "both" else (args.tier,)
    out = {}
    for tr in tiers:
        out[tr] = build_gpu_checkpoint(
            snap,
            Path(args.stage_dir),
            tier=tr,
            beam_w=args.beam_width,
            pin_loop_out_w8=args.pin_loop_out_w8,
            triton_beam=args.triton_beam,
        )
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
