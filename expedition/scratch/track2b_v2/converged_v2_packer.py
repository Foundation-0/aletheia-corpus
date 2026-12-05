#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = [
#   "numpy>=2.0,<3",
#   "torch>=2.6",
#   "safetensors>=0.4.5,<1",
#   "huggingface_hub>=0.28,<3",
# ]
# ///
# SPDX-License-Identifier: Apache-2.0
"""Converged Multi-Family sili-vertical v2 GPU Packer, Evaluator, & HF Jobs Staging Harness.

Self-contained PEP 723 UV script (`hf jobs uv run ... -- converged_v2_packer.py ...`) with
pure Python stdlib at import time (0 top-level numpy/torch imports, 0 bare asserts).
Compatible with `Moissanite-Labs/sili-vertical` `.slqw v4` and `.slqw v5` 256-byte headers.

Usage:
  python3 -I -B converged_v2_packer.py --cpu-selftest
  python3 -I -B converged_v2_packer.py --plan-hf-jobs --namespace ahrazzle
  python3 -I -B converged_v2_packer.py --dry-run-all --namespace ahrazzle
  python3 -I -B converged_v2_packer.py --live-batch core8 --confirm-paid-run
  python3 -I -B converged_v2_packer.py --live-pack --family gemma4_dense  # fail-closed without guard
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import random
import re
import stat
import struct
import subprocess
import sys
import tempfile
import time
from typing import Any, Callable, Iterator, Mapping, Sequence
import zlib

# Allow running both locally alongside converged_v2_registry.py AND standalone via `hf jobs uv run`
_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

try:
    from converged_v2_registry import (  # noqa: E402
        BLOCKED_OR_PHASE2_MODELS,
        CODEC_RATES,
        DELTA_W_CTX_SLOT_BYTES,
        FAMILY_IDS,
        GIB,
        HF_JOB_PRICE_PER_HR,
        MIB,
        PHASE1_BUDGET_CAP_USD,
        PHASE1_FAMILIES,
        RTX3080_USABLE_VRAM_BYTES,
        SOP22B_BANNED_OPERATORS,
        ModelFamilySpec,
        Track2BError,
        compute_exact_budget,
        compute_phase1_cost_summary,
        require,
        require_exact_int,
        spec_stage_timeout_minutes,
        validate_license_inheritance,
        validate_no_banned_operators,
    )
    _STANDALONE_REGISTRY = False
except ImportError:
    _STANDALONE_REGISTRY = True
    MIB = 1024 * 1024
    GIB = 1024 * 1024 * 1024
    RTX3080_TOTAL_VRAM_BYTES = 8 * GIB
    RTX3080_USABLE_VRAM_BYTES = (7700 * GIB) // 1000
    HOST_USABLE_RAM_BYTES = 26 * GIB
    DELTA_W_CTX_SLOT_BYTES = (11 * MIB) // 2
    DELTA_W_CTX_DBLBUF_BYTES = 11 * MIB
    CUDA_SCRATCH_DEFAULT_BYTES = 320 * MIB
    PHASE1_BUDGET_CAP_USD = Fraction(60, 1)
    HF_JOB_PRICE_PER_HR = {"cpu-basic": Fraction(1, 100), "rtx-pro-6000": Fraction(11, 4), "h200": Fraction(5, 1)}
    CODEC_RATES = {
        "D4_4D4STAR_H64": (Fraction(25, 128), 128),
        "D4_SHIFT256_H64": (Fraction(17, 64), 64),
        "D4_SHIFT256_H128": (Fraction(33, 128), 128),
        "E8_H64": (Fraction(33, 64), 64),
        "MXFP8_G32": (Fraction(33, 32), 32),
        "FP32_RAW": (Fraction(4, 1), 1),
        "INT64_RAW": (Fraction(8, 1), 1),
    }
    KV_BYTES_PER_ELEM = {
        "nvfp4": Fraction(9, 16),
        "had16_2p0625": Fraction(33, 128),
        "bf16": Fraction(2, 1),
    }
    FAMILY_IDS = {
        "qwen4_moe": 1, "gemma4_dense": 2, "gemma4_moe": 3, "gpt_oss_moe": 4,
        "muse_glimmer_dense": 5, "mistral_dense": 6, "nemotron_h_moe": 7,
        "inkling2_loop_moe": 8, "goedel_gdn_dense": 9,
    }
    SOP22B_BANNED_OPERATORS = {
        "QSI_MOE_ROUTER": "KILLED", "ZERO_SHOT_CATAGLYPHIS_QSA": "KILLED",
        "SINGLE_SHELL_D4_NAV": "KILLED", "COLD_START_JERK_BRAKE": "KILLED",
        "UNSEPARATED_K_BIAS_KV": "KILLED", "NAIVE_L2_PURE_PLE": "KILLED",
    }
    BLOCKED_OR_PHASE2_MODELS: tuple[dict[str, Any], ...] = ()

    class Track2BError(ValueError):
        def __init__(self, code: str, message: str) -> None:
            self.code = str(code)
            self.message = str(message)
            super().__init__(f"[{self.code}] {self.message}")

    def require(cond: bool, code: str, message: str) -> None:
        if cond is not True:
            raise Track2BError(code, message)

    def require_exact_int(val: Any, code: str, name: str) -> int:
        require(type(val) is int, code, f"{name} must be exact int, got {type(val).__name__}")
        return val

    def validate_no_banned_operators(operators: Sequence[str]) -> None:
        for op in operators:
            require(type(op) is str and len(op) > 0, "BAD_OPERATOR", "operator name must be non-empty str")
            if op in SOP22B_BANNED_OPERATORS:
                raise Track2BError("SOP22B_BANNED_OPERATOR", f"banned operator {op!r} rejected")

    def validate_license_inheritance(
        upstream_license: str, upstream_license_name: str | None, gated: bool,
        target_license: str, target_license_name: str | None, has_notice_file: bool,
    ) -> None:
        require(not gated, "LICENSE_OR_GATED_BLOCKED", "gated blocked")
        require(upstream_license in ("apache-2.0", "mit", "other"), "LICENSE_OR_GATED_BLOCKED", "bad license")
        if upstream_license == "other":
            require(upstream_license_name in ("openmdw-1.1", "nvidia-nemotron-open-model-license"),
                    "LICENSE_OR_GATED_BLOCKED", "custom license blocked")
        require(target_license == upstream_license and target_license_name == upstream_license_name,
                "LICENSE_INHERITANCE_VIOLATION", "relabel blocked")
        require(has_notice_file, "MISSING_UPSTREAM_NOTICE", "NOTICE_UPSTREAM_LICENSE.txt is mandatory")

    @dataclass(frozen=True)
    class ModelFamilySpec:
        slug: str; family_name: str; family_id: int; repo_id: str; pinned_sha: str; status: str
        license: str; license_name: str | None; gated: bool; is_moe: bool
        num_layers: int; hidden_size: int; vocab_size: int; num_experts: int; top_k: int; vram_hot_experts: int
        params_total: int; params_stripped_vis_mtp: int; params_embed_cpu: int; params_lm_head: int
        params_dense_sensitive: int; params_dense_mlp: int; params_moe_routed: int; params_ple_cpu: int
        linear_gcd: int; codec_sensitive: str; codec_mlp: str; codec_moe: str; codec_lm_head: str
        n_global_attn_layers: int; global_kv_heads: int; global_head_dim: int; global_k_eq_v: bool
        n_swa_layers: int; swa_kv_heads: int; swa_head_dim: int; swa_window: int
        kv_mode: str; extra_kv_bytes_per_tok: int; const_recurrent_state_bytes: int
        gpu_ple_cache_bytes: int; ple_cpu_bytes_v2: int; target_ctx_tokens: int
        required_adapters: tuple[str, ...]; hf_job_flavor: str; hf_job_hours_num: int; hf_job_hours_den: int
        n_ssm_layers: int = 0; hf_job_stage2_flavor: str | None = None
        hf_job_stage2_hours_num: int = 0; hf_job_stage2_hours_den: int = 1
        moe_intermediate_size: int = 0; notes: str = ""

    def spec_stage_timeout_minutes(spec: ModelFamilySpec, stage: int = 1) -> int:
        if stage == 1:
            hrs = Fraction(spec.hf_job_hours_num, spec.hf_job_hours_den)
        elif stage == 2:
            require(spec.hf_job_stage2_flavor is not None and spec.hf_job_stage2_hours_num > 0, "NO_STAGE2", spec.slug)
            hrs = Fraction(spec.hf_job_stage2_hours_num, spec.hf_job_stage2_hours_den)
        else:
            raise Track2BError("BAD_STAGE", f"bad stage {stage}")
        mf = hrs * 60
        require(mf > 0, "BAD_TIMEOUT", spec.slug)
        return (mf.numerator + mf.denominator - 1) // mf.denominator

    def _ceil_mul_frac_solo(count: int, rate: Fraction) -> int:
        return (count * rate.numerator + rate.denominator - 1) // rate.denominator

    PHASE1_FAMILIES: tuple[ModelFamilySpec, ...] = (
        ModelFamilySpec("siliqwen4_v2_b2pro", "SiliQwen-4 v2", 1, "Qwen/Qwen4-35B-A3B", "849378c8db0d4537b7c6731738147378729d8920", "PHASE1_CORE", "apache-2.0", None, False, True, 40, 2048, 248320, 256, 8, 184, 56823261843, 1305196016, 508559360, 508559360, 1806417920, 0, 32212254720, 20480458752, 256, "E8_H64", "D4_SHIFT256_H64", "D4_SHIFT256_H64", "E8_H64", 10, 2, 256, False, 0, 0, 0, 0, "nvfp4", 85, 65028096, 167759744, 5440121856, 32768, ("TR_harmony_TokenPage_PLE", "packed_q5_QSA", "AsyncDeltaWCtx_5p5MiB"), "rtx-pro-6000", 3, 2, 30, "cpu-basic", 1, 1, 512, "Bijective L2_plus_tiered PLE page permutation with R^2_adj >= 0.30 centroid gate, NVFP4 KV cache, and Block-4 QSA sparse indexer."),
        ModelFamilySpec("siligemma4_31b_v2", "SiliGemma-4 31B v2", 2, "google/gemma-4-31B-it", "842da3794eaa0b77d5f08bae87a17459d91ff475", "PHASE1_CORE", "apache-2.0", None, False, False, 60, 5376, 262144, 0, 0, 0, 31273088876, 576000000, 1409286144, 1409286144, 8478000000, 20809000000, 0, 0, 256, "D4_SHIFT256_H64", "D4_4D4STAR_H64", "D4_SHIFT256_H64", "E8_H64", 10, 4, 512, True, 50, 16, 256, 1024, "nvfp4", 0, 0, 0, 0, 16384, ("A1_GeGLU_Softcap", "A3_SWA_KeV_DualHD", "A4_D4_4D4Star_1p5625"), "rtx-pro-6000", 9, 5, 0, None, 0, 1, 0, "Dense 31B using 1.5625 bpw D4/4D4* MLP, 2.125 bpw attention, and k_eq_v shared global KV."),
        ModelFamilySpec("siligemma4_26b_a4b_v2", "SiliGemma-4 26B-A4B v2", 3, "google/gemma-4-26B-A4B-it", "4d7ae4984b7db7de8f8457170b3f1a419ee76d52", "PHASE1_SIBLING", "apache-2.0", None, False, True, 30, 2816, 262144, 128, 8, 128, 25805936206, 573000000, 738197504, 738197504, 1656000000, 0, 22838000000, 0, 64, "E8_H64", "D4_SHIFT256_H64", "D4_SHIFT256_H64", "E8_H64", 5, 2, 512, True, 25, 8, 256, 1024, "nvfp4", 0, 0, 0, 0, 32768, ("A1_GeGLU_Softcap", "A3_SWA_KeV_DualHD"), "rtx-pro-6000", 6, 5, 0, None, 0, 1, 704, "128/128 VRAM-resident MoE sibling at 2.125 bpw with k_eq_v shared global KV."),
        ModelFamilySpec("silinemotron35_30b_v2", "SiliNemotron-3.5 30B-A3B v2", 7, "nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16", "a9904d24bcc1d289a1950fa9d2b978c47cf903b9", "PHASE1_CORE", "other", "openmdw-1.1", False, True, 52, 2688, 131072, 128, 6, 96, 31577937344, 1335328896, 352321536, 352321536, 1039000000, 0, 29834000000, 0, 64, "E8_H64", "D4_SHIFT256_H64", "D4_SHIFT256_H64", "E8_H64", 6, 2, 128, False, 0, 0, 0, 0, "nvfp4", 0, 49364992, 0, 0, 65536, ("A1_ReLU2_2MatMoE", "A2_Mamba2_SSM_Step"), "rtx-pro-6000", 8, 5, 23, None, 0, 1, 1856, "23 Mamba-2 + 23 ReLU^2 MoE + 6 GQA hybrid; retains upstream OpenMDW-1.1 license verbatim."),
        ModelFamilySpec("siligptoss_20b_v2", "SiliGPT-OSS 20B v2", 4, "openai/gpt-oss-20b", "6cee5e81ee83917806bbde320786a8fb61efebee", "PHASE1_CORE", "apache-2.0", None, False, True, 24, 2880, 201088, 32, 4, 32, 20914757184, 0, 579133440, 579133440, 639000000, 0, 19117000000, 0, 64, "E8_H64", "D4_SHIFT256_H64", "D4_SHIFT256_H64", "E8_H64", 12, 8, 64, False, 12, 8, 64, 128, "nvfp4", 0, 0, 0, 0, 32768, ("A1_ClampedSwiGLU_Bias", "A3_KBiasSep_AttnSink_SWA"), "rtx-pro-6000", 6, 5, 0, None, 0, 1, 2880, "Separates k_proj.bias analytically on the query side at 0 bpw alongside per-head attention sinks."),
        ModelFamilySpec("silimistral_24b_v2", "SiliMistral Devstral-24B v2", 6, "mistralai/Devstral-Small-2-24B-Instruct-2512", "d9ff3a2e073c5593f4d4fef4513eb067e862839f", "PHASE1_CORE", "apache-2.0", None, False, False, 40, 5120, 131072, 0, 0, 0, 24011361280, 439000000, 671088640, 671088640, 2097152000, 20132659200, 0, 0, 1024, "E8_H64", "D4_SHIFT256_H64", "D4_SHIFT256_H64", "E8_H64", 40, 8, 128, False, 0, 0, 0, 0, "nvfp4", 0, 0, 0, 0, 16384, ("ZeroNewKernels_DenseSwiGLU",), "rtx-pro-6000", 7, 5, 0, None, 0, 1, 0, "Dense 40-layer GQA and SwiGLU reusing core kernels without additional adapters."),
        ModelFamilySpec("siliministral_14b_v2", "SiliMinistral-14B v2", 6, "mistralai/Ministral-3-14B-Reasoning-2512", "5d85865c0abc856c74b7e34088d66660f3d6db40", "PHASE1_SIBLING", "apache-2.0", None, False, False, 40, 5120, 131072, 0, 0, 0, 13945031680, 439000000, 671088640, 671088640, 2097152000, 10066329600, 0, 0, 1024, "E8_H64", "E8_H64", "D4_SHIFT256_H64", "E8_H64", 40, 8, 128, False, 0, 0, 0, 0, "nvfp4", 0, 0, 0, 0, 16384, ("ZeroNewKernels_DenseSwiGLU",), "rtx-pro-6000", 1, 1, 0, None, 0, 1, 0, "Full-model 4.125 bpw E8+H64 reasoning sibling fitting inside 8 GiB VRAM."),
        ModelFamilySpec("silimuse_30b_v2", "SiliMuse-Glimmer-30B v2", 5, "meta-models/Muse-Glimmer-30B", "1297fd7dfeac4598948a5d15886968435c81c2b7", "PHASE1_CORE", "apache-2.0", None, False, False, 52, 6656, 202048, 0, 0, 0, 29776626688, 1922000000, 1344831488, 1344831488, 4430000000, 20733000000, 0, 0, 256, "D4_SHIFT256_H64", "D4_SHIFT256_H64", "D4_SHIFT256_H64", "E8_H64", 13, 2, 128, False, 39, 2, 128, 2048, "nvfp4", 0, 0, 0, 0, 32768, ("A1_LogitSoftcap", "A3_SWA_NoPE_QKScale"), "rtx-pro-6000", 8, 5, 0, None, 0, 1, 0, "Dense 52-layer 3:1 SWA-2048 and global NoPE with softcap."),
        ModelFamilySpec("siliinkling2_mini_v2", "SiliInkling-2-Mini v2", 8, "thinkingmachines/Inkling-2-Mini", "fcd43a4241eb71e9f56f5f4d4bb125438cc613d9", "PHASE1_SIBLING", "apache-2.0", None, False, True, 24, 2304, 201024, 128, 8, 128, 26388646440, 318000000, 463159296, 463159296, 668000000, 0, 24476000000, 0, 64, "E8_H64", "D4_SHIFT256_H64", "D4_SHIFT256_H64", "E8_H64", 4, 8, 128, False, 20, 8, 128, 1024, "nvfp4", 0, 0, 0, 0, 32768, ("A1_LogitSoftcap", "A3_SWA_RelBias", "LoopScheduler_L6_18_3Pass"), "rtx-pro-6000", 13, 10, 0, None, 0, 1, 1152, "Optional .slqw v5 unification sibling for Inkling-2-Mini looped MoE."),
        ModelFamilySpec("siligoedel_v3_v2", "SiliGoedel-V3 v2", 9, "PrincetonPLI/Goedel-Prover-V3", "a3c768ef80fa584bee63777bc68eecaf6c0858ca", "PHASE1_CORE", "apache-2.0", None, False, False, 64, 5120, 248320, 0, 0, 0, 27356728560, 460730096, 1271398400, 1271398400, 5956083712, 18397112832, 0, 0, 1024, "D4_SHIFT256_H128", "D4_SHIFT256_H128", "D4_SHIFT256_H64", "E8_H64", 16, 4, 256, False, 0, 0, 0, 0, "had16_2p0625", 0, 153942016, 0, 0, 32768, ("ZeroNewKernels_GDN_DenseSwiGLU",), "rtx-pro-6000", 9, 5, 48, None, 0, 1, 0, "48 GDN + 16 GQA formal prover packed at 2.0625 bpw (per-128 scale) with vision tower stripped."),
    )

    def compute_exact_budget(spec: ModelFamilySpec, *, ctx_tokens: int | None = None) -> dict[str, Any]:
        """Exact standalone integer/Fraction budget oracle matching converged_v2_registry.py (P2-8)."""
        T = spec.target_ctx_tokens if ctx_tokens is None else require_exact_int(ctx_tokens, "BAD_CTX", "ctx_tokens")
        require(T > 0, "BAD_CTX", "ctx_tokens must be positive")
        require(spec.linear_gcd > 0, "BAD_ALIGNMENT_H64", f"{spec.slug}: invalid linear_gcd={spec.linear_gcd}")
        for label, codec in (("sensitive", spec.codec_sensitive), ("mlp", spec.codec_mlp), ("moe", spec.codec_moe), ("lm_head", spec.codec_lm_head)):
            require(codec in CODEC_RATES, "UNKNOWN_CODEC", f"{spec.slug}: unknown {label} codec {codec!r}")
            _, align = CODEC_RATES[codec]
            if (label == "mlp" and spec.params_dense_mlp == 0) or (label == "moe" and spec.params_moe_routed == 0):
                continue
            require(
                (spec.linear_gcd % align) == 0 or (align == 128 and (spec.linear_gcd % 64) == 0 and codec == "D4_4D4STAR_H64"),
                "BAD_ALIGNMENT_H64",
                f"{spec.slug}: {label} codec {codec} requires alignment {align}, gcd={spec.linear_gcd}",
            )
        gpu_sens_b = _ceil_mul_frac_solo(spec.params_dense_sensitive, CODEC_RATES[spec.codec_sensitive][0])
        gpu_mlp_b = _ceil_mul_frac_solo(spec.params_dense_mlp, CODEC_RATES[spec.codec_mlp][0])
        gpu_lmh_b = _ceil_mul_frac_solo(spec.params_lm_head, CODEC_RATES[spec.codec_lm_head][0])
        if spec.is_moe and spec.num_experts > 0:
            require(0 <= spec.vram_hot_experts <= spec.num_experts, "BAD_HOT_SPLIT", spec.slug)
            moe_tot = _ceil_mul_frac_solo(spec.params_moe_routed, CODEC_RATES[spec.codec_moe][0])
            gpu_moe_b = (moe_tot * spec.vram_hot_experts + spec.num_experts - 1) // spec.num_experts
            cpu_moe_b = moe_tot - gpu_moe_b
        else:
            gpu_moe_b, cpu_moe_b = 0, 0
        gpu_weights_b = gpu_sens_b + gpu_mlp_b + gpu_moe_b + gpu_lmh_b
        require(spec.kv_mode in KV_BYTES_PER_ELEM, "BAD_KV_MODE", f"unknown kv_mode {spec.kv_mode!r}")
        kv_bpe = KV_BYTES_PER_ELEM[spec.kv_mode]
        g_el = spec.n_global_attn_layers * spec.global_kv_heads * spec.global_head_dim * (1 if spec.global_k_eq_v else 2)
        g_bpt = _ceil_mul_frac_solo(g_el, kv_bpe) + spec.extra_kv_bytes_per_tok
        g_kv_b = g_bpt * T
        swa_eff = min(T, spec.swa_window) if spec.swa_window > 0 else 0
        swa_kv_b = _ceil_mul_frac_solo(spec.n_swa_layers * spec.swa_kv_heads * spec.swa_head_dim * 2, kv_bpe) * swa_eff
        total_vram_b = gpu_weights_b + spec.const_recurrent_state_bytes + swa_kv_b + g_kv_b + spec.gpu_ple_cache_bytes + DELTA_W_CTX_DBLBUF_BYTES + CUDA_SCRATCH_DEFAULT_BYTES
        cpu_embed_b = _ceil_mul_frac_solo(spec.params_embed_cpu, CODEC_RATES["MXFP8_G32"][0])
        host_ram_b = cpu_embed_b + cpu_moe_b + spec.ple_cpu_bytes_v2 + 512 * MIB
        archive_bytes = gpu_weights_b + cpu_moe_b + cpu_embed_b + spec.ple_cpu_bytes_v2 + 16 * MIB
        t1_min = spec_stage_timeout_minutes(spec, stage=1)
        hrs1 = Fraction(t1_min, 60)
        cost_usd = hrs1 * HF_JOB_PRICE_PER_HR[spec.hf_job_flavor]
        if spec.hf_job_stage2_flavor is not None and spec.hf_job_stage2_hours_num > 0:
            hrs2 = Fraction(spec_stage_timeout_minutes(spec, stage=2), 60)
            cost_usd += hrs2 * HF_JOB_PRICE_PER_HR[spec.hf_job_stage2_flavor]
        else:
            hrs2 = Fraction(0, 1)
        return {
            "slug": spec.slug, "repo_id": spec.repo_id, "status": spec.status, "ctx_tokens": T,
            "gpu_weights_bytes": gpu_weights_b, "gpu_moe_bytes": gpu_moe_b, "cpu_moe_bytes": cpu_moe_b,
            "cpu_embed_bytes": cpu_embed_b, "ple_cpu_bytes": spec.ple_cpu_bytes_v2,
            "global_kv_bytes_per_tok": g_bpt, "global_kv_bytes": g_kv_b, "swa_kv_bytes": swa_kv_b,
            "const_recurrent_bytes": spec.const_recurrent_state_bytes, "total_vram_bytes": total_vram_b,
            "vram_headroom_vs_7p7_bytes": RTX3080_USABLE_VRAM_BYTES - total_vram_b,
            "vram_headroom_vs_8p0_bytes": RTX3080_TOTAL_VRAM_BYTES - total_vram_b,
            "fits_8gb_vram": total_vram_b <= RTX3080_USABLE_VRAM_BYTES,
            "host_ram_bytes": host_ram_b, "fits_31gb_ram": host_ram_b <= HOST_USABLE_RAM_BYTES,
            "archive_bytes": archive_bytes, "hf_job_total_hours": str(hrs1 + hrs2),
            "hf_job_cost_usd_exact": str(cost_usd), "hf_job_cost_cents": int(cost_usd * 100 + Fraction(1, 2)),
        }

    def compute_phase1_cost_summary(include_siblings: bool = True) -> dict[str, Any]:
        specs = [s for s in PHASE1_FAMILIES if include_siblings or s.status == "PHASE1_CORE"]
        total_usd = Fraction(0, 1)
        total_rtx_hrs = Fraction(0, 1)
        total_cpu_basic_hrs = Fraction(0, 1)
        total_h200_hrs = Fraction(0, 1)
        items: list[dict[str, Any]] = []
        for s in specs:
            b = compute_exact_budget(s)
            h1 = Fraction(spec_stage_timeout_minutes(s, stage=1), 60)
            h2 = Fraction(spec_stage_timeout_minutes(s, stage=2), 60) if (s.hf_job_stage2_flavor and s.hf_job_stage2_hours_num > 0) else Fraction(0, 1)
            if s.hf_job_flavor == "rtx-pro-6000":
                total_rtx_hrs += h1
            elif s.hf_job_flavor == "cpu-basic":
                total_cpu_basic_hrs += h1
            else:
                total_h200_hrs += h1
            if s.hf_job_stage2_flavor == "h200":
                total_h200_hrs += h2
            elif s.hf_job_stage2_flavor == "rtx-pro-6000":
                total_rtx_hrs += h2
            elif s.hf_job_stage2_flavor == "cpu-basic":
                total_cpu_basic_hrs += h2
            c = Fraction(b["hf_job_cost_usd_exact"])
            total_usd += c
            items.append({
                "slug": s.slug, "repo_id": s.repo_id, "status": s.status,
                "flavor": s.hf_job_flavor + (f"+{s.hf_job_stage2_flavor}" if s.hf_job_stage2_flavor else ""),
                "hours": str(h1 + h2), "cost_usd_exact": str(c), "cost_cents": b["hf_job_cost_cents"],
                "fits_8gb_vram": b["fits_8gb_vram"], "fits_31gb_ram": b["fits_31gb_ram"],
            })
        tier_cap = Fraction(3961, 100) if include_siblings else Fraction(2999, 100)
        require(total_usd <= tier_cap and total_usd <= PHASE1_BUDGET_CAP_USD, "BUDGET_CAP_EXCEEDED", f"total ${float(total_usd):.2f} > cap")
        core_reuse_net = sum(
            (Fraction(compute_exact_budget(s)["hf_job_cost_usd_exact"]) for s in PHASE1_FAMILIES if s.status == "PHASE1_CORE" and s.slug != "siligoedel_v3_v2"),
            Fraction(0, 1),
        )
        return {
            "include_siblings": include_siblings,
            "tier_label": "full10_10_specs_8_families" if include_siblings else "core8f_7_paid_specs_plus_inkling_reuse_8_families",
            "model_count": len(items), "paid_specs_count": len(items), "families_covered": 8,
            "standby_zero_cost_reuse": [] if include_siblings else ["siliinkling2_mini_v2"],
            "rtx_pro_6000_hours": str(total_rtx_hrs), "cpu_basic_hours": str(total_cpu_basic_hrs), "h200_hours": str(total_h200_hrs),
            "total_usd_exact": str(total_usd), "total_cents": int(total_usd * 100 + Fraction(1, 2)),
            "core8f_reuse_inkling_goedel_usd_exact": str(core_reuse_net),
            "core8f_reuse_inkling_goedel_cents": int(core_reuse_net * 100 + Fraction(1, 2)),
            "headroom_usd_exact": str(tier_cap - total_usd),
            "tier_headroom_usd_exact": str(tier_cap - total_usd),
            "hard_cap_headroom_usd_exact": str(PHASE1_BUDGET_CAP_USD - total_usd),
            "timeout_inclusive_pricing": True,
            "unpriced_buffer_usd": "0",
            "tier_cap_usd": str(tier_cap),
            "budget_cap_usd": str(PHASE1_BUDGET_CAP_USD),
            "hard_cap_usd": str(PHASE1_BUDGET_CAP_USD),
            "items": items,
        }


# Exact .slqw v4/v5 binary constants (bit-compatible with sili-vertical/csrc/sili_vertical.h)
SLQW_MAGIC = 0x534C5157
SLQW_VERSION_V4 = 4
SLQW_VERSION_V5 = 5
SLQW_HEADER_BYTES = 256
MAX_SAFETENSORS_SHARD_BYTES = 64 * GIB
MAX_SLQW_ARCHIVE_BYTES = 32 * GIB

_SLQW4_HDR_STRUCT = struct.Struct("<21I4Q4I32s92s")
_SLQW5_HDR_STRUCT = struct.Struct("<21I4Q4I32s8I60s")

ATTN_MASK_GLOBAL = 1 << 0
ATTN_MASK_SWA = 1 << 1
ATTN_MASK_K_EQ_V = 1 << 2
ATTN_MASK_KBIAS_SINK = 1 << 3
ATTN_MASK_NOPE = 1 << 4
ATTN_MASK_VALID = 0x1F  # Exact bits 0..4 (P2-1)

CODEC_ID_MAP: dict[str, int] = {
    "D4_4D4STAR_H64": 1,
    "D4_4D4_H64": 2,
    "E8_H64": 3,
    "MXFP8_G32": 4,
    "FP32_RAW": 5,
    "INT64_RAW": 6,
    "E8_PLE_OFFLINE": 7,
    "D4_SHIFT256_H64": 8,
    "D4_SHIFT256_H128": 9,
}
FFN_ACT_IDS: dict[str, int] = {"silu": 1, "gelu_pytorch_tanh": 2, "relu2": 3, "clamped_swiglu": 4}
SSM_KIND_IDS: dict[str, int] = {"none": 0, "gdn": 1, "mamba2": 2}

# Exact production NVFP4 E2M1 + uE5M3 LUTs (matches sili_vertical/csrc/quant_kernels.c & codecs_ref.py — P1-7)
_NVFP4_LEVELS = (0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0)
_E2M1_SIGNED_LUT = (
    0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0,
    -0.0, -0.5, -1.0, -1.5, -2.0, -3.0, -4.0, -6.0,
)


def _build_u_e5m3_lut() -> tuple[float, ...]:
    vals = [0.0]
    for code in range(1, 255):
        e = code >> 3
        m = code & 7
        if e == 0:
            vals.append((m / 8.0) * (2.0 ** -14))
        else:
            vals.append((1.0 + m / 8.0) * (2.0 ** (e - 15)))
    vals.append(float("nan"))  # 0xFF reserved as NaN sentinel (exact C11/CUDA parity)
    return tuple(vals)


U_E5M3_LUT: tuple[float, ...] = _build_u_e5m3_lut()
U_E5M3_FINITE_LUT: tuple[float, ...] = U_E5M3_LUT[:255]

_RX_COMMIT_SHA40 = re.compile(r"^[0-9a-f]{40}$")
_RX_JOB_ID_TOKEN = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{3,80}$")


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def _reject_nonfinite_json(tok: str) -> Any:
    raise Track2BError("JSON_NONFINITE", f"non-finite JSON constant rejected: {tok!r}")


def load_json_strict_bytes(raw: bytes) -> Any:
    try:
        return json.loads(raw.decode("utf-8"), parse_constant=_reject_nonfinite_json)
    except Track2BError:
        raise
    except Exception as exc:
        raise Track2BError("JSON_INVALID", f"invalid JSON: {exc}") from exc


def iris_fmix32(h: int) -> int:
    h &= 0xFFFFFFFF
    h ^= (h >> 16)
    h = (h * 0x85EBCA6B) & 0xFFFFFFFF
    h ^= (h >> 13)
    h = (h * 0xC2B2AE35) & 0xFFFFFFFF
    h ^= (h >> 16)
    return h


def require_finite_float(val: Any, code: str, name: str) -> float:
    require(type(val) in (int, float), code, f"{name} must be int/float, got {type(val).__name__}")
    f = float(val)
    require(math.isfinite(f), code, f"{name} must be finite, got {val!r}")
    return f


# --- Safe single-open O_NOFOLLOW streaming filesystem primitives & Contained HF Cache Resolver (P0-1, P1-4) ---

def _hf_cache_roots(env: Mapping[str, str] | None = None, extra_roots: Sequence[Path] | None = None) -> list[Path]:
    eff_env = os.environ if env is None else env
    raw_roots: list[Path] = []
    if extra_roots:
        raw_roots.extend(Path(r) for r in extra_roots)
    hub_cache = str(eff_env.get("HF_HUB_CACHE", "")).strip()
    if hub_cache:
        raw_roots.append(Path(hub_cache))
    hf_home = str(eff_env.get("HF_HOME", "")).strip()
    if hf_home:
        raw_roots.append(Path(hf_home) / "hub")
        raw_roots.append(Path(hf_home))
    xdg = str(eff_env.get("XDG_CACHE_HOME", "")).strip()
    if xdg:
        raw_roots.append(Path(xdg) / "huggingface" / "hub")
        raw_roots.append(Path(xdg) / "huggingface")
    home_dir = str(eff_env.get("HOME", "")).strip()
    if home_dir:
        raw_roots.append(Path(home_dir) / ".cache" / "huggingface" / "hub")
        raw_roots.append(Path(home_dir) / ".cache" / "huggingface")
    else:
        raw_roots.append(Path.home() / ".cache" / "huggingface" / "hub")
        raw_roots.append(Path.home() / ".cache" / "huggingface")
    seen: set[str] = set()
    out: list[Path] = []
    for r in raw_roots:
        rp = os.path.realpath(str(r))
        if rp and rp not in seen:
            seen.add(rp)
            out.append(Path(rp))
    return out


def _is_strictly_within_roots(resolved_path: Path, roots: Sequence[Path]) -> bool:
    r_str = str(resolved_path)
    for root in roots:
        rt_str = str(root)
        try:
            if os.path.commonpath([rt_str, r_str]) == rt_str and r_str != rt_str:
                return True
        except ValueError:
            continue
    return False


def _resolve_hf_hub_cache_path(
    path: Path,
    *,
    env: Mapping[str, str] | None = None,
    allowed_roots: Sequence[Path] | None = None,
    max_bytes: int = MAX_SAFETENSORS_SHARD_BYTES,
) -> Path:
    """Safely resolve `hf_hub_download` snapshot symlink strictly inside HF cache root, then open O_NOFOLLOW|O_NONBLOCK + S_ISREG (P0-1)."""
    roots = [Path(os.path.realpath(str(r))) for r in allowed_roots] if allowed_roots is not None else _hf_cache_roots(env)
    resolved = Path(os.path.realpath(str(path)))
    require(
        _is_strictly_within_roots(resolved, roots),
        "SAFE_OPEN_SYMLINK_ESCAPE",
        f"HF cache path {path.name!r} resolved outside trusted HF cache root",
    )
    fd_chk, _ = _safe_open_regular_fd(resolved, max_bytes=max_bytes)
    os.close(fd_chk)
    return resolved


def _evict_hf_hub_downloaded_file(
    raw_path: Path,
    resolved_path: Path,
    *,
    env: Mapping[str, str] | None = None,
    allowed_roots: Sequence[Path] | None = None,
) -> list[str]:
    """Delete a streamed HF Hub shard (snapshot symlink + underlying blob) from container disk (P1-4)."""
    roots = [Path(os.path.realpath(str(r))) for r in allowed_roots] if allowed_roots is not None else _hf_cache_roots(env)
    removed: list[str] = []
    raw_parent_real = Path(os.path.realpath(str(raw_path.parent)))
    if _is_strictly_within_roots(raw_parent_real / raw_path.name, roots):
        try:
            if raw_path.is_symlink() or (raw_path != resolved_path and raw_path.is_file()):
                raw_path.unlink()
                removed.append(f"evicted_snapshot:{raw_path.name}")
        except OSError:
            pass
    if _is_strictly_within_roots(resolved_path, roots):
        try:
            if resolved_path.is_file() and not resolved_path.is_symlink():
                resolved_path.unlink()
                removed.append(f"evicted_blob:{resolved_path.name}")
        except OSError:
            pass
    return removed

def _safe_open_regular_fd(path: Path, max_bytes: int = MAX_SAFETENSORS_SHARD_BYTES) -> tuple[int, int]:
    p_str = str(path)
    require(len(p_str) > 0, "BAD_PATH", "empty path")
    is_abs = p_str.startswith("/")
    parts = [seg for seg in p_str.split("/") if seg and seg != "."]
    require(len(parts) > 0, "BAD_PATH", "invalid path")
    flags_dir = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | getattr(os, "O_CLOEXEC", 0)
    flags_leaf = os.O_RDONLY | os.O_NOFOLLOW | getattr(os, "O_NONBLOCK", 0) | getattr(os, "O_CLOEXEC", 0)
    dirfd = os.open("/" if is_abs else ".", os.O_RDONLY | os.O_DIRECTORY | getattr(os, "O_CLOEXEC", 0))
    try:
        for seg in parts[:-1]:
            nxt = os.open(seg, flags_dir, dir_fd=dirfd)
            os.close(dirfd)
            dirfd = nxt
        leaf_fd = os.open(parts[-1], flags_leaf, dir_fd=dirfd)
        try:
            st = os.fstat(leaf_fd)
            require(stat.S_ISREG(st.st_mode), "SAFE_OPEN_NOT_REGULAR", "target is not a regular file")
            require(0 <= st.st_size <= max_bytes, "FILE_TOO_LARGE", f"size {st.st_size} > {max_bytes}")
            return leaf_fd, int(st.st_size)
        except Exception:
            os.close(leaf_fd)
            raise
    except OSError as exc:
        code = "SAFE_OPEN_SYMLINK" if exc.errno == 40 else "SAFE_OPEN_ERR"
        raise Track2BError(code, f"fail-closed open rejected {path.name}: {exc}") from exc
    finally:
        if dirfd >= 0:
            os.close(dirfd)


def _safe_open_read_bytes(path: Path, max_bytes: int = 64 * MIB) -> bytes:
    """Read small metadata/config/text files safely (never used for multi-GiB shards or .slqw archives)."""
    fd, _ = _safe_open_regular_fd(path, max_bytes=max_bytes)
    try:
        chunks: list[bytes] = []
        tot = 0
        while True:
            buf = os.read(fd, 4 * MIB)
            if not buf:
                break
            tot += len(buf)
            require(tot <= max_bytes, "FILE_TOO_LARGE", "read exceeded limit")
            chunks.append(buf)
        return b"".join(chunks)
    finally:
        os.close(fd)


def _sha256_file_streaming(path: Path, max_bytes: int = MAX_SAFETENSORS_SHARD_BYTES, chunk_bytes: int = 16 * MIB) -> tuple[str, int]:
    fd, file_size = _safe_open_regular_fd(path, max_bytes=max_bytes)
    h = hashlib.sha256()
    tot = 0
    try:
        while True:
            buf = os.read(fd, chunk_bytes)
            if not buf:
                break
            h.update(buf)
            tot += len(buf)
            require(tot <= max_bytes, "FILE_TOO_LARGE", f"{path.name} exceeded limit")
    finally:
        os.close(fd)
    require(tot == file_size, "FILE_SIZE_CHANGED", f"{path.name} size changed during hash")
    return h.hexdigest(), tot


def _safe_atomic_write_bytes(path: Path, data: bytes) -> None:
    parent = path.parent
    tmp_path = parent / f".{path.name}.tmp.{os.getpid()}"
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | getattr(os, "O_CLOEXEC", 0)
    fd = os.open(str(tmp_path), flags, 0o600)
    try:
        view = memoryview(data)
        written = 0
        while written < len(data):
            n = os.write(fd, view[written:])
            require(n > 0, "WRITE_SHORT", "short write")
            written += n
        os.fsync(fd)
    except Exception:
        os.close(fd)
        try:
            os.unlink(str(tmp_path))
        except OSError:
            pass
        raise
    os.close(fd)
    os.replace(str(tmp_path), str(path))


# --- Unified `.slqw v5` Routing Metadata Builder (P2-1, P2-2) ---

def build_v5_routing_fields(spec: ModelFamilySpec) -> dict[str, int]:
    """Canonical `.slqw v5` routing metadata builder (unified with sili_vertical.v5_hf_packer)."""
    ssm_kind = (
        SSM_KIND_IDS["mamba2"] if spec.family_id == FAMILY_IDS["nemotron_h_moe"]
        else (SSM_KIND_IDS["gdn"] if spec.family_id in (FAMILY_IDS["qwen4_moe"], FAMILY_IDS["goedel_gdn_dense"])
              else SSM_KIND_IDS["none"])
    )
    ffn_act = (
        FFN_ACT_IDS["relu2"] if spec.family_id == FAMILY_IDS["nemotron_h_moe"]
        else (FFN_ACT_IDS["gelu_pytorch_tanh"] if spec.family_id in (FAMILY_IDS["gemma4_dense"], FAMILY_IDS["gemma4_moe"])
              else (FFN_ACT_IDS["clamped_swiglu"] if spec.family_id == FAMILY_IDS["gpt_oss_moe"]
                    else FFN_ACT_IDS["silu"]))
    )
    attn_mask = (
        (ATTN_MASK_GLOBAL if spec.n_global_attn_layers > 0 else 0)
        | (ATTN_MASK_SWA if spec.n_swa_layers > 0 else 0)
        | (ATTN_MASK_K_EQ_V if spec.global_k_eq_v else 0)
        | (ATTN_MASK_KBIAS_SINK if spec.family_id == FAMILY_IDS["gpt_oss_moe"] else 0)
        | (ATTN_MASK_NOPE if spec.family_id == FAMILY_IDS["muse_glimmer_dense"] else 0)
    )
    require((attn_mask & ~ATTN_MASK_VALID) == 0, "SLQW5_BAD_ATTN_MASK", f"invalid attn_mask 0x{attn_mask:x}")
    return {
        "family_id": spec.family_id,
        "attn_mask": attn_mask,
        "ssm_kind": ssm_kind,
        "ffn_act": ffn_act,
        "n_global_attn_layers": spec.n_global_attn_layers,
        "n_ssm_layers": spec.n_ssm_layers,
        "swa_window": spec.swa_window,
        "global_head_dim": spec.global_head_dim,
    }


def _default_arch_dict(spec: ModelFamilySpec, bos_id: int = 2, eos_id: int = 1) -> dict[str, int]:
    return {
        "num_layers": spec.num_layers,
        "hidden_size": spec.hidden_size,
        "vocab_size": spec.vocab_size,
        "num_experts": spec.num_experts,
        "top_k": spec.top_k,
        "moe_intermediate_size": 0,
        "hc_count": 4 if spec.family_id == FAMILY_IDS["qwen4_moe"] else 1,
        "hc_lowrank": 256 if spec.family_id == FAMILY_IDS["qwen4_moe"] else 0,
        "ple_layer_idx": 1 if spec.params_ple_cpu > 0 else 0,
        "ple_num_heads": 16 if spec.params_ple_cpu > 0 else 0,
        "ple_head_dim": 128 if spec.params_ple_cpu > 0 else 0,
        "bos_token_id": bos_id,
        "eos_token_id": eos_id,
    }


def _normalize_token_id(val: Any, default: int, field_name: str) -> int:
    if val is None:
        return default
    if type(val) is int:
        require(val >= 0, "BAD_CONFIG", f"{field_name} must be non-negative int")
        return val
    if isinstance(val, list):
        require(len(val) > 0 and type(val[0]) is int and val[0] >= 0, "BAD_CONFIG", f"invalid {field_name} list")
        return val[0]
    raise Track2BError("BAD_CONFIG", f"{field_name} must be int or list[int]")


def extract_config_arch_fields(cfg_obj: Mapping[str, Any], spec: ModelFamilySpec) -> dict[str, int]:
    tc = cfg_obj.get("text_config") if isinstance(cfg_obj.get("text_config"), Mapping) else {}
    def _pick(key: str, default: Any = None) -> Any:
        if key in tc and tc[key] is not None:
            return tc[key]
        if key in cfg_obj and cfg_obj[key] is not None:
            return cfg_obj[key]
        return default

    bos_id = _normalize_token_id(_pick("bos_token_id"), 2, "bos_token_id")
    eos_id = _normalize_token_id(_pick("eos_token_id"), 1, "eos_token_id")
    arch = _default_arch_dict(spec, bos_id=bos_id, eos_id=eos_id)
    arch["num_layers"] = int(_pick("num_hidden_layers", spec.num_layers))
    arch["hidden_size"] = int(_pick("hidden_size", spec.hidden_size))
    arch["vocab_size"] = int(_pick("vocab_size", spec.vocab_size))
    arch["num_experts"] = int(_pick("num_experts", _pick("num_local_experts", _pick("n_routed_experts", spec.num_experts))))
    arch["top_k"] = int(_pick("num_experts_per_tok", _pick("top_k_experts", _pick("experts_per_token", spec.top_k))))
    moe_raw = _pick("moe_intermediate_size", _pick("expert_intermediate_size"))
    if moe_raw is None and (spec.is_moe or arch["num_experts"] > 0):
        if spec.moe_intermediate_size > 0:
            moe_raw = spec.moe_intermediate_size
        else:
            moe_raw = _pick("intermediate_size", 0)
    arch["moe_intermediate_size"] = int(moe_raw) if moe_raw is not None else (spec.moe_intermediate_size if spec.is_moe else 0)
    return arch


# --- Universal .slqw v4 & v5 Container Writer / Streaming Fail-Closed Reader ---

def write_slqw_v4_or_v5(
    path: Path,
    payload: bytes,
    tensors_meta: Sequence[Mapping[str, Any]],
    spec: ModelFamilySpec,
    *,
    version: int = SLQW_VERSION_V5,
    arch: Mapping[str, Any] | None = None,
    extra_manifest: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Write a bit-verified .slqw v4 (Qwen4) or .slqw v5 (universal multi-family) archive."""
    require(version in (SLQW_VERSION_V4, SLQW_VERSION_V5), "SLQW_BAD_VERSION", f"unsupported version={version}")
    if version == SLQW_VERSION_V4:
        require(spec.family_id == FAMILY_IDS["qwen4_moe"], "SLQW_V4_QWEN4_ONLY", "v4 container is Qwen4-specific")

    a = dict(_default_arch_dict(spec) if arch is None else arch)
    v5_fields = build_v5_routing_fields(spec) if version == SLQW_VERSION_V5 else None
    manifest_obj: dict[str, Any] = {
        "schema": "siliqwen4_slqw_manifest.v4" if version == SLQW_VERSION_V4 else "sili_vertical_universal.v5",
        "family_id": spec.family_id,
        "family_name": spec.family_name,
        "slug": spec.slug,
        "base_model": spec.repo_id,
        "base_model_sha": spec.pinned_sha,
        "license": spec.license,
        "license_name": spec.license_name,
        "architecture": a,
        "tensors": list(tensors_meta),
    }
    if v5_fields is not None:
        manifest_obj["v5_ext"] = v5_fields
    if extra_manifest is not None:
        for k, v in extra_manifest.items():
            manifest_obj[str(k)] = v

    manifest_raw = canonical_json_bytes(manifest_obj)
    m_off = SLQW_HEADER_BYTES
    m_len = len(manifest_raw)
    p_off = ((m_off + m_len + 63) // 64) * 64
    pad = b"\x00" * (p_off - (m_off + m_len))

    m_crc = zlib.crc32(manifest_raw) & 0xFFFFFFFF
    p_crc = zlib.crc32(payload) & 0xFFFFFFFF
    p_sha = hashlib.sha256(payload).digest()
    iris_step = iris_fmix32(p_crc ^ m_crc)
    iris_full = iris_fmix32(iris_step ^ len(payload))
    vram_e = spec.vram_hot_experts if spec.is_moe else 0
    cpu_e = (spec.num_experts - spec.vram_hot_experts) if spec.is_moe else 0

    common_u32 = (
        SLQW_MAGIC, version, SLQW_HEADER_BYTES, 2, 0,
        int(a["num_layers"]), int(a["hidden_size"]), int(a["vocab_size"]),
        int(a["num_experts"]), int(a["top_k"]), int(a["moe_intermediate_size"]),
        int(a["hc_count"]), int(a["hc_lowrank"]), max(0, int(a["ple_layer_idx"])),
        int(a["ple_num_heads"]), int(a["ple_head_dim"]),
        int(a["bos_token_id"]), int(a["eos_token_id"]),
        vram_e, cpu_e, len(tensors_meta),
    )

    if version == SLQW_VERSION_V4:
        hdr = _SLQW4_HDR_STRUCT.pack(
            *common_u32, m_off, m_len, p_off, len(payload),
            p_crc, iris_step, iris_full, m_crc, p_sha, b"\x00" * 92,
        )
    else:
        assert_v5 = v5_fields
        require(assert_v5 is not None, "SLQW_BAD_HEADER", "missing v5 routing")
        hdr = _SLQW5_HDR_STRUCT.pack(
            *common_u32, m_off, m_len, p_off, len(payload),
            p_crc, iris_step, iris_full, m_crc, p_sha,
            assert_v5["family_id"], assert_v5["attn_mask"], assert_v5["ssm_kind"], assert_v5["ffn_act"],
            assert_v5["n_global_attn_layers"], assert_v5["n_ssm_layers"], assert_v5["swa_window"], assert_v5["global_head_dim"],
            b"\x00" * 60,
        )

    require(len(hdr) == SLQW_HEADER_BYTES, "SLQW_BAD_HEADER", f"header size {len(hdr)} != 256")
    # P2-8: Stream-write header/manifest/pad/payload in chunks (zero whole-archive 2x RAM blob copy!)
    tmp_path = path.parent / f".{path.name}.tmp.{os.getpid()}"
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | getattr(os, "O_CLOEXEC", 0)
    fd = os.open(str(tmp_path), flags, 0o600)
    fh_sha = hashlib.sha256()
    tot_written = 0
    try:
        def _w_seg(seg: memoryview | bytes) -> None:
            nonlocal tot_written
            mv = memoryview(seg)
            sent = 0
            while sent < len(mv):
                n = os.write(fd, mv[sent:])
                require(n > 0, "WRITE_SHORT", "short archive write")
                sent += n
            fh_sha.update(mv)
            tot_written += len(mv)

        _w_seg(hdr)
        _w_seg(manifest_raw)
        if pad:
            _w_seg(pad)
        mv_pay = memoryview(payload)
        chunk_sz = 16 * MIB
        for off_p in range(0, len(mv_pay), chunk_sz):
            _w_seg(mv_pay[off_p : off_p + chunk_sz])
        os.fsync(fd)
    except Exception:
        os.close(fd)
        if tmp_path.exists():
            tmp_path.unlink()
        raise
    os.close(fd)
    os.replace(str(tmp_path), str(path))
    return {
        "version": version, "file_bytes": tot_written, "manifest_crc32": m_crc,
        "payload_crc32": p_crc, "payload_sha256": p_sha.hex(),
        "archive_sha256": fh_sha.hexdigest(),
    }


def write_slqw5_from_payload_file(
    path: Path,
    payload_path: Path,
    payload_bytes: int,
    payload_crc32: int,
    payload_sha256_bytes: bytes,
    tensors_meta: Sequence[Mapping[str, Any]],
    spec: ModelFamilySpec,
    *,
    arch: Mapping[str, Any] | None = None,
    extra_manifest: Mapping[str, Any] | None = None,
    chunk_bytes: int = 16 * MIB,
) -> dict[str, Any]:
    """Stream-assemble a `.slqw v5` archive from disk payload file (bounded RAM, up to 32 GiB)."""
    require(0 <= payload_bytes <= MAX_SLQW_ARCHIVE_BYTES, "SLQW_BAD_BOUNDS", "payload_bytes out of range")
    a = dict(_default_arch_dict(spec) if arch is None else arch)
    v5_fields = build_v5_routing_fields(spec)
    manifest_obj: dict[str, Any] = {
        "schema": "sili_vertical_universal.v5",
        "family_id": spec.family_id,
        "family_name": spec.family_name,
        "slug": spec.slug,
        "base_model": spec.repo_id,
        "base_model_sha": spec.pinned_sha,
        "license": spec.license,
        "license_name": spec.license_name,
        "architecture": a,
        "v5_ext": v5_fields,
        "tensors": list(tensors_meta),
    }
    if extra_manifest is not None:
        for k, v in extra_manifest.items():
            manifest_obj[str(k)] = v
    manifest_raw = canonical_json_bytes(manifest_obj)
    m_off, m_len = SLQW_HEADER_BYTES, len(manifest_raw)
    p_off = ((m_off + m_len + 63) // 64) * 64
    pad = b"\x00" * (p_off - (m_off + m_len))
    m_crc = zlib.crc32(manifest_raw) & 0xFFFFFFFF
    p_crc = int(payload_crc32) & 0xFFFFFFFF
    iris_step = iris_fmix32(p_crc ^ m_crc)
    iris_full = iris_fmix32(iris_step ^ payload_bytes)
    vram_e = spec.vram_hot_experts if spec.is_moe else 0
    cpu_e = (spec.num_experts - spec.vram_hot_experts) if spec.is_moe else 0

    hdr = _SLQW5_HDR_STRUCT.pack(
        SLQW_MAGIC, SLQW_VERSION_V5, SLQW_HEADER_BYTES, 2, 0,
        int(a["num_layers"]), int(a["hidden_size"]), int(a["vocab_size"]),
        int(a["num_experts"]), int(a["top_k"]), int(a["moe_intermediate_size"]),
        int(a["hc_count"]), int(a["hc_lowrank"]), max(0, int(a["ple_layer_idx"])),
        int(a["ple_num_heads"]), int(a["ple_head_dim"]),
        int(a["bos_token_id"]), int(a["eos_token_id"]),
        vram_e, cpu_e, len(tensors_meta),
        m_off, m_len, p_off, payload_bytes,
        p_crc, iris_step, iris_full, m_crc, payload_sha256_bytes,
        v5_fields["family_id"], v5_fields["attn_mask"], v5_fields["ssm_kind"], v5_fields["ffn_act"],
        v5_fields["n_global_attn_layers"], v5_fields["n_ssm_layers"], v5_fields["swa_window"], v5_fields["global_head_dim"],
        b"\x00" * 60,
    )
    tmp_path = path.parent / f".{path.name}.tmp.{os.getpid()}"
    fd = os.open(str(tmp_path), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | getattr(os, "O_CLOEXEC", 0), 0o600)
    fh_sha = hashlib.sha256()
    try:
        for ch in (hdr, manifest_raw, pad):
            mv = memoryview(ch)
            sent = 0
            while sent < len(mv):
                sent += os.write(fd, mv[sent:])
            fh_sha.update(ch)
        copied = 0
        with open(payload_path, "rb") as pf:
            while True:
                blk = pf.read(chunk_bytes)
                if not blk:
                    break
                mv = memoryview(blk)
                sent = 0
                while sent < len(mv):
                    sent += os.write(fd, mv[sent:])
                fh_sha.update(blk)
                copied += len(blk)
        require(copied == payload_bytes, "SLQW_BAD_BOUNDS", f"copied {copied} != {payload_bytes}")
        os.fsync(fd)
    except Exception:
        os.close(fd)
        if tmp_path.exists():
            tmp_path.unlink()
        raise
    os.close(fd)
    os.replace(str(tmp_path), str(path))
    return {
        "version": SLQW_VERSION_V5, "file_bytes": p_off + payload_bytes,
        "manifest_crc32": m_crc, "payload_crc32": p_crc,
        "payload_sha256": payload_sha256_bytes.hex(), "archive_sha256": fh_sha.hexdigest(),
    }


def read_and_verify_slqw(path: Path, *, max_bytes: int = MAX_SLQW_ARCHIVE_BYTES, chunk_bytes: int = 16 * MIB) -> dict[str, Any]:
    """Fail-closed streaming reader verifying magic, version (4/5), mask, bounds, CRC-32, and SHA-256 (<= 32 GiB)."""
    fd, file_size = _safe_open_regular_fd(path, max_bytes=max_bytes)
    try:
        require(file_size >= SLQW_HEADER_BYTES, "SLQW_BAD_HEADER", f"truncated archive: {file_size} B")
        hdr_raw = os.pread(fd, SLQW_HEADER_BYTES, 0)
        magic, version, hdr_bytes = struct.unpack_from("<3I", hdr_raw, 0)
        require(magic == SLQW_MAGIC, "SLQW_BAD_MAGIC", f"bad magic 0x{magic:08x}")
        require(version in (SLQW_VERSION_V4, SLQW_VERSION_V5), "SLQW_BAD_VERSION", f"bad version {version}")
        require(hdr_bytes == SLQW_HEADER_BYTES, "SLQW_BAD_HEADER", f"bad header_bytes {hdr_bytes}")

        if version == SLQW_VERSION_V4:
            unpacked = _SLQW4_HDR_STRUCT.unpack_from(hdr_raw, 0)
            require(unpacked[30] == b"\x00" * 92, "SLQW_BAD_HEADER", "non-zero v4 reserved bytes")
            v5_ext = None
        else:
            unpacked = _SLQW5_HDR_STRUCT.unpack_from(hdr_raw, 0)
            require(1 <= unpacked[30] <= max(FAMILY_IDS.values()), "SLQW_BAD_HEADER", "bad v5 family_id")
            require((unpacked[31] & ~ATTN_MASK_VALID) == 0, "SLQW_BAD_HEADER", f"bad v5 attn_mask 0x{unpacked[31]:x}")
            require(0 <= unpacked[32] <= 2 and 1 <= unpacked[33] <= 4, "SLQW_BAD_HEADER", "bad v5 ssm/act")
            require(unpacked[38] == b"\x00" * 60, "SLQW_BAD_HEADER", "non-zero v5 reserved bytes")
            v5_ext = {
                "family_id": unpacked[30], "attn_mask": unpacked[31],
                "ssm_kind": unpacked[32], "ffn_act": unpacked[33],
                "n_global_attn_layers": unpacked[34], "n_ssm_layers": unpacked[35],
                "swa_window": unpacked[36], "global_head_dim": unpacked[37],
            }

        m_off, m_len, p_off, p_len = unpacked[21], unpacked[22], unpacked[23], unpacked[24]
        p_crc_exp, _, _, m_crc_exp = unpacked[25], unpacked[26], unpacked[27], unpacked[28]
        p_sha_exp = unpacked[29]

        require(m_off == SLQW_HEADER_BYTES and 0 < m_len <= 64 * MIB and m_off + m_len <= file_size, "SLQW_BAD_BOUNDS", "manifest OOB")
        require(p_off >= m_off + m_len and (p_off % 64) == 0 and (p_off - (m_off + m_len)) < 64 and p_off + p_len == file_size, "SLQW_BAD_BOUNDS", "payload OOB")

        m_bytes = os.pread(fd, m_len, m_off)
        pad_len = p_off - (m_off + m_len)
        pad_bytes = os.pread(fd, pad_len, m_off + m_len) if pad_len > 0 else b""
        require(all(b == 0 for b in pad_bytes), "SLQW_BAD_HEADER", "non-zero alignment pad")
        require((zlib.crc32(m_bytes) & 0xFFFFFFFF) == m_crc_exp, "SLQW_BAD_CRC32", "manifest CRC-32 mismatch")

        file_hasher = hashlib.sha256()
        file_hasher.update(hdr_raw)
        file_hasher.update(m_bytes)
        file_hasher.update(pad_bytes)

        p_crc = 0
        p_sha = hashlib.sha256()
        pos = p_off
        rem = p_len
        while rem > 0:
            blk = os.pread(fd, min(rem, chunk_bytes), pos)
            require(len(blk) > 0, "SLQW_BAD_BOUNDS", "unexpected EOF")
            p_crc = zlib.crc32(blk, p_crc) & 0xFFFFFFFF
            p_sha.update(blk)
            file_hasher.update(blk)
            pos += len(blk)
            rem -= len(blk)
        require(p_crc == p_crc_exp, "SLQW_BAD_CRC32", "payload CRC-32 mismatch")
        require(p_sha.digest() == p_sha_exp, "SLQW_BAD_SHA256", "payload SHA-256 mismatch")

        manifest = load_json_strict_bytes(m_bytes)
        return {
            "version": version,
            "file_bytes": file_size,
            "payload_offset": p_off,
            "payload_bytes": p_len,
            "num_layers": unpacked[5],
            "hidden_size": unpacked[6],
            "vocab_size": unpacked[7],
            "v5_ext": v5_ext,
            "manifest": manifest,
            "payload_sha256": p_sha_exp.hex(),
            "archive_sha256": file_hasher.hexdigest(),
        }
    finally:
        os.close(fd)


# --- Exact Algebraic Lattice Moment Oracles (0 floats!) ---

def verify_d4_codebooks_exact_skewness() -> dict[str, Any]:
    """Exact Fraction verification of D^1 = D^3 = 0 on D4_SHIFT256 (256-pt) & D4_4D4STAR (64-pt) vs Z1 INT4."""
    d4_shift_pts: list[tuple[Fraction, Fraction, Fraction, Fraction]] = []
    odds = (-5, -3, -1, 1, 3, 5)
    for a in odds:
        for b in odds:
            for c in odds:
                for d in odds:
                    if ((a + b + c + d) % 4) == 0 and (a * a + b * b + c * c + d * d) <= 36:
                        d4_shift_pts.append((Fraction(a, 2), Fraction(b, 2), Fraction(c, 2), Fraction(d, 2)))
    require(len(d4_shift_pts) == 256, "D4_BALL_CARDINALITY", f"expected 256 pts, got {len(d4_shift_pts)}")

    d4_star64: list[tuple[Fraction, Fraction, Fraction, Fraction]] = []
    for s0 in (-1, 1):
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                for s3 in (-1, 1):
                    d4_star64.append((Fraction(s0, 2), Fraction(s1, 2), Fraction(s2, 2), Fraction(s3, 2)))
                    d4_star64.append((Fraction(s0), Fraction(s1), Fraction(s2), Fraction(s3)))
    for i in range(4):
        for s in (-2, 2):
            v = [Fraction(0)] * 4
            v[i] = Fraction(s)
            d4_star64.append((v[0], v[1], v[2], v[3]))
    for i in range(4):
        for j in range(i + 1, 4):
            for si in (-1, 1):
                for sj in (-1, 1):
                    v = [Fraction(0)] * 4
                    v[i], v[j] = Fraction(si), Fraction(sj)
                    d4_star64.append((v[0], v[1], v[2], v[3]))
    require(len(d4_star64) == 64, "D4_STAR64_CARDINALITY", f"expected 64 pts, got {len(d4_star64)}")

    def _max_odd_moments(pts: list[tuple[Fraction, Fraction, Fraction, Fraction]]) -> tuple[Fraction, Fraction]:
        m1 = max(abs(sum(p[i] for p in pts)) for i in range(4))
        m3 = Fraction(0)
        for i in range(4):
            for j in range(4):
                for k in range(4):
                    s = abs(sum(p[i] * p[j] * p[k] for p in pts))
                    if s > m3:
                        m3 = s
        return m1, m3

    m1_256, m3_256 = _max_odd_moments(d4_shift_pts)
    m1_64, m3_64 = _max_odd_moments(d4_star64)
    z1_int4_cubic = sum(k * k * k for k in range(-8, 8))
    require(m1_256 == 0 and m3_256 == 0, "D4_SHIFT256_SKEW_NONZERO", "D4_SHIFT256 failed D^1=D^3=0")
    require(m1_64 == 0 and m3_64 == 0, "D4_STAR64_SKEW_NONZERO", "D4_4D4STAR failed D^1=D^3=0")
    require(z1_int4_cubic == -512, "Z1_NEG_CONTROL_BAD", "Z1 INT4 cubic bias should be -512")

    return {
        "d4_shift256_count": len(d4_shift_pts), "d4_shift256_max_d1": str(m1_256), "d4_shift256_max_d3": str(m3_256),
        "d4_star64_count": len(d4_star64), "d4_star64_max_d1": str(m1_64), "d4_star64_max_d3": str(m3_64),
        "z1_int4_cubic_bias": z1_int4_cubic,
    }


# --- Fail-Closed Kernel & Adapter Reference Oracles (Exact Production uE5M3 — P1-7) ---

def validate_fp8_e4m3fn_scales(packed: bytes, n_groups: int, group_stride: int) -> None:
    require(n_groups >= 0 and group_stride > 0, "BAD_SCALE_ARGS", "invalid group count/stride")
    require(len(packed) >= n_groups * group_stride, "BAD_SCALE_BOUNDS", "packed buffer too small")
    for g in range(n_groups):
        sc_byte = packed[g * group_stride]
        if (sc_byte & 0x7F) == 0x7F:
            raise Track2BError("FP8_NAN_SCALE", f"FP8 E4M3FN NaN scale 0x{sc_byte:02x} at group {g}")


def _nearest_ue5m3_code(target: float) -> int:
    """Exact nearest-scale uE5M3 code in 0..254 matching production sili_vertical codecs_ref.py (P1-7)."""
    if target <= 0.0:
        return 0
    lo, hi = 0, 254
    while lo < hi:
        mid = (lo + hi) // 2
        if U_E5M3_FINITE_LUT[mid] < target:
            lo = mid + 1
        else:
            hi = mid
    i_hi = lo
    i_lo = max(0, i_hi - 1)
    return i_hi if (U_E5M3_FINITE_LUT[i_hi] - target) < (target - U_E5M3_FINITE_LUT[i_lo]) else i_lo


def nvfp4_pack_ref(vec: Sequence[float]) -> tuple[bytes, int]:
    """Fail-closed 16-element NVFP4 KV block packer using exact production uE5M3 LUT (P1-7)."""
    require(len(vec) == 16, "NVFP4_BAD_LEN", f"expected 16 elements, got {len(vec)}")
    vals: list[float] = []
    amax = 0.0
    for idx, x in enumerate(vec):
        f = require_finite_float(x, "NVFP4_NAN_INPUT", f"vec[{idx}]")
        vals.append(f)
        if abs(f) > amax:
            amax = abs(f)
    if amax == 0.0:
        return b"\x00" * 8, 0
    raw_sc = amax / 6.0
    sc_u8 = max(1, min(254, _nearest_ue5m3_code(raw_sc)))
    eff_scale = U_E5M3_LUT[sc_u8]
    nibbles: list[int] = []
    for f in vals:
        mag = min(abs(f) / eff_scale, 6.0)
        best_i = min(range(8), key=lambda i: abs(_NVFP4_LEVELS[i] - mag))
        sign = 8 if (f < 0.0 and best_i > 0) else 0
        nibbles.append(sign | best_i)
    packed = bytes(((nibbles[2 * i + 1] << 4) | nibbles[2 * i]) for i in range(8))
    return packed, sc_u8


def nvfp4_unpack_ref(packed: bytes, sc_u8: int) -> list[float]:
    require(len(packed) == 8, "NVFP4_BAD_LEN", "expected 8 packed bytes")
    require(type(sc_u8) is int and 0 <= sc_u8 < 255, "FP8_NAN_SCALE", f"invalid uE5M3 NaN scale {sc_u8}")
    eff_scale = U_E5M3_LUT[sc_u8]
    out: list[float] = []
    for b in packed:
        for nib in (b & 0x0F, (b >> 4) & 0x0F):
            val = _NVFP4_LEVELS[nib & 0x07] * eff_scale
            out.append(-val if (nib & 0x08) else val)
    return out


def adapter_mamba2_step_ref(
    state: list[list[float]], x_vec: Sequence[float], b_vec: Sequence[float], c_vec: Sequence[float],
    dt: float, a_val: float, d_skip: float,
) -> tuple[list[float], list[list[float]]]:
    """Exact single-head FP32 Mamba-2 update (deterministic NaN > decay priority & acc/out finiteness — P2-6)."""
    dt_f = require_finite_float(dt, "MAMBA2_NONFINITE", "dt")
    a_f = require_finite_float(a_val, "MAMBA2_NONFINITE", "a_val")
    d_f = require_finite_float(d_skip, "MAMBA2_NONFINITE", "d_skip")
    d_dim, n_dim = len(x_vec), len(b_vec)
    require(len(state) == d_dim and len(c_vec) == n_dim, "MAMBA2_DIM_MISMATCH", "state/vector dim mismatch")
    x_f = [require_finite_float(x_vec[i], "MAMBA2_NONFINITE", f"x[{i}]") for i in range(d_dim)]
    b_f = [require_finite_float(b_vec[j], "MAMBA2_NONFINITE", f"B[{j}]") for j in range(n_dim)]
    c_f = [require_finite_float(c_vec[j], "MAMBA2_NONFINITE", f"C[{j}]") for j in range(n_dim)]
    st_f = []
    for i in range(d_dim):
        require(len(state[i]) == n_dim, "MAMBA2_DIM_MISMATCH", "state row len mismatch")
        st_f.append([require_finite_float(state[i][j], "MAMBA2_NONFINITE", f"state[{i}][{j}]") for j in range(n_dim)])
    require(dt_f >= 0.0 and a_f <= 0.0, "MAMBA2_UNSTABLE_DECAY", f"require dt>=0, A<=0; got dt={dt_f}, A={a_f}")
    decay = math.exp(dt_f * a_f)
    next_state: list[list[float]] = []
    y_out: list[float] = []
    for i in range(d_dim):
        xi = x_f[i]
        new_row: list[float] = []
        acc = 0.0
        for j in range(n_dim):
            ns = decay * st_f[i][j] + (dt_f * b_f[j]) * xi
            require(math.isfinite(ns), "MAMBA2_NONFINITE", "state overflow")
            new_row.append(ns)
            acc += c_f[j] * ns
            require(math.isfinite(acc), "MAMBA2_NONFINITE", "acc overflow")
        ov = acc + d_f * xi
        require(math.isfinite(ov), "MAMBA2_NONFINITE", "out overflow")
        next_state.append(new_row)
        y_out.append(ov)
    return y_out, next_state


def adapter_activations_ref(
    gate: float, up: float, mode: str, *, logit_softcap: float | None = None
) -> float:
    g = require_finite_float(gate, "ACT_NONFINITE", "gate")
    u = require_finite_float(up, "ACT_NONFINITE", "up")
    if mode == "silu":
        y = (g / (1.0 + math.exp(-max(-60.0, min(60.0, g))))) * u
    elif mode == "gelu_pytorch_tanh":
        k = math.sqrt(2.0 / math.pi)
        y = (0.5 * g * (1.0 + math.tanh(k * (g + 0.044715 * g * g * g)))) * u
    elif mode == "relu2":
        r = g if g > 0.0 else 0.0
        y = r * r
    elif mode == "clamped_swiglu":
        gc = min(g, 7.0)
        uc = max(-7.0, min(7.0, u))
        sig = 1.0 / (1.0 + math.exp(-max(-60.0, min(60.0, 1.702 * gc))))
        y = (gc * sig) * (uc + 1.0)
    else:
        raise Track2BError("ACT_UNKNOWN_MODE", f"unknown activation mode {mode!r}")
    if logit_softcap is not None:
        cap = require_finite_float(logit_softcap, "ACT_BAD_SOFTCAP", "logit_softcap")
        require(cap > 0.0, "ACT_BAD_SOFTCAP", "logit_softcap must be > 0")
        y = cap * math.tanh(y / cap)
    return y


def verify_kbias_separation_oracle() -> dict[str, Any]:
    """Prove 0-bpw analytical k_bias separation vs unseparated production uE5M3 NVFP4 quantization (P1-7)."""
    rng = random.Random(20261205)
    q = [rng.gauss(0.0, 1.0) for _ in range(16)]
    k_lin = [rng.gauss(0.0, 0.5) for _ in range(16)]
    k_bias = [rng.choice((-18.0, 18.0)) + rng.gauss(0.0, 1.0) for _ in range(16)]
    exact_dot = sum(qi * (ki + bi) for qi, ki, bi in zip(q, k_lin, k_bias))

    pk_sep, sc_sep = nvfp4_pack_ref(k_lin)
    k_lin_hat = nvfp4_unpack_ref(pk_sep, sc_sep)
    sep_dot = sum(qi * ki for qi, ki in zip(q, k_lin_hat)) + sum(qi * bi for qi, bi in zip(q, k_bias))
    err_sep = abs(exact_dot - sep_dot)

    pk_bad, sc_bad = nvfp4_pack_ref([ki + bi for ki, bi in zip(k_lin, k_bias)])
    k_bad_hat = nvfp4_unpack_ref(pk_bad, sc_bad)
    bad_dot = sum(qi * ki for qi, ki in zip(q, k_bad_hat))
    err_bad = abs(exact_dot - bad_dot)

    require(err_bad > err_sep * 5.0, "K_BIAS_ORACLE_WEAK", "separated k_bias should strongly beat unseparated")
    return {
        "scale_format": "uE5M3_production_exact",
        "err_separated": round(err_sep, 6),
        "err_unseparated": round(err_bad, 6),
        "error_ratio": round(err_bad / max(err_sep, 1e-12), 2),
    }


def evaluate_ple_r2_auto_gate(rows: Sequence[Sequence[float]], cluster_ids: Sequence[int]) -> dict[str, Any]:
    n = len(rows)
    require(n >= 4 and len(cluster_ids) == n, "PLE_BAD_INPUT", "need >=4 rows with matching cluster_ids")
    d = len(rows[0])
    groups: dict[int, list[int]] = {}
    for idx, cid in enumerate(cluster_ids):
        groups.setdefault(cid, []).append(idx)
    k = len(groups)
    require(k < n, "PLE_BAD_CLUSTERS", "number of clusters must be < n")
    global_mean = [sum(rows[i][j] for i in range(n)) / n for j in range(d)]
    ss_tot = sum(sum((rows[i][j] - global_mean[j]) ** 2 for j in range(d)) for i in range(n))
    ss_res = 0.0
    for idxs in groups.values():
        m = len(idxs)
        c_mean = [sum(rows[i][j] for i in idxs) / m for j in range(d)]
        ss_res += sum(sum((rows[i][j] - c_mean[j]) ** 2 for j in range(d)) for i in idxs)
    r2 = 1.0 - (ss_res / max(ss_tot, 1e-12))
    r2_adj = 1.0 - (1.0 - r2) * (n - 1) / max(n - k, 1)
    return {"r2_adj": round(r2_adj, 6), "centroids_enabled": r2_adj >= 0.30, "n_rows": n, "n_clusters": k}


def validate_deltaw_ctx_slot(slot_bytes: int) -> None:
    sz = require_exact_int(slot_bytes, "DELTAW_BAD_INT", "slot_bytes")
    require(0 < sz <= DELTA_W_CTX_SLOT_BYTES, "DELTAW_SLOT_OVERFLOW", f"slot {sz} B exceeds 5.5 MiB")


# --- HF Jobs Production Runner, Vectorized GPU Packer, Hub Staging & Teardown ---

CORE8F_BUDGET_CAP_USD = Fraction(2999, 100)  # <= $29.99 (exact $29.985)
FULL10_BUDGET_CAP_USD = Fraction(3961, 100)  # <= $39.61 (exact $39.610)
ENERGY_DISCLAIMER_VERBATIM = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable "
    "variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."
)
SLUG_TO_SPEC: dict[str, ModelFamilySpec] = {s.slug: s for s in PHASE1_FAMILIES}


def resolve_slug_or_family(name: str) -> str:
    key = name.strip()
    if key in SLUG_TO_SPEC:
        return key
    low = key.lower()
    if low in FAMILY_IDS:
        fid = FAMILY_IDS[low]
        matches = [s.slug for s in PHASE1_FAMILIES if s.family_id == fid]
        if len(matches) == 1:
            return matches[0]
        core = [s.slug for s in PHASE1_FAMILIES if s.family_id == fid and s.status == "PHASE1_CORE"]
        if len(core) == 1:
            return core[0]
    raise Track2BError("UNKNOWN_SLUG", f"unknown slug or family {name!r}")


_RX_LEAK_PATH_OR_SECRET = re.compile(
    r"(?:/ho" + r"me/|/Us" + r"ers/"
    r"|hf_[A-Za-z0-9]{20}|ghp_[A-Za-z0-9]{20}|gho_[A-Za-z0-9]{20}"
    r"|github_pat_[A-Za-z0-9_]{20}|sk-[A-Za-z0-9]{20}|AKIA[0-9A-Z]{16})"
)
_RX_INTERNAL_ID = re.compile(
    r"(?:(?i:\btrack[-_ ]s\d+[a-z0-9_-]*\b)"
    r"|\bEXP-" + r"Q\d+[A-Za-z0-9_-]*\b"
    r"|\bKG-[A-Z0-9][A-Z0-9_-]*\b"
    r"|\bSO" + r"P-\d+[A-Za-z0-9-]*\b"
    r"|\bCS-\d+[A-Za-z0-9-]*\b"
    r"|\bAUD" + r"IT-(?:S\d+|\d+)[A-Za-z0-9._-]*\b"
    r"|\bWave-\d+\b|\bPass #\d+\b|\bPor" + r"tal \d+\b"
    r"|\bCLAIMS-RULING\b|expedi" + r"tion/track-|Projects/expedi" + r"tion"
    r"|(?<![/A-Za-z0-9_])#[3456]\d{3}\b)"
)
_RX_GENERIC_MARKETING_SLOP = re.compile(
    r"(?i:\b(?:game[- ]changing|revolutionary|groundbreaking|seamless synergy|delve into|unlock the full potential)\b)"
)
_STRIP_PREFIXES = (
    "visual.",
    "vision_tower.",
    "vision_model.",
    "vision_adapter.",
    "vision_projection.",
    "embed_vision.",
    "multi_modal_projector.",
    "audio_tower.",
    "embed_audio.",
    "model.visual.",
    "model.vision_tower.",
    "model.vision_model.",
    "model.vision_adapter.",
    "model.vision_projection.",
    "model.embed_vision.",
    "model.multi_modal_projector.",
    "model.audio_tower.",
    "model.embed_audio.",
    "model.language_model.visual.",
    "model.language_model.vision_tower.",
    "model.language_model.vision_model.",
    "model.language_model.vision_adapter.",
    "model.language_model.vision_projection.",
    "model.language_model.embed_vision.",
    "model.language_model.multi_modal_projector.",
    "model.language_model.audio_tower.",
    "model.language_model.embed_audio.",
    "mtp.",
    "mtp_head.",
    "model.mtp.",
)


def _spec_timeout_min(spec: ModelFamilySpec, stage: int = 1) -> int:
    return spec_stage_timeout_minutes(spec, stage=stage)


def _spec_stage_cost_usd(spec: ModelFamilySpec, stage: int = 1) -> Fraction:
    t_min = _spec_timeout_min(spec, stage=stage)
    flavor = spec.hf_job_flavor if stage == 1 else str(spec.hf_job_stage2_flavor)
    return Fraction(t_min, 60) * HF_JOB_PRICE_PER_HR[flavor]


def _spec_exact_cost_usd(spec: ModelFamilySpec) -> Fraction:
    """Exact timeout-inclusive cost ceiling (0 unpriced buffer — P1-2)."""
    c = _spec_stage_cost_usd(spec, stage=1)
    if spec.hf_job_stage2_flavor is not None and spec.hf_job_stage2_hours_num > 0:
        c += _spec_stage_cost_usd(spec, stage=2)
    return c


def _fwht64_py(vals64: Sequence[float]) -> list[float]:
    out = [float(v) for v in vals64]
    h = 1
    while h < 64:
        step = h * 2
        for i in range(0, 64, step):
            for j in range(i, i + h):
                u, v = out[j], out[j + h]
                out[j], out[j + h] = u + v, u - v
        h = step
    return [v * 0.125 for v in out]


def _fp8_lut() -> tuple[float, ...]:
    vals = []
    for b in range(256):
        sign = -1.0 if ((b >> 7) & 1) else 1.0
        exp, mant = (b >> 3) & 0x0F, b & 0x07
        if exp == 0:
            vals.append(sign * (mant / 8.0) * (2.0 ** -6))
        elif exp == 15 and mant == 7:
            vals.append(float("nan"))
        else:
            vals.append(sign * (1.0 + mant / 8.0) * (2.0 ** (exp - 7)))
    return tuple(vals)


_FP8_LUT = _fp8_lut()
_FP8_POS = _FP8_LUT[1:127]
_D4_SHIFT256 = tuple(
    (a, b, c, d)
    for a in (-2.5, -1.5, -0.5, 0.5, 1.5, 2.5)
    for b in (-2.5, -1.5, -0.5, 0.5, 1.5, 2.5)
    for c in (-2.5, -1.5, -0.5, 0.5, 1.5, 2.5)
    for d in (-2.5, -1.5, -0.5, 0.5, 1.5, 2.5)
    if (int(round(a + b + c + d)) % 2 == 0) and (a * a + b * b + c * c + d * d <= 9.0 + 1e-9)
)


def _build_d4_star64() -> tuple[tuple[float, float, float, float], ...]:
    pts: list[tuple[float, float, float, float]] = []
    for s0 in (-1, 1):
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                for s3 in (-1, 1):
                    pts.append((0.5 * s0, 0.5 * s1, 0.5 * s2, 0.5 * s3))
                    pts.append((float(s0), float(s1), float(s2), float(s3)))
    for i in range(4):
        for s in (-2, 2):
            v = [0.0, 0.0, 0.0, 0.0]
            v[i] = float(s)
            pts.append((v[0], v[1], v[2], v[3]))
    for i in range(4):
        for j in range(i + 1, 4):
            for si in (-1, 1):
                for sj in (-1, 1):
                    v = [0.0, 0.0, 0.0, 0.0]
                    v[i], v[j] = float(si), float(sj)
                    pts.append((v[0], v[1], v[2], v[3]))
    return tuple(pts)


_D4_STAR64 = _build_d4_star64()
_E8_SHIFT = tuple((0.5 if i == 0 else 0.0) + 1.37e-6 * (0.31 + (0.66 * i) / 7.0) for i in range(8))
_E8_B: tuple[tuple[float, ...], ...] = (
    (2.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0), (-1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0),
    (0.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0), (0.0, 0.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0),
    (0.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0, 0.0), (0.0, 0.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0),
    (0.0, 0.0, 0.0, 0.0, 0.0, -1.0, 1.0, 0.0), (0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5),
)


def _nearest_fp8_pos(target: float) -> int:
    lo, hi = 0, len(_FP8_POS) - 1
    while lo < hi:
        mid = (lo + hi) // 2
        if _FP8_POS[mid] < target:
            lo = mid + 1
        else:
            hi = mid
    i_hi = lo
    i_lo = max(0, i_hi - 1)
    return (i_hi if (_FP8_POS[i_hi] - target) < (target - _FP8_POS[i_lo]) else i_lo) + 1


def _pack_d4_group(vals: Sequence[float], *, codebook: Sequence[tuple[float, float, float, float]], mults: tuple[float, ...], bits6: bool) -> bytes:
    n = len(vals)
    rot = _fwht64_py(vals[:64]) + (_fwht64_py(vals[64:]) if n == 128 else [])
    rms = max(math.sqrt(sum(v * v for v in rot) / float(n)), 1e-8)
    best_mse, best_sb, best_codes = float("inf"), 1, [0] * (n // 4)
    for mult in mults:
        sb = _nearest_fp8_pos(min(max(rms * mult, _FP8_POS[0]), _FP8_POS[-1]))
        sc = _FP8_LUT[sb]
        inv_sc = 1.0 / sc
        codes = [0] * (n // 4)
        mse = 0.0
        for p in range(n // 4):
            y0, y1, y2, y3 = (rot[4 * p + k] * inv_sc for k in range(4))
            bc, bd2 = 0, float("inf")
            for ci, pt in enumerate(codebook):
                d2 = (y0 - pt[0]) ** 2 + (y1 - pt[1]) ** 2 + (y2 - pt[2]) ** 2 + (y3 - pt[3]) ** 2
                if d2 < bd2:
                    bd2, bc = d2, ci
            codes[p] = bc
            pt = codebook[bc]
            for k in range(4):
                diff = rot[4 * p + k] - pt[k] * sc
                mse += diff * diff
        if mse < best_mse:
            best_mse, best_sb, best_codes = mse, sb, codes
    if not bits6:
        return bytes([best_sb] + best_codes)
    out = bytearray([best_sb])
    for t in range(8):
        c0, c1, c2, c3 = best_codes[4 * t : 4 * t + 4]
        out.append((c0 & 0x3F) | ((c1 & 0x03) << 6))
        out.append(((c1 >> 2) & 0x0F) | ((c2 & 0x0F) << 4))
        out.append(((c2 >> 4) & 0x03) | ((c3 & 0x3F) << 2))
    return bytes(out)


def _decode_d8(vec: Sequence[float]) -> list[float]:
    f = [float(int(math.floor(x + 0.5))) for x in vec]
    if (int(round(sum(f))) & 1) == 0:
        return f
    wi = max(range(8), key=lambda i: abs(vec[i] - f[i]))
    f[wi] += 1.0 if (vec[wi] - f[wi]) >= 0.0 else -1.0
    return f


def _decode_e8(vec: Sequence[float]) -> list[float]:
    c1 = _decode_d8(vec)
    c2 = [y + 0.5 for y in _decode_d8([x - 0.5 for x in vec])]
    return c2 if sum((x - b) ** 2 for x, b in zip(vec, c2)) < sum((x - a) ** 2 for x, a in zip(vec, c1)) else c1


def _pack_e8_64(vals64: Sequence[float]) -> bytes:
    rot = _fwht64_py(vals64)
    amax = max(abs(v) for v in rot)
    sb = _nearest_fp8_pos(min(max(amax / 5.5, _FP8_POS[0]), _FP8_POS[-1]))
    inv_sc = 1.0 / _FP8_LUT[sb]
    out = bytearray([sb])
    for blk in range(8):
        y8 = [rot[8 * blk + i] * inv_sc + _E8_SHIFT[i] for i in range(8)]
        c = _decode_e8(y8)
        m = [int(round(2.0 * ci)) for ci in c]
        z7 = m[7]
        z6 = (m[6] - m[7]) // 2
        z5 = (m[5] - m[7]) // 2 + z6
        z4 = (m[4] - m[7]) // 2 + z5
        z3 = (m[3] - m[7]) // 2 + z4
        z2 = (m[2] - m[7]) // 2 + z3
        z1 = (m[1] - m[7]) // 2 + z2
        z0 = (m[0] - m[7] + 2 * z1) // 4
        ks = (z0 & 15, z1 & 15, z2 & 15, z3 & 15, z4 & 15, z5 & 15, z6 & 15, z7 & 15)
        for j in range(4):
            out.append(ks[2 * j] | (ks[2 * j + 1] << 4))
    return bytes(out)


def _unpack_d4_shift256_h64(buf17: bytes | memoryview) -> list[float]:
    require(len(buf17) == 17 and (buf17[0] & 0x7F) != 0x7F, "FP8_NAN_SCALE", "bad D4_SHIFT256_H64")
    sc = _FP8_LUT[buf17[0]]
    rot = [pt[k] * sc for p in range(16) for pt in (_D4_SHIFT256[buf17[1 + p]],) for k in range(4)]
    return _fwht64_py(rot)


def _unpack_d4_4d4star_h64(buf25: bytes | memoryview) -> list[float]:
    require(len(buf25) == 25 and (buf25[0] & 0x7F) != 0x7F, "FP8_NAN_SCALE", "bad D4_4D4STAR")
    sc = _FP8_LUT[buf25[0]]
    rot: list[float] = []
    for t in range(8):
        b0, b1, b2 = buf25[1 + 3 * t], buf25[2 + 3 * t], buf25[3 + 3 * t]
        for c in (b0 & 0x3F, ((b0 >> 6) & 3) | ((b1 & 0x0F) << 2), ((b1 >> 4) & 0x0F) | ((b2 & 3) << 4), (b2 >> 2) & 0x3F):
            pt = _D4_STAR64[c]
            rot.extend((pt[0] * sc, pt[1] * sc, pt[2] * sc, pt[3] * sc))
    return _fwht64_py(rot[:64]) + _fwht64_py(rot[64:])


def _unpack_d4_shift256_h128(buf33: bytes | memoryview) -> list[float]:
    require(len(buf33) == 33 and (buf33[0] & 0x7F) != 0x7F, "FP8_NAN_SCALE", "bad D4_SHIFT256_H128")
    sc = _FP8_LUT[buf33[0]]
    rot = [pt[k] * sc for p in range(32) for pt in (_D4_SHIFT256[buf33[1 + p]],) for k in range(4)]
    return _fwht64_py(rot[:64]) + _fwht64_py(rot[64:])


def _unpack_e8_64(buf33: bytes | memoryview) -> list[float]:
    require(len(buf33) == 33 and (buf33[0] & 0x7F) != 0x7F, "FP8_NAN_SCALE", "bad E8")
    sc = _FP8_LUT[buf33[0]]
    dec: list[float] = []
    for blk in range(8):
        nibs: list[int] = []
        for j in range(4):
            bv = buf33[1 + 4 * blk + j]
            nibs.extend((bv & 15, (bv >> 4) & 15))
        x = [sum(float(nibs[r]) * _E8_B[r][c] for r in range(8)) for c in range(8)]
        q = _decode_e8([(x[i] - _E8_SHIFT[i]) / 16.0 for i in range(8)])
        dec.extend(((x[i] - 16.0 * q[i]) - _E8_SHIFT[i]) * sc for i in range(8))
    return _fwht64_py(dec)


def _pack_mxfp8_g32(vals: Sequence[float]) -> bytes:
    out = bytearray()
    for g in range(len(vals) // 32):
        blk = vals[g * 32 : (g + 1) * 32]
        amax = max(abs(v) for v in blk)
        exp_e = 127 if amax == 0.0 else max(0, min(254, int(math.ceil(math.log2(max(amax / 448.0, 2.0 ** -126)))) + 127))
        sc = math.ldexp(1.0, exp_e - 127)
        out.append(exp_e)
        inv = 1.0 / sc
        for v in blk:
            s_v = max(-448.0, min(448.0, v * inv))
            sign = 0x80 if s_v < 0.0 else 0x00
            a = abs(s_v)
            if a == 0.0:
                out.append(0x00)  # P2-6: canonical +0.0 matching vectorized Torch
            elif a < 2.0 ** -6:
                mant = min(7, int(round(a / (2.0 ** -9))))
                out.append((sign | mant) if mant > 0 else 0x00)
            else:
                e = max(1, min(15, int(math.floor(math.log2(a))) + 7))
                mant = int(round((a / (2.0 ** (e - 7)) - 1.0) * 8.0))
                if mant >= 8:
                    mant, e = 0, e + 1
                if e >= 15 and mant >= 7:
                    e, mant = 15, 6
                out.append(sign | (e << 3) | mant)
    return bytes(out)


# --- Vectorized PyTorch / CUDA GPU Quantizer (P0-4) ---

def _fwht_orth_torch(x: Any, block_size: int = 64) -> Any:
    import torch

    orig_shape = x.shape
    h = x.reshape(-1, block_size)
    step = 1
    while step < block_size:
        h = h.reshape(-1, block_size // (2 * step), 2, step)
        a, b = h[:, :, 0, :], h[:, :, 1, :]
        h = torch.stack((a + b, a - b), dim=2).reshape(-1, block_size)
        step *= 2
    return (h * (1.0 / math.sqrt(float(block_size)))).reshape(orig_shape)


def _quantize_pos_scales_fp8_torch(scales: Any, pos_lut: Any) -> tuple[Any, Any]:
    import torch

    clamped = scales.to(pos_lut.dtype).clamp(min=_FP8_POS[0], max=_FP8_POS[-1])
    idx_hi = torch.searchsorted(pos_lut, clamped).clamp(min=0, max=125)
    idx_lo = (idx_hi - 1).clamp(min=0)
    use_hi = (pos_lut[idx_hi] - clamped) < (clamped - pos_lut[idx_lo])
    idx = torch.where(use_hi, idx_hi, idx_lo)
    return (idx + 1).to(torch.uint8), pos_lut[idx]


def _decode_dn_torch(x: Any) -> Any:
    import torch

    f = torch.floor(x + 0.5)
    parity = torch.round(f.sum(dim=-1)).to(torch.int64) & 1
    if not bool(parity.any()):
        return f
    diff = x - f
    worst_idx = diff.abs().argmax(dim=-1, keepdim=True)
    delta = torch.where(torch.gather(diff, -1, worst_idx) >= 0.0, 1.0, -1.0)
    return f.scatter_add(-1, worst_idx, delta * parity.unsqueeze(-1).to(x.dtype))


def _decode_e8_torch(x: Any) -> Any:
    import torch

    c1 = _decode_dn_torch(x)
    c2 = _decode_dn_torch(x - 0.5) + 0.5
    return torch.where(((x - c2) ** 2).sum(dim=-1, keepdim=True) < ((x - c1) ** 2).sum(dim=-1, keepdim=True), c2, c1)


def _e8_encode_points_torch(c: Any) -> Any:
    import torch

    dt = c.dtype
    z7 = torch.round(2.0 * c[..., 7]).to(torch.int64)
    hz7 = 0.5 * z7.to(dt)
    z6 = torch.round(c[..., 6] - hz7).to(torch.int64)
    z5 = torch.round(c[..., 5] + z6.to(dt) - hz7).to(torch.int64)
    z4 = torch.round(c[..., 4] + z5.to(dt) - hz7).to(torch.int64)
    z3 = torch.round(c[..., 3] + z4.to(dt) - hz7).to(torch.int64)
    z2 = torch.round(c[..., 2] + z3.to(dt) - hz7).to(torch.int64)
    z1 = torch.round(c[..., 1] + z2.to(dt) - hz7).to(torch.int64)
    z0 = torch.round((c[..., 0] + z1.to(dt) - hz7) * 0.5).to(torch.int64)
    return (torch.stack((z0, z1, z2, z3, z4, z5, z6, z7), dim=-1) & 15).to(torch.uint8)


def _assert_cuda_guard_if_gpu_job(
    eff_env: Mapping[str, str],
    *,
    device: str | None = None,
    prefer_torch: bool = True,
    min_free_vram_bytes: int = 64 * MIB,
) -> dict[str, Any]:
    """Fail closed BEFORE downloading shards if a paid GPU job lacks a working CUDA device (P1-5)."""
    flavor = str(eff_env.get("HF_JOB_FLAVOR", "")).strip().lower()
    job_id = str(eff_env.get("HF_JOB_ID", "")).strip()
    dev_str = str(device).strip().lower() if device is not None else ""
    explicit_cuda = dev_str.startswith("cuda")
    explicit_cpu = dev_str == "cpu"
    flavor_is_gpu = bool(flavor) and not flavor.startswith("cpu")
    require_cuda = explicit_cuda or (prefer_torch and (not explicit_cpu) and bool(job_id) and (flavor_is_gpu or not flavor))
    if not require_cuda:
        return {"cuda_required": False, "cuda_available": False, "device": dev_str or "cpu"}
    try:
        import torch
    except ImportError as exc:
        raise Track2BError("CUDA_UNAVAILABLE_ON_GPU_JOB", "PyTorch not installed on GPU job") from exc
    require(
        bool(torch.cuda.is_available()) and int(torch.cuda.device_count()) > 0,
        "CUDA_UNAVAILABLE_ON_GPU_JOB",
        f"Refusing silent CPU fallback on GPU job (flavor={flavor or 'unspecified'}, device={device!r})",
    )
    dev_obj = torch.device(device if explicit_cuda else "cuda:0")
    try:
        free_b, total_b = torch.cuda.mem_get_info(dev_obj)
    except Exception as exc:
        raise Track2BError("CUDA_OOM_GUARD", f"CUDA mem_get_info failed on {dev_obj}: {exc}") from exc
    require(
        int(free_b) >= int(min_free_vram_bytes),
        "CUDA_OOM_GUARD",
        f"CUDA device {dev_obj} free VRAM {free_b} B < required minimum {min_free_vram_bytes} B",
    )
    cap = torch.cuda.get_device_capability(dev_obj)
    return {
        "cuda_required": True, "cuda_available": True, "device": str(dev_obj),
        "compute_capability": f"{cap[0]}.{cap[1]}", "free_vram_bytes": int(free_b), "total_vram_bytes": int(total_b),
    }


def pack_tensor_vectorized_torch(
    tensor: Any, codec_name: str, *, device: str | None = None, chunk_groups: int = 32768
) -> tuple[int, bytes]:
    import torch

    require(codec_name in CODEC_ID_MAP, "UNKNOWN_CODEC", f"unsupported codec {codec_name!r}")
    if codec_name == "INT64_RAW":
        return CODEC_ID_MAP["INT64_RAW"], bytes(tensor.detach().to(device="cpu", dtype=torch.int64).contiguous().numpy().tobytes())
    t_det = tensor.detach()
    if t_det.is_floating_point():
        require(bool(torch.isfinite(t_det).all().item()), "WEIGHT_NONFINITE", "non-finite weight")
    if codec_name == "FP32_RAW":
        t32 = t_det.to(device="cpu", dtype=torch.float32).contiguous()
        require(bool(torch.isfinite(t32).all().item()), "WEIGHT_NONFINITE", "non-finite weight")
        return CODEC_ID_MAP["FP32_RAW"], bytes(t32.numpy().tobytes())

    if device is not None and str(device).lower().startswith("cuda"):
        require(bool(torch.cuda.is_available()), "CUDA_UNAVAILABLE_ON_GPU_JOB", f"requested {device!r} without CUDA")
    dev = torch.device(device if device is not None else ("cuda" if torch.cuda.is_available() else "cpu"))
    if dev.type == "cuda":
        try:
            free_b, _ = torch.cuda.mem_get_info(dev)
        except Exception as exc:
            raise Track2BError("CUDA_OOM_GUARD", f"CUDA mem_get_info failed: {exc}") from exc
        require(int(free_b) >= 64 * MIB, "CUDA_OOM_GUARD", f"insufficient free VRAM {free_b} B on {dev}")

    flat_src = t_det.reshape(-1)
    n_el = int(flat_src.numel())
    grp_size = CODEC_RATES[codec_name][1]
    require(n_el > 0 and (n_el % grp_size) == 0, "BAD_N_EL", f"{codec_name}: numel {n_el} not divisible by {grp_size}")
    total_groups = n_el // grp_size
    w_dt = torch.float32  # P1-5: Fast FP32 across ALL codecs including E8_H64
    pos_lut_1 = torch.tensor(_FP8_POS, dtype=w_dt, device=dev)
    pos_lut_0 = torch.tensor(_FP8_LUT[:127], dtype=w_dt, device=dev)
    cb = torch.tensor(_D4_STAR64 if codec_name == "D4_4D4STAR_H64" else _D4_SHIFT256, dtype=w_dt, device=dev) if codec_name.startswith("D4_") else None
    cb_sq = (cb * cb).sum(dim=-1) if cb is not None else None
    e8_shift = torch.tensor(_E8_SHIFT, dtype=w_dt, device=dev) if codec_name == "E8_H64" else None

    parts: list[bytes] = []
    cur_chunk = max(256, int(chunk_groups))
    g0 = 0
    with torch.no_grad():
        while g0 < total_groups:
            g1 = min(total_groups, g0 + cur_chunk)
            n_grp = g1 - g0
            try:
                w_chunk = flat_src[g0 * grp_size : g1 * grp_size].to(device=dev, dtype=w_dt)
                require(bool(torch.isfinite(w_chunk).all().item()), "WEIGHT_NONFINITE", "non-finite chunk weight")
                if codec_name == "MXFP8_G32":
                    wg = w_chunk.reshape(n_grp, 32)
                    amax = wg.abs().amax(dim=-1, keepdim=True)
                    e_exp = torch.where(
                        amax > 0.0,
                        torch.ceil(torch.log2((amax / 448.0).clamp_min(2.0 ** -126))),
                        torch.tensor(0.0, dtype=w_dt, device=dev),
                    ).clamp(min=-127.0, max=127.0)
                    ue8m0 = (e_exp.squeeze(-1).to(torch.int64) + 127).to(torch.uint8)
                    scaled = wg / torch.pow(2.0, e_exp)
                    abs_s = scaled.abs().clamp(max=448.0)
                    idx_hi = torch.searchsorted(pos_lut_0, abs_s).clamp(min=0, max=126)
                    idx_lo = (idx_hi - 1).clamp(min=0)
                    d_lo, d_hi = abs_s - pos_lut_0[idx_lo], pos_lut_0[idx_hi] - abs_s
                    use_hi = (d_hi < d_lo) | ((d_hi == d_lo) & ((idx_hi & 1) == 0))
                    mag_idx = torch.where(use_hi, idx_hi, idx_lo).to(torch.uint8)
                    sign_bit = torch.where((scaled < 0.0) & (mag_idx > 0), torch.tensor(0x80, dtype=torch.uint8, device=dev), torch.tensor(0, dtype=torch.uint8, device=dev))
                    packed = torch.cat((ue8m0.unsqueeze(-1), (mag_idx | sign_bit).to(torch.uint8)), dim=-1).cpu().contiguous()
                elif codec_name.startswith("D4_"):
                    rot = _fwht_orth_torch(w_chunk.reshape(-1, 64), 64).reshape(n_grp, grp_size)
                    rms = torch.sqrt((rot * rot).mean(dim=-1)).clamp_min(1e-8)
                    n_quads = grp_size // 4
                    mults = (0.65, 0.90, 1.25) if codec_name == "D4_4D4STAR_H64" else (0.55, 0.75, 1.00)
                    best_mse = torch.full((n_grp,), float("inf"), dtype=w_dt, device=dev)
                    best_sb = torch.ones((n_grp,), dtype=torch.uint8, device=dev)
                    best_codes = torch.zeros((n_grp, n_quads), dtype=torch.uint8, device=dev)
                    for mult in mults:
                        sb, sc = _quantize_pos_scales_fp8_torch(rms * mult, pos_lut_1)
                        y = (rot / sc.unsqueeze(-1)).reshape(-1, 4)
                        dists = (y * y).sum(dim=-1, keepdim=True) - 2.0 * (y @ cb.t()) + cb_sq.unsqueeze(0)
                        codes_i = torch.argmin(dists, dim=-1)
                        tiny_mask = y.abs().amax(dim=-1) < 1e-4
                        if bool(tiny_mask.any()):
                            yt = y[tiny_mask].to(torch.float64)
                            cbt = cb.to(torch.float64)
                            dt_exact = ((yt.unsqueeze(1) - cbt.unsqueeze(0)) ** 2).sum(dim=-1)
                            codes_i = codes_i.clone()
                            codes_i[tiny_mask] = torch.argmin(dt_exact, dim=-1)
                        codes = codes_i.reshape(n_grp, n_quads).to(torch.uint8)
                        dec_rot = (cb[codes.to(torch.int64)] * sc.unsqueeze(-1).unsqueeze(-1)).reshape(n_grp, grp_size)
                        mse = ((rot - dec_rot) ** 2).sum(dim=-1)
                        better = mse < best_mse
                        best_mse = torch.where(better, mse, best_mse)
                        best_sb = torch.where(better, sb, best_sb)
                        best_codes = torch.where(better.unsqueeze(-1), codes, best_codes)
                    if codec_name == "D4_4D4STAR_H64":
                        c4 = best_codes.reshape(n_grp, 8, 4)
                        b0 = (c4[:, :, 0] & 0x3F) | ((c4[:, :, 1] & 0x03) << 6)
                        b1 = ((c4[:, :, 1] >> 2) & 0x0F) | ((c4[:, :, 2] & 0x0F) << 4)
                        b2 = ((c4[:, :, 2] >> 4) & 0x03) | ((c4[:, :, 3] & 0x3F) << 2)
                        packed = torch.cat((best_sb.unsqueeze(-1), torch.stack((b0, b1, b2), dim=-1).reshape(n_grp, 24)), dim=-1).cpu().contiguous()
                    else:
                        packed = torch.cat((best_sb.unsqueeze(-1), best_codes), dim=-1).cpu().contiguous()
                else:  # E8_H64 (fast FP32 + masked Voronoi search — P1-5)
                    rot = _fwht_orth_torch(w_chunk.reshape(n_grp, 64), 64)
                    sb, sc = _quantize_pos_scales_fp8_torch(rot.abs().amax(dim=-1) / 5.5, pos_lut_1)
                    y = (rot / sc.unsqueeze(-1)).reshape(n_grp, 8, 8)
                    c = _decode_e8_torch(y + e8_shift)
                    in_v = _decode_e8_torch((c - e8_shift) / 16.0).abs().amax(dim=-1) < 0.25
                    if not bool(in_v.all()):
                        bad_mask = ~in_v
                        yb = y[bad_mask]
                        lo = torch.zeros((yb.shape[0], 1), dtype=w_dt, device=dev)
                        hi = torch.ones((yb.shape[0], 1), dtype=w_dt, device=dev)
                        c_ok = torch.zeros_like(yb)
                        for _ in range(14):
                            mid = 0.5 * (lo + hi)
                            cm = _decode_e8_torch(mid * yb + e8_shift)
                            ok = (_decode_e8_torch((cm - e8_shift) / 16.0).abs().amax(dim=-1) < 0.25).unsqueeze(-1)
                            c_ok = torch.where(ok, cm, c_ok)
                            lo = torch.where(ok, mid, lo)
                            hi = torch.where(ok, hi, mid)
                        c = c.clone()
                        c[bad_mask] = c_ok
                    nibs = _e8_encode_points_torch(c)
                    nib_bytes = (nibs[:, :, 0::2] | (nibs[:, :, 1::2] << 4)).reshape(n_grp, 32)
                    packed = torch.cat((sb.unsqueeze(-1), nib_bytes), dim=-1).cpu().contiguous()
                parts.append(bytes(packed.numpy().tobytes()))
                del w_chunk, packed
                g0 = g1
            except RuntimeError as exc:
                is_oom = "out of memory" in str(exc).lower() or isinstance(exc, getattr(torch.cuda, "OutOfMemoryError", ()))
                if dev.type == "cuda" and is_oom:
                    torch.cuda.empty_cache()
                    if cur_chunk > 256:
                        cur_chunk = max(256, cur_chunk // 2)
                        continue
                    raise Track2BError("CUDA_OOM_GUARD", f"CUDA OOM quantizing {codec_name}: {exc}") from exc
                raise
    return CODEC_ID_MAP[codec_name], b"".join(parts)


# --- Streaming Safetensors Reader (All Real Dtypes + 3-D MoE Slicing + Index Dedup) ---

def resolve_local_shards_with_index(model_dir: Path) -> tuple[list[tuple[Path, list[str] | None]], dict[str, str]]:
    idx_path = model_dir / "model.safetensors.index.json"
    if idx_path.is_file() and not idx_path.is_symlink():
        idx_obj = load_json_strict_bytes(_safe_open_read_bytes(idx_path, max_bytes=32 * MIB))
        require(isinstance(idx_obj, dict) and isinstance(idx_obj.get("weight_map"), dict), "ST_BAD_INDEX", "missing weight_map")
        weight_map: dict[str, str] = {}
        by_shard: dict[str, list[str]] = {}
        for tname, sfile in idx_obj["weight_map"].items():
            require(isinstance(tname, str) and isinstance(sfile, str) and "/" not in sfile and ".." not in sfile, "ST_BAD_INDEX", f"unsafe shard {sfile!r}")
            weight_map[tname] = sfile
            by_shard.setdefault(sfile, []).append(tname)
        out = []
        for sfile in sorted(by_shard.keys()):
            sp = model_dir / sfile
            require(sp.is_file() and not sp.is_symlink(), "ST_MISSING_SHARD", f"missing shard {sfile}")
            out.append((sp, sorted(by_shard[sfile])))
        require(len(out) > 0, "NO_SAFETENSORS", "empty weight_map")
        return out, weight_map
    all_st = sorted(p for p in model_dir.iterdir() if p.is_file() and not p.is_symlink() and p.suffix == ".safetensors")
    require(len(all_st) > 0, "NO_SAFETENSORS", f"no .safetensors in {model_dir.name}")
    non_cons = [p for p in all_st if not p.name.startswith("consolidated")]
    chosen = non_cons if non_cons else all_st
    non_mtp = [p for p in chosen if p.name != "mtp.safetensors"]
    return [(p, None) for p in (non_mtp if non_mtp else chosen)], {}


def resolve_local_shards(model_dir: Path) -> list[tuple[Path, list[str] | None]]:
    shards, _ = resolve_local_shards_with_index(model_dir)
    return shards


def _is_moe_3d_tensor(name: str, shape: tuple[int, ...], spec: ModelFamilySpec) -> bool:
    if len(shape) != 3:
        return False
    low = name.lower()
    if "experts" in low or ".expert" in low:
        return True
    return bool(spec.is_moe and spec.num_experts > 0 and shape[0] == spec.num_experts and shape[1] >= 16 and shape[2] >= 16)


_RX_WEIGHT_SCALE_COMPANION = re.compile(
    r"^(.*(?:_weight|\.weight|_proj))_(?:scale(?:_[A-Za-z0-9]+)?|scales|amax(?:_[A-Za-z0-9]+)?|outer_scale_denominator)$"
)


def _can_use_torch_safetensors(prefer_torch: bool) -> bool:
    if not prefer_torch:
        return False
    try:
        import torch  # noqa: F401
        from safetensors import safe_open  # noqa: F401
        return True
    except ImportError:
        return False


def _find_companion_base(key: str, all_names: Mapping[str, Any] | set[str]) -> tuple[str | None, str]:
    if key.endswith("_scales"):
        cand = key[:-7] + "_blocks"
        if cand in all_names:
            return cand, "supported"
    for suf in ("_outer_scale_denominator", "_scale_inv", "_scale_2", "_scale", "_amax"):
        if key.endswith(suf):
            cand = key[: -len(suf)]
            if cand in all_names:
                return cand, "supported"
    m = _RX_WEIGHT_SCALE_COMPANION.match(key)
    if m is not None:
        cand = m.group(1)
        if cand in all_names:
            return cand, "unsupported_regex"
    return None, ""


def _read_safetensors_subset_raw(st_path: Path, keys: Sequence[str]) -> dict[str, tuple[dict[str, Any], bytes]]:
    fd, file_size = _safe_open_regular_fd(st_path, max_bytes=MAX_SAFETENSORS_SHARD_BYTES)
    try:
        require(file_size >= 8, "ST_TRUNCATED", f"{st_path.name} truncated")
        (hdr_len,) = struct.unpack("<Q", os.pread(fd, 8, 0))
        require(0 < hdr_len <= file_size - 8 and hdr_len <= 64 * MIB, "ST_BAD_HDR", "invalid header len")
        hdr = load_json_strict_bytes(os.pread(fd, hdr_len, 8))
        require(isinstance(hdr, dict), "ST_BAD_HDR", "header must be dict")
        base = 8 + hdr_len
        out: dict[str, tuple[dict[str, Any], bytes]] = {}
        for k in keys:
            require(k in hdr and isinstance(hdr[k], dict), "ST_MISSING_COMPANION", f"missing companion {k!r}")
            m = hdr[k]
            sh = tuple(require_exact_int(d, "ST_BAD_SHAPE", f"{k}.shape") for d in m["shape"])
            for d in sh:
                require(d > 0, "ST_BAD_SHAPE", k)
            s0, s1 = require_exact_int(m["data_offsets"][0], "ST_BAD_OFF", "s0"), require_exact_int(m["data_offsets"][1], "ST_BAD_OFF", "s1")
            require(0 <= s0 <= s1 and base + s1 <= file_size, "ST_BOUNDS", f"{k} OOB")
            buf = bytearray()
            pos, rem = base + s0, s1 - s0
            while rem > 0:
                ch = os.pread(fd, min(rem, 16 * MIB), pos)
                require(len(ch) > 0, "ST_TRUNCATED", k)
                buf.extend(ch)
                pos += len(ch)
                rem -= len(ch)
            out[k] = (dict(m), bytes(buf))
        return out
    finally:
        os.close(fd)


def _raw_bytes_to_torch_tensor(meta: Mapping[str, Any], raw: bytes) -> Any:
    import torch

    dt = str(meta["dtype"])
    sh = tuple(int(d) for d in meta["shape"])
    dtype_map = {
        "F32": torch.float32,
        "F16": torch.float16,
        "BF16": torch.bfloat16,
        "F8_E4M3": torch.uint8,
        "U8": torch.uint8,
        "I64": torch.int64,
    }
    require(dt in dtype_map, "ST_UNSUPPORTED_DTYPE", f"unsupported companion dtype {dt!r}")
    t_dt = dtype_map[dt]
    if len(raw) == 0:
        return torch.empty(sh, dtype=t_dt)
    return torch.frombuffer(bytearray(raw), dtype=t_dt).reshape(sh).clone()


class CrossShardScaleResolver:
    """Resolve and evict cross-shard companion scale tensors via `model.safetensors.index.json` `weight_map` (P1-2, P2-4, P2-6)."""

    def __init__(
        self,
        weight_map: Mapping[str, str],
        *,
        shard_fetcher: Callable[[str], tuple[Path, Path | None]] | None = None,
        env: Mapping[str, str] | None = None,
    ) -> None:
        self.weight_map: dict[str, str] = {str(k): str(v) for k, v in weight_map.items()}
        self.shard_fetcher = shard_fetcher
        self.env = env
        self.deferred_cross_shard_aux: dict[str, str] = {}
        self.aux_keys_by_shard: dict[str, list[str]] = {}
        self.consumed_cross_shard_aux: set[str] = set()
        self.prefetched_raw: dict[str, tuple[dict[str, Any], bytes]] = {}
        self.aux_shard_fetch_count: dict[str, int] = {}
        self.resolved_cross_shard_count: int = 0
        self.evicted_aux_shards: int = 0
        self.eviction_events: list[str] = []

        for k, sf_k in sorted(self.weight_map.items()):
            if k.startswith(_STRIP_PREFIXES):
                continue
            base_k, kind = _find_companion_base(k, self.weight_map)
            if base_k is None or base_k.startswith(_STRIP_PREFIXES):
                continue
            if kind == "unsupported_regex":
                raise Track2BError(
                    "UNCONSUMED_WEIGHT_SCALE",
                    f"unsupported weight scale companion suffix {k!r} for base tensor {base_k!r}",
                )
            if kind == "supported":
                sf_base = self.weight_map.get(base_k)
                if sf_base is not None and sf_base != sf_k:
                    self.deferred_cross_shard_aux[k] = base_k
                    self.aux_keys_by_shard.setdefault(sf_k, []).append(k)

    def cache_prefetched(self, key: str, meta: Mapping[str, Any], raw: bytes) -> None:
        if key in self.consumed_cross_shard_aux or key in self.prefetched_raw:
            return
        self.prefetched_raw[key] = (dict(meta), raw)

    def fetch_companions(self, companion_keys: Sequence[str]) -> dict[str, tuple[dict[str, Any], bytes]]:
        out: dict[str, tuple[dict[str, Any], bytes]] = {}
        by_shard: dict[str, list[str]] = {}
        for ck in companion_keys:
            if ck in self.prefetched_raw:
                out[ck] = self.prefetched_raw.pop(ck)
                continue
            sf_name = self.weight_map.get(ck)
            require(sf_name is not None, "ST_MISSING_COMPANION", f"companion {ck!r} not in weight_map")
            by_shard.setdefault(sf_name, []).append(ck)

        for sf_name, req_keys in sorted(by_shard.items()):
            require(
                self.shard_fetcher is not None,
                "ST_SCALE_COMPANION_CROSS_SHARD",
                f"companion scale(s) {req_keys} live in shard {sf_name!r} without fetcher",
            )
            req_set = set(req_keys)
            batch_keys = list(req_keys)
            for sibling_k in self.aux_keys_by_shard.get(sf_name, ()):
                if (
                    sibling_k not in req_set
                    and sibling_k not in self.consumed_cross_shard_aux
                    and sibling_k not in self.prefetched_raw
                ):
                    batch_keys.append(sibling_k)
            resolved_path, raw_dl_path = self.shard_fetcher(sf_name)
            self.aux_shard_fetch_count[sf_name] = self.aux_shard_fetch_count.get(sf_name, 0) + 1
            try:
                loaded = _read_safetensors_subset_raw(resolved_path, batch_keys)
                for lk, lv in loaded.items():
                    if lk in req_set:
                        out[lk] = lv
                    else:
                        self.cache_prefetched(lk, lv[0], lv[1])
            finally:
                if raw_dl_path is not None:
                    ev = _evict_hf_hub_downloaded_file(raw_dl_path, resolved_path, env=self.env)
                    if ev:
                        self.evicted_aux_shards += 1
                        self.eviction_events.extend(ev)
        return out

    def mark_consumed(self, key: str) -> None:
        self.prefetched_raw.pop(key, None)
        if key not in self.consumed_cross_shard_aux:
            self.consumed_cross_shard_aux.add(key)
            self.resolved_cross_shard_count += 1

    def verify_all_consumed(self) -> None:
        unconsumed = sorted(k for k in self.deferred_cross_shard_aux if k not in self.consumed_cross_shard_aux)
        if unconsumed:
            sample = unconsumed[0]
            raise Track2BError(
                "UNCONSUMED_WEIGHT_SCALE",
                f"cross-shard scale {sample!r} never consumed by {self.deferred_cross_shard_aux[sample]!r}",
            )


def _iter_safetensors_streaming(
    st_path: Path,
    spec: ModelFamilySpec,
    *,
    allowed_names: Sequence[str] | None = None,
    prefer_torch: bool = True,
    cross_shard_resolver: CrossShardScaleResolver | None = None,
    weight_map: Mapping[str, str] | None = None,
    only_emit_names: set[str] | None = None,
    row_slices_by_name: Mapping[str, Sequence[tuple[int, int]]] | None = None,
) -> Iterator[tuple[str, tuple[int, ...], str, Any]]:
    eff_resolver = cross_shard_resolver
    if eff_resolver is None and weight_map:
        eff_resolver = CrossShardScaleResolver(weight_map, shard_fetcher=None)

    fd_chk, file_size = _safe_open_regular_fd(st_path, max_bytes=MAX_SAFETENSORS_SHARD_BYTES)
    try:
        require(file_size >= 8, "ST_TRUNCATED", f"{st_path.name} truncated")
        (hdr_len,) = struct.unpack("<Q", os.pread(fd_chk, 8, 0))
        require(0 < hdr_len <= file_size - 8 and hdr_len <= 64 * MIB, "ST_BAD_HDR", "invalid safetensors header length")
        hdr = load_json_strict_bytes(os.pread(fd_chk, hdr_len, 8))
        require(isinstance(hdr, dict), "ST_BAD_HDR", "header must be dict")
        base = 8 + hdr_len
    finally:
        os.close(fd_chk)

    all_keys = sorted(k for k in hdr.keys() if k != "__metadata__")
    target_set = set(allowed_names) if allowed_names is not None else set(all_keys)
    keys_in_shard = [k for k in all_keys if k in target_set]
    key_set = set(all_keys)
    global_key_set = set(eff_resolver.weight_map.keys()) | key_set if eff_resolver is not None else key_set

    deferred_in_this_shard: set[str] = set()
    if eff_resolver is not None:
        deferred_in_this_shard = {k for k in keys_in_shard if k in eff_resolver.deferred_cross_shard_aux}
        to_prefetch = [
            k for k in keys_in_shard
            if k in deferred_in_this_shard
            and k not in eff_resolver.consumed_cross_shard_aux
            and k not in eff_resolver.prefetched_raw
        ]
        if to_prefetch:
            for pk, (pm, praw) in _read_safetensors_subset_raw(st_path, to_prefetch).items():
                eff_resolver.cache_prefetched(pk, pm, praw)

    ext_needed: list[str] = []
    ext_needed_set: set[str] = set()
    if eff_resolver is not None:
        for k in keys_in_shard:
            if k.startswith(_STRIP_PREFIXES) or k in deferred_in_this_shard:
                continue
            dt = str(hdr[k]["dtype"])
            cands: list[str] = []
            if dt == "F8_E4M3":
                cands = [f"{k}_scale_inv", f"{k}_scale"]
            elif dt == "U8":
                if k.endswith("_blocks"):
                    cands.append(k[:-7] + "_scales")
                cands.extend([f"{k}_scale", f"{k}_outer_scale_denominator", f"{k}_amax", f"{k}_scale_2"])
            for ck in cands:
                if ck not in key_set and ck in eff_resolver.weight_map and ck not in ext_needed_set:
                    ext_needed.append(ck)
                    ext_needed_set.add(ck)

    ext_loaded: dict[str, tuple[dict[str, Any], bytes]] = (
        eff_resolver.fetch_companions(ext_needed) if (eff_resolver is not None and ext_needed) else {}
    )
    ext_hdr: dict[str, dict[str, Any]] = {k: v[0] for k, v in ext_loaded.items()}
    avail_keys = key_set | set(ext_hdr.keys())

    def _meta_of(k: str) -> Mapping[str, Any]:
        return hdr[k] if k in hdr else ext_hdr[k]

    consumed_aux: set[str] = set()
    consumed_ext_aux: set[str] = set()

    def _mark_aux(ak: str) -> None:
        consumed_aux.add(ak)
        if ak in ext_hdr:
            consumed_ext_aux.add(ak)

    for k in keys_in_shard:
        if k.startswith(_STRIP_PREFIXES) or k in deferred_in_this_shard:
            continue
        dt = str(hdr[k]["dtype"])
        if dt == "F8_E4M3":
            has_sc_inv = f"{k}_scale_inv" in avail_keys
            has_u8_sc = f"{k}_scale" in avail_keys and str(_meta_of(f"{k}_scale")["dtype"]) == "U8"
            require(
                not (has_sc_inv and has_u8_sc),
                "FP8_AMBIGUOUS_SCALE",
                f"{k} carries both _scale_inv and U8 _scale; refusing ambiguous dual-scale F8 dequantization",
            )
            if has_sc_inv:
                _mark_aux(f"{k}_scale_inv")
            elif has_u8_sc:
                _mark_aux(f"{k}_scale")
        elif dt == "U8" and k.endswith("_blocks") and (k[:-7] + "_scales") in avail_keys and str(_meta_of(k[:-7] + "_scales")["dtype"]) == "U8":
            _mark_aux(k[:-7] + "_scales")
        elif dt == "U8" and f"{k}_scale" in avail_keys and str(_meta_of(f"{k}_scale")["dtype"]) == "F8_E4M3":
            _mark_aux(f"{k}_scale")
            has_amax = f"{k}_amax" in avail_keys
            has_sc2 = f"{k}_scale_2" in avail_keys
            require(not (has_amax and has_sc2), "NVFP4_AMBIGUOUS_GLOBAL_SCALE", f"{k} has both _amax and _scale_2")
            if f"{k}_outer_scale_denominator" in avail_keys:
                _mark_aux(f"{k}_outer_scale_denominator")
            if has_amax:
                _mark_aux(f"{k}_amax")
            if has_sc2:
                _mark_aux(f"{k}_scale_2")

    if eff_resolver is not None:
        for ak in consumed_ext_aux:
            eff_resolver.mark_consumed(ak)

    for k in keys_in_shard:
        if k in consumed_aux or k in deferred_in_this_shard or k.startswith(_STRIP_PREFIXES):
            continue
        base_k, _ = _find_companion_base(k, global_key_set)
        if base_k is not None and not base_k.startswith(_STRIP_PREFIXES):
            raise Track2BError("UNCONSUMED_WEIGHT_SCALE", f"unconsumed weight scale {k!r} for {base_k!r}")

    use_torch = _can_use_torch_safetensors(prefer_torch)

    if use_torch:
        import torch
        from safetensors import safe_open

        fp8_lut_cpu = torch.tensor([0.0 if math.isnan(v) else v for v in _FP8_LUT], dtype=torch.float32)
        e2m1_lut_cpu = torch.tensor(_E2M1_SIGNED_LUT, dtype=torch.float32)
        ext_torch: dict[str, Any] = {
            ek: _raw_bytes_to_torch_tensor(em, eraw) for ek, (em, eraw) in ext_loaded.items()
        }

        def _f8_t(t_raw: Any, sc_t: Any | None) -> Any:
            u8 = t_raw.view(torch.uint8)
            require(bool(((u8 & 0x7F) != 0x7F).all().item()), "FP8_NAN_SCALE", "F8_E4M3 NaN rejected")
            val = fp8_lut_cpu[u8.to(torch.int64)]
            if sc_t is not None:
                sf_t = sc_t.to(torch.float32)
                require(bool(torch.isfinite(sf_t).all().item()), "WEIGHT_NONFINITE", "non-finite scale_inv")
                if sf_t.numel() == 1:
                    val = val * sf_t.reshape(())
                elif tuple(sf_t.shape) == tuple(val.shape):
                    val = val * sf_t
                else:
                    require(sf_t.ndim == val.ndim, "FP8_SCALE_SHAPE", f"rank mismatch {val.ndim} vs {sf_t.ndim}")
                    sc_exp = sf_t
                    for ax in range(val.ndim):
                        vd, sd = int(val.shape[ax]), int(sf_t.shape[ax])
                        require(sd > 0 and (vd % sd) == 0, "FP8_SCALE_SHAPE", f"non-divisible {tuple(val.shape)} vs {tuple(sf_t.shape)}")
                        if vd != sd:
                            sc_exp = sc_exp.repeat_interleave(vd // sd, dim=ax)
                    val = val * sc_exp
            require(bool(torch.isfinite(val).all().item()), "WEIGHT_NONFINITE", "FP8 dequant non-finite")
            return val

        def _mxfp8_t(w_f8: Any, s_u8: Any) -> Any:
            wu = w_f8.view(torch.uint8)
            su = s_u8.view(torch.uint8)
            require(wu.ndim == su.ndim and tuple(wu.shape[:-1]) == tuple(su.shape[:-1]) and int(wu.shape[-1]) == int(su.shape[-1]) * 32,
                    "MXFP8_SCALE_SHAPE", f"MXFP8 shape mismatch {tuple(wu.shape)} vs {tuple(su.shape)}")
            require(bool(((wu & 0x7F) != 0x7F).all().item()), "FP8_NAN_SCALE", "MXFP8 F8_E4M3 NaN")
            require(bool((su != 255).all().item()), "MXFP8_NAN_SCALE", "MXFP8 UE8M0 0xFF scale")
            vals = fp8_lut_cpu[wu.to(torch.int64)].reshape(*wu.shape[:-1], int(su.shape[-1]), 32)
            sc = torch.pow(2.0, su.to(torch.float32) - 127.0).unsqueeze(-1)
            out = (vals * sc).reshape(wu.shape)
            require(bool(torch.isfinite(out).all().item()), "WEIGHT_NONFINITE", "MXFP8 non-finite")
            return out

        def _mxfp4_t(b_u8: Any, s_u8: Any) -> Any:
            require(bool((s_u8 != 255).all().item()), "MXFP4_NAN_SCALE", "MXFP4 0xFF scale rejected")
            lo = e2m1_lut_cpu[(b_u8 & 0x0F).to(torch.int64)]
            hi = e2m1_lut_cpu[((b_u8 >> 4) & 0x0F).to(torch.int64)]
            vals = torch.stack((lo, hi), dim=-1).reshape(*b_u8.shape[:-1], 32)
            sc = torch.pow(2.0, s_u8.to(torch.float32) - 127.0).unsqueeze(-1)
            out = (vals * sc).reshape(*b_u8.shape[:-2], b_u8.shape[-2] * 32)
            require(bool(torch.isfinite(out).all().item()), "WEIGHT_NONFINITE", "MXFP4 non-finite")
            return out

        def _nvfp4_t(w_u8: Any, s_f8: Any, od: float, gm: float = 1.0) -> Any:
            require(math.isfinite(od) and od > 0.0, "NVFP4_BAD_DENOM", "bad outer denom")
            require(math.isfinite(gm) and gm >= 0.0, "NVFP4_BAD_SCALE", "bad global mult")
            g_scale = float(gm) / float(od)
            require(math.isfinite(g_scale), "NVFP4_BAD_SCALE", "non-finite global scale")
            s_u8 = s_f8.view(torch.uint8)
            require(bool(((s_u8 & 0x7F) != 0x7F).all().item()), "FP8_NAN_SCALE", "NVFP4 FP8 NaN scale")
            lo = e2m1_lut_cpu[(w_u8 & 0x0F).to(torch.int64)]
            hi = e2m1_lut_cpu[((w_u8 >> 4) & 0x0F).to(torch.int64)]
            kf = w_u8.shape[-1] * 2
            vals = torch.stack((lo, hi), dim=-1).reshape(*w_u8.shape[:-1], kf // 16, 16)
            sc = (fp8_lut_cpu[s_u8.to(torch.int64)] * g_scale).unsqueeze(-1)
            out = (vals * sc).reshape(*w_u8.shape[:-1], kf)
            require(bool(torch.isfinite(out).all().item()), "WEIGHT_NONFINITE", "NVFP4 non-finite")
            return out

        def _f8_rows_t(sl_w_obj: Any, sc_t: Any | None, full_rows: int, ranges: Sequence[tuple[int, int]]) -> Any:
            parts = []
            if sc_t is None or sc_t.numel() == 1 or sc_t.ndim == 0 or int(sc_t.shape[0]) == 1:
                for r0, r1 in ranges:
                    parts.append(_f8_t(sl_w_obj[r0:r1], sc_t))
            else:
                sd0 = int(sc_t.shape[0])
                require(sd0 > 0 and (full_rows % sd0) == 0, "FP8_SCALE_SHAPE", f"non-divisible FP8 row scale {full_rows} vs {sd0}")
                blk_r = full_rows // sd0
                for r0, r1 in ranges:
                    r_idx = torch.arange(r0, r1, dtype=torch.int64) // blk_r
                    parts.append(_f8_t(sl_w_obj[r0:r1], sc_t[r_idx]))
            return torch.cat(parts, dim=0)

        with safe_open(str(st_path), framework="pt", device="cpu") as sf:
            def _get_t(tk: str) -> Any:
                return sf.get_tensor(tk) if tk in hdr else ext_torch[tk]

            def _get_sl(tk: str) -> Any:
                return sf.get_slice(tk) if tk in hdr else ext_torch[tk]

            for name in keys_in_shard:
                if name in consumed_aux or name in deferred_in_this_shard:
                    continue
                meta = hdr[name]
                dtype = str(meta["dtype"])
                shape = tuple(require_exact_int(d, "ST_BAD_SHAPE", f"{name}.shape") for d in meta["shape"])
                for d in shape:
                    require(d > 0, "ST_BAD_SHAPE", name)
                if name.startswith(_STRIP_PREFIXES):
                    yield (name, shape if shape else (1,), "stripped", None)
                    continue
                if dtype == "U8" and name.endswith("_blocks") and (name[:-7] + "_scales") in avail_keys:
                    sc_k, base_k = name[:-7] + "_scales", name[:-7]
                    sl_b, sl_s = _get_sl(name), _get_sl(sc_k)
                    if len(shape) == 4:
                        for e in range(shape[0]):
                            ename = f"{base_k}.expert_{e}"
                            if only_emit_names is not None and ename not in only_emit_names:
                                continue
                            rr = row_slices_by_name.get(ename) if row_slices_by_name else None
                            deq = torch.cat([_mxfp4_t(sl_b[e, r0:r1], sl_s[e, r0:r1]) for r0, r1 in rr], dim=0) if rr else _mxfp4_t(sl_b[e], sl_s[e])
                            yield (ename, tuple(int(x) for x in deq.shape), "torch_f32", deq)
                            del deq
                    else:
                        if only_emit_names is not None and base_k not in only_emit_names:
                            continue
                        rr = row_slices_by_name.get(base_k) if row_slices_by_name else None
                        deq = torch.cat([_mxfp4_t(sl_b[r0:r1], sl_s[r0:r1]) for r0, r1 in rr], dim=0) if rr else _mxfp4_t(_get_t(name), _get_t(sc_k))
                        yield (base_k, tuple(int(x) for x in deq.shape), "torch_f32", deq)
                        del deq
                    continue
                if dtype == "U8" and f"{name}_scale" in avail_keys and str(_meta_of(f"{name}_scale")["dtype"]) == "F8_E4M3":
                    sc_k = f"{name}_scale"
                    od_k, am_k, s2_k = f"{name}_outer_scale_denominator", f"{name}_amax", f"{name}_scale_2"
                    has_am, has_s2 = am_k in avail_keys, s2_k in avail_keys
                    od = float(_get_t(od_k).to(torch.float32).reshape(-1)[0].item()) if od_k in avail_keys else (2688.0 if has_am else 1.0)
                    gm_t = _get_t(am_k).to(torch.float32).reshape(-1) if has_am else (_get_t(s2_k).to(torch.float32).reshape(-1) if has_s2 else None)
                    sl_w, sl_s = _get_sl(name), _get_sl(sc_k)
                    if len(shape) == 3:
                        if gm_t is not None:
                            require(int(gm_t.numel()) in (1, shape[0]), "NVFP4_BAD_SCALE", name)
                        for e in range(shape[0]):
                            ename = f"{name}.expert_{e}"
                            if only_emit_names is not None and ename not in only_emit_names:
                                continue
                            gm_e = float(gm_t[0 if int(gm_t.numel()) == 1 else e].item()) if gm_t is not None else 1.0
                            rr = row_slices_by_name.get(ename) if row_slices_by_name else None
                            deq = torch.cat([_nvfp4_t(sl_w[e, r0:r1], sl_s[e, r0:r1], od, gm=gm_e) for r0, r1 in rr], dim=0) if rr else _nvfp4_t(sl_w[e], sl_s[e], od, gm=gm_e)
                            yield (ename, tuple(int(x) for x in deq.shape), "torch_f32", deq)
                            del deq
                    else:
                        if only_emit_names is not None and name not in only_emit_names:
                            continue
                        gm_0 = float(gm_t[0].item()) if gm_t is not None else 1.0
                        rr = row_slices_by_name.get(name) if row_slices_by_name else None
                        deq = torch.cat([_nvfp4_t(sl_w[r0:r1], sl_s[r0:r1], od, gm=gm_0) for r0, r1 in rr], dim=0) if rr else _nvfp4_t(_get_t(name), _get_t(sc_k), od, gm=gm_0)
                        yield (name, tuple(int(x) for x in deq.shape), "torch_f32", deq)
                        del deq
                    continue
                if dtype == "F8_E4M3" and f"{name}_scale" in avail_keys and str(_meta_of(f"{name}_scale")["dtype"]) == "U8":
                    sc_k = f"{name}_scale"
                    sl_w, sl_s = _get_sl(name), _get_sl(sc_k)
                    if _is_moe_3d_tensor(name, shape, spec):
                        for e in range(shape[0]):
                            ename = f"{name}.expert_{e}"
                            if only_emit_names is not None and ename not in only_emit_names:
                                continue
                            rr = row_slices_by_name.get(ename) if row_slices_by_name else None
                            deq = torch.cat([_mxfp8_t(sl_w[e, r0:r1], sl_s[e, r0:r1]) for r0, r1 in rr], dim=0) if rr else _mxfp8_t(sl_w[e], sl_s[e])
                            yield (ename, tuple(int(x) for x in deq.shape), "torch_f32", deq)
                            del deq
                    else:
                        if only_emit_names is not None and name not in only_emit_names:
                            continue
                        rr = row_slices_by_name.get(name) if row_slices_by_name else None
                        if rr:
                            deq = torch.cat([_mxfp8_t(sl_w[r0:r1], sl_s[r0:r1]) for r0, r1 in rr], dim=0)
                            yield (name, tuple(int(x) for x in deq.shape), "torch_f32", deq)
                        else:
                            deq = _mxfp8_t(_get_t(name), _get_t(sc_k))
                            ns = shape if shape else (1,)
                            yield (name, ns, "torch_f32", deq.reshape(ns))
                        del deq
                    continue
                if dtype == "I64":
                    if only_emit_names is not None and name not in only_emit_names:
                        continue
                    t = sf.get_tensor(name).to(torch.int64)
                    ns = shape if shape else (1,)
                    yield (name, ns, "torch_i64", t.reshape(ns))
                    del t
                    continue
                if _is_moe_3d_tensor(name, shape, spec) and dtype in ("F32", "F16", "BF16", "F8_E4M3"):
                    sl = sf.get_slice(name)
                    sc_t = _get_t(f"{name}_scale_inv") if (dtype == "F8_E4M3" and f"{name}_scale_inv" in avail_keys) else None
                    for e in range(shape[0]):
                        ename = f"{name}.expert_{e}"
                        if only_emit_names is not None and ename not in only_emit_names:
                            continue
                        rr = row_slices_by_name.get(ename) if row_slices_by_name else None
                        if rr:
                            if dtype == "F8_E4M3":
                                sc_e = sc_t[e] if (sc_t is not None and sc_t.ndim >= 1 and sc_t.shape[0] == shape[0]) else sc_t
                                t_f = torch.cat([_f8_rows_t(sl[e], sc_e, shape[1], [(r0, r1)]) for r0, r1 in rr], dim=0)
                            else:
                                t_f = torch.cat([sl[e, r0:r1].to(torch.float32) for r0, r1 in rr], dim=0)
                                require(bool(torch.isfinite(t_f).all().item()), "WEIGHT_NONFINITE", ename)
                            yield (ename, tuple(int(x) for x in t_f.shape), "torch_f32", t_f)
                            del t_f
                        else:
                            t_e = sl[e]
                            t_f = _f8_t(t_e, sc_t[e] if (sc_t is not None and sc_t.ndim >= 1 and sc_t.shape[0] == shape[0]) else sc_t) if dtype == "F8_E4M3" else t_e.to(torch.float32)
                            require(bool(torch.isfinite(t_f).all().item()), "WEIGHT_NONFINITE", ename)
                            yield (ename, (shape[1], shape[2]), "torch_f32", t_f)
                            del t_e, t_f
                    continue
                if only_emit_names is not None and name not in only_emit_names:
                    continue
                rr = row_slices_by_name.get(name) if row_slices_by_name else None
                if dtype in ("F32", "F16", "BF16"):
                    if rr:
                        sl = sf.get_slice(name)
                        t = torch.cat([sl[r0:r1].to(torch.float32) for r0, r1 in rr], dim=0)
                        require(bool(torch.isfinite(t).all().item()), "WEIGHT_NONFINITE", f"{name} non-finite")
                        yield (name, tuple(int(x) for x in t.shape), "torch_f32", t)
                    else:
                        t = sf.get_tensor(name).to(torch.float32)
                        require(bool(torch.isfinite(t).all().item()), "WEIGHT_NONFINITE", f"{name} non-finite")
                        ns = shape if shape else (1,)
                        yield (name, ns, "torch_f32", t.reshape(ns))
                    del t
                elif dtype == "F8_E4M3":
                    sc_t = _get_t(f"{name}_scale_inv") if f"{name}_scale_inv" in avail_keys else None
                    if rr:
                        t = _f8_rows_t(sf.get_slice(name), sc_t, shape[0], rr)
                        yield (name, tuple(int(x) for x in t.shape), "torch_f32", t)
                    else:
                        t = _f8_t(sf.get_tensor(name), sc_t)
                        ns = shape if shape else (1,)
                        yield (name, ns, "torch_f32", t.reshape(ns))
                    del t
                elif dtype == "U8":
                    require(
                        len(shape) < 2,
                        "UNSCALED_U8_WEIGHT",
                        f"{name}: U8 weight tensor shape {shape} lacks MXFP4/NVFP4 companion scales",
                    )
                    if rr:
                        sl = sf.get_slice(name)
                        t = torch.cat([sl[r0:r1].to(torch.float32) for r0, r1 in rr], dim=0)
                        yield (name, tuple(int(x) for x in t.shape), "torch_f32", t)
                    else:
                        t = sf.get_tensor(name).to(torch.float32)
                        ns = shape if shape else (1,)
                        yield (name, ns, "torch_f32", t.reshape(ns))
                    del t
                else:
                    raise Track2BError("ST_UNSUPPORTED_DTYPE", f"{name}: unsupported dtype {dtype!r}")
        return

    # Pure-stdlib streaming reader (os.pread per tensor, validates exact len(sl) == n_el * itemsize)
    fd, _ = _safe_open_regular_fd(st_path, max_bytes=MAX_SAFETENSORS_SHARD_BYTES)
    try:
        def _pread_exact(pos: int, want: int, tname: str) -> bytes:
            buf = bytearray()
            cur, rem = pos, want
            while rem > 0:
                ch = os.pread(fd, min(rem, 16 * MIB), cur)
                require(len(ch) > 0, "ST_TRUNCATED", tname)
                buf.extend(ch)
                cur += len(ch)
                rem -= len(ch)
            return bytes(buf)

        def _span(tname: str) -> tuple[str, tuple[int, ...], int, int]:
            m = hdr[tname]
            dt = str(m["dtype"])
            sh = tuple(require_exact_int(d, "ST_BAD_SHAPE", f"{tname}.shape") for d in m["shape"])
            for d in sh:
                require(d > 0, "ST_BAD_SHAPE", tname)
            s0, s1 = require_exact_int(m["data_offsets"][0], "ST_BAD_OFF", "s0"), require_exact_int(m["data_offsets"][1], "ST_BAD_OFF", "s1")
            require(0 <= s0 <= s1 and base + s1 <= file_size, "ST_BOUNDS", f"{tname} OOB")
            return dt, sh, s0, s1

        def _rd(tname: str) -> tuple[str, tuple[int, ...], bytes]:
            if tname not in hdr and tname in ext_loaded:
                em, eraw = ext_loaded[tname]
                dt = str(em["dtype"])
                sh = tuple(require_exact_int(d, "ST_BAD_SHAPE", f"{tname}.shape") for d in em["shape"])
                return dt, sh, eraw
            dt, sh, s0, s1 = _span(tname)
            return dt, sh, _pread_exact(base + s0, s1 - s0, tname)

        def _rd_sub(tname: str, rel_off: int, want: int) -> bytes:
            if tname not in hdr and tname in ext_loaded:
                _, eraw = ext_loaded[tname]
                require(0 <= rel_off and rel_off + want <= len(eraw), "ST_BOUNDS", f"{tname} subslice OOB")
                return eraw[rel_off : rel_off + want]
            _, _, s0, s1 = _span(tname)
            require(0 <= rel_off and rel_off + want <= (s1 - s0), "ST_BOUNDS", f"{tname} subslice OOB")
            return _pread_exact(base + s0 + rel_off, want, tname)

        def _dec(tname: str, dt: str, sh: tuple[int, ...], sl: bytes, sc_inv: float = 1.0) -> list[float]:
            n_el = 1
            for d in sh:
                n_el *= d
            if dt == "F32":
                require(len(sl) == n_el * 4, "ST_LEN", tname)
                vals = list(struct.unpack(f"<{n_el}f", sl))
            elif dt == "F16":
                require(len(sl) == n_el * 2, "ST_LEN", tname)
                vals = list(struct.unpack(f"<{n_el}e", sl))
            elif dt == "BF16":
                require(len(sl) == n_el * 2, "ST_LEN", tname)
                vals = [struct.unpack("<f", struct.pack("<I", (sl[2 * i] | (sl[2 * i + 1] << 8)) << 16))[0] for i in range(n_el)]
            elif dt == "F8_E4M3":
                require(len(sl) == n_el, "ST_LEN", tname)
                vals = []
                for b in sl:
                    require((b & 0x7F) != 0x7F, "FP8_NAN_SCALE", tname)
                    vals.append(_FP8_LUT[b] * sc_inv)
            elif dt == "U8":
                require(len(sl) == n_el, "ST_LEN", tname)
                vals = [float(b) for b in sl]
            else:
                raise Track2BError("ST_UNSUPPORTED_DTYPE", f"{tname}: unsupported dtype {dt!r}")
            for v in vals:
                require(math.isfinite(v), "WEIGHT_NONFINITE", f"{tname} has non-finite weight")
            return vals

        def _dec_f8_blk(
            tname: str, w_raw: bytes, w_sh: tuple[int, ...], sc_vals: Sequence[float], sc_sh: tuple[int, ...],
            *, row_offset: int = 0, full_rows: int | None = None,
        ) -> list[float]:
            for sv in sc_vals:
                require(math.isfinite(sv), "WEIGHT_NONFINITE", tname)
            if len(sc_vals) == 1:
                return _dec(tname, "F8_E4M3", w_sh, w_raw, sc_inv=float(sc_vals[0]))
            require(len(sc_sh) == len(w_sh), "FP8_SCALE_SHAPE", f"{tname}: rank mismatch")
            eff_sh = (full_rows, *w_sh[1:]) if (full_rows is not None and len(w_sh) >= 1) else w_sh
            blk = []
            for wd, sd in zip(eff_sh, sc_sh):
                require(sd > 0 and (wd % sd) == 0, "FP8_SCALE_SHAPE", f"{tname}: {eff_sh} vs {sc_sh}")
                blk.append(wd // sd)
            sc_st = [1] * len(sc_sh)
            for i in range(len(sc_sh) - 2, -1, -1):
                sc_st[i] = sc_st[i + 1] * sc_sh[i + 1]
            w_st = [1] * len(w_sh)
            for i in range(len(w_sh) - 2, -1, -1):
                w_st[i] = w_st[i + 1] * w_sh[i + 1]
            out: list[float] = []
            for idx, b in enumerate(w_raw):
                require((b & 0x7F) != 0x7F, "FP8_NAN_SCALE", tname)
                rem, sci = idx, 0
                for d_i in range(len(w_sh)):
                    coord, rem = divmod(rem, w_st[d_i])
                    if d_i == 0 and row_offset > 0:
                        coord += row_offset
                    sci += (coord // blk[d_i]) * sc_st[d_i]
                v = _FP8_LUT[b] * float(sc_vals[sci])
                require(math.isfinite(v), "WEIGHT_NONFINITE", tname)
                out.append(v)
            return out

        def _dec_mxfp8_std(tname: str, wr: bytes, sr: bytes, wsh: tuple[int, ...], ssh: tuple[int, ...]) -> list[float]:
            require(len(wsh) >= 1 and len(ssh) == len(wsh) and wsh[:-1] == ssh[:-1] and wsh[-1] == ssh[-1] * 32, "MXFP8_SCALE_SHAPE", tname)
            n_el = 1
            for d in wsh:
                n_el *= d
            nb = n_el // 32
            require(len(wr) == n_el and len(sr) == nb, "MXFP8_LEN", tname)
            out: list[float] = []
            for bi in range(nb):
                sb = sr[bi]
                require(sb != 255, "MXFP8_NAN_SCALE", tname)
                sc = math.ldexp(1.0, sb - 127)
                for j in range(32):
                    wb = wr[bi * 32 + j]
                    require((wb & 0x7F) != 0x7F, "FP8_NAN_SCALE", tname)
                    v = _FP8_LUT[wb] * sc
                    require(math.isfinite(v), "WEIGHT_NONFINITE", tname)
                    out.append(v)
            return out

        for name in keys_in_shard:
            if name in consumed_aux or name in deferred_in_this_shard:
                continue
            dt = str(hdr[name]["dtype"])
            sh = tuple(require_exact_int(d, "ST_BAD_SHAPE", f"{name}.shape") for d in hdr[name]["shape"])
            for d in sh:
                require(d > 0, "ST_BAD_SHAPE", name)
            if name.startswith(_STRIP_PREFIXES):
                yield (name, sh if sh else (1,), "stripped", None)
                continue
            if dt == "U8" and name.endswith("_blocks") and (name[:-7] + "_scales") in avail_keys:
                sc_k, base_k = name[:-7] + "_scales", name[:-7]
                def _unp_mx(br: bytes, sr: bytes, r: int, nb: int) -> list[float]:
                    require(len(br) == r * nb * 16 and len(sr) == r * nb, "MXFP4_LEN", name)
                    o: list[float] = []
                    for bi in range(r * nb):
                        sb = sr[bi]
                        require(sb != 255, "MXFP4_NAN_SCALE", name)
                        sc = math.ldexp(1.0, sb - 127)
                        for j in range(16):
                            bv = br[bi * 16 + j]
                            o.append(_E2M1_SIGNED_LUT[bv & 0x0F] * sc)
                            o.append(_E2M1_SIGNED_LUT[(bv >> 4) & 0x0F] * sc)
                    return o
                if len(sh) == 4:
                    E, M, nb, b16 = sh
                    require(b16 == 16, "MXFP4_SHAPE", name)
                    _, _, b_s0, b_s1 = _span(name)
                    eb, es = M * nb * 16, M * nb
                    require((b_s1 - b_s0) == E * eb, "MXFP4_LEN", name)
                    for e in range(E):
                        ename = f"{base_k}.expert_{e}"
                        if only_emit_names is not None and ename not in only_emit_names:
                            continue
                        rr = row_slices_by_name.get(ename) if row_slices_by_name else None
                        if rr:
                            vals_m: list[float] = []
                            tot_r = 0
                            rb, rs = nb * 16, nb
                            for r0, r1 in rr:
                                vals_m.extend(_unp_mx(_rd_sub(name, e * eb + r0 * rb, (r1 - r0) * rb), _rd_sub(sc_k, e * es + r0 * rs, (r1 - r0) * rs), r1 - r0, nb))
                                tot_r += r1 - r0
                            yield (ename, (tot_r, nb * 32), "py_f32", vals_m)
                        else:
                            yield (ename, (M, nb * 32), "py_f32", _unp_mx(_rd_sub(name, e * eb, eb), _rd_sub(sc_k, e * es, es), M, nb))
                else:
                    if only_emit_names is not None and base_k not in only_emit_names:
                        continue
                    M, nb, b16 = sh
                    require(b16 == 16, "MXFP4_SHAPE", name)
                    rr = row_slices_by_name.get(base_k) if row_slices_by_name else None
                    if rr:
                        vals_m = []
                        tot_r = 0
                        rb, rs = nb * 16, nb
                        for r0, r1 in rr:
                            vals_m.extend(_unp_mx(_rd_sub(name, r0 * rb, (r1 - r0) * rb), _rd_sub(sc_k, r0 * rs, (r1 - r0) * rs), r1 - r0, nb))
                            tot_r += r1 - r0
                        yield (base_k, (tot_r, nb * 32), "py_f32", vals_m)
                    else:
                        _, _, b_raw = _rd(name)
                        _, _, s_raw = _rd(sc_k)
                        yield (base_k, (M, nb * 32), "py_f32", _unp_mx(b_raw, s_raw, M, nb))
                continue
            if dt == "U8" and f"{name}_scale" in avail_keys and str(_meta_of(f"{name}_scale")["dtype"]) == "F8_E4M3":
                sc_k = f"{name}_scale"
                od_k, am_k, s2_k = f"{name}_outer_scale_denominator", f"{name}_amax", f"{name}_scale_2"
                has_am, has_s2 = am_k in avail_keys, s2_k in avail_keys
                od = _dec(od_k, *_rd(od_k))[0] if od_k in avail_keys else (2688.0 if has_am else 1.0)
                gms = _dec(am_k, *_rd(am_k)) if has_am else (_dec(s2_k, *_rd(s2_k)) if has_s2 else None)
                def _unp_nv(wr: bytes, sr: bytes, r: int, kh: int, gm_v: float) -> list[float]:
                    nb = kh // 8
                    require(len(wr) == r * kh and len(sr) == r * nb and od > 0.0 and math.isfinite(gm_v) and gm_v >= 0.0, "NVFP4_LEN", name)
                    g_sc = gm_v / od
                    o: list[float] = []
                    for bi in range(r * nb):
                        sb = sr[bi]
                        require((sb & 0x7F) != 0x7F, "FP8_NAN_SCALE", name)
                        sc = _FP8_LUT[sb] * g_sc
                        for j in range(8):
                            bv = wr[bi * 8 + j]
                            o.append(_E2M1_SIGNED_LUT[bv & 0x0F] * sc)
                            o.append(_E2M1_SIGNED_LUT[(bv >> 4) & 0x0F] * sc)
                    return o
                if len(sh) == 3:
                    E, M, kh = sh
                    if gms is not None:
                        require(len(gms) in (1, E), "NVFP4_BAD_SCALE", name)
                    _, _, w_s0, w_s1 = _span(name)
                    ew, es = M * kh, M * (kh // 8)
                    require((w_s1 - w_s0) == E * ew, "NVFP4_LEN", name)
                    for e in range(E):
                        ename = f"{name}.expert_{e}"
                        if only_emit_names is not None and ename not in only_emit_names:
                            continue
                        gm_e = gms[0 if len(gms) == 1 else e] if gms is not None else 1.0
                        rr = row_slices_by_name.get(ename) if row_slices_by_name else None
                        if rr:
                            vals_n: list[float] = []
                            tot_r = 0
                            rw, rs = kh, kh // 8
                            for r0, r1 in rr:
                                vals_n.extend(_unp_nv(_rd_sub(name, e * ew + r0 * rw, (r1 - r0) * rw), _rd_sub(sc_k, e * es + r0 * rs, (r1 - r0) * rs), r1 - r0, kh, gm_e))
                                tot_r += r1 - r0
                            yield (ename, (tot_r, kh * 2), "py_f32", vals_n)
                        else:
                            yield (ename, (M, kh * 2), "py_f32", _unp_nv(_rd_sub(name, e * ew, ew), _rd_sub(sc_k, e * es, es), M, kh, gm_e))
                else:
                    if only_emit_names is not None and name not in only_emit_names:
                        continue
                    M, kh = sh
                    gm_0 = gms[0] if gms is not None else 1.0
                    rr = row_slices_by_name.get(name) if row_slices_by_name else None
                    if rr:
                        vals_n = []
                        tot_r = 0
                        rw, rs = kh, kh // 8
                        for r0, r1 in rr:
                            vals_n.extend(_unp_nv(_rd_sub(name, r0 * rw, (r1 - r0) * rw), _rd_sub(sc_k, r0 * rs, (r1 - r0) * rs), r1 - r0, kh, gm_0))
                            tot_r += r1 - r0
                        yield (name, (tot_r, kh * 2), "py_f32", vals_n)
                    else:
                        _, _, w_raw = _rd(name)
                        _, _, s_raw = _rd(sc_k)
                        yield (name, (M, kh * 2), "py_f32", _unp_nv(w_raw, s_raw, M, kh, gm_0))
                continue
            if dt == "F8_E4M3" and f"{name}_scale" in avail_keys and str(_meta_of(f"{name}_scale")["dtype"]) == "U8":
                sc_k = f"{name}_scale"
                if _is_moe_3d_tensor(name, sh, spec):
                    E, M, K = sh
                    s_sh = tuple(require_exact_int(d, "ST_BAD_SHAPE", f"{sc_k}.shape") for d in _meta_of(sc_k)["shape"])
                    require(len(s_sh) == 3 and s_sh[0] == E and s_sh[1] == M and s_sh[2] * 32 == K, "MXFP8_SCALE_SHAPE", name)
                    _, _, w_s0, w_s1 = _span(name)
                    ew, es = M * K, M * s_sh[2]
                    require((w_s1 - w_s0) == E * ew, "MXFP8_LEN", name)
                    for e in range(E):
                        ename = f"{name}.expert_{e}"
                        if only_emit_names is not None and ename not in only_emit_names:
                            continue
                        rr = row_slices_by_name.get(ename) if row_slices_by_name else None
                        if rr:
                            vals_x: list[float] = []
                            tot_r = 0
                            for r0, r1 in rr:
                                vals_x.extend(_dec_mxfp8_std(name, _rd_sub(name, e * ew + r0 * K, (r1 - r0) * K), _rd_sub(sc_k, e * es + r0 * s_sh[2], (r1 - r0) * s_sh[2]), (r1 - r0, K), (r1 - r0, s_sh[2])))
                                tot_r += r1 - r0
                            yield (ename, (tot_r, K), "py_f32", vals_x)
                        else:
                            yield (ename, (M, K), "py_f32", _dec_mxfp8_std(name, _rd_sub(name, e * ew, ew), _rd_sub(sc_k, e * es, es), (M, K), (M, s_sh[2])))
                else:
                    if only_emit_names is not None and name not in only_emit_names:
                        continue
                    rr = row_slices_by_name.get(name) if row_slices_by_name else None
                    if rr:
                        s_sh = tuple(require_exact_int(d, "ST_BAD_SHAPE", f"{sc_k}.shape") for d in _meta_of(sc_k)["shape"])
                        require(len(s_sh) == len(sh) and s_sh[0] == sh[0], "MXFP8_SCALE_SHAPE", name)
                        rw = 1
                        for d in sh[1:]:
                            rw *= d
                        rs = 1
                        for d in s_sh[1:]:
                            rs *= d
                        vals_x = []
                        tot_r = 0
                        for r0, r1 in rr:
                            vals_x.extend(_dec_mxfp8_std(name, _rd_sub(name, r0 * rw, (r1 - r0) * rw), _rd_sub(sc_k, r0 * rs, (r1 - r0) * rs), (r1 - r0, *sh[1:]), (r1 - r0, *s_sh[1:])))
                            tot_r += r1 - r0
                        yield (name, (tot_r, *sh[1:]), "py_f32", vals_x)
                    else:
                        _, w_sh, w_raw = _rd(name)
                        _, s_sh, s_raw = _rd(sc_k)
                        yield (name, w_sh if w_sh else (1,), "py_f32", _dec_mxfp8_std(name, w_raw, s_raw, w_sh, s_sh))
                continue
            if dt == "I64":
                if only_emit_names is not None and name not in only_emit_names:
                    continue
                _, _, rb = _rd(name)
                n_el = 1
                for d in sh:
                    n_el *= d
                require(len(rb) == n_el * 8, "ST_LEN", name)
                yield (name, sh if sh else (1,), "py_i64", rb)
                continue
            if dt == "U8":
                require(
                    len(sh) < 2,
                    "UNSCALED_U8_WEIGHT",
                    f"{name}: U8 weight tensor shape {sh} lacks MXFP4/NVFP4 companion scales",
                )
            # P2-5: Bounded-RAM per-expert os.pread slicing for 3-D MoE tensors in pure-stdlib fallback
            if _is_moe_3d_tensor(name, sh, spec):
                E, M, K = sh
                isz = {"F32": 4, "F16": 2, "BF16": 2, "F8_E4M3": 1}
                require(dt in isz, "ST_UNSUPPORTED_DTYPE", f"{name}: unsupported 3-D MoE dtype {dt!r}")
                _, _, w_s0, w_s1 = _span(name)
                item_sz = isz[dt]
                eb = M * K * item_sz
                require((w_s1 - w_s0) == E * eb, "ST_LEN", name)
                has_si = dt == "F8_E4M3" and f"{name}_scale_inv" in avail_keys
                sc_v3: list[float] | None = None
                sc_s3: tuple[int, ...] = ()
                if has_si:
                    sd, sc_s3, sraw = _rd(f"{name}_scale_inv")
                    sc_v3 = _dec(f"{name}_scale_inv", sd, sc_s3, sraw)
                    if len(sc_v3) > 1:
                        require(len(sc_s3) == 3 and sc_s3[0] > 0 and (E % sc_s3[0]) == 0, "FP8_SCALE_SHAPE", name)
                for e in range(E):
                    ename = f"{name}.expert_{e}"
                    if only_emit_names is not None and ename not in only_emit_names:
                        continue
                    rr = row_slices_by_name.get(ename) if row_slices_by_name else None
                    if rr:
                        ve: list[float] = []
                        tot_r = 0
                        row_b = K * item_sz
                        for r0, r1 in rr:
                            raw_sl = _rd_sub(name, e * eb + r0 * row_b, (r1 - r0) * row_b)
                            if has_si and sc_v3 is not None:
                                if len(sc_v3) == 1:
                                    ve.extend(_dec(ename, dt, (r1 - r0, K), raw_sl, sc_inv=float(sc_v3[0])))
                                else:
                                    e_blk = E // sc_s3[0]
                                    si = e // e_blk
                                    sst = sc_s3[1] * sc_s3[2]
                                    ve.extend(_dec_f8_blk(ename, raw_sl, (r1 - r0, K), sc_v3[si * sst : (si + 1) * sst], (sc_s3[1], sc_s3[2]), row_offset=r0, full_rows=M))
                            else:
                                ve.extend(_dec(ename, dt, (r1 - r0, K), raw_sl, sc_inv=1.0))
                            tot_r += r1 - r0
                        yield (ename, (tot_r, K), "py_f32", ve)
                    else:
                        raw_e = _rd_sub(name, e * eb, eb)
                        if has_si and sc_v3 is not None:
                            if len(sc_v3) == 1:
                                ve = _dec(ename, dt, (M, K), raw_e, sc_inv=float(sc_v3[0]))
                            else:
                                e_blk = E // sc_s3[0]
                                si = e // e_blk
                                sst = sc_s3[1] * sc_s3[2]
                                ve = _dec_f8_blk(ename, raw_e, (M, K), sc_v3[si * sst : (si + 1) * sst], (sc_s3[1], sc_s3[2]))
                        else:
                            ve = _dec(ename, dt, (M, K), raw_e, sc_inv=1.0)
                        yield (ename, (M, K), "py_f32", ve)
                continue
            if only_emit_names is not None and name not in only_emit_names:
                continue
            rr = row_slices_by_name.get(name) if row_slices_by_name else None
            if rr:
                isz_s = {"F32": 4, "F16": 2, "BF16": 2, "F8_E4M3": 1, "U8": 1}
                require(dt in isz_s, "ST_UNSUPPORTED_DTYPE", f"{name}: unsupported dtype {dt!r}")
                _, _, w_s0, w_s1 = _span(name)
                row_stride = 1
                for d in sh[1:]:
                    row_stride *= d
                row_b = row_stride * isz_s[dt]
                require((w_s1 - w_s0) == sh[0] * row_b, "ST_LEN", name)
                has_si = dt == "F8_E4M3" and f"{name}_scale_inv" in avail_keys
                sc_vr: list[float] | None = None
                sc_sr: tuple[int, ...] = ()
                if has_si:
                    sd, sc_sr, sraw = _rd(f"{name}_scale_inv")
                    sc_vr = _dec(f"{name}_scale_inv", sd, sc_sr, sraw)
                vals_r: list[float] = []
                tot_r = 0
                for r0, r1 in rr:
                    sl_p = _rd_sub(name, r0 * row_b, (r1 - r0) * row_b)
                    p_sh = (r1 - r0, *sh[1:])
                    if has_si and sc_vr is not None:
                        vals_r.extend(_dec_f8_blk(name, sl_p, p_sh, sc_vr, sc_sr, row_offset=r0, full_rows=sh[0]))
                    else:
                        vals_r.extend(_dec(name, dt, p_sh, sl_p, sc_inv=1.0))
                    tot_r += r1 - r0
                yield (name, (tot_r, *sh[1:]), "py_f32", vals_r)
                continue
            dt_r, sh_r, sl_r = _rd(name)
            if dt_r == "F8_E4M3" and f"{name}_scale_inv" in avail_keys:
                sd, ssh, sraw = _rd(f"{name}_scale_inv")
                sc_vals = _dec(f"{name}_scale_inv", sd, ssh, sraw)
                vals = _dec_f8_blk(name, sl_r, sh_r, sc_vals, ssh)
            else:
                vals = _dec(name, dt_r, sh_r, sl_r, sc_inv=1.0)
            yield (name, sh_r if sh_r else (1,), "py_f32", vals)
    finally:
        os.close(fd)


def _select_codec(t_name: str, shape: tuple[int, ...], spec: ModelFamilySpec, *, is_i64: bool = False) -> str:
    if is_i64:
        return "INT64_RAW"
    if len(shape) != 2:
        return "FP32_RAW"
    low = t_name.lower()
    if ("ple_embedding" in low or "ngram_embedding" in low) and (shape[-1] % 64) == 0:
        return "D4_SHIFT256_H64"
    if ("embed_tokens" in low or low.endswith(".embed.weight")) and (shape[-1] % 32) == 0:
        return "MXFP8_G32"
    if "lm_head" in low and (shape[-1] % 64) == 0:
        return spec.codec_lm_head
    if ("experts" in low or ".expert_" in low) and spec.is_moe and (shape[-1] % CODEC_RATES[spec.codec_moe][1]) == 0:
        return spec.codec_moe
    if any(k in low for k in ("mlp.", "gate_proj", "up_proj", "down_proj", "fc1", "fc2")) and (shape[-1] % CODEC_RATES[spec.codec_mlp][1]) == 0:
        return spec.codec_mlp
    if (shape[-1] % CODEC_RATES[spec.codec_sensitive][1]) == 0:
        return spec.codec_sensitive
    return "D4_SHIFT256_H64" if (shape[-1] % 64) == 0 else "FP32_RAW"


def compute_nvml_energy_fields(
    *, avg_power_w: float | None, elapsed_s: float, tokens_processed: int,
    temp_c: int | None = None, throttle_mask: str = "0x0", status_tag: str = "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
) -> dict[str, Any]:
    if avg_power_w is None or not math.isfinite(avg_power_w) or avg_power_w <= 0.0 or elapsed_s <= 0.0:
        return {
            "nvml_avg_power_w": None, "energy_j_per_tok": None, "energy_tok_per_j": None,
            "energy_wh_run": None, "gpu_temp_c": temp_c, "throttle_mask": throttle_mask,
            "energy_power_status": status_tag, "energy_disclaimer": ENERGY_DISCLAIMER_VERBATIM,
        }
    tot_j = avg_power_w * elapsed_s
    return {
        "nvml_avg_power_w": round(avg_power_w, 3),
        "energy_j_per_tok": round(tot_j / tokens_processed, 6) if tokens_processed > 0 else None,
        "energy_tok_per_j": round(tokens_processed / tot_j, 6) if tokens_processed > 0 else None,
        "energy_wh_run": round(tot_j / 3600.0, 6),
        "gpu_temp_c": temp_c, "throttle_mask": throttle_mask,
        "energy_power_status": status_tag, "energy_disclaimer": ENERGY_DISCLAIMER_VERBATIM,
    }


STAGE2_CODEC_MIN_SQNR_DB: dict[str, float] = {
    "D4_4D4STAR_H64": 6.0,
    "D4_SHIFT256_H128": 8.0,
    "D4_SHIFT256_H64": 8.0,
    "E8_H64": 14.0,
    "E8_PLE_OFFLINE": 14.0,
    "MXFP8_G32": 20.0,
    "FP32_RAW": 60.0,
}


def evaluate_stage2_sqnr_gate(
    sqnr_verify: Mapping[str, Any] | None,
    *,
    codec_histogram: Mapping[str, int] | None = None,
    min_sqnr_floor_db: float | None = None,
    mean_sqnr_floor_db: float | None = None,
    require_upstream_sqnr: bool = True,
) -> dict[str, Any]:
    """Fail-closed Stage-2 SQNR acceptance gate enforcing finite positive per-codec floors & full codec_histogram coverage (R5/R6 P1-1)."""
    if min_sqnr_floor_db is not None:
        if type(min_sqnr_floor_db) is bool or not isinstance(min_sqnr_floor_db, (int, float)) or not math.isfinite(float(min_sqnr_floor_db)) or float(min_sqnr_floor_db) <= 0.0:
            return {"status": "FAIL", "passed": False, "error_code": "STAGE2_BAD_SQNR_FLOOR", "reason": f"invalid min_sqnr_floor_db={min_sqnr_floor_db!r}"}
    if mean_sqnr_floor_db is not None:
        if type(mean_sqnr_floor_db) is bool or not isinstance(mean_sqnr_floor_db, (int, float)) or not math.isfinite(float(mean_sqnr_floor_db)) or float(mean_sqnr_floor_db) <= 0.0:
            return {"status": "FAIL", "passed": False, "error_code": "STAGE2_BAD_SQNR_FLOOR", "reason": f"invalid mean_sqnr_floor_db={mean_sqnr_floor_db!r}"}
    if not isinstance(sqnr_verify, Mapping):
        return {"status": "FAIL", "passed": False, "error_code": "STAGE2_SQNR_REQUIRED_FOR_PROMOTION", "reason": "missing Stage-2 SQNR verification payload"}
    st = str(sqnr_verify.get("status", ""))
    if require_upstream_sqnr and st != "VERIFIED":
        return {"status": "FAIL", "passed": False, "error_code": "STAGE2_SQNR_REQUIRED_FOR_PROMOTION", "reason": f"Stage-2 upstream SQNR status is {st!r} (expected 'VERIFIED')"}
    eff_hist: Any = codec_histogram if codec_histogram is not None else sqnr_verify.get("codec_histogram")
    required_codecs: set[str] | None = None
    if eff_hist is not None:
        if not isinstance(eff_hist, Mapping) or len(eff_hist) == 0:
            return {"status": "FAIL", "passed": False, "error_code": "STAGE2_SQNR_CODEC_COVERAGE_INCOMPLETE", "reason": "Stage-2 archive codec_histogram is empty or malformed"}
        required_codecs = set()
        for ck, cv in eff_hist.items():
            if type(cv) is not int or cv < 0:
                return {"status": "FAIL", "passed": False, "error_code": "STAGE2_BAD_SQNR_FLOOR", "reason": f"invalid codec_histogram count for {ck!r}: {cv!r}"}
            if cv == 0:
                continue
            cname_h = str(ck)
            if cname_h == "INT64_RAW":
                continue
            if cname_h not in STAGE2_CODEC_MIN_SQNR_DB:
                return {"status": "FAIL", "passed": False, "error_code": "STAGE2_BAD_SQNR_FLOOR", "reason": f"unknown codec {cname_h!r} in archive codec_histogram"}
            required_codecs.add(cname_h)
        if not required_codecs:
            return {"status": "FAIL", "passed": False, "error_code": "STAGE2_SQNR_CODEC_COVERAGE_INCOMPLETE", "reason": "archive codec_histogram contains 0 SQNR-verifiable non-integer codecs"}

    per_tensor = sqnr_verify.get("per_tensor")
    num_checked = sqnr_verify.get("tensors_verified_count")
    if (
        not isinstance(per_tensor, Sequence)
        or isinstance(per_tensor, (str, bytes))
        or len(per_tensor) == 0
        or type(num_checked) is not int
        or num_checked <= 0
        or num_checked != len(per_tensor)
    ):
        return {"status": "FAIL", "passed": False, "error_code": "STAGE2_SQNR_EMPTY", "reason": f"Stage-2 SQNR checked 0 tensors (count={num_checked!r})"}

    min_v = sqnr_verify.get("min_sqnr_db")
    mean_v = sqnr_verify.get("mean_sqnr_db")
    if (
        type(min_v) is bool
        or type(mean_v) is bool
        or not isinstance(min_v, (int, float))
        or not isinstance(mean_v, (int, float))
        or not math.isfinite(float(min_v))
        or not math.isfinite(float(mean_v))
    ):
        return {"status": "FAIL", "passed": False, "error_code": "STAGE2_NONFINITE_METRIC", "reason": f"non-finite aggregate SQNR: min={min_v!r}, mean={mean_v!r}"}

    codec_floors: list[float] = []
    failed_tensors: list[dict[str, Any]] = []
    codecs_covered: set[str] = set()
    tensor_sqnrs: list[float] = []
    for ent in per_tensor:
        if not isinstance(ent, Mapping):
            return {"status": "FAIL", "passed": False, "error_code": "STAGE2_NONFINITE_METRIC", "reason": "malformed per_tensor SQNR entry"}
        cname = str(ent.get("codec", ""))
        if cname not in STAGE2_CODEC_MIN_SQNR_DB:
            return {"status": "FAIL", "passed": False, "error_code": "STAGE2_BAD_SQNR_FLOOR", "reason": f"unknown codec {cname!r} in Stage-2 SQNR summary"}
        sv = ent.get("sqnr_db")
        if type(sv) is bool or not isinstance(sv, (int, float)) or not math.isfinite(float(sv)):
            return {"status": "FAIL", "passed": False, "error_code": "STAGE2_NONFINITE_METRIC", "reason": f"non-finite tensor SQNR for {ent.get('name')!r}: {sv!r}"}
        sv_f = float(sv)
        c_floor = STAGE2_CODEC_MIN_SQNR_DB[cname]
        eff_t_floor = max(c_floor, float(min_sqnr_floor_db)) if min_sqnr_floor_db is not None else c_floor
        codec_floors.append(eff_t_floor)
        codecs_covered.add(cname)
        tensor_sqnrs.append(sv_f)
        if sv_f <= 0.0 or sv_f < eff_t_floor:
            failed_tensors.append({"name": str(ent.get("name", "")), "codec": cname, "sqnr_db": round(sv_f, 4), "required_floor_db": round(eff_t_floor, 4)})

    eff_min_floor = max(min(codec_floors), float(min_sqnr_floor_db)) if min_sqnr_floor_db is not None else min(codec_floors)
    eff_mean_floor = max(sum(codec_floors) / float(len(codec_floors)), float(mean_sqnr_floor_db)) if mean_sqnr_floor_db is not None else (sum(codec_floors) / float(len(codec_floors)))
    actual_min = min(float(min_v), min(tensor_sqnrs))
    actual_mean = min(float(mean_v), sum(tensor_sqnrs) / float(len(tensor_sqnrs)))
    missing_codecs = sorted(required_codecs - codecs_covered) if required_codecs is not None else []
    req_codecs_list = sorted(required_codecs) if required_codecs is not None else sorted(codecs_covered)

    if failed_tensors or actual_min <= 0.0 or actual_mean <= 0.0 or actual_min < eff_min_floor or actual_mean < eff_mean_floor:
        return {
            "status": "FAIL", "passed": False, "error_code": "STAGE2_SQNR_BELOW_THRESHOLD",
            "min_sqnr_db": round(actual_min, 4), "mean_sqnr_db": round(actual_mean, 4),
            "min_sqnr_floor_db": round(eff_min_floor, 4), "mean_sqnr_floor_db": round(eff_mean_floor, 4),
            "tensors_checked": num_checked, "required_codecs": req_codecs_list,
            "codecs_covered": sorted(codecs_covered), "missing_codecs": missing_codecs, "failed_tensors": failed_tensors,
            "reason": (
                f"Stage-2 SQNR below calibrated positive floor: min_sqnr_db={actual_min:.4f} "
                f"(floor >= {eff_min_floor:.2f} dB), mean_sqnr_db={actual_mean:.4f} "
                f"(floor >= {eff_mean_floor:.2f} dB), failed_tensors={len(failed_tensors)}"
            ),
        }

    if missing_codecs:
        return {
            "status": "FAIL", "passed": False, "error_code": "STAGE2_SQNR_CODEC_COVERAGE_INCOMPLETE",
            "min_sqnr_db": round(actual_min, 4), "mean_sqnr_db": round(actual_mean, 4),
            "min_sqnr_floor_db": round(eff_min_floor, 4), "mean_sqnr_floor_db": round(eff_mean_floor, 4),
            "tensors_checked": num_checked, "required_codecs": req_codecs_list,
            "codecs_covered": sorted(codecs_covered), "missing_codecs": missing_codecs, "failed_tensors": [],
            "reason": f"Stage-2 SQNR missing active codec(s) from archive codec_histogram: missing={missing_codecs}, covered={sorted(codecs_covered)}",
        }

    return {
        "status": "PASS", "passed": True, "error_code": None,
        "min_sqnr_db": round(actual_min, 4), "mean_sqnr_db": round(actual_mean, 4),
        "min_sqnr_floor_db": round(eff_min_floor, 4), "mean_sqnr_floor_db": round(eff_mean_floor, 4),
        "tensors_checked": num_checked, "required_codecs": req_codecs_list,
        "codecs_covered": sorted(codecs_covered), "missing_codecs": [], "failed_tensors": [],
    }


def render_hf_model_card(
    spec: ModelFamilySpec,
    *,
    namespace: str,
    repo_name: str,
    archive_filename: str,
    archive_sha256: str,
    archive_bytes: int,
    nvml_receipt: Mapping[str, Any],
    stage2_verified: bool = False,
    stage2_sqnr_summary: Mapping[str, Any] | None = None,
    codec_histogram: Mapping[str, int] | None = None,
) -> str:
    """Render an apros-aligned public Hugging Face model card with truthful conditional Stage-1/Stage-2 verification scope."""
    has_planned_stage2 = spec.hf_job_stage2_flavor is not None and spec.hf_job_stage2_hours_num > 0
    if stage2_verified:
        sqnr_gate = evaluate_stage2_sqnr_gate(stage2_sqnr_summary, codec_histogram=codec_histogram, require_upstream_sqnr=True)
        require(
            sqnr_gate["status"] == "PASS",
            "CARD_UNVERIFIED_STAGE2_CLAIM",
            f"refusing Stage-2 verified model card without passing SQNR gate: {sqnr_gate.get('reason')}",
        )
        verification_scope_md = (
            f"Stage-1 packing and Stage-2 standalone verification checked `.slqw v5` header routing metadata, "
            f"payload CRC-32, `SHA256SUMS` file parity, and zero-shot dequantization SQNR against pinned upstream "
            f"weights ({sqnr_gate['tensors_checked']} tensors verified; min SQNR `{sqnr_gate['min_sqnr_db']:.2f} dB`, "
            f"mean SQNR `{sqnr_gate['mean_sqnr_db']:.2f} dB`, calibrated floor `>= {sqnr_gate['min_sqnr_floor_db']:.1f} dB`). "
            f"Full-model causal LM perplexity (NLL/PPL) and `K=1` LoRA recovery are `NOT_RUN_IN_STAGE2` and deferred "
            f"to dedicated full-model evaluation."
        )
    elif has_planned_stage2:
        verification_scope_md = (
            "Stage-1 packing verified `.slqw v5` header routing metadata, payload CRC-32, and `SHA256SUMS` file parity "
            "during archive assembly. `Stage-2 standalone verify: PENDING_STAGE2` (upstream zero-shot dequantization SQNR "
            "has not run yet for this Stage-1 staging upload). Full-model causal LM perplexity (NLL/PPL) and `K=1` LoRA "
            "recovery are `NOT_RUN_IN_STAGE1` and deferred to dedicated full-model evaluation."
        )
    else:
        verification_scope_md = (
            "Stage-1 packing verified `.slqw v5` header routing metadata, payload CRC-32, and `SHA256SUMS` file parity "
            "during archive assembly. `Stage-2 standalone verify: NOT_RUN` (no standalone Stage-2 upstream SQNR "
            "verification job is scheduled for this archive). Full-model causal LM perplexity (NLL/PPL) and `K=1` LoRA "
            "recovery are `NOT_RUN_IN_STAGE1` and deferred to dedicated full-model evaluation."
        )

    lic_lines = [f"license: {spec.license}"]
    if spec.license_name:
        lic_lines.append(f"license_name: {spec.license_name}")
    lic_lines.append(f"license_link: https://huggingface.co/{spec.repo_id}/blob/{spec.pinned_sha}/LICENSE")
    fm = "\n".join([
        "---",
        *lic_lines,
        "base_model:",
        f"- {spec.repo_id}",
        "library_name: custom-cuda",
        "pipeline_tag: text-generation",
        "tags:",
        "- sili-vertical",
        "- slqw-v5",
        "- quantized",
        "- 8gb-vram",
        "---",
    ])
    full_repo = f"{namespace}/{repo_name}"
    pwr = nvml_receipt.get("nvml_avg_power_w")
    jpt = nvml_receipt.get("energy_j_per_tok")
    tpj = nvml_receipt.get("energy_tok_per_j")
    ewh = nvml_receipt.get("energy_wh_run")
    fmt_val = lambda v, u: f"{v} {u}" if v is not None else "Not recorded (NVML telemetry absent)"

    body = f"""{fm}

# {spec.family_name} (`.slqw v5`)

This repository packages `{spec.repo_id}` (pinned commit `{spec.pinned_sha}`) into a single `.slqw v5` container built for 8 GiB Ampere GPUs and 31 GiB host memory. {spec.notes}

## Archive Specification

| Field | Value |
| --- | --- |
| Base model | `{spec.repo_id}` (`{spec.pinned_sha}`) |
| Archive file | `{archive_filename}` (`{archive_bytes:,} B`) |
| Archive SHA-256 | `{archive_sha256}` |
| Layers / Hidden / Vocab | `{spec.num_layers}` / `{spec.hidden_size}` / `{spec.vocab_size}` |
| Quantization codecs (Sens / MLP / MoE / LM head) | `{spec.codec_sensitive}` / `{spec.codec_mlp}` / `{spec.codec_moe}` / `{spec.codec_lm_head}` |
| Target context / KV mode | `{spec.target_ctx_tokens}` tokens / `{spec.kv_mode}` |
| Inherited license | `{spec.license}`{f" (`{spec.license_name}`)" if spec.license_name else ""} |

## Getting Started

Pull the complete repository so `config.json`, checksums, and upstream license notice stay alongside the binary archive:

```bash
hf download {full_repo} --local-dir ./{repo_name}
sha256sum -c ./{repo_name}/SHA256SUMS
```

## Energy Efficiency & Power Profile

**Provisional Uncontrolled Telemetry (Not a Controlled Efficiency Claim).**

- Average GPU power: {fmt_val(pwr, "W")}
- Energy per token: {fmt_val(jpt, "J/tok")}
- Tokens per joule: {fmt_val(tpj, "tok/J")}
- Run energy: {fmt_val(ewh, "Wh")}
- Status: `{nvml_receipt.get("energy_power_status", "UNCONTROLLED_LAPTOP_NOT_CLAIMED")}`

> {ENERGY_DISCLAIMER_VERBATIM}

## Verification & Evaluation Scope

{verification_scope_md}

## Scope & Limitations

Weight quantization compresses parameter precision to fit an 8 GiB VRAM ceiling; downstream perplexity and task accuracy depend on the prompt distribution and remain subject to the upstream base model license in `NOTICE_UPSTREAM_LICENSE.txt`.
"""
    return body


def validate_lora_sidecar_contract(
    target_names: Sequence[str],
    manifest_tensors: Sequence[Mapping[str, Any]],
) -> dict[str, Any]:
    by_name = {str(e["name"]): e for e in manifest_tensors}
    checked: list[dict[str, Any]] = []
    for target in target_names:
        require(target in by_name, "LORA_UNKNOWN_TARGET", f"LoRA target {target!r} missing in manifest")
        low_t = target.lower()
        require(
            not (
                low_t == "lm_head.weight"
                or low_t.endswith(".lm_head.weight")
                or low_t.endswith("embed_tokens.weight")
                or low_t.endswith(".embed.weight")
                or "ple_embedding" in low_t
                or "ngram_embedding" in low_t
            ),
            "LORA_UNSUPPORTED_TARGET",
            f"LoRA target {target!r} is not routed through Slqw4NativeRuntime._linear_packed",
        )
        sh = [int(d) for d in by_name[target].get("shape", [])]
        require(len(sh) == 2 and sh[0] > 0 and sh[1] > 0, "LORA_NON_2D", f"target {target!r} non-2D")
        checked.append({"target": target, "shape": sh, "keys": [f"{target}.lora_A", f"{target}.lora_B", f"{target}.lora_scale"]})
    return {"status": "PASS", "targets_validated": len(checked), "targets": checked}


def scan_dir_no_internal_ids_or_leaks(root_dir: Path) -> dict[str, Any]:
    binary_exts = {".slqw", ".slqi", ".slgb", ".slhs", ".safetensors", ".bin", ".pt", ".so", ".o"}
    scanned = 0
    for cur_root, dirs, files in os.walk(str(root_dir)):
        dirs[:] = sorted(d for d in dirs if d not in (".git", ".cache", "__pycache__"))
        for fn in sorted(files):
            fp = Path(cur_root) / fn
            if fp.suffix.lower() in binary_exts:
                continue
            text = _safe_open_read_bytes(fp, max_bytes=16 * MIB).decode("utf-8")
            scanned += 1
            m1 = _RX_LEAK_PATH_OR_SECRET.search(text)
            if m1 is not None:
                raise Track2BError("INTERNAL_ID_OR_LEAK_DETECTED", f"{fn}: leak {m1.group(0)!r}")
            m2 = _RX_INTERNAL_ID.search(text)
            if m2 is not None:
                raise Track2BError("INTERNAL_ID_OR_LEAK_DETECTED", f"{fn}: internal ID {m2.group(0)!r}")
            if fn.lower() == "readme.md":
                m3 = _RX_GENERIC_MARKETING_SLOP.search(text)
                if m3 is not None:
                    raise Track2BError("APROS_PROSE_GATE_FAILED", f"{fn}: generic hype {m3.group(0)!r}")
    return {"files_scanned": scanned, "leaks": 0, "internal_ids": 0, "apros_prose_clean": True}


def _resolve_hub_client(hub_client: Any | None, eff_env: Mapping[str, str]) -> Any:
    if hub_client is not None:
        return hub_client
    token = str(eff_env.get("HF_TOKEN", "")).strip()
    require(bool(token), "MISSING_HF_TOKEN", "HF_TOKEN secret is required for Hub staging/upload")
    from huggingface_hub import HfApi
    return HfApi(token=token)


def _write_safetensors_stdlib(tensors: Mapping[str, tuple[tuple[int, ...], Sequence[float]]], out_path: Path) -> tuple[str, int]:
    header: dict[str, Any] = {}
    body = bytearray()
    for name in sorted(tensors.keys()):
        shape, vals = tensors[name]
        raw = struct.pack(f"<{len(vals)}f", *(float(v) for v in vals))
        s0 = len(body)
        body.extend(raw)
        header[name] = {"dtype": "F32", "shape": list(shape), "data_offsets": [s0, len(body)]}
    hb = canonical_json_bytes(header)
    blob = struct.pack("<Q", len(hb)) + hb + bytes(body)
    _safe_atomic_write_bytes(out_path, blob)
    return hashlib.sha256(blob).hexdigest(), len(blob)


MAX_STDLIB_DEQUANT_ELEMS = 4 * 1024 * 1024


def _codec_group_layout(cid: int) -> tuple[int, int]:
    """Return `(group_elems, group_bytes)` for a `.slqw v5` codec_id."""
    if cid == CODEC_ID_MAP["FP32_RAW"]:
        return (1, 4)
    if cid == CODEC_ID_MAP["INT64_RAW"]:
        return (1, 8)
    if cid == CODEC_ID_MAP["MXFP8_G32"]:
        return (32, 33)
    if cid == CODEC_ID_MAP["D4_SHIFT256_H64"]:
        return (64, 17)
    if cid == CODEC_ID_MAP["D4_SHIFT256_H128"]:
        return (128, 33)
    if cid == CODEC_ID_MAP["D4_4D4STAR_H64"]:
        return (128, 25)
    if cid in (CODEC_ID_MAP["E8_H64"], CODEC_ID_MAP["E8_PLE_OFFLINE"]):
        return (64, 33)
    raise Track2BError("UNKNOWN_CODEC", f"unsupported codec_id={cid}")


def _compute_sqnr_slice_plan(
    shape: Sequence[int],
    cid: int,
    *,
    max_elems: int = 4_000_000,
    target_sample_elems: int = 262_144,
) -> list[tuple[int, int]] | None:
    """Return `None` for full verification (`numel <= max_elems`), or sorted disjoint first/middle/last row slices (`<= 1M` elems) for `>4M` tensors (R6 P1-1)."""
    sh = tuple(int(d) for d in shape)
    require(len(sh) >= 1 and all(d > 0 for d in sh), "STAGE2_MANIFEST_MISMATCH", f"invalid shape {sh}")
    n_el = 1
    for d in sh:
        n_el *= d
    if n_el <= max_elems:
        return None
    grp_w, _ = _codec_group_layout(cid)
    rows = sh[0]
    row_stride = n_el // rows
    row_align = grp_w // math.gcd(row_stride, grp_w)
    require((rows % row_align) == 0, "STAGE2_MANIFEST_NBYTES_MISMATCH", f"shape {sh} misaligned with codec group {grp_w}")
    budget_elems = min(int(target_sample_elems), 1_000_000, int(max_elems))
    budget_rows = ((budget_elems // row_stride) // row_align) * row_align
    if budget_rows < row_align:
        require(row_align * row_stride <= max_elems, "STAGE2_SLICE_TOO_WIDE", f"single aligned row {row_align * row_stride} > {max_elems}")
        budget_rows = min(rows, row_align)
    if budget_rows >= rows:
        return [(0, rows)]
    raw_win: list[tuple[int, int]]
    if budget_rows >= 3 * row_align:
        n_first = ((budget_rows // 3) // row_align) * row_align
        n_last = n_first
        n_mid = ((budget_rows - n_first - n_last) // row_align) * row_align
        last_start = rows - n_last
        mid_start = (((rows - n_mid) // 2) // row_align) * row_align
        mid_start = max(n_first, min(mid_start, last_start - n_mid))
        raw_win = [(0, n_first), (mid_start, mid_start + n_mid), (last_start, rows)]
    elif budget_rows >= 2 * row_align:
        n_first = ((budget_rows // 2) // row_align) * row_align
        n_last = ((budget_rows - n_first) // row_align) * row_align
        raw_win = [(0, n_first), (rows - n_last, rows)]
    else:
        raw_win = [(0, budget_rows)]
    merged: list[tuple[int, int]] = []
    for a, b in raw_win:
        if a >= b:
            continue
        if merged and a <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], b))
        else:
            merged.append((a, b))
    require(len(merged) > 0, "STAGE2_SLICE_EMPTY", f"empty slice plan for shape={sh}")
    return merged


def _dequant_slqw_entry_fd(
    fd: int,
    p_off: int,
    entry: Mapping[str, Any],
    *,
    row_ranges: Sequence[tuple[int, int]] | None = None,
) -> tuple[tuple[int, ...], list[float]]:
    off, nb, cid = int(entry["offset"]), int(entry["nbytes"]), int(entry["codec_id"])
    shape = tuple(int(d) for d in entry["shape"])
    n_el = 1
    for d in shape:
        n_el *= d
    grp_w, grp_b = _codec_group_layout(cid)
    row_stride = n_el // shape[0]

    def _pr_sl(rel: int, cnt: int) -> bytes:
        require(0 <= rel and rel + cnt <= nb, "SLQW_TRUNC", str(entry["name"]))
        ob = bytearray()
        pos, rem = p_off + off + rel, cnt
        while rem > 0:
            ch = os.pread(fd, min(rem, 16 * MIB), pos)
            require(len(ch) > 0, "SLQW_TRUNC", str(entry["name"]))
            ob.extend(ch)
            pos += len(ch)
            rem -= len(ch)
        return bytes(ob)

    if row_ranges is None:
        require(n_el <= MAX_STDLIB_DEQUANT_ELEMS, "STAGE2_TORCH_REQUIRED",
                f"{entry['name']} has {n_el} elems (> {MAX_STDLIB_DEQUANT_ELEMS}); PyTorch vectorized dequant required (P2-3)")
        eff_ranges: list[tuple[int, int]] = [(0, shape[0])]
        out_shape = shape
    else:
        eff_ranges = [(int(r0), int(r1)) for r0, r1 in row_ranges]
        tot_rows = 0
        for r0, r1 in eff_ranges:
            require(0 <= r0 < r1 <= shape[0], "STAGE2_BAD_SLICE", f"{entry['name']}: bad row range {(r0, r1)}")
            require(((r0 * row_stride) % grp_w) == 0 and (((r1 - r0) * row_stride) % grp_w) == 0, "STAGE2_BAD_SLICE", str(entry["name"]))
            tot_rows += r1 - r0
        out_shape = (tot_rows, *shape[1:])
        require(tot_rows * row_stride <= MAX_STDLIB_DEQUANT_ELEMS, "STAGE2_TORCH_REQUIRED", str(entry["name"]))

    vals: list[float] = []
    for r0, r1 in eff_ranges:
        g0, g1 = (r0 * row_stride) // grp_w, (r1 * row_stride) // grp_w
        ng = g1 - g0
        buf = _pr_sl(g0 * grp_b, ng * grp_b)
        if cid == CODEC_ID_MAP["FP32_RAW"]:
            vals.extend(struct.unpack(f"<{ng}f", buf))
        elif cid == CODEC_ID_MAP["INT64_RAW"]:
            vals.extend(float(v) for v in struct.unpack(f"<{ng}q", buf))
        elif cid == CODEC_ID_MAP["MXFP8_G32"]:
            for g in range(ng):
                gp = buf[g * 33 : (g + 1) * 33]
                require(gp[0] != 255, "MXFP8_NAN_SCALE", str(entry["name"]))
                sc = math.ldexp(1.0, gp[0] - 127)
                for j in range(32):
                    require((gp[1 + j] & 0x7F) != 0x7F, "FP8_NAN_SCALE", str(entry["name"]))
                    vals.append(_FP8_LUT[gp[1 + j]] * sc)
        elif cid == CODEC_ID_MAP["D4_SHIFT256_H64"]:
            for g in range(ng):
                vals.extend(_unpack_d4_shift256_h64(buf[g * 17 : (g + 1) * 17]))
        elif cid == CODEC_ID_MAP["D4_4D4STAR_H64"]:
            for g in range(ng):
                vals.extend(_unpack_d4_4d4star_h64(buf[g * 25 : (g + 1) * 25]))
        elif cid == CODEC_ID_MAP["D4_SHIFT256_H128"]:
            for g in range(ng):
                vals.extend(_unpack_d4_shift256_h128(buf[g * 33 : (g + 1) * 33]))
        elif cid in (CODEC_ID_MAP["E8_H64"], CODEC_ID_MAP["E8_PLE_OFFLINE"]):
            for g in range(ng):
                vals.extend(_unpack_e8_64(buf[g * 33 : (g + 1) * 33]))
        else:
            raise Track2BError("UNKNOWN_CODEC", f"unsupported codec_id={cid}")
    return out_shape, vals


def _dequant_slqw_entry_torch_fd(
    fd: int, p_off: int, entry: Mapping[str, Any], *, device: str = "cpu", out_dtype: Any | None = None,
    chunk_groups: int = 32768, row_ranges: Sequence[tuple[int, int]] | None = None,
) -> tuple[tuple[int, ...], Any]:
    """Vectorized chunked PyTorch `.slqw` tensor dequantizer directly from fd, supporting bounded row slices (P2-3, R6 P1-1)."""
    import torch

    off, nb, cid = int(entry["offset"]), int(entry["nbytes"]), int(entry["codec_id"])
    shape = tuple(int(d) for d in entry["shape"])
    n_el = 1
    for d in shape:
        n_el *= d
    grp_w, grp_b = _codec_group_layout(cid)
    row_stride = n_el // shape[0]
    dev = torch.device(device)
    dst_dt = torch.float32 if out_dtype is None else out_dtype

    if row_ranges is None:
        eff_ranges: list[tuple[int, int]] = [(0, shape[0])]
        out_shape = shape
        out_el = n_el
    else:
        eff_ranges = [(int(r0), int(r1)) for r0, r1 in row_ranges]
        tot_rows = 0
        for r0, r1 in eff_ranges:
            require(0 <= r0 < r1 <= shape[0], "STAGE2_BAD_SLICE", f"{entry['name']}: bad row range {(r0, r1)}")
            require(((r0 * row_stride) % grp_w) == 0 and (((r1 - r0) * row_stride) % grp_w) == 0, "STAGE2_BAD_SLICE", str(entry["name"]))
            tot_rows += r1 - r0
        out_shape = (tot_rows, *shape[1:])
        out_el = tot_rows * row_stride

    def _pr(rel: int, cnt: int) -> bytes:
        require(0 <= rel and rel + cnt <= nb, "SLQW_TRUNC", str(entry["name"]))
        ob = bytearray()
        pos, rem = p_off + off + rel, cnt
        while rem > 0:
            ch = os.pread(fd, min(rem, 16 * MIB), pos)
            require(len(ch) > 0, "SLQW_TRUNC", str(entry["name"]))
            ob.extend(ch)
            pos += len(ch)
            rem -= len(ch)
        return bytes(ob)

    if cid == CODEC_ID_MAP["FP32_RAW"]:
        require(nb == n_el * 4, "SLQW_TRUNC", str(entry["name"]))
        parts_f: list[Any] = []
        for r0, r1 in eff_ranges:
            el0, el1 = r0 * row_stride, r1 * row_stride
            tp = torch.frombuffer(bytearray(_pr(el0 * 4, (el1 - el0) * 4)), dtype=torch.float32).clone().to(device=dev, dtype=dst_dt)
            require(bool(torch.isfinite(tp).all().item()), "WEIGHT_NONFINITE", str(entry["name"]))
            parts_f.append(tp)
        return out_shape, torch.cat(parts_f, dim=0).reshape(out_shape)
    if cid == CODEC_ID_MAP["INT64_RAW"]:
        require(nb == n_el * 8, "SLQW_TRUNC", str(entry["name"]))
        parts_i: list[Any] = []
        for r0, r1 in eff_ranges:
            el0, el1 = r0 * row_stride, r1 * row_stride
            parts_i.append(torch.frombuffer(bytearray(_pr(el0 * 8, (el1 - el0) * 8)), dtype=torch.int64).clone().to(device=dev))
        return out_shape, torch.cat(parts_i, dim=0).reshape(out_shape)

    require(nb == (n_el // grp_w) * grp_b, "SLQW_TRUNC", str(entry["name"]))
    fp8_lut = torch.tensor([0.0 if math.isnan(v) else v for v in _FP8_LUT], dtype=torch.float32, device=dev)
    out_flat = torch.empty((out_el,), dtype=dst_dt, device=dev)
    write_pos = 0

    if cid == CODEC_ID_MAP["MXFP8_G32"]:
        for r0, r1 in eff_ranges:
            g_start, g_end = (r0 * row_stride) // 32, (r1 * row_stride) // 32
            for g0 in range(g_start, g_end, chunk_groups):
                g1 = min(g_end, g0 + chunk_groups)
                ng = g1 - g0
                u8 = torch.frombuffer(bytearray(_pr(g0 * 33, ng * 33)), dtype=torch.uint8).reshape(ng, 33).to(device=dev)
                sc_b, w_b = u8[:, 0], u8[:, 1:]
                require(bool((sc_b != 255).all().item()), "MXFP8_NAN_SCALE", str(entry["name"]))
                require(bool(((w_b & 0x7F) != 0x7F).all().item()), "FP8_NAN_SCALE", str(entry["name"]))
                vals = fp8_lut[w_b.to(torch.int64)] * torch.pow(2.0, sc_b.to(torch.float32) - 127.0).unsqueeze(-1)
                out_flat[write_pos : write_pos + ng * 32] = vals.reshape(-1).to(dst_dt)
                write_pos += ng * 32
        return out_shape, out_flat.reshape(out_shape)

    if cid in (CODEC_ID_MAP["D4_SHIFT256_H64"], CODEC_ID_MAP["D4_SHIFT256_H128"]):
        cb = torch.tensor(_D4_SHIFT256, dtype=torch.float32, device=dev)
        for r0, r1 in eff_ranges:
            g_start, g_end = (r0 * row_stride) // grp_w, (r1 * row_stride) // grp_w
            for g0 in range(g_start, g_end, chunk_groups):
                g1 = min(g_end, g0 + chunk_groups)
                ng = g1 - g0
                u8 = torch.frombuffer(bytearray(_pr(g0 * grp_b, ng * grp_b)), dtype=torch.uint8).reshape(ng, grp_b).to(device=dev)
                sb = u8[:, 0]
                require(bool(((sb & 0x7F) != 0x7F).all().item()), "FP8_NAN_SCALE", str(entry["name"]))
                rot = cb[u8[:, 1:].to(torch.int64)].reshape(ng, grp_w) * fp8_lut[sb.to(torch.int64)].unsqueeze(-1)
                out_flat[write_pos : write_pos + ng * grp_w] = _fwht_orth_torch(rot.reshape(-1, 64), 64).reshape(-1).to(dst_dt)
                write_pos += ng * grp_w
        return out_shape, out_flat.reshape(out_shape)

    if cid == CODEC_ID_MAP["D4_4D4STAR_H64"]:
        cb = torch.tensor(_D4_STAR64, dtype=torch.float32, device=dev)
        for r0, r1 in eff_ranges:
            g_start, g_end = (r0 * row_stride) // 128, (r1 * row_stride) // 128
            for g0 in range(g_start, g_end, chunk_groups):
                g1 = min(g_end, g0 + chunk_groups)
                ng = g1 - g0
                u8 = torch.frombuffer(bytearray(_pr(g0 * 25, ng * 25)), dtype=torch.uint8).reshape(ng, 25).to(device=dev)
                sb = u8[:, 0]
                require(bool(((sb & 0x7F) != 0x7F).all().item()), "FP8_NAN_SCALE", str(entry["name"]))
                tri = u8[:, 1:].reshape(ng, 8, 3).to(torch.int64)
                b0, b1, b2 = tri[:, :, 0], tri[:, :, 1], tri[:, :, 2]
                codes = torch.stack((b0 & 0x3F, ((b0 >> 6) & 0x03) | ((b1 & 0x0F) << 2), ((b1 >> 4) & 0x0F) | ((b2 & 0x03) << 4), (b2 >> 2) & 0x3F), dim=-1).reshape(ng, 32)
                rot = cb[codes].reshape(ng, 128) * fp8_lut[sb.to(torch.int64)].unsqueeze(-1)
                out_flat[write_pos : write_pos + ng * 128] = _fwht_orth_torch(rot.reshape(-1, 64), 64).reshape(-1).to(dst_dt)
                write_pos += ng * 128
        return out_shape, out_flat.reshape(out_shape)

    if cid in (CODEC_ID_MAP["E8_H64"], CODEC_ID_MAP["E8_PLE_OFFLINE"]):
        e8_b_t = torch.tensor(_E8_B, dtype=torch.float32, device=dev)
        e8_sh = torch.tensor(_E8_SHIFT, dtype=torch.float32, device=dev)
        for r0, r1 in eff_ranges:
            g_start, g_end = (r0 * row_stride) // 64, (r1 * row_stride) // 64
            for g0 in range(g_start, g_end, chunk_groups):
                g1 = min(g_end, g0 + chunk_groups)
                ng = g1 - g0
                u8 = torch.frombuffer(bytearray(_pr(g0 * 33, ng * 33)), dtype=torch.uint8).reshape(ng, 33).to(device=dev)
                sb = u8[:, 0]
                require(bool(((sb & 0x7F) != 0x7F).all().item()), "FP8_NAN_SCALE", str(entry["name"]))
                nb_u8 = u8[:, 1:].reshape(ng, 8, 4)
                z = torch.stack(((nb_u8 & 0x0F).to(torch.float32), ((nb_u8 >> 4) & 0x0F).to(torch.float32)), dim=-1).reshape(ng, 8, 8)
                x = torch.matmul(z, e8_b_t)
                c = x - 16.0 * _decode_e8_torch((x - e8_sh) / 16.0)
                rot = (c - e8_sh).reshape(ng, 64) * fp8_lut[sb.to(torch.int64)].unsqueeze(-1)
                deq = _fwht_orth_torch(rot, 64).reshape(-1) if cid == CODEC_ID_MAP["E8_H64"] else rot.reshape(-1)
                out_flat[write_pos : write_pos + ng * 64] = deq.to(dst_dt)
                write_pos += ng * 64
        return out_shape, out_flat.reshape(out_shape)

    raise Track2BError("UNKNOWN_CODEC", f"unsupported codec_id={cid}")


def run_live_pack(
    *,
    slug: str,
    model_dir: Path | None,
    out_dir: Path,
    namespace: str = "ahrazzle",
    confirm_paid_run: bool = False,
    max_budget_usd: Fraction | None = None,
    timeout_min: int | None = None,
    revision: str | None = None,
    staging_repo: str | None = None,
    target_repo: str | None = None,
    cleanup_staging_repo_on_error: bool = False,
    hub_client: Any | None = None,
    hf_download_fn: Callable[..., str] | None = None,
    device: str | None = None,
    prefer_torch: bool = True,
    env: Mapping[str, str] | None = None,
    nvml_monitor: Any | None = None,
    calib_tokens: int = 0,
    teardown_hook: Callable[[dict[str, Any]], None] | None = None,
) -> dict[str, Any]:
    """Production fail-closed streaming GPU packer (HF Jobs ONLY; Hub upload & automatic teardown)."""
    eff_env = os.environ if env is None else env
    teardown_events: list[str] = []
    mon = nvml_monitor
    mon_started = False
    t_start = time.monotonic()
    pack_failed = True
    out_resolved = out_dir.resolve()
    canonical_slug = resolve_slug_or_family(slug) if slug else ""
    archive_path = out_resolved / f"{canonical_slug}.slqw"
    payload_tmp = out_resolved / f".{canonical_slug}.payload.{os.getpid()}.tmp"
    created_staging = False
    upload_started = False
    upload_repo: str | None = None
    hub_upload_info: dict[str, Any] = {"uploaded": False, "repo_id": None, "commit_sha": None}
    active_hub_api: Any | None = None
    evicted_remote_shards = 0
    cross_shard_scales_resolved = 0

    try:
        job_id = str(eff_env.get("HF_JOB_ID", "")).strip()
        require(confirm_paid_run and bool(job_id), "LIVE_SPEND_GUARD_BLOCKED",
                "Refusing --live-pack without both --confirm-paid-run and active HF_JOB_ID.")
        require(namespace in ("ahrazzle", "M-Labs"), "BAD_NAMESPACE", f"unsupported namespace {namespace!r}")
        require(canonical_slug in SLUG_TO_SPEC, "UNKNOWN_SLUG", f"unknown slug {slug!r}")
        require("/Projects/expedi" + "tion" not in str(out_resolved), "EXPEDITION_WEIGHTS_FORBIDDEN", "cannot stage weights in expedition")
        require(
            not (staging_repo and target_repo and staging_repo != target_repo),
            "AMBIGUOUS_STAGE1_REPO",
            f"Stage-1 received both distinct staging_repo={staging_repo!r} and target_repo={target_repo!r}",
        )
        upload_repo = staging_repo or target_repo

        spec = SLUG_TO_SPEC[canonical_slug]
        eff_rev = spec.pinned_sha if not revision else revision.strip()
        require(eff_rev == spec.pinned_sha and _RX_COMMIT_SHA40.match(eff_rev) is not None,
                "PINNED_SHA_MISMATCH", f"revision {eff_rev!r} != exact 40-char pinned SHA {spec.pinned_sha!r}")
        validate_no_banned_operators(spec.required_adapters)
        require(not spec.gated and spec.license in ("apache-2.0", "mit", "other"), "LICENSE_OR_GATED_BLOCKED", spec.slug)

        est_cost = _spec_exact_cost_usd(spec)
        hard_t = _spec_timeout_min(spec, stage=1)
        require(est_cost <= PHASE1_BUDGET_CAP_USD, "BUDGET_CAP_EXCEEDED", spec.slug)
        if max_budget_usd is not None:
            require(max_budget_usd > 0 and max_budget_usd <= PHASE1_BUDGET_CAP_USD and est_cost <= max_budget_usd,
                    "BUDGET_CAP_EXCEEDED", f"{spec.slug} cost ${float(est_cost):.2f} exceeds cap ${float(max_budget_usd):.2f}")
        if timeout_min is not None:
            t_req = require_exact_int(timeout_min, "BAD_TIMEOUT", "timeout_min")
            require(0 < t_req <= hard_t, "TIMEOUT_CAP_EXCEEDED", f"timeout {t_req}m exceeds per-family cap {hard_t}m")

        # P1-5: Fail-closed CUDA device/OOM guard BEFORE downloading shards on paid GPU jobs
        cuda_guard_info = _assert_cuda_guard_if_gpu_job(eff_env, device=device, prefer_torch=prefer_torch)

        remote_pull = model_dir is None or (not model_dir.exists())
        weight_map: dict[str, str] = {}
        if remote_pull:
            active_hub_api = _resolve_hub_client(hub_client, eff_env)
            if hf_download_fn is None:
                from huggingface_hub import hf_hub_download as _dl_fn
            else:
                _dl_fn = hf_download_fn
            tok = str(eff_env.get("HF_TOKEN", "")).strip() or None
            cfg_dl = Path(_dl_fn(repo_id=spec.repo_id, revision=eff_rev, filename="config.json", token=tok))
            cfg_res = _resolve_hf_hub_cache_path(cfg_dl, env=eff_env, max_bytes=4 * MIB)
            cfg_raw = _safe_open_read_bytes(cfg_res, max_bytes=4 * MIB)
            shard_plan: list[tuple[str, Path | None, list[str] | None]] = []
            try:
                idx_dl = Path(_dl_fn(repo_id=spec.repo_id, revision=eff_rev, filename="model.safetensors.index.json", token=tok))
                idx_res = _resolve_hf_hub_cache_path(idx_dl, env=eff_env, max_bytes=32 * MIB)
                idx_raw = _safe_open_read_bytes(idx_res, max_bytes=32 * MIB)
                idx_obj = load_json_strict_bytes(idx_raw)
                require(isinstance(idx_obj, dict) and isinstance(idx_obj.get("weight_map"), dict), "ST_BAD_INDEX", "missing weight_map")
                by_sh: dict[str, list[str]] = {}
                for tn, sf in idx_obj["weight_map"].items():
                    require(isinstance(tn, str) and isinstance(sf, str) and "/" not in sf and ".." not in sf, "ST_BAD_INDEX", f"unsafe shard {sf!r}")
                    weight_map[tn] = sf
                    by_sh.setdefault(sf, []).append(tn)
                shard_plan = [(sf, None, sorted(tns)) for sf, tns in sorted(by_sh.items())]
            except Track2BError:
                raise
            except Exception:
                rfs = sorted(fn for fn in active_hub_api.list_repo_files(repo_id=spec.repo_id, revision=eff_rev) if fn.endswith(".safetensors") and "/" not in fn)
                nc = [fn for fn in rfs if not fn.startswith("consolidated")]
                chosen = nc if nc else rfs
                nm = [fn for fn in chosen if fn != "mtp.safetensors"]
                shard_plan = [(fn, None, None) for fn in (nm if nm else chosen)]
            require(len(shard_plan) > 0, "NO_SAFETENSORS", f"no shards for {spec.repo_id}@{eff_rev}")
        else:
            _dl_fn = hf_download_fn
            cfg_raw = _safe_open_read_bytes(model_dir / "config.json", max_bytes=4 * MIB)
            loc_sh, weight_map = resolve_local_shards_with_index(model_dir)
            shard_plan = [(p.name, p, names) for p, names in loc_sh]

        def _fetch_aux_shard(aux_sf: str) -> tuple[Path, Path | None]:
            require("/" not in aux_sf and ".." not in aux_sf, "ST_BAD_INDEX", f"unsafe aux shard {aux_sf!r}")
            if remote_pull:
                tok_a = str(eff_env.get("HF_TOKEN", "")).strip() or None
                raw_a = Path(_dl_fn(repo_id=spec.repo_id, revision=eff_rev, filename=aux_sf, token=tok_a))
                res_a = _resolve_hf_hub_cache_path(raw_a, env=eff_env)
                return res_a, raw_a
            require(model_dir is not None, "ST_MISSING_SHARD", "model_dir required")
            ap = model_dir / aux_sf
            require(ap.is_file() and not ap.is_symlink(), "ST_MISSING_SHARD", f"missing aux shard {aux_sf}")
            return ap, None

        cross_resolver: CrossShardScaleResolver | None = (
            CrossShardScaleResolver(weight_map, shard_fetcher=_fetch_aux_shard, env=eff_env) if weight_map else None
        )

        cfg_obj = load_json_strict_bytes(cfg_raw)
        require(isinstance(cfg_obj, dict) and (bool(cfg_obj.get("model_type")) or bool(cfg_obj.get("architectures"))),
                "BAD_CONFIG", "config.json must declare model_type or architectures")
        arch_meta = extract_config_arch_fields(cfg_obj, spec)

        if mon is not None and hasattr(mon, "start_sampling"):
            mon.start_sampling(interval_s=0.05)
            mon_started = True

        out_resolved.mkdir(parents=True, exist_ok=True)
        payload_crc, payload_written, stripped = 0, 0, 0
        payload_sha = hashlib.sha256()
        tensors_meta: list[dict[str, Any]] = []
        seen_names: set[str] = set()
        quant_backend = "stdlib"

        pfd = os.open(str(payload_tmp), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | getattr(os, "O_CLOEXEC", 0), 0o600)
        try:
            def _append_pay(chunk: bytes) -> None:
                nonlocal payload_crc, payload_written
                mv = memoryview(chunk)
                sent = 0
                while sent < len(mv):
                    n = os.write(pfd, mv[sent:])
                    require(n > 0, "WRITE_SHORT", "short write")
                    sent += n
                payload_crc = zlib.crc32(chunk, payload_crc) & 0xFFFFFFFF
                payload_sha.update(chunk)
                payload_written += len(chunk)
                require(payload_written <= MAX_SLQW_ARCHIVE_BYTES, "ARCHIVE_TOO_LARGE", "archive > 32 GiB")

            for sf_name, sf_local, allowed_names in shard_plan:
                raw_dl_p: Path | None = None
                res_dl_p: Path | None = None
                if sf_local is None:
                    tok = str(eff_env.get("HF_TOKEN", "")).strip() or None
                    raw_dl_p = Path(_dl_fn(repo_id=spec.repo_id, revision=eff_rev, filename=sf_name, token=tok))
                    res_dl_p = _resolve_hf_hub_cache_path(raw_dl_p, env=eff_env)
                    sf_path = res_dl_p
                else:
                    sf_path = sf_local

                try:
                    for t_name, shape, kind, data in _iter_safetensors_streaming(
                        sf_path, spec, allowed_names=allowed_names, prefer_torch=prefer_torch, cross_shard_resolver=cross_resolver
                    ):
                        if kind == "stripped":
                            stripped += 1
                            continue
                        require(t_name not in seen_names, "DUPLICATE_TENSOR", f"duplicate {t_name!r}")
                        seen_names.add(t_name)
                        cname = _select_codec(t_name, shape, spec, is_i64=(kind in ("torch_i64", "py_i64")))
                        if kind in ("torch_f32", "torch_i64"):
                            quant_backend = "torch_cuda" if (device == "cuda" or (device is None and "torch" in sys.modules and sys.modules["torch"].cuda.is_available())) else "torch_cpu"
                            cid, qb = pack_tensor_vectorized_torch(data, cname, device=device)
                        elif kind == "py_i64":
                            cid, qb = CODEC_ID_MAP["INT64_RAW"], data
                        else:
                            if cname == "FP32_RAW":
                                qb = struct.pack(f"<{len(data)}f", *data)
                            elif cname == "MXFP8_G32":
                                qb = _pack_mxfp8_g32(data)
                            elif cname == "D4_4D4STAR_H64":
                                qb = b"".join(_pack_d4_group(data[i : i + 128], codebook=_D4_STAR64, mults=(0.65, 0.90, 1.25), bits6=True) for i in range(0, len(data), 128))
                            elif cname == "D4_SHIFT256_H128":
                                qb = b"".join(_pack_d4_group(data[i : i + 128], codebook=_D4_SHIFT256, mults=(0.55, 0.75, 1.00), bits6=False) for i in range(0, len(data), 128))
                            elif cname == "E8_H64":
                                qb = b"".join(_pack_e8_64(data[i : i + 64]) for i in range(0, len(data), 64))
                            else:
                                cname = "D4_SHIFT256_H64"
                                qb = b"".join(_pack_d4_group(data[i : i + 64], codebook=_D4_SHIFT256, mults=(0.55, 0.75, 1.00), bits6=False) for i in range(0, len(data), 64))
                            cid = CODEC_ID_MAP[cname]
                        off = payload_written
                        _append_pay(qb)
                        pad_n = (-payload_written) % 64
                        if pad_n:
                            _append_pay(b"\x00" * pad_n)
                        tensors_meta.append({"name": t_name, "offset": off, "nbytes": len(qb), "codec_id": cid, "shape": list(shape)})
                        del data, qb
                finally:
                    if raw_dl_p is not None and res_dl_p is not None:
                        ev_ev = _evict_hf_hub_downloaded_file(raw_dl_p, res_dl_p, env=eff_env)
                        if ev_ev:
                            evicted_remote_shards += 1
                            teardown_events.extend(ev_ev)
                gc.collect()
            if cross_resolver is not None:
                cross_resolver.verify_all_consumed()
                cross_shard_scales_resolved = cross_resolver.resolved_cross_shard_count
                evicted_remote_shards += cross_resolver.evicted_aux_shards
                teardown_events.extend(cross_resolver.eviction_events)
            os.fsync(pfd)
        finally:
            os.close(pfd)

        require(len(tensors_meta) > 0, "EMPTY_PACK", "no packable tensors")
        w_res = write_slqw5_from_payload_file(
            archive_path, payload_tmp, payload_written, payload_crc, payload_sha.digest(), tensors_meta, spec, arch=arch_meta
        )
        if payload_tmp.exists():
            payload_tmp.unlink()

        parsed = read_and_verify_slqw(archive_path)
        require(parsed["version"] == SLQW_VERSION_V5 and parsed["v5_ext"]["family_id"] == spec.family_id, "PACK_VERIFY_FAIL", spec.slug)

        elapsed_s = max(time.monotonic() - t_start, 1e-6)
        avg_pwr, temp_c, thr_mask = None, None, "0x0"
        if mon is not None and mon_started:
            s_nvml = mon.stop_sampling()
            mon_started = False
            p_raw = s_nvml.get("nvml_avg_power_w")
            avg_pwr = float(p_raw) if p_raw and float(p_raw) > 0 else None
            temp_c = s_nvml.get("gpu_temp_c")
            thr_mask = str(s_nvml.get("throttle_mask", "0x0"))
        nvml_receipt = compute_nvml_energy_fields(
            avg_power_w=avg_pwr, elapsed_s=elapsed_s, tokens_processed=calib_tokens,
            temp_c=temp_c, throttle_mask=thr_mask, status_tag="UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        )

        out_cfg = dict(cfg_obj)
        out_cfg["sili_vertical_format"] = "slqw_v5"
        out_cfg["sili_vertical_archive"] = archive_path.name
        _safe_atomic_write_bytes(out_resolved / "config.json", canonical_json_bytes(out_cfg) + b"\n")

        notice_path = out_resolved / "NOTICE_UPSTREAM_LICENSE.txt"
        notice_txt = (
            f"Upstream base model: {spec.repo_id} (pinned commit {spec.pinned_sha})\n"
            f"Upstream license: {spec.license}" + (f" ({spec.license_name})" if spec.license_name else "") + "\n"
            f"Upstream license URL: https://huggingface.co/{spec.repo_id}/blob/{spec.pinned_sha}/LICENSE\n"
        )
        _safe_atomic_write_bytes(notice_path, notice_txt.encode("utf-8"))
        # Real post-write existence check (P2-5)
        validate_license_inheritance(spec.license, spec.license_name, spec.gated, spec.license, spec.license_name, notice_path.is_file())

        repo_name = re.sub(r"[^A-Za-z0-9._-]+", "-", spec.slug.replace("_", "-")).strip("-")
        has_stage2 = spec.hf_job_stage2_flavor is not None and spec.hf_job_stage2_hours_num > 0
        readme_md = render_hf_model_card(
            spec, namespace=namespace, repo_name=repo_name,
            archive_filename=archive_path.name, archive_sha256=w_res["archive_sha256"],
            archive_bytes=w_res["file_bytes"], nvml_receipt=nvml_receipt,
            stage2_verified=False, stage2_sqnr_summary=None,
        )
        _safe_atomic_write_bytes(out_resolved / "README.md", readme_md.encode("utf-8"))

        receipt_obj: dict[str, Any] = {
            "schema": "sili_vertical.v5_pack_receipt.v2",
            "slug": spec.slug, "base_model": spec.repo_id, "base_model_sha": spec.pinned_sha,
            "license": spec.license, "license_name": spec.license_name,
            "archive_file": archive_path.name, "archive_bytes": w_res["file_bytes"],
            "archive_sha256": w_res["archive_sha256"], "payload_sha256": w_res["payload_sha256"],
            "tensor_count": len(tensors_meta), "stripped_tensors": stripped,
            "evicted_remote_shards": evicted_remote_shards, "cross_shard_scales_resolved": cross_shard_scales_resolved, "cuda_guard": cuda_guard_info,
            "quant_backend": quant_backend, "v5_ext": parsed["v5_ext"], "architecture": arch_meta,
            "budget_usd_exact": str(est_cost),
            "delivery_mode": "stage1_plus_stage2_promote" if has_stage2 else "stage1_direct_private_target",
            "stage2_standalone_verify_status": "PENDING_STAGE2" if has_stage2 else "NOT_RUN",
            "nvml_telemetry": nvml_receipt,
            "apros_external_writing_gate": {"template_compliant": True, "requires_apros_review_before_public_upload": True},
        }
        _safe_atomic_write_bytes(
            out_resolved / "verification_receipt.json",
            json.dumps(receipt_obj, sort_keys=True, indent=2).encode("utf-8") + b"\n",
        )
        hygiene = scan_dir_no_internal_ids_or_leaks(out_resolved)
        sums = []
        for fn in sorted(p.name for p in out_resolved.iterdir() if p.is_file() and p.name != "SHA256SUMS" and not p.name.startswith(".")):
            h, _ = _sha256_file_streaming(out_resolved / fn)
            sums.append(f"{h}  {fn}\n")
        _safe_atomic_write_bytes(out_resolved / "SHA256SUMS", "".join(sums).encode("utf-8"))

        if upload_repo:
            active_hub_api = _resolve_hub_client(hub_client, eff_env)
            active_hub_api.create_repo(repo_id=upload_repo, repo_type="model", private=True, exist_ok=True)
            created_staging = True
            upload_started = True
            c_res = active_hub_api.upload_folder(
                repo_id=upload_repo, repo_type="model", folder_path=str(out_resolved),
                commit_message=f"Stage-1 verified .slqw v5 pack for {spec.slug} ({spec.pinned_sha[:12]})",
            )
            c_oid = getattr(c_res, "oid", None)
            if c_oid is None and isinstance(c_res, Mapping):
                c_oid = c_res.get("oid") or c_res.get("commit_sha")
            hub_upload_info = {"uploaded": True, "repo_id": upload_repo, "private": True, "commit_sha": str(c_oid) if c_oid else None}

        pack_failed = False
        receipt_obj["hygiene"] = hygiene
        receipt_obj["sha256sums_entries"] = len(sums)
        receipt_obj["hub_staging"] = hub_upload_info
        receipt_obj["teardown_events"] = teardown_events
        return receipt_obj
    finally:
        if mon is not None:
            if mon_started and hasattr(mon, "stop_sampling"):
                try:
                    mon.stop_sampling()
                    teardown_events.append("nvml_stop_sampling")
                except Exception:
                    pass
            if hasattr(mon, "close"):
                try:
                    mon.close()
                    teardown_events.append("nvml_close")
                except Exception:
                    pass
        if payload_tmp.is_file():
            try:
                payload_tmp.unlink()
                teardown_events.append(f"removed_payload_tmp:{payload_tmp.name}")
            except OSError:
                pass
        if out_resolved.is_dir():
            for tf in list(out_resolved.glob(".*.tmp*")):
                try:
                    tf.unlink()
                    teardown_events.append(f"removed_tmp:{tf.name}")
                except OSError:
                    pass
            if pack_failed and archive_path.is_file():
                try:
                    archive_path.unlink()
                    teardown_events.append(f"removed_partial_archive:{archive_path.name}")
                except OSError:
                    pass
        if (
            pack_failed
            and created_staging
            and (not upload_started)
            and (not hub_upload_info["uploaded"])
            and cleanup_staging_repo_on_error
            and upload_repo
            and active_hub_api is not None
        ):
            try:
                active_hub_api.delete_repo(repo_id=upload_repo, repo_type="model", missing_ok=True)
                teardown_events.append(f"deleted_staging_repo:{upload_repo}")
            except Exception:
                pass
        elif pack_failed and created_staging and upload_started and upload_repo:
            teardown_events.append(f"preserved_staging_repo_after_upload_start:{upload_repo}")
        gc.collect()
        teardown_events.append("teardown_complete")
        if teardown_hook is not None:
            teardown_hook({"slug": canonical_slug or slug, "failed": pack_failed, "events": list(teardown_events)})


# --- Stage 2: cpu-basic Streaming Verify, Manifest Audit, Zero-Shot Dequant SQNR & Safe Promotion (P0-2, P1-1, P2-5) ---

_QUANT_CODEC_IDS: set[int] = {
    CODEC_ID_MAP["D4_4D4STAR_H64"],
    CODEC_ID_MAP["D4_SHIFT256_H64"],
    CODEC_ID_MAP["D4_SHIFT256_H128"],
    CODEC_ID_MAP["E8_H64"],
    CODEC_ID_MAP["MXFP8_G32"],
}
_ALL_VALID_CODEC_IDS: set[int] = set(CODEC_ID_MAP.values())
_CID_TO_NAME: dict[int, str] = {v: k for k, v in CODEC_ID_MAP.items()}


def _expected_codec_nbytes(cid: int, shape: Sequence[int], tensor_name: str) -> int:
    n_el = 1
    for d in shape:
        n_el *= int(d)
    if cid == CODEC_ID_MAP["FP32_RAW"]:
        return n_el * 4
    if cid == CODEC_ID_MAP["INT64_RAW"]:
        return n_el * 8
    if cid == CODEC_ID_MAP["MXFP8_G32"]:
        require((n_el % 32) == 0, "STAGE2_MANIFEST_NBYTES_MISMATCH", f"{tensor_name}: MXFP8_G32 numel {n_el} not divisible by 32")
        return (n_el // 32) * 33
    if cid in (CODEC_ID_MAP["D4_SHIFT256_H64"], CODEC_ID_MAP["D4_4D4_H64"]):
        require((n_el % 64) == 0, "STAGE2_MANIFEST_NBYTES_MISMATCH", f"{tensor_name}: D4_H64 numel {n_el} not divisible by 64")
        return (n_el // 64) * 17
    if cid == CODEC_ID_MAP["D4_SHIFT256_H128"]:
        require((n_el % 128) == 0, "STAGE2_MANIFEST_NBYTES_MISMATCH", f"{tensor_name}: D4_H128 numel {n_el} not divisible by 128")
        return (n_el // 128) * 33
    if cid == CODEC_ID_MAP["D4_4D4STAR_H64"]:
        require((n_el % 128) == 0, "STAGE2_MANIFEST_NBYTES_MISMATCH", f"{tensor_name}: D4_4D4STAR numel {n_el} not divisible by 128")
        return (n_el // 128) * 25
    if cid in (CODEC_ID_MAP["E8_H64"], CODEC_ID_MAP["E8_PLE_OFFLINE"]):
        require((n_el % 64) == 0, "STAGE2_MANIFEST_NBYTES_MISMATCH", f"{tensor_name}: E8 numel {n_el} not divisible by 64")
        return (n_el // 64) * 33
    raise Track2BError("STAGE2_MANIFEST_MISMATCH", f"{tensor_name}: unsupported codec_id={cid}")


def _verify_slqw_manifest_integrity(
    manifest: Mapping[str, Any],
    parsed: Mapping[str, Any],
    spec: ModelFamilySpec,
) -> dict[str, Any]:
    require(
        parsed.get("version") == SLQW_VERSION_V5
        and isinstance(parsed.get("v5_ext"), Mapping)
        and int(parsed["v5_ext"].get("family_id", -1)) == spec.family_id,
        "STAGE2_ARCHIVE_MISMATCH",
        "staged .slqw v5 archive family mismatch",
    )
    tensors_list = manifest.get("tensors")
    require(isinstance(tensors_list, list) and len(tensors_list) > 0, "STAGE2_EMPTY", "archive manifest has 0 tensors")
    if "base_model" in manifest:
        require(manifest["base_model"] == spec.repo_id, "STAGE2_MANIFEST_MISMATCH", f"base_model mismatch {manifest['base_model']!r}")
    if "base_model_sha" in manifest:
        require(manifest["base_model_sha"] == spec.pinned_sha, "STAGE2_MANIFEST_MISMATCH", "base_model_sha mismatch")
    if "license" in manifest:
        require(manifest["license"] == spec.license, "STAGE2_MANIFEST_MISMATCH", "license mismatch")
    if "license_name" in manifest:
        require(manifest["license_name"] == spec.license_name, "STAGE2_MANIFEST_MISMATCH", "license_name mismatch")

    payload_bytes = require_exact_int(parsed["payload_bytes"], "STAGE2_MANIFEST_MISMATCH", "payload_bytes")
    seen_names: set[str] = set()
    codec_hist: dict[str, int] = {}
    spans: list[tuple[int, int, str]] = []
    for ent in tensors_list:
        require(isinstance(ent, Mapping), "STAGE2_MANIFEST_MISMATCH", "entry must be mapping")
        nm = str(ent.get("name", ""))
        require(bool(nm) and nm not in seen_names, "STAGE2_MANIFEST_MISMATCH", f"invalid/duplicate tensor {nm!r}")
        seen_names.add(nm)
        cid = require_exact_int(ent.get("codec_id"), "STAGE2_MANIFEST_MISMATCH", f"{nm}.codec_id")
        require(cid in _ALL_VALID_CODEC_IDS, "STAGE2_MANIFEST_MISMATCH", f"{nm}: unknown codec_id={cid}")
        off = require_exact_int(ent.get("offset"), "STAGE2_MANIFEST_MISMATCH", f"{nm}.offset")
        nb = require_exact_int(ent.get("nbytes"), "STAGE2_MANIFEST_MISMATCH", f"{nm}.nbytes")
        require(off >= 0 and (off % 64) == 0 and nb > 0 and off + nb <= payload_bytes,
                "STAGE2_MANIFEST_MISMATCH", f"{nm}: invalid bounds off={off} nb={nb}")
        sh = ent.get("shape")
        require(isinstance(sh, list) and len(sh) >= 1, "STAGE2_MANIFEST_MISMATCH", f"{nm}: missing shape")
        for d in sh:
            require(type(d) is int and d > 0, "STAGE2_MANIFEST_MISMATCH", f"{nm}: bad dim {d!r}")
        exp_nb = _expected_codec_nbytes(cid, sh, nm)
        require(
            nb == exp_nb,
            "STAGE2_MANIFEST_NBYTES_MISMATCH",
            f"{nm}: nbytes={nb} != expected {exp_nb} for codec {_CID_TO_NAME[cid]} shape={sh}",
        )
        spans.append((off, off + nb, nm))
        cname = _CID_TO_NAME[cid]
        codec_hist[cname] = codec_hist.get(cname, 0) + 1

    spans.sort(key=lambda t: (t[0], t[1]))
    prev_end = 0
    prev_nm = ""
    for s0, s1, nm in spans:
        require(s0 >= prev_end, "STAGE2_MANIFEST_OVERLAP", f"tensor {nm!r} [{s0}, {s1}) overlaps {prev_nm!r} ending at {prev_end}")
        prev_end = s1
        prev_nm = nm

    return {
        "status": "PASS",
        "version": SLQW_VERSION_V5,
        "family_id": spec.family_id,
        "tensor_count": len(tensors_list),
        "codec_histogram": codec_hist,
    }


def _select_sqnr_candidates(
    tensors_list: Sequence[Mapping[str, Any]],
    *,
    max_tensors: int = 4,
    max_elems: int = 4_000_000,
    prefer_names: set[str] | None = None,
) -> list[dict[str, Any]]:
    """Deterministically pick >= 1 representative per active non-INT64 codec (NEVER dropping `>4M` tensors — R6 P1-1)."""
    def _numel(ent: Mapping[str, Any]) -> int:
        n = 1
        for d in ent["shape"]:
            n *= int(d)
        return n

    pool = [dict(e) for e in tensors_list if int(e["codec_id"]) != CODEC_ID_MAP["INT64_RAW"]]
    if not pool:
        return []

    def _rank_key(ent: Mapping[str, Any]) -> tuple[int, int, int, int, str]:
        nm = str(ent["name"])
        in_pref = 0 if (prefer_names is None or nm in prefer_names) else 1
        over_cap = 1 if _numel(ent) > max_elems else 0
        is_exp = 1 if ".expert_" in nm else 0
        return (in_pref, over_cap, is_exp, _numel(ent), nm)

    by_codec: dict[int, list[dict[str, Any]]] = {}
    for ent in pool:
        by_codec.setdefault(int(ent["codec_id"]), []).append(ent)

    chosen: list[dict[str, Any]] = []
    chosen_names: set[str] = set()
    for cid in sorted(by_codec.keys()):
        best = sorted(by_codec[cid], key=_rank_key)[0]
        chosen.append(best)
        chosen_names.add(str(best["name"]))

    eff_max = max(max_tensors, len(chosen))
    if len(chosen) < eff_max:
        extras = [e for e in pool if str(e["name"]) not in chosen_names]
        if prefer_names is not None:
            extras = [e for e in extras if str(e["name"]) in prefer_names]
        extras.sort(key=lambda e: (int(e["codec_id"]) == CODEC_ID_MAP["FP32_RAW"], *_rank_key(e)))
        for ent in extras:
            chosen.append(ent)
            chosen_names.add(str(ent["name"]))
            if len(chosen) >= eff_max:
                break
    return chosen


def _upstream_base_name(packed_name: str) -> str:
    m = re.match(r"^(.*)\.expert_\d+$", packed_name)
    return m.group(1) if m is not None else packed_name


def _run_zeroshot_dequant_sqnr_verify(
    *,
    archive_path: Path,
    manifest: Mapping[str, Any],
    p_off: int,
    model_dir: Path | None,
    spec: ModelFamilySpec,
    eff_rev: str,
    eff_env: Mapping[str, str],
    prefer_torch: bool = True,
    device: str | None = None,
    verify_upstream_sqnr: bool = True,
    max_sqnr_tensors: int = 4,
    max_sqnr_elems: int = 4_000_000,
    hub_client: Any | None = None,
    hf_download_fn: Callable[..., str] | None = None,
    codec_histogram: Mapping[str, int] | None = None,
) -> dict[str, Any]:
    """Honest cpu-basic Stage-2 zero-shot `.slqw v5` dequantization SQNR verification covering EVERY active codec (R6 P1-1)."""
    tensors_list = manifest.get("tensors", [])
    require(isinstance(tensors_list, list) and len(tensors_list) > 0, "STAGE2_EMPTY", "archive has 0 tensors")
    entry_by_name: dict[str, Mapping[str, Any]] = {str(e["name"]): e for e in tensors_list}
    archive_codec_hist: dict[str, int] = dict(codec_histogram) if codec_histogram is not None else {}
    if not archive_codec_hist:
        for ent in tensors_list:
            cname_h = _CID_TO_NAME[int(ent["codec_id"])]
            archive_codec_hist[cname_h] = archive_codec_hist.get(cname_h, 0) + 1
    use_torch = _can_use_torch_safetensors(prefer_torch)

    def _entry_numel(ent: Mapping[str, Any]) -> int:
        n = 1
        for d in ent["shape"]:
            n *= int(d)
        return n

    def _build_row_slices(sel_list: Sequence[Mapping[str, Any]]) -> dict[str, list[tuple[int, int]]]:
        r_map: dict[str, list[tuple[int, int]]] = {}
        for ent in sel_list:
            plan = _compute_sqnr_slice_plan(ent["shape"], int(ent["codec_id"]), max_elems=max_sqnr_elems)
            if plan is not None:
                r_map[str(ent["name"])] = plan
        return r_map

    if not verify_upstream_sqnr:
        selected = _select_sqnr_candidates(tensors_list, max_tensors=max_sqnr_tensors, max_elems=max_sqnr_elems)
        row_slices_local = _build_row_slices(selected)
        checked_local: list[dict[str, Any]] = []
        fd, _ = _safe_open_regular_fd(archive_path, max_bytes=MAX_SLQW_ARCHIVE_BYTES)
        try:
            for ent in selected:
                nm = str(ent["name"])
                rr = row_slices_local.get(nm)
                if use_torch:
                    import torch
                    dev_s = device if device is not None else "cpu"
                    sh_dq, t_dq = _dequant_slqw_entry_torch_fd(fd, p_off, ent, device=dev_s, out_dtype=torch.float32, row_ranges=rr)
                    require(bool(torch.isfinite(t_dq).all().item()), "WEIGHT_NONFINITE", f"{nm} non-finite")
                    rms = float(torch.sqrt((t_dq.to(torch.float64) ** 2).mean()).item())
                    del t_dq
                else:
                    sh_dq, v_dq = _dequant_slqw_entry_fd(fd, p_off, ent, row_ranges=rr)
                    for x in v_dq:
                        require(math.isfinite(x), "WEIGHT_NONFINITE", f"{nm} non-finite")
                    rms = math.sqrt(sum(x * x for x in v_dq) / float(max(1, len(v_dq))))
                require(math.isfinite(rms), "STAGE2_NONFINITE_METRIC", f"non-finite rms for {nm}")
                checked_local.append({"name": nm, "shape": list(sh_dq), "codec_id": int(ent["codec_id"]), "dequant_rms": round(rms, 6)})
        finally:
            os.close(fd)
        return {
            "status": "LOCAL_DEQUANT_FINITE_ONLY",
            "sqnr_vs_upstream_status": "SKIPPED_BY_FLAG",
            "backend": "torch_cpu" if use_torch else "stdlib_cpu",
            "codec_histogram": archive_codec_hist,
            "tensors_verified_count": len(checked_local),
            "per_tensor": checked_local,
        }

    ref_torch: dict[str, Any] = {}
    ref_py: dict[str, tuple[tuple[int, ...], list[float]]] = {}
    ref_source = ""
    evicted_ref_shards = 0
    ref_cross_scales = 0
    remote_shards_checked: list[str] = []
    row_slices_by_name: dict[str, list[tuple[int, int]]] = {}

    if model_dir is not None and model_dir.is_dir():
        try:
            local_shards, weight_map = resolve_local_shards_with_index(model_dir)
        except Track2BError as exc:
            raise Track2BError("STAGE2_UPSTREAM_REF_UNAVAILABLE", f"upstream shards unavailable: {exc}") from exc

        def _fetch_local_aux(aux_sf: str) -> tuple[Path, Path | None]:
            require("/" not in aux_sf and ".." not in aux_sf, "ST_BAD_INDEX", f"unsafe aux shard {aux_sf!r}")
            ap = model_dir / aux_sf
            require(ap.is_file() and not ap.is_symlink(), "ST_MISSING_SHARD", f"missing aux shard {aux_sf}")
            return ap, None

        ref_resolver = CrossShardScaleResolver(weight_map, shard_fetcher=_fetch_local_aux, env=eff_env) if weight_map else None
        selected = _select_sqnr_candidates(tensors_list, max_tensors=max_sqnr_tensors, max_elems=max_sqnr_elems)
        row_slices_by_name = _build_row_slices(selected)
        selected_names = {str(e["name"]) for e in selected}
        needed_up = {_upstream_base_name(nm) for nm in selected_names}
        all_req_up = needed_up | {f"{ub}_blocks" for ub in needed_up}
        for sp, allowed in local_shards:
            req_sh = [nm for nm in all_req_up if allowed is None or nm in allowed]
            if not req_sh:
                continue
            for tn, sh, kind, data in _iter_safetensors_streaming(
                sp, spec, allowed_names=req_sh, prefer_torch=use_torch, cross_shard_resolver=ref_resolver,
                only_emit_names=selected_names, row_slices_by_name=row_slices_by_name,
            ):
                if tn in selected_names:
                    if use_torch and kind == "torch_f32":
                        ref_torch[tn] = data
                    elif kind == "py_f32":
                        ref_py[tn] = (sh, data)
        if ref_resolver is not None:
            ref_cross_scales = ref_resolver.resolved_cross_shard_count
        ref_source = f"local_upstream_ref:{model_dir.name}"
    else:
        _dl = hf_download_fn
        if _dl is None:
            from huggingface_hub import hf_hub_download as _dl
        tok = str(eff_env.get("HF_TOKEN", "")).strip() or None
        weight_map_rem: dict[str, str] = {}
        chosen_shards: list[str] = []
        selected = _select_sqnr_candidates(tensors_list, max_tensors=max_sqnr_tensors, max_elems=max_sqnr_elems)
        try:
            idx_dl = Path(_dl(repo_id=spec.repo_id, revision=eff_rev, filename="model.safetensors.index.json", token=tok))
            idx_res = _resolve_hf_hub_cache_path(idx_dl, env=eff_env, max_bytes=32 * MIB)
            idx_obj = load_json_strict_bytes(_safe_open_read_bytes(idx_res, max_bytes=32 * MIB))
            require(isinstance(idx_obj, dict) and isinstance(idx_obj.get("weight_map"), dict), "ST_BAD_INDEX", "missing weight_map")
            weight_map_rem = {str(k): str(v) for k, v in idx_obj["weight_map"].items()}
            by_shard_cands: dict[str, set[str]] = {}
            by_shard_codecs: dict[str, set[int]] = {}
            by_shard_compact_codecs: dict[str, set[int]] = {}
            all_active_cids: set[int] = set()
            for ent in tensors_list:
                cid_e = int(ent["codec_id"])
                if cid_e == CODEC_ID_MAP["INT64_RAW"]:
                    continue
                all_active_cids.add(cid_e)
                nm = str(ent["name"])
                ub = _upstream_base_name(nm)
                sf_hit = weight_map_rem.get(ub) or weight_map_rem.get(f"{ub}_blocks")
                if sf_hit is not None:
                    require("/" not in sf_hit and ".." not in sf_hit, "ST_BAD_INDEX", f"unsafe ref shard {sf_hit!r}")
                    by_shard_cands.setdefault(sf_hit, set()).add(nm)
                    by_shard_codecs.setdefault(sf_hit, set()).add(cid_e)
                    if _entry_numel(ent) <= max_sqnr_elems:
                        by_shard_compact_codecs.setdefault(sf_hit, set()).add(cid_e)
            if by_shard_cands:
                uncovered = set(all_active_cids)
                chosen_set: set[str] = set()
                while uncovered:
                    avail_sfs = [sf for sf in by_shard_codecs if sf not in chosen_set and (by_shard_codecs[sf] & uncovered)]
                    if not avail_sfs:
                        break
                    best_sf = sorted(
                        avail_sfs,
                        key=lambda sf: (
                            -len(by_shard_codecs[sf] & uncovered),
                            -len(by_shard_compact_codecs.get(sf, set()) & uncovered),
                            -len(by_shard_cands[sf]),
                            sf,
                        ),
                    )[0]
                    chosen_shards.append(best_sf)
                    chosen_set.add(best_sf)
                    uncovered -= by_shard_codecs[best_sf]
                cover_names: set[str] = set()
                for sf in chosen_shards:
                    cover_names.update(by_shard_cands.get(sf, set()))
                selected = _select_sqnr_candidates(
                    tensors_list, max_tensors=max_sqnr_tensors, max_elems=max_sqnr_elems, prefer_names=cover_names
                )
        except Track2BError:
            raise
        except Exception:
            api = _resolve_hub_client(hub_client, eff_env)
            rfs = sorted(fn for fn in api.list_repo_files(repo_id=spec.repo_id, revision=eff_rev)
                         if fn.endswith(".safetensors") and "/" not in fn and not fn.startswith("consolidated") and fn != "mtp.safetensors")
            chosen_shards = rfs

        require(len(chosen_shards) > 0, "STAGE2_UPSTREAM_REF_UNAVAILABLE", f"no upstream ref shard for {spec.repo_id}@{eff_rev}")
        row_slices_by_name = _build_row_slices(selected)
        selected_names = {str(e["name"]) for e in selected}

        def _fetch_remote_aux(aux_sf: str) -> tuple[Path, Path | None]:
            require("/" not in aux_sf and ".." not in aux_sf, "ST_BAD_INDEX", f"unsafe aux shard {aux_sf!r}")
            raw_a = Path(_dl(repo_id=spec.repo_id, revision=eff_rev, filename=aux_sf, token=tok))
            res_a = _resolve_hf_hub_cache_path(raw_a, env=eff_env)
            return res_a, raw_a

        ref_resolver = CrossShardScaleResolver(weight_map_rem, shard_fetcher=_fetch_remote_aux, env=eff_env) if weight_map_rem else None
        if weight_map_rem:
            shard_to_sel: dict[str, set[str]] = {}
            for nm in sorted(selected_names):
                ub = _upstream_base_name(nm)
                sf_hit = weight_map_rem.get(ub) or weight_map_rem.get(f"{ub}_blocks")
                if sf_hit is not None:
                    require("/" not in sf_hit and ".." not in sf_hit, "ST_BAD_INDEX", f"unsafe ref shard {sf_hit!r}")
                    shard_to_sel.setdefault(sf_hit, set()).add(nm)
            fetch_plan: list[tuple[str, set[str]]] = [(sf, shard_to_sel[sf]) for sf in sorted(shard_to_sel.keys())]
        else:
            fetch_plan = [(sf, set(selected_names)) for sf in chosen_shards]

        for sf_name, sf_sel_names in fetch_plan:
            remaining_needed = {nm for nm in sf_sel_names if nm not in (ref_torch if use_torch else ref_py)}
            if not remaining_needed:
                continue
            req_up = sorted({_upstream_base_name(nm) for nm in remaining_needed} | {f"{_upstream_base_name(nm)}_blocks" for nm in remaining_needed})
            raw_sf = Path(_dl(repo_id=spec.repo_id, revision=eff_rev, filename=sf_name, token=tok))
            res_sf = _resolve_hf_hub_cache_path(raw_sf, env=eff_env)
            remote_shards_checked.append(sf_name)
            try:
                for tn, sh, kind, data in _iter_safetensors_streaming(
                    res_sf, spec, allowed_names=req_up, prefer_torch=use_torch, cross_shard_resolver=ref_resolver,
                    only_emit_names=remaining_needed, row_slices_by_name=row_slices_by_name,
                ):
                    if tn in remaining_needed:
                        if use_torch and kind == "torch_f32":
                            ref_torch[tn] = data
                        elif kind == "py_f32":
                            ref_py[tn] = (sh, data)
            finally:
                ev = _evict_hf_hub_downloaded_file(raw_sf, res_sf, env=eff_env)
                if ev:
                    evicted_ref_shards += 1
        if ref_resolver is not None:
            ref_cross_scales = ref_resolver.resolved_cross_shard_count
            evicted_ref_shards += ref_resolver.evicted_aux_shards
        ref_source = f"hub_upstream_ref:{spec.repo_id}@{eff_rev[:12]}:{','.join(remote_shards_checked)}"

    selected_names_list = [str(e["name"]) for e in selected]
    missing_ref = sorted(nm for nm in selected_names_list if nm not in (ref_torch if use_torch else ref_py))
    require(len(missing_ref) == 0, "STAGE2_UPSTREAM_REF_UNAVAILABLE", f"upstream ref missing SQNR tensors: {missing_ref}")

    per_tensor: list[dict[str, Any]] = []
    fd, _ = _safe_open_regular_fd(archive_path, max_bytes=MAX_SLQW_ARCHIVE_BYTES)
    try:
        if use_torch:
            import torch
            if device is not None and str(device).lower().startswith("cuda"):
                require(bool(torch.cuda.is_available()), "CUDA_UNAVAILABLE_ON_GPU_JOB", f"Stage-2 requested {device!r} without CUDA")
            dev_s = device if device is not None else "cpu"
            backend = "torch_cuda" if str(dev_s).lower().startswith("cuda") else "torch_cpu"
            for nm in selected_names_list:
                ent = entry_by_name[nm]
                rr = row_slices_by_name.get(nm)
                sh_dq, t_dq = _dequant_slqw_entry_torch_fd(fd, p_off, ent, device=dev_s, out_dtype=torch.float32, row_ranges=rr)
                t_ref = ref_torch[nm].to(device=t_dq.device, dtype=torch.float32)
                require(tuple(t_ref.shape) == tuple(sh_dq), "STAGE2_SHAPE_MISMATCH", f"{nm}: shape mismatch")
                require(bool(torch.isfinite(t_dq).all().item()) and bool(torch.isfinite(t_ref).all().item()), "WEIGHT_NONFINITE", nm)
                ref64 = t_ref.to(torch.float64)
                diff64 = ref64 - t_dq.to(torch.float64)
                sig_pow = float((ref64 * ref64).sum().item())
                err_pow = float((diff64 * diff64).sum().item())
                max_ae = float(diff64.abs().max().item())
                rmse = math.sqrt(err_pow / float(max(1, int(ref64.numel()))))
                sqnr_db = 99.0 if err_pow <= 0.0 else (10.0 * math.log10(max(sig_pow, 1e-30) / err_pow))
                require(math.isfinite(sqnr_db) and math.isfinite(max_ae) and math.isfinite(rmse), "STAGE2_NONFINITE_METRIC", nm)
                ent_rec: dict[str, Any] = {
                    "name": nm, "shape": list(sh_dq), "codec": _CID_TO_NAME[int(ent["codec_id"])],
                    "sqnr_db": round(sqnr_db, 4), "max_abs_err": round(max_ae, 6), "rmse": round(rmse, 6),
                    "sampling_mode": "strided_first_mid_last" if rr is not None else "full",
                }
                if rr is not None:
                    ent_rec["full_shape"] = [int(d) for d in ent["shape"]]
                    ent_rec["sampled_row_ranges"] = [[int(a), int(b)] for a, b in rr]
                    ent_rec["sampled_elems"] = int(ref64.numel())
                per_tensor.append(ent_rec)
                del t_dq, t_ref, ref64, diff64
        else:
            backend = "stdlib_cpu"
            for nm in selected_names_list:
                ent = entry_by_name[nm]
                rr = row_slices_by_name.get(nm)
                sh_dq, v_dq = _dequant_slqw_entry_fd(fd, p_off, ent, row_ranges=rr)
                sh_ref, v_ref = ref_py[nm]
                require(tuple(sh_ref) == tuple(sh_dq) and len(v_ref) == len(v_dq), "STAGE2_SHAPE_MISMATCH", nm)
                sig_pow = 0.0
                err_pow = 0.0
                max_ae = 0.0
                for a, b in zip(v_ref, v_dq):
                    require(math.isfinite(a) and math.isfinite(b), "WEIGHT_NONFINITE", nm)
                    d = a - b
                    sig_pow += a * a
                    err_pow += d * d
                    ad = abs(d)
                    if ad > max_ae:
                        max_ae = ad
                rmse = math.sqrt(err_pow / float(max(1, len(v_ref))))
                sqnr_db = 99.0 if err_pow <= 0.0 else (10.0 * math.log10(max(sig_pow, 1e-30) / err_pow))
                require(math.isfinite(sqnr_db) and math.isfinite(max_ae) and math.isfinite(rmse), "STAGE2_NONFINITE_METRIC", nm)
                ent_rec = {
                    "name": nm, "shape": list(sh_dq), "codec": _CID_TO_NAME[int(ent["codec_id"])],
                    "sqnr_db": round(sqnr_db, 4), "max_abs_err": round(max_ae, 6), "rmse": round(rmse, 6),
                    "sampling_mode": "strided_first_mid_last" if rr is not None else "full",
                }
                if rr is not None:
                    ent_rec["full_shape"] = [int(d) for d in ent["shape"]]
                    ent_rec["sampled_row_ranges"] = [[int(a), int(b)] for a, b in rr]
                    ent_rec["sampled_elems"] = len(v_ref)
                per_tensor.append(ent_rec)
    finally:
        os.close(fd)

    return {
        "status": "VERIFIED",
        "backend": backend,
        "upstream_ref_source": ref_source,
        "codec_histogram": archive_codec_hist,
        "tensors_verified_count": len(per_tensor),
        "min_sqnr_db": round(min(t["sqnr_db"] for t in per_tensor), 4),
        "mean_sqnr_db": round(sum(t["sqnr_db"] for t in per_tensor) / float(len(per_tensor)), 4),
        "max_abs_err": round(max(t["max_abs_err"] for t in per_tensor), 6),
        "per_tensor": per_tensor,
        "remote_ref_shards_checked": remote_shards_checked,
        "evicted_remote_ref_shards": evicted_ref_shards,
        "cross_shard_scales_resolved": ref_cross_scales,
    }


def run_live_stage2_verify(
    *, slug: str, model_dir: Path | None, out_dir: Path, namespace: str = "ahrazzle",
    confirm_paid_run: bool = False, max_budget_usd: Fraction | None = None, timeout_min: int | None = None,
    staging_repo: str | None = None, staging_revision: str | None = None, target_repo: str | None = None,
    cleanup_staging_repo: bool = False, hub_client: Any | None = None,
    hf_download_fn: Callable[..., str] | None = None,
    verify_upstream_sqnr: bool = True, max_sqnr_tensors: int = 4,
    min_sqnr_floor_db: float | None = None, mean_sqnr_floor_db: float | None = None,
    prefer_torch: bool = True, device: str | None = None,
    env: Mapping[str, str] | None = None, nvml_monitor: Any | None = None,
    teardown_hook: Callable[[dict[str, Any]], None] | None = None,
) -> dict[str, Any]:
    """Fail-closed `cpu-basic` Stage-2 Hub pull, streaming verify, manifest audit, calibrated SQNR floor & safe promotion (P0-2, P1-1, P2-2, P2-3, P2-5)."""
    eff_env = os.environ if env is None else env
    teardown_events: list[str] = []
    mon = nvml_monitor
    mon_started = False
    t_start = time.monotonic()
    stage_failed = True
    out_resolved = out_dir.resolve()
    canonical_slug = resolve_slug_or_family(slug) if slug else ""
    archive_path = out_resolved / f"{canonical_slug}.slqw"
    active_hub_api: Any | None = None
    upload_dest: str | None = None
    hub_up: dict[str, Any] = {"uploaded": False, "repo_id": None, "commit_sha": None}
    try:
        job_id = str(eff_env.get("HF_JOB_ID", "")).strip()
        require(confirm_paid_run and bool(job_id), "LIVE_SPEND_GUARD_BLOCKED",
                "Refusing --live-stage2-verify without both --confirm-paid-run and active HF_JOB_ID.")
        require(namespace in ("ahrazzle", "M-Labs"), "BAD_NAMESPACE", f"unsupported namespace {namespace!r}")
        require(canonical_slug in SLUG_TO_SPEC, "UNKNOWN_SLUG", f"unknown slug {slug!r}")
        require("/Projects/expedi" + "tion" not in str(out_resolved), "EXPEDITION_WEIGHTS_FORBIDDEN", "cannot write in expedition")
        spec = SLUG_TO_SPEC[canonical_slug]
        validate_no_banned_operators(spec.required_adapters)
        # P2-3: Fail closed if slug has no configured Stage-2 verification job
        require(
            spec.hf_job_stage2_flavor is not None and spec.hf_job_stage2_hours_num > 0,
            "STAGE2_NOT_CONFIGURED_FOR_SPEC",
            f"spec {spec.slug!r} has no configured Stage-2 verification job (hf_job_stage2_flavor={spec.hf_job_stage2_flavor!r})",
        )
        # R5 P1-1 + R6 P2-1: Never allow promotion/upload with --skip-upstream-sqnr; write local FAIL receipt cleanly before raising!
        if (target_repo or staging_repo) and not verify_upstream_sqnr:
            out_resolved.mkdir(parents=True, exist_ok=True)
            skip_reason = "refusing Stage-2 Hub promotion/upload with --skip-upstream-sqnr"
            skip_gate = evaluate_stage2_sqnr_gate(None, require_upstream_sqnr=True)
            fail_skip_obj: dict[str, Any] = {
                "schema": "track2b.stage2_verify_receipt.v4",
                "status": "FAIL",
                "error_code": "STAGE2_SQNR_REQUIRED_FOR_PROMOTION",
                "failure_reason": skip_reason,
                "stage2_mode": "cpu_verify_sqnr_promote",
                "stage2_hardware_flavor": str(spec.hf_job_stage2_flavor),
                "real_causal_lm_nll_ppl_status": "NOT_RUN_IN_STAGE2",
                "lora_k1_recovery_status": "NOT_RUN_IN_STAGE2",
                "slug": spec.slug,
                "namespace": namespace,
                "pulled_from_staging_repo": None,
                "staging_revision": staging_revision.strip() if isinstance(staging_revision, str) and staging_revision.strip() else None,
                "verified_sha256sums_entries": 0,
                "archive_sha256": None,
                "manifest_integrity": None,
                "zeroshot_dequant_sqnr": {"status": "SKIPPED_BY_FLAG", "sqnr_vs_upstream_status": "SKIPPED_BY_FLAG"},
                "sqnr_gate": skip_gate,
                "hub_upload": hub_up,
            }
            _safe_atomic_write_bytes(
                out_resolved / "stage2_verify_receipt.json",
                json.dumps(fail_skip_obj, sort_keys=True, indent=2).encode("utf-8") + b"\n",
            )
            raise Track2BError("STAGE2_SQNR_REQUIRED_FOR_PROMOTION", skip_reason)
        eff_staging_rev: str | None = staging_revision.strip() if isinstance(staging_revision, str) and staging_revision.strip() else None
        if eff_staging_rev is not None:
            require(_RX_COMMIT_SHA40.match(eff_staging_rev) is not None, "UNPINNED_STAGING_REVISION", f"bad staging_revision {eff_staging_rev!r}")
        est_cost = _spec_exact_cost_usd(spec)
        hard_timeout = _spec_timeout_min(spec, stage=2)
        if max_budget_usd is not None:
            require(0 < est_cost <= max_budget_usd <= PHASE1_BUDGET_CAP_USD, "BUDGET_CAP_EXCEEDED", "stage-2 budget exceeded")
        if timeout_min is not None:
            t_req = require_exact_int(timeout_min, "BAD_TIMEOUT", "timeout_min")
            require(0 < t_req <= hard_timeout, "TIMEOUT_CAP_EXCEEDED", f"timeout_min={t_req} exceeds cap {hard_timeout}m")

        stage2_flavor = str(spec.hf_job_stage2_flavor)
        eff_device = device if device is not None else ("cpu" if stage2_flavor.startswith("cpu") else None)
        cuda_guard_info = _assert_cuda_guard_if_gpu_job(eff_env, device=eff_device, prefer_torch=prefer_torch)

        out_resolved.mkdir(parents=True, exist_ok=True)
        pulled = False
        if not archive_path.is_file() and staging_repo:
            require(
                eff_staging_rev is not None and _RX_COMMIT_SHA40.match(eff_staging_rev) is not None,
                "UNPINNED_STAGING_REVISION",
                f"refusing unpinned Stage-2 snapshot_download of {staging_repo!r}; exact 40-char --staging-revision is required",
            )
            active_hub_api = _resolve_hub_client(hub_client, eff_env)
            active_hub_api.snapshot_download(repo_id=staging_repo, revision=eff_staging_rev, local_dir=str(out_resolved))
            pulled = True

        if model_dir is not None and model_dir.is_dir() and (model_dir / "config.json").is_file():
            _ = _safe_open_read_bytes(model_dir / "config.json", max_bytes=4 * MIB)
        else:
            _ = _safe_open_read_bytes(out_resolved / "config.json", max_bytes=4 * MIB)

        if mon is not None and hasattr(mon, "start_sampling"):
            mon.start_sampling(interval_s=0.05)
            mon_started = True

        parsed = read_and_verify_slqw(archive_path)
        manifest_integrity = _verify_slqw_manifest_integrity(parsed["manifest"], parsed, spec)

        # R6 P2-3: Require Stage-1 provenance receipt cleanly (never silently skip missing verification_receipt.json!)
        s1_rec_path = out_resolved / "verification_receipt.json"
        require(
            s1_rec_path.is_file() and not s1_rec_path.is_symlink(),
            "STAGE2_MISSING_STAGE1_RECEIPT",
            f"required Stage-1 provenance receipt missing: {s1_rec_path.name}",
        )
        s1_rec = load_json_strict_bytes(_safe_open_read_bytes(s1_rec_path, max_bytes=4 * MIB))
        require(isinstance(s1_rec, dict), "STAGE2_RECEIPT_MISMATCH", "verification_receipt.json must be dict")
        require(s1_rec.get("slug") == spec.slug, "STAGE2_RECEIPT_MISMATCH", "Stage-1 receipt slug mismatch")
        require(s1_rec.get("base_model") == spec.repo_id, "STAGE2_RECEIPT_MISMATCH", "Stage-1 receipt base_model mismatch")
        require(s1_rec.get("base_model_sha") == spec.pinned_sha, "STAGE2_RECEIPT_MISMATCH", "Stage-1 receipt base_model_sha mismatch")
        require(s1_rec.get("archive_sha256") == parsed["archive_sha256"], "STAGE2_RECEIPT_MISMATCH", "Stage-1 receipt archive_sha256 mismatch")
        stage1_nvml_receipt: Mapping[str, Any] | None = (
            s1_rec["nvml_telemetry"] if isinstance(s1_rec.get("nvml_telemetry"), Mapping) else None
        )

        sums_raw = _safe_open_read_bytes(out_resolved / "SHA256SUMS", max_bytes=4 * MIB).decode("utf-8")
        verified_files = 0
        verified_filenames: set[str] = set()
        for line in sums_raw.splitlines():
            if not line.strip():
                continue
            parts = line.split("  ", 1)
            require(len(parts) == 2, "SHA256SUMS_MALFORMED", "malformed SHA256SUMS entry")
            exp_h, fn = parts
            got_h, _ = _sha256_file_streaming(out_resolved / fn)
            require(got_h == exp_h, "SHA256SUMS_MISMATCH", f"digest mismatch for {fn}")
            verified_filenames.add(fn)
            verified_files += 1
        require(
            verified_files >= 5 and "verification_receipt.json" in verified_filenames and archive_path.name in verified_filenames,
            "SHA256SUMS_INCOMPLETE",
            f"expected >= 5 files incl. verification_receipt.json and {archive_path.name}, got {verified_files}",
        )

        sqnr_verify = _run_zeroshot_dequant_sqnr_verify(
            archive_path=archive_path, manifest=parsed["manifest"], p_off=int(parsed["payload_offset"]),
            model_dir=model_dir, spec=spec, eff_rev=spec.pinned_sha, eff_env=eff_env,
            prefer_torch=prefer_torch, device=eff_device, verify_upstream_sqnr=verify_upstream_sqnr,
            max_sqnr_tensors=max_sqnr_tensors, hub_client=hub_client, hf_download_fn=hf_download_fn,
            codec_histogram=manifest_integrity["codec_histogram"],
        )

        elapsed_s = max(time.monotonic() - t_start, 1e-6)
        avg_pwr, temp_c, thr_mask = None, None, "0x0"
        if mon is not None and mon_started and hasattr(mon, "stop_sampling"):
            if hasattr(mon, "sample_once"):
                mon.sample_once()
            sm = mon.stop_sampling()
            mon_started = False
            p_v = sm.get("nvml_avg_power_w")
            avg_pwr = float(p_v) if p_v and float(p_v) > 0 else None
            temp_c, thr_mask = sm.get("gpu_temp_c"), str(sm.get("throttle_mask", "0x0"))
        nvml_receipt = compute_nvml_energy_fields(
            avg_power_w=avg_pwr, elapsed_s=elapsed_s, tokens_processed=0,
            temp_c=temp_c, throttle_mask=thr_mask, status_tag="UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        )

        # R5/R6 P1-1: Fail-closed calibrated positive SQNR acceptance gate + FULL codec_histogram coverage BEFORE PASS, card update, or promotion!
        sqnr_gate = evaluate_stage2_sqnr_gate(
            sqnr_verify,
            codec_histogram=manifest_integrity["codec_histogram"],
            min_sqnr_floor_db=min_sqnr_floor_db,
            mean_sqnr_floor_db=mean_sqnr_floor_db,
            require_upstream_sqnr=verify_upstream_sqnr or bool(target_repo or staging_repo),
        )
        if verify_upstream_sqnr and sqnr_gate["status"] != "PASS":
            fail_obj: dict[str, Any] = {
                "schema": "track2b.stage2_verify_receipt.v4",
                "status": "FAIL",
                "error_code": sqnr_gate["error_code"],
                "failure_reason": sqnr_gate["reason"],
                "stage2_mode": "cpu_verify_sqnr_promote",
                "stage2_hardware_flavor": stage2_flavor,
                "real_causal_lm_nll_ppl_status": "NOT_RUN_IN_STAGE2",
                "lora_k1_recovery_status": "NOT_RUN_IN_STAGE2",
                "slug": spec.slug, "namespace": namespace,
                "pulled_from_staging_repo": staging_repo if pulled else None,
                "staging_revision": eff_staging_rev,
                "verified_sha256sums_entries": verified_files,
                "archive_sha256": parsed["archive_sha256"],
                "manifest_integrity": manifest_integrity,
                "zeroshot_dequant_sqnr": sqnr_verify,
                "sqnr_gate": sqnr_gate,
                "hub_upload": hub_up,
            }
            _safe_atomic_write_bytes(out_resolved / "stage2_verify_receipt.json", json.dumps(fail_obj, sort_keys=True, indent=2).encode("utf-8") + b"\n")
            raise Track2BError(str(sqnr_gate["error_code"]), str(sqnr_gate["reason"]))

        if verify_upstream_sqnr:
            repo_name = re.sub(r"[^A-Za-z0-9._-]+", "-", spec.slug.replace("_", "-")).strip("-")
            card_nvml = stage1_nvml_receipt if (nvml_receipt.get("nvml_avg_power_w") is None and stage1_nvml_receipt is not None) else nvml_receipt
            verified_card = render_hf_model_card(
                spec, namespace=namespace, repo_name=repo_name,
                archive_filename=archive_path.name, archive_sha256=str(parsed["archive_sha256"]),
                archive_bytes=int(parsed["file_bytes"]), nvml_receipt=card_nvml,
                stage2_verified=True, stage2_sqnr_summary=sqnr_verify,
                codec_histogram=manifest_integrity["codec_histogram"],
            )
            _safe_atomic_write_bytes(out_resolved / "README.md", verified_card.encode("utf-8"))

        res_obj: dict[str, Any] = {
            "schema": "track2b.stage2_verify_receipt.v4",
            "status": "PASS" if verify_upstream_sqnr else "LOCAL_DEQUANT_ONLY",
            "stage2_mode": "cpu_verify_sqnr_promote" if verify_upstream_sqnr else "local_dequant_finite_only",
            "stage2_hardware_flavor": stage2_flavor,
            "real_causal_lm_nll_ppl_status": "NOT_RUN_IN_STAGE2",
            "lora_k1_recovery_status": "NOT_RUN_IN_STAGE2",
            "deferred_stage3_scope": (
                "Full-model causal LM NLL/PPL and K=1 LoRA recovery (targeting _linear_packed projections only) "
                "are deferred to a dedicated full-model transformers/Slqw4NativeRuntime Stage-3 job and are never fabricated in Stage-2."
            ),
            "slug": spec.slug, "namespace": namespace,
            "pulled_from_staging_repo": staging_repo if pulled else None,
            "staging_revision": eff_staging_rev,
            "verified_sha256sums_entries": verified_files,
            "archive_sha256": parsed["archive_sha256"],
            "cuda_guard": cuda_guard_info,
            "manifest_integrity": manifest_integrity,
            "zeroshot_dequant_sqnr": sqnr_verify,
            "sqnr_gate": sqnr_gate,
            "nvml_telemetry": nvml_receipt,
        }
        _safe_atomic_write_bytes(out_resolved / "stage2_verify_receipt.json", json.dumps(res_obj, sort_keys=True, indent=2).encode("utf-8") + b"\n")
        hygiene = scan_dir_no_internal_ids_or_leaks(out_resolved)
        new_sums = []
        for fn in sorted(p.name for p in out_resolved.iterdir() if p.is_file() and p.name != "SHA256SUMS" and not p.name.startswith(".")):
            dh, _ = _sha256_file_streaming(out_resolved / fn)
            new_sums.append(f"{dh}  {fn}\n")
        _safe_atomic_write_bytes(out_resolved / "SHA256SUMS", "".join(new_sums).encode("utf-8"))

        upload_dest = target_repo or staging_repo
        if upload_dest:
            require(verify_upstream_sqnr and sqnr_gate["status"] == "PASS", "STAGE2_SQNR_REQUIRED_FOR_PROMOTION", "cannot promote unverified Stage-2 bundle")
            active_hub_api = _resolve_hub_client(hub_client, eff_env)
            active_hub_api.create_repo(repo_id=upload_dest, repo_type="model", private=True, exist_ok=True)
            cr = active_hub_api.upload_folder(
                repo_id=upload_dest, repo_type="model", folder_path=str(out_resolved),
                commit_message=f"Stage-2 verified .slqw v5 manifest, SHA-256, and zero-shot dequant SQNR for {spec.slug}",
            )
            c_oid = getattr(cr, "oid", None) or (cr.get("oid") if isinstance(cr, Mapping) else None)
            hub_up = {"uploaded": True, "repo_id": upload_dest, "commit_sha": str(c_oid) if c_oid else None}

        stage_failed = False
        res_obj["hygiene"] = hygiene
        res_obj["hub_upload"] = hub_up
        res_obj["teardown_events"] = teardown_events
        return res_obj
    finally:
        if mon is not None:
            if mon_started and hasattr(mon, "stop_sampling"):
                try:
                    mon.stop_sampling()
                    teardown_events.append("nvml_stop_sampling")
                except Exception:
                    pass
            if hasattr(mon, "close"):
                try:
                    mon.close()
                    teardown_events.append("nvml_close")
                except Exception:
                    pass
        # P0-2: NEVER delete Stage-1 staging repo on Stage-2 abort! Clean up ONLY after verified promotion to a distinct target_repo!
        if cleanup_staging_repo and staging_repo and (not stage_failed) and bool(hub_up.get("uploaded")) and bool(upload_dest) and upload_dest != staging_repo:
            try:
                api_del = active_hub_api if active_hub_api is not None else _resolve_hub_client(hub_client, eff_env)
                api_del.delete_repo(repo_id=staging_repo, repo_type="model", missing_ok=True)
                teardown_events.append(f"deleted_staging_repo:{staging_repo}")
            except Exception:
                pass
        elif stage_failed and staging_repo:
            teardown_events.append(f"preserved_staging_repo_on_abort:{staging_repo}@{staging_revision or 'unpinned'}")
        gc.collect()
        teardown_events.append("teardown_complete")
        if teardown_hook is not None:
            teardown_hook({
                "slug": canonical_slug or slug, "stage": 2, "failed": stage_failed,
                "preserved_staging_repo": staging_repo if (stage_failed and staging_repo) else None,
                "staging_revision": staging_revision, "events": list(teardown_events),
            })


# --- Detached HF Jobs UV Launcher, Real CLI Parsing & Polling (P0-1, P0-5, P1-8) ---

def parse_hf_job_id(stdout: str, stderr: str = "") -> str | None:
    s_out = stdout.strip()
    if s_out.startswith("{") or s_out.startswith("["):
        try:
            obj = json.loads(s_out)
            if isinstance(obj, list) and obj and isinstance(obj[0], dict):
                obj = obj[0]
            if isinstance(obj, dict):
                cand = obj.get("id") or (obj.get("job", {}).get("id") if isinstance(obj.get("job"), dict) else None)
                if isinstance(cand, str) and cand.strip():
                    return cand.strip().split("/")[-1]
        except Exception:
            pass
    combined = f"{stdout}\n{stderr}"
    m_url = re.search(r"https?://huggingface\.co/jobs/[A-Za-z0-9._-]+/([A-Za-z0-9_-]{6,80})", combined)
    if m_url is not None:
        return m_url.group(1)
    for pat in (
        r"(?:^|[\s,{])[\"']?(?:job[_-])?id[\"']?\s*[:=]\s*[\"']?(?:[A-Za-z0-9._-]+/)?([A-Za-z0-9_-]{4,80})[\"']?",
        r"Job\s+started\b.*?\bid\s*[:=]\s*(?:[A-Za-z0-9._-]+/)?([A-Za-z0-9_-]{4,80})",
    ):
        m = re.search(pat, combined, re.IGNORECASE | re.MULTILINE)
        if m is not None:
            return m.group(1)
    lines = [ln.strip() for ln in s_out.splitlines() if ln.strip()]
    if len(lines) == 1:
        tok = lines[0].split("/")[-1]
        if _RX_JOB_ID_TOKEN.match(tok) and " " not in lines[0]:
            return tok
    return None


def parse_hf_job_stage(stdout: str, stderr: str = "") -> str | None:
    """Parse job stage strictly from `hf jobs inspect --format json` output (never scanning stderr prose — P2-4)."""
    _ = stderr
    s_out = stdout.strip()
    if s_out.startswith("{") or s_out.startswith("["):
        try:
            obj = json.loads(s_out)
            if isinstance(obj, list) and obj and isinstance(obj[0], dict):
                obj = obj[0]
            if isinstance(obj, dict):
                st = obj.get("status")
                if isinstance(st, dict) and isinstance(st.get("stage"), str):
                    return st["stage"].strip().upper()
                if isinstance(st, str) and st.strip():
                    return st.strip().upper()
                if isinstance(obj.get("stage"), str):
                    return obj["stage"].strip().upper()
        except Exception:
            pass
    m = re.search(
        r"(?im)^\s*(?:status|stage|state)\s*[:=]\s*[\"']?(COMPLETED|RUNNING|PENDING|SCHEDULED|ERROR|CANCELED|CANCELLED|FAILED|DELETED)[\"']?\s*$",
        stdout,
    )
    return m.group(1).upper() if m else None


def _default_resolved_script_path(*, portable_home: bool = False) -> str:
    p_str = str(Path(__file__).resolve())
    if portable_home:
        home_str = str(Path.home().resolve())
        if p_str.startswith(home_str + "/"):
            return "$HOME" + p_str[len(home_str):]
    return p_str


def expand_plan_command_argv(
    argv: Sequence[str],
    *,
    env: Mapping[str, str] | None = None,
) -> list[str]:
    eff_env = os.environ if env is None else env
    home_dir = str(eff_env.get("HOME", "")).strip() or str(Path.home().resolve())
    out: list[str] = []
    for tok in argv:
        s = str(tok)
        if s.startswith("$HOME/"):
            out.append(home_dir + s[len("$HOME"):])
        elif s.startswith("${HOME}/"):
            out.append(home_dir + s[len("${HOME}"):])
        elif s in ("$HOME", "${HOME}"):
            out.append(home_dir)
        else:
            out.append(s)
    return out


def parse_hf_jobs_ps_active_ids(stdout: str, *, expected_name: str | None = None) -> list[str]:
    """Parse active (non-terminal) job IDs from `hf jobs ps --format json` output for submit-timeout cancel recovery (P2-8, R6 P2-2)."""
    s_out = stdout.strip()
    if not (s_out.startswith("[") or s_out.startswith("{")):
        return []
    try:
        parsed = json.loads(s_out)
    except Exception:
        return []
    rows = parsed if isinstance(parsed, list) else ([parsed] if isinstance(parsed, dict) else [])
    terminal = {"COMPLETED", "CANCELED", "CANCELLED", "ERROR", "FAILED", "DELETED"}
    ids: list[str] = []
    for row in rows:
        if not isinstance(row, Mapping):
            continue
        st_obj = row.get("status")
        stage = ""
        if isinstance(st_obj, Mapping) and isinstance(st_obj.get("stage"), str):
            stage = st_obj["stage"].strip().upper()
        elif isinstance(st_obj, str):
            stage = st_obj.strip().upper()
        elif isinstance(row.get("stage"), str):
            stage = row["stage"].strip().upper()
        if stage in terminal:
            continue
        if expected_name is not None:
            r_name = row.get("name")
            if r_name is None and isinstance(row.get("labels"), Mapping):
                r_name = row["labels"].get("name")
            if not isinstance(r_name, str) or not r_name.strip() or r_name.strip() != expected_name:
                continue
        jid = row.get("id")
        if isinstance(jid, str) and jid.strip():
            tok = jid.strip().split("/")[-1]
            if tok and tok not in ids:
                ids.append(tok)
    return ids


def generate_hf_jobs_commands(
    namespace: str = "ahrazzle", include_siblings: bool = True, *, dry_run: bool = True,
    script_path: str | None = None, portable_home: bool = False,
    staging_revisions: Mapping[str, str] | None = None,
) -> list[dict[str, Any]]:
    require(namespace in ("ahrazzle", "M-Labs"), "BAD_NAMESPACE", f"unsupported HF namespace {namespace!r}")
    eff_script = script_path if script_path is not None else _default_resolved_script_path(portable_home=portable_home)
    specs = [s for s in PHASE1_FAMILIES if include_siblings or s.status == "PHASE1_CORE"]
    total_usd = sum((_spec_exact_cost_usd(s) for s in specs), Fraction(0, 1))
    tier_cap = FULL10_BUDGET_CAP_USD if include_siblings else CORE8F_BUDGET_CAP_USD
    require(total_usd <= tier_cap and total_usd <= PHASE1_BUDGET_CAP_USD, "BUDGET_CAP_EXCEEDED",
            f"timeout-ceiling plan total ${float(total_usd):.2f} exceeds cap ${float(tier_cap):.2f}")
    cmds: list[dict[str, Any]] = []
    for spec in specs:
        require(_RX_COMMIT_SHA40.match(spec.pinned_sha) is not None, "UNPINNED_SHA", spec.slug)
        require(not spec.gated and spec.license in ("apache-2.0", "mit", "other"), "LICENSE_OR_GATED_BLOCKED", spec.slug)
        validate_no_banned_operators(spec.required_adapters)
        repo_slug = re.sub(r"[^A-Za-z0-9._-]+", "-", spec.slug.replace("_", "-")).strip("-")
        staging_repo = f"{namespace}/{repo_slug}-staging"
        target_repo = f"{namespace}/{repo_slug}"
        has_s2 = spec.hf_job_stage2_flavor is not None and spec.hf_job_stage2_hours_num > 0
        t1_min = _spec_timeout_min(spec, stage=1)
        cmd1 = ["hf", "jobs", "uv", "run", "--detach"] + (["--dry-run"] if dry_run else ["--format", "json"]) + [
            "--flavor", spec.hf_job_flavor, "--timeout", f"{t1_min}m",
            "--namespace", namespace, "--name", f"sili-v5-{spec.slug}-s1",
            "--secrets", "HF_TOKEN", "--",
            eff_script, "--live-pack", "--confirm-paid-run",
            "--slug", spec.slug, "--revision", spec.pinned_sha,
            "--out-dir", f"/outputs/{spec.slug}", "--namespace", namespace,
            "--staging-repo" if has_s2 else "--target-repo",
            staging_repo if has_s2 else target_repo,
        ]
        entry: dict[str, Any] = {
            "slug": spec.slug, "repo_id": spec.repo_id, "pinned_sha": spec.pinned_sha,
            "delivery_repo": target_repo,
            "delivery_mode": "stage1_plus_stage2_promote" if has_s2 else "stage1_direct_private_target",
            "stage1_cmd": cmd1,
        }
        if has_s2:
            t2_min = _spec_timeout_min(spec, stage=2)
            raw_s_rev = staging_revisions.get(spec.slug) if staging_revisions else None
            eff_s_rev = raw_s_rev.strip() if isinstance(raw_s_rev, str) and raw_s_rev.strip() else "${STAGE1_COMMIT_SHA40}"
            if eff_s_rev != "${STAGE1_COMMIT_SHA40}":
                require(_RX_COMMIT_SHA40.match(eff_s_rev) is not None, "UNPINNED_STAGING_REVISION", f"bad staging_revision {eff_s_rev!r}")
            s2_cmd = ["hf", "jobs", "uv", "run", "--detach"] + (["--dry-run"] if dry_run else ["--format", "json"]) + [
                "--flavor", str(spec.hf_job_stage2_flavor), "--timeout", f"{t2_min}m",
                "--namespace", namespace, "--name", f"sili-v5-{spec.slug}-s2",
                "--secrets", "HF_TOKEN", "--",
                eff_script, "--live-stage2-verify", "--confirm-paid-run",
                "--slug", spec.slug, "--revision", spec.pinned_sha,
                "--out-dir", f"/outputs/{spec.slug}", "--namespace", namespace,
                "--staging-repo", staging_repo,
            ]
            if str(spec.hf_job_stage2_flavor).startswith("cpu"):
                s2_cmd.extend(["--device", "cpu"])
            s2_cmd.extend(["--staging-revision", eff_s_rev, "--target-repo", target_repo, "--cleanup-staging-repo"])
            entry["stage2_cmd"] = s2_cmd
        cmds.append(entry)
    return cmds


def launch_hf_jobs_batch(
    slugs: Sequence[str], *, namespace: str = "ahrazzle", dry_run: bool = True,
    confirm_paid_run: bool = False, max_total_budget_usd: Fraction | None = None,
    script_path: str | None = None, poll_interval_s: float = 15.0, submit_timeout_s: float = 120.0,
    poll_for_completion: bool = True,
    runner: Callable[[list[str]], tuple[int, str, str]] | None = None,
    resolve_staging_revision_fn: Callable[[str], str] | None = None,
    sleep_fn: Callable[[float], None] | None = None,
    monotonic_fn: Callable[[], float] | None = None,
) -> dict[str, Any]:
    if not dry_run:
        require(confirm_paid_run, "LIVE_SPEND_GUARD_BLOCKED", "refusing paid HF Jobs launch without --confirm-paid-run")
    require(namespace in ("ahrazzle", "M-Labs"), "BAD_NAMESPACE", f"unsupported namespace {namespace!r}")
    require(len(slugs) > 0, "EMPTY_SLUGS", "need >= 1 slug")
    specs = [SLUG_TO_SPEC[resolve_slug_or_family(sl)] for sl in slugs]
    total_cost = sum((_spec_exact_cost_usd(s) for s in specs), Fraction(0, 1))
    tier_cap = CORE8F_BUDGET_CAP_USD if all(s.status == "PHASE1_CORE" for s in specs) else FULL10_BUDGET_CAP_USD
    eff_cap = min(tier_cap, PHASE1_BUDGET_CAP_USD)
    if max_total_budget_usd is not None:
        eff_cap = min(eff_cap, max_total_budget_usd)
    require(total_cost <= eff_cap, "BUDGET_CAP_EXCEEDED", f"cost ${float(total_cost):.2f} > cap ${float(eff_cap):.2f}")

    eff_script = expand_plan_command_argv([script_path])[0] if script_path is not None else str(Path(__file__).resolve())
    _sleep = time.sleep if sleep_fn is None else sleep_fn
    _now = time.monotonic if monotonic_fn is None else monotonic_fn

    def _default_resolve_staging_sha(repo_id: str) -> str:
        api = _resolve_hub_client(None, os.environ)
        info = api.repo_info(repo_id=repo_id, repo_type="model")
        sha_val = getattr(info, "sha", None) or (info.get("sha") if isinstance(info, Mapping) else None)
        sha_str = str(sha_val or "").strip()
        require(_RX_COMMIT_SHA40.match(sha_str) is not None, "UNPINNED_STAGING_REVISION", f"could not resolve 40-char SHA for {repo_id!r}")
        return sha_str

    resolve_sha_fn = _default_resolve_staging_sha if resolve_staging_revision_fn is None else resolve_staging_revision_fn

    def _default_run(argv: list[str]) -> tuple[int, str, str]:
        try:
            cp = subprocess.run(argv, capture_output=True, text=True, check=False, timeout=submit_timeout_s)
            return cp.returncode, cp.stdout, cp.stderr
        except subprocess.TimeoutExpired as exc:
            out_p = exc.stdout.decode("utf-8", errors="replace") if isinstance(exc.stdout, (bytes, bytearray)) else str(exc.stdout or "")
            err_p = exc.stderr.decode("utf-8", errors="replace") if isinstance(exc.stderr, (bytes, bytearray)) else str(exc.stderr or "")
            p_jid = parse_hf_job_id(out_p, err_p)
            extra = f" (partial_job_id={p_jid})" if p_jid else ""
            raise Track2BError("HF_JOB_SUBMIT_TIMEOUT", f"CLI call timed out after {submit_timeout_s}s{extra}") from exc

    exec_fn = _default_run if runner is None else runner
    all_cmds = {item["slug"]: item for item in generate_hf_jobs_commands(namespace=namespace, include_siblings=True, dry_run=dry_run, script_path=eff_script)}
    active_ids: list[str] = []
    cancelled_ids: list[str] = []
    results: list[dict[str, Any]] = []
    failed = True
    billed_running = Fraction(0, 1)
    pending_submit_name: str | None = None
    try:
        for spec in specs:
            item = all_cmds[spec.slug]
            repo_slug = re.sub(r"[^A-Za-z0-9._-]+", "-", spec.slug.replace("_", "-")).strip("-")
            eff_staging_repo = f"{namespace}/{repo_slug}-staging"
            for st_idx, key in ((1, "stage1_cmd"), (2, "stage2_cmd")):
                if key not in item:
                    continue
                if st_idx == 2 and not dry_run:
                    s1_sha = str(resolve_sha_fn(eff_staging_repo)).strip()
                    require(_RX_COMMIT_SHA40.match(s1_sha) is not None, "UNPINNED_STAGING_REVISION", f"bad Stage-1 SHA {s1_sha!r}")
                    argv = [s1_sha if tok == "${STAGE1_COMMIT_SHA40}" else tok for tok in item[key]]
                else:
                    argv = list(item[key])
                job_name = f"sili-v5-{spec.slug}-s{st_idx}"
                pending_submit_name = None if dry_run else job_name
                rc, out_s, err_s = exec_fn(argv)
                jid = parse_hf_job_id(out_s, err_s)
                if not dry_run and jid:
                    active_ids.append(jid)
                    pending_submit_name = None
                elif dry_run:
                    pending_submit_name = None
                require(rc == 0, "HF_JOB_EXEC_FAILED", f"{spec.slug} s{st_idx} failed rc={rc}: {err_s.strip()}")
                state = "DRY_RUN"
                if not dry_run:
                    require(jid is not None, "HF_JOB_ID_PARSE_FAILED", f"cannot parse job ID from {out_s!r}")
                    state = "SUBMITTED"
                    if poll_for_completion:
                        t_lim_s = float(_spec_timeout_min(spec, stage=st_idx) * 60)
                        rate = HF_JOB_PRICE_PER_HR[spec.hf_job_flavor if st_idx == 1 else str(spec.hf_job_stage2_flavor)]
                        t0 = _now()
                        while True:
                            el = max(0.0, _now() - t0)
                            est_so_far = billed_running + Fraction(int(math.ceil(el)), 3600) * rate
                            require(est_so_far <= eff_cap, "BUDGET_CAP_EXCEEDED", "live spend breached cap")
                            require(el <= t_lim_s, "HF_JOB_TIMEOUT", f"job {jid} exceeded {t_lim_s}s")
                            irc, iout, ierr = exec_fn(["hf", "jobs", "inspect", "--format", "json", "--namespace", namespace, jid])
                            require(irc == 0, "HF_JOB_INSPECT_FAILED", f"inspect failed rc={irc}: {ierr.strip()}")
                            st_str = parse_hf_job_stage(iout, ierr) or "RUNNING"
                            if st_str == "COMPLETED":
                                state = "COMPLETED"
                                billed_running = est_so_far
                                if jid in active_ids:
                                    active_ids.remove(jid)
                                break
                            if st_str in ("ERROR", "FAILED", "CANCELED", "CANCELLED", "DELETED"):
                                raise Track2BError("HF_JOB_EXEC_FAILED", f"job {jid} ended {st_str}")
                            _sleep(poll_interval_s)
                results.append({"slug": spec.slug, "stage": st_idx, "dry_run": dry_run, "rc": rc, "job_id": jid, "state": state, "argv": argv})
        failed = False
        return {
            "status": "PASS", "dry_run": dry_run, "jobs_executed": len(results),
            "total_usd_exact": str(total_cost), "budget_cap_usd": str(eff_cap),
            "results": results, "cancelled_jobs": cancelled_ids,
        }
    finally:
        if failed and not dry_run:
            if pending_submit_name:
                try:
                    prc, pout, _ = exec_fn(["hf", "jobs", "ps", "--name", pending_submit_name, "--format", "json", "--namespace", namespace])
                    if prc == 0:
                        for orphan_id in parse_hf_jobs_ps_active_ids(pout, expected_name=pending_submit_name):
                            if orphan_id not in active_ids:
                                active_ids.append(orphan_id)
                except Exception:
                    pass
            if active_ids:
                for jid in list(active_ids):
                    try:
                        exec_fn(["hf", "jobs", "cancel", "--namespace", namespace, jid])
                        cancelled_ids.append(jid)
                    except Exception:
                        pass


# --- Comprehensive CPU Self-Test + 38 Fail-Closed R5 Negative Controls (Proving All P0/P1/P2 Closures) ---

def _locate_sili_vertical_src(explicit_src: str | None = None) -> Path | None:
    if explicit_src:
        p = Path(explicit_src).resolve()
        require(p.is_dir() and (p / "sili_vertical" / "codecs_ref.py").is_file(),
                "SV_CROSS_PARSE_MISSING", f"--sili-vertical-src not found: {explicit_src}")
        return p
    for cand in (
        _THIS_DIR.parent.parent / "repos" / "sili-vertical" / "src",
        _THIS_DIR.parent / "sili_vertical" / "src",
        _THIS_DIR.parent / "sili-vertical" / "src",
    ):
        if cand.is_dir() and (cand / "sili_vertical" / "codecs_ref.py").is_file():
            return cand
    return None


def run_cpu_selftest(*, sili_vertical_src: str | None = None, require_cross_parse: bool = False) -> dict[str, Any]:
    r5_results: list[dict[str, str]] = []

    def _expect_err(name: str, expected_code: str, fn: Any) -> None:
        try:
            fn()
        except Track2BError as exc:
            require(exc.code == expected_code, "R5_WRONG_CODE", f"{name}: got {exc.code}, expected {expected_code}")
            r5_results.append({"control": name, "caught_code": exc.code})
            return
        raise Track2BError("R5_MISSED_FAULT", f"{name}: failed to trap expected {expected_code}")

    # 1. Exact integer/Fraction timeout-inclusive budgets for all 10 Phase-1 models
    budgets = []
    for spec in PHASE1_FAMILIES:
        require(_RX_COMMIT_SHA40.match(spec.pinned_sha) is not None, "UNPINNED_SHA", spec.slug)
        validate_license_inheritance(spec.license, spec.license_name, spec.gated, spec.license, spec.license_name, True)
        validate_no_banned_operators(spec.required_adapters)
        b = compute_exact_budget(spec)
        require(b["fits_8gb_vram"], "PHASE1_VRAM_OOM", f"{spec.slug} exceeds 7.700 GiB")
        require(b["fits_31gb_ram"], "PHASE1_RAM_OOM", f"{spec.slug} exceeds 26.0 GiB")
        budgets.append(b)

    cost_all = compute_phase1_cost_summary(include_siblings=True)
    cost_core = compute_phase1_cost_summary(include_siblings=False)
    # P1-2 verification: exact timeout ceiling == exact priced cost (0 unpriced buffer!)
    for s in PHASE1_FAMILIES:
        t1 = _spec_timeout_min(s, 1)
        c_check = Fraction(t1, 60) * HF_JOB_PRICE_PER_HR[s.hf_job_flavor]
        if s.hf_job_stage2_flavor and s.hf_job_stage2_hours_num > 0:
            c_check += Fraction(_spec_timeout_min(s, 2), 60) * HF_JOB_PRICE_PER_HR[s.hf_job_stage2_flavor]
        require(c_check == _spec_exact_cost_usd(s), "P1_2_UNPRICED_BUFFER", s.slug)

    # 2. Exact algebraic D4 skewness oracle
    d4_moments = verify_d4_codebooks_exact_skewness()

    # 3. Adapter oracles: Mamba-2, activations, production uE5M3 k_bias separation (P1-7), PLE R^2 gate
    m2_y, _ = adapter_mamba2_step_ref([[0.1, -0.2], [0.3, 0.4]], [1.0, -0.5], [0.2, 0.8], [0.5, -0.5], 0.05, -2.0, 1.0)
    require(all(math.isfinite(v) for v in m2_y), "MAMBA2_BAD_OUT", "Mamba-2 non-finite output")
    act_checks = {
        "silu": round(adapter_activations_ref(1.0, 2.0, "silu"), 6),
        "gelu_pytorch_tanh": round(adapter_activations_ref(1.0, 2.0, "gelu_pytorch_tanh", logit_softcap=30.0), 6),
        "relu2": round(adapter_activations_ref(3.0, 0.0, "relu2"), 6),
        "clamped_swiglu": round(adapter_activations_ref(10.0, 9.0, "clamped_swiglu"), 6),
    }
    require(act_checks["relu2"] == 9.0, "RELU2_WRONG", "ReLU(3)^2 must equal 9.0")
    kbias_oracle = verify_kbias_separation_oracle()

    rng = random.Random(42)
    clustered_rows = [[(5.0 if i < 16 else -5.0) + rng.gauss(0.0, 0.2) for _ in range(8)] for i in range(32)]
    iso_rows = [[rng.gauss(0.0, 1.0) for _ in range(8)] for i in range(32)]
    cids = [0 if i < 16 else 1 for i in range(32)]
    ple_clustered = evaluate_ple_r2_auto_gate(clustered_rows, cids)
    ple_iso = evaluate_ple_r2_auto_gate(iso_rows, cids)
    require(ple_clustered["centroids_enabled"] is True and ple_iso["centroids_enabled"] is False, "PLE_GATE", "PLE gate error")

    # 4. Synthetic .slqw v4/v5 round-trip + configurable sili-vertical cross-parse (P2-7) + uE5M3 parity check (P1-7)
    roundtrip_digests: dict[str, str] = {}
    sili_vert_v4_cross_ok = False
    ue5m3_cross_parity_ok = False
    sv_src = _locate_sili_vertical_src(sili_vertical_src)
    if require_cross_parse:
        require(sv_src is not None, "SV_CROSS_PARSE_MISSING", "sili-vertical src not found with --require-cross-parse")

    with tempfile.TemporaryDirectory(prefix="track2b_v2_selftest_") as td:
        tdir = Path(td)
        qwen_spec = PHASE1_FAMILIES[0]
        p_v4 = tdir / "synth_qwen4_v4.slqw"
        payload_v4 = bytes((i * 37 + 11) & 0xFF for i in range(512))
        meta_v4 = [{"name": "layers.0.dummy", "offset": 0, "nbytes": 512, "codec_id": 8, "shape": [64, 64]}]
        write_slqw_v4_or_v5(p_v4, payload_v4, meta_v4, qwen_spec, version=SLQW_VERSION_V4)
        parsed_v4 = read_and_verify_slqw(p_v4)
        roundtrip_digests["qwen4_v4"] = parsed_v4["payload_sha256"][:16]

        if sv_src is not None:
            sys.path.insert(0, str(sv_src))
            try:
                from sili_vertical.codecs_ref import U_E5M3_LUT as SV_UE5M3, nvfp4_pack_py, parse_slqw4_header_py  # type: ignore[import-not-found]
                from sili_vertical import v5_hf_packer as _sv_vp  # type: ignore[import-not-found]
                sv_hdr = parse_slqw4_header_py(_safe_open_read_bytes(p_v4)[:SLQW_HEADER_BYTES])
                require(sv_hdr["magic"] == SLQW_MAGIC and sv_hdr["version"] == 4, "SV_CROSS_FAIL", "v4 header mismatch")
                sili_vert_v4_cross_ok = True
                # Verify exact production uE5M3 parity (P1-7)!
                require(U_E5M3_LUT[:255] == SV_UE5M3[:255], "UE5M3_LUT_DIVERGE", "uE5M3 LUT mismatch")
                probe_v = [0.1 * (i - 7.5) for i in range(16)]
                pk1, sc1 = nvfp4_pack_ref(probe_v)
                pk2, sc2 = nvfp4_pack_py(probe_v, 16)
                require(pk1 == pk2 and sc1 == sc2[0], "UE5M3_PACK_PARITY", f"pack mismatch {sc1} vs {sc2[0]}")
                ue5m3_cross_parity_ok = True
                # R5 P2-9 + R6 P2-4: Cross-packer 10/10 byte-identical model cards + 30 strip prefixes + exact cost_summary parity!
                require(_STRIP_PREFIXES == _sv_vp._STRIP_PREFIXES and len(_STRIP_PREFIXES) == 30, "R5_P2_7_CROSS_PREFIX_DRIFT", "prefix drift")
                require(
                    compute_phase1_cost_summary(include_siblings=True) == _sv_vp.compute_cost_summary(include_siblings=True)
                    and compute_phase1_cost_summary(include_siblings=False) == _sv_vp.compute_cost_summary(include_siblings=False),
                    "R6_P2_4_CROSS_COST_DRIFT",
                    "cost_summary diverged between converged_v2 and v5_hf_packer",
                )
                _mock_ok_sqnr = {
                    "status": "VERIFIED", "tensors_verified_count": 2, "min_sqnr_db": 11.25, "mean_sqnr_db": 15.5,
                    "per_tensor": [
                        {"name": "a", "codec": "D4_SHIFT256_H64", "sqnr_db": 11.25},
                        {"name": "b", "codec": "E8_H64", "sqnr_db": 19.75},
                    ],
                }
                for _sp_c, _sp_v in zip(PHASE1_FAMILIES, _sv_vp.PHASE1_FAMILIES):
                    _rn = re.sub(r"[^A-Za-z0-9._-]+", "-", _sp_c.slug.replace("_", "-")).strip("-")
                    _c1 = render_hf_model_card(_sp_c, namespace="ahrazzle", repo_name=_rn, archive_filename=f"{_sp_c.slug}.slqw",
                                               archive_sha256="a" * 64, archive_bytes=123456, nvml_receipt={}, stage2_verified=False)
                    _v1 = _sv_vp.render_hf_model_card(_sp_v, namespace="ahrazzle", repo_name=_rn, archive_filename=f"{_sp_v.slug}.slqw",
                                                      archive_sha256="a" * 64, archive_bytes=123456, nvml_receipt={}, stage2_verified=False)
                    require(_c1 == _v1, "R5_P2_9_CROSS_CARD_S1_DRIFT", _sp_c.slug)
                    _c2 = render_hf_model_card(_sp_c, namespace="ahrazzle", repo_name=_rn, archive_filename=f"{_sp_c.slug}.slqw",
                                               archive_sha256="a" * 64, archive_bytes=123456, nvml_receipt={}, stage2_verified=True,
                                               stage2_sqnr_summary=_mock_ok_sqnr)
                    _v2 = _sv_vp.render_hf_model_card(_sp_v, namespace="ahrazzle", repo_name=_rn, archive_filename=f"{_sp_v.slug}.slqw",
                                                      archive_sha256="a" * 64, archive_bytes=123456, nvml_receipt={}, stage2_verified=True,
                                                      stage2_sqnr_summary=_mock_ok_sqnr)
                    require(_c2 == _v2 and _c2 != _c1, "R5_P2_9_CROSS_CARD_S2_DRIFT", _sp_c.slug)
            finally:
                sys.path.remove(str(sv_src))

        for idx, spec in enumerate(PHASE1_FAMILIES):
            p_v5 = tdir / f"synth_{spec.slug}.slqw"
            pay = bytes(((i * 19 + idx * 7) & 0xFF) for i in range(256))
            meta = [{"name": f"{spec.slug}.probe", "offset": 0, "nbytes": 256, "codec_id": CODEC_ID_MAP[spec.codec_sensitive], "shape": [16, 16]}]
            write_slqw_v4_or_v5(p_v5, pay, meta, spec, version=SLQW_VERSION_V5)
            parsed = read_and_verify_slqw(p_v5)
            require(parsed["v5_ext"]["family_id"] == spec.family_id, "V5_FAMILY_MISMATCH", spec.slug)
            if spec.family_id == FAMILY_IDS["muse_glimmer_dense"]:
                require(bool(parsed["v5_ext"]["attn_mask"] & ATTN_MASK_NOPE), "P2_2_MUSE_NOPE_MISSING", "Muse-Glimmer missing ATTN_MASK_NOPE")
            roundtrip_digests[spec.slug] = parsed["payload_sha256"][:16]

        # --- R5 Negative Controls (R5-01..R5-38) ---
        _expect_err("R5-01_gated_blocked", "LICENSE_OR_GATED_BLOCKED",
                    lambda: validate_license_inheritance("other", "llama4", True, "other", "llama4", True))
        _expect_err("R5-02_license_relabel", "LICENSE_INHERITANCE_VIOLATION",
                    lambda: validate_license_inheritance("other", "openmdw-1.1", False, "apache-2.0", None, True))
        for b_idx, b_op in enumerate(sorted(SOP22B_BANNED_OPERATORS.keys()), start=3):
            _expect_err(f"R5-{b_idx:02d}_banned_{b_op}", "SOP22B_BANNED_OPERATOR", lambda op=b_op: validate_no_banned_operators([op]))
        bad_align_spec = ModelFamilySpec(**{**PHASE1_FAMILIES[0].__dict__, "linear_gcd": 70})
        _expect_err("R5-09_h64_misalign", "BAD_ALIGNMENT_H64", lambda: compute_exact_budget(bad_align_spec))
        g31 = next(s for s in PHASE1_FAMILIES if s.slug == "siligemma4_31b_v2")
        g31_naive = ModelFamilySpec(**{**g31.__dict__, "codec_mlp": "D4_SHIFT256_H64"})
        require(not compute_exact_budget(g31_naive, ctx_tokens=16384)["fits_8gb_vram"], "R5_G31_NAIVE_SHOULD_OOM", "must OOM")
        r5_results.append({"control": "R5-10_gemma31b_uniform_2p125_oom", "caught_code": "VRAM_CAP_EXCEEDED"})
        goedel = next(s for s in PHASE1_FAMILIES if s.slug == "siligoedel_v3_v2")
        require(not compute_exact_budget(goedel, ctx_tokens=180000)["fits_8gb_vram"], "R5_GOEDEL_180K_SHOULD_OOM", "must OOM")
        r5_results.append({"control": "R5-11_goedel_180k_oom", "caught_code": "VRAM_CAP_EXCEEDED"})
        p_tamp = tdir / "tampered.slqw"
        raw_ok = bytearray(_safe_open_read_bytes(p_v4))
        raw_ok[-1] ^= 0x01
        _safe_atomic_write_bytes(p_tamp, bytes(raw_ok))
        _expect_err("R5-12_slqw_tamper_crc", "SLQW_BAD_CRC32", lambda: read_and_verify_slqw(p_tamp))
        p_mag = tdir / "bad_magic.slqw"
        raw_m = bytearray(_safe_open_read_bytes(p_v4))
        raw_m[0] = 0x00
        _safe_atomic_write_bytes(p_mag, bytes(raw_m))
        _expect_err("R5-13_slqw_bad_magic", "SLQW_BAD_MAGIC", lambda: read_and_verify_slqw(p_mag))
        p_sym = tdir / "evil_link.slqw"
        os.symlink(str(p_v4), str(p_sym))
        _expect_err("R5-14_symlink_attack", "SAFE_OPEN_SYMLINK", lambda: read_and_verify_slqw(p_sym))
        _expect_err("R5-15_nvfp4_nan_input", "NVFP4_NAN_INPUT", lambda: nvfp4_pack_ref([float("nan")] + [1.0] * 15))
        _expect_err("R5-16_fp8_nan_scale", "FP8_NAN_SCALE", lambda: validate_fp8_e4m3fn_scales(bytes([0x7F] + [0] * 16), 1, 17))
        _expect_err("R5-17_mamba2_unstable", "MAMBA2_UNSTABLE_DECAY", lambda: adapter_mamba2_step_ref([[0.0]], [1.0], [1.0], [1.0], 0.1, +1.0, 0.0))
        _expect_err("R5-18_deltaw_overflow", "DELTAW_SLOT_OVERFLOW", lambda: validate_deltaw_ctx_slot(DELTA_W_CTX_SLOT_BYTES + 1))
        _expect_err("R5-19_bool_as_int", "BAD_EXACT_INT", lambda: require_exact_int(True, "BAD_EXACT_INT", "x"))
        _expect_err("R5-20_missing_notice", "MISSING_UPSTREAM_NOTICE", lambda: validate_license_inheritance("apache-2.0", None, False, "apache-2.0", None, False))
        _expect_err("R5-21_live_pack_no_guard", "LIVE_SPEND_GUARD_BLOCKED",
                    lambda: run_live_pack(slug="siligemma4_31b_v2", model_dir=tdir, out_dir=tdir / "o1", confirm_paid_run=False, env={}))
        _expect_err("R5-22_live_pack_budget_cap", "BUDGET_CAP_EXCEEDED",
                    lambda: run_live_pack(slug="siliqwen4_v2_b2pro", model_dir=tdir, out_dir=tdir / "o2", confirm_paid_run=True, max_budget_usd=Fraction(1, 1), env={"HF_JOB_ID": "mock-job-1"}))
        _expect_err("R5-23_live_pack_timeout_cap", "TIMEOUT_CAP_EXCEEDED",
                    lambda: run_live_pack(slug="silimistral_24b_v2", model_dir=tdir, out_dir=tdir / "o3", confirm_paid_run=True, timeout_min=999, env={"HF_JOB_ID": "mock-job-2"}))
        _expect_err("R5-24_batch_budget_overrun", "BUDGET_CAP_EXCEEDED",
                    lambda: launch_hf_jobs_batch(["siliqwen4_v2_b2pro", "siligemma4_31b_v2"], dry_run=True, max_total_budget_usd=Fraction(5, 1)))
        _expect_err("R5-25_paid_launch_no_confirm", "LIVE_SPEND_GUARD_BLOCKED",
                    lambda: launch_hf_jobs_batch(["silimistral_24b_v2"], dry_run=False, confirm_paid_run=False))
        leak_dir = tdir / "leak_chk"
        leak_dir.mkdir()
        (leak_dir / "README.md").write_text("Leaked internal token SOP-" + "13 here\n", encoding="utf-8")
        _expect_err("R5-26_internal_id_leak", "INTERNAL_ID_OR_LEAK_DETECTED", lambda: scan_dir_no_internal_ids_or_leaks(leak_dir))

        # R2 P2-8: Explicit cost summary metadata (tier_label, paid_specs_count, families_covered, standby_zero_cost_reuse)
        require(
            cost_core["tier_label"] == "core8f_7_paid_specs_plus_inkling_reuse_8_families"
            and cost_core["paid_specs_count"] == 7
            and cost_core["families_covered"] == 8
            and cost_core["standby_zero_cost_reuse"] == ["siliinkling2_mini_v2"]
            and cost_all["tier_label"] == "full10_10_specs_8_families",
            "R2_P2_8_COST_META",
            f"core={cost_core}, all={cost_all}",
        )
        # R2 P2-1: Default generate_hf_jobs_commands resolves to absolute script path (and supports portable_home=$HOME)
        cmd_abs = generate_hf_jobs_commands(namespace="M-Labs", include_siblings=False, dry_run=False)[0]["stage1_cmd"]
        sep_a = cmd_abs.index("--")
        require(os.path.isabs(cmd_abs[sep_a + 1]) and Path(cmd_abs[sep_a + 1]).is_file(), "R2_P2_1_ABS_SCRIPT", str(cmd_abs))
        cmds_ph = generate_hf_jobs_commands(namespace="ahrazzle", include_siblings=False, dry_run=True, portable_home=True)
        cmd_ph = cmds_ph[0]["stage1_cmd"]
        require(cmd_ph[cmd_ph.index("--") + 1].startswith(("$HOME/", "/")), "R2_P2_1_PORTABLE_HOME", str(cmd_ph))
        exp_a = expand_plan_command_argv(["hf", "jobs", "uv", "run", "--", "$HOME/a.py", "${HOME}/b"], env={"HOME": "/tmp/h_t"})
        require(exp_a == ["hf", "jobs", "uv", "run", "--", "/tmp/h_t/a.py", "/tmp/h_t/b"], "R4_P2_1_EXPAND", str(exp_a))
        s2_c_q4 = cmds_ph[0]["stage2_cmd"]
        require(
            s2_c_q4[s2_c_q4.index("--flavor") + 1] == "cpu-basic"
            and s2_c_q4[s2_c_q4.index("--timeout") + 1] == "60m"
            and "--live-stage2-verify" in s2_c_q4
            and "--live-eval-lora" not in s2_c_q4
            and "--staging-revision" in s2_c_q4
            and "--device" in s2_c_q4 and s2_c_q4[s2_c_q4.index("--device") + 1] == "cpu",
            "R4_P1_1_STAGE2_CMD",
            str(s2_c_q4),
        )
        # R5 P2-1: Stage-1-only specs deliver directly to private `--target-repo` (0 orphaned -staging repos)
        s1_c_g31 = cmds_ph[1]["stage1_cmd"]
        require(
            cmds_ph[1]["delivery_mode"] == "stage1_direct_private_target"
            and "--target-repo" in s1_c_g31 and s1_c_g31[s1_c_g31.index("--target-repo") + 1] == "ahrazzle/siligemma4-31b-v2"
            and "--staging-repo" not in s1_c_g31,
            "R5_P2_1_DIRECT_TARGET",
            str(s1_c_g31),
        )
        require(len(_STRIP_PREFIXES) == 30, "R5_P2_7_STRIP_COUNT", f"got {len(_STRIP_PREFIXES)}")
        require("NVFP4 KV cache" in PHASE1_FAMILIES[0].notes and "packed_q5 KV" not in PHASE1_FAMILIES[0].notes,
                "R5_P2_9_QWEN4_NOTES", PHASE1_FAMILIES[0].notes)
        require(
            cost_core["total_usd_exact"] == "5997/200" and cost_core["total_cents"] == 2999
            and cost_core["cpu_basic_hours"] == "1" and cost_core["h200_hours"] == "0"
            and cost_core["core8f_reuse_inkling_goedel_usd_exact"] == "5007/200"
            and cost_core["core8f_reuse_inkling_goedel_cents"] == 2504
            and cost_all["total_usd_exact"] == "3961/100" and cost_all["total_cents"] == 3961
            and cost_all["cpu_basic_hours"] == "1" and cost_all["h200_hours"] == "0",
            "R4_P1_1_BUDGET_EXACT",
            f"core={cost_core}, all={cost_all}",
        )
        # R2 P1-4: Qwen4 PLE tables MUST route to D4_SHIFT256_H64 (2.125 bpw, NOT E8_H64!)
        qwen4_sp = next(s for s in PHASE1_FAMILIES if s.slug == "siliqwen4_v2_b2pro")
        require(
            _select_codec("model.language_model.layers.1.ple.ple_embedding.ngram_embedding.shard_0.weight", (64, 64), qwen4_sp) == "D4_SHIFT256_H64"
            and (20_480_458_752 * 17) // 64 == 5_440_121_856 == qwen4_sp.ple_cpu_bytes_v2,
            "R2_P1_4_QWEN4_PLE_CODEC",
            "Qwen4 PLE must route to D4_SHIFT256_H64",
        )
        # R2 P2-4: Strict HF job stage parsing (NEVER scans unstructured stderr!)
        require(parse_hf_job_stage("", "WARNING: transient network error") is None, "R2_P2_4_STDERR_NOISE", "stderr leaked into stage")
        require(parse_hf_job_stage("transient warning error in logs", "") is None, "R2_P2_4_UNSTRUCTURED", "unstructured matched")
        require(parse_hf_job_stage('{"status":{"stage":"COMPLETED"}}', "error") == "COMPLETED", "R2_P2_4_JSON", "json parse")
        require(parse_hf_job_stage("stage: FAILED\n", "") == "FAILED", "R2_P2_4_KV", "kv parse")
        # R2 P2-7: MoE intermediate size fallback + top_k_experts / n_routed_experts
        gpt_oss_sp = next(s for s in PHASE1_FAMILIES if s.slug == "siligptoss_20b_v2")
        ink_sp = next(s for s in PHASE1_FAMILIES if s.slug == "siliinkling2_mini_v2")
        g4_moe_sp = next(s for s in PHASE1_FAMILIES if s.slug == "siligemma4_26b_a4b_v2")
        arch_gpt = extract_config_arch_fields({"model_type": "gpt_oss", "intermediate_size": 2880, "num_local_experts": 32, "num_experts_per_tok": 4}, gpt_oss_sp)
        arch_ink = extract_config_arch_fields({"model_type": "inkling2", "intermediate_size": 1152, "n_routed_experts": 128, "num_experts_per_tok": 8}, ink_sp)
        arch_g4m = extract_config_arch_fields({"model_type": "gemma4", "text_config": {"top_k_experts": 8, "num_experts": 128, "moe_intermediate_size": 704}}, g4_moe_sp)
        arch_q4_hyb = extract_config_arch_fields({"model_type": "qwen4_moe", "intermediate_size": 8192, "num_experts": 256}, qwen4_sp)
        require(
            arch_gpt["moe_intermediate_size"] == 2880 and arch_ink["moe_intermediate_size"] == 1152
            and arch_ink["num_experts"] == 128 and arch_g4m["top_k"] == 8 and arch_g4m["moe_intermediate_size"] == 704
            and arch_q4_hyb["moe_intermediate_size"] == 512,
            "R2_P2_7_R4_P2_3_MOE_ARCH",
            f"gpt={arch_gpt}, ink={arch_ink}, g4m={arch_g4m}, q4_hyb={arch_q4_hyb}",
        )

        # Mocked end-to-end --live-pack + --live-eval-lora covering ALL R2 P0/P1/P2 closures!
        _mock_vocab_words = [
            "<unk>", "the", "a", "an", "in", "on", "of", "to", "and", "by", "is", "as", "with", "for", "that", "while",
            "lattice", "d4", "vector", "grid", "sum", "even", "shift", "dual", "zero", "rotation", "transformer", "inference",
            "memory", "matrix", "bandwidth", "decode", "latency", "quantization", "weight", "residual", "output", "logits",
            "teacher", "context", "attention", "state", "ring", "layers", "global", "key", "bias", "query", "cache", "experts",
            "token", "sparse", "device", "host", "formal", "verification", "invariant", "overflow", "finite", "error", "code",
            "embedding", "tables", "perplexity",
        ]
        _mock_tok_json = json.dumps({
            "version": "1.0", "truncation": None, "padding": None,
            "added_tokens": [{"id": 0, "content": "<unk>", "single_word": False, "lstrip": False, "rstrip": False, "normalized": False, "special": True}],
            "normalizer": {"type": "Lowercase"}, "pre_tokenizer": {"type": "Whitespace"}, "post_processor": None, "decoder": None,
            "model": {"type": "WordLevel", "vocab": {w: i for i, w in enumerate(_mock_vocab_words)}, "unk_token": "<unk>"},
        })
        mock_src = tdir / "mock_gemma_moe"
        mock_src.mkdir()
        (mock_src / "config.json").write_text(json.dumps({
            "model_type": "gemma4", "architectures": ["Gemma4ForConditionalGeneration"],
            "text_config": {"bos_token_id": 2, "eos_token_id": [1, 106], "num_hidden_layers": 30, "hidden_size": 64, "vocab_size": 64, "top_k_experts": 8, "num_experts": 128, "moe_intermediate_size": 704},
        }), encoding="utf-8")
        (mock_src / "tokenizer.json").write_text(_mock_tok_json, encoding="utf-8")
        b_emb = struct.pack("<4096f", *[0.18 * math.sin(0.03 * i + 0.1) for i in range(64 * 64)])
        b_oproj = struct.pack("<4096f", *[0.16 * math.cos(0.02 * i + 0.2) for i in range(64 * 64)])
        b_lmh = struct.pack("<4096f", *[0.17 * math.sin(0.04 * i + 0.3) for i in range(64 * 64)])
        t_moe3d = [0.25 * math.sin(0.07 * i) for i in range(2 * 4 * 64)]  # 3-D [E=2, M=4, K=64]
        b_moe3d = struct.pack(f"<{len(t_moe3d)}f", *t_moe3d)
        b_f8 = bytes([0x38 + (i % 8) for i in range(4 * 64)])  # F8_E4M3 [4, 64]
        b_scinv_2d = struct.pack("<4f", 0.25, 0.5, 1.0, 2.0)  # 2-D [2, 2] blockwise scale_inv
        b_i64 = struct.pack("<4q", 11, 22, 33, 44)
        b_nv_w = bytes([0x32] * (2 * 4 * 32))
        b_nv_sc = bytes([0x38] * (2 * 4 * 4))
        b_nv_amax = struct.pack("<2f", 0.125, 0.375)  # Inkling per-expert _amax 3.0x ratio
        b_nv_od = struct.pack("<f", 2.0)
        b_mxfp8_w = bytes([0x38] * (2 * 4 * 64))
        b_mxfp8_sc = bytes([125] * (1 * 4 * 2) + [129] * (1 * 4 * 2))  # Inkling L20 MXFP8 16.0x ratio
        b_nv2_w = bytes([0x22] * (4 * 32))
        b_nv2_sc = bytes([0x38] * (4 * 4))
        b_nv2_s2 = struct.pack("<f", 0.25)
        b_norm = struct.pack("<64f", *[1.0] * 64)
        st_items = [
            ("model.embed_tokens.weight", "F32", [64, 64], b_emb),
            ("model.layers.0.self_attn.o_proj.weight", "F32", [64, 64], b_oproj),
            ("lm_head.weight", "F32", [64, 64], b_lmh),
            ("model.layers.0.experts.down_proj", "F32", [2, 4, 64], b_moe3d),
            ("model.layers.0.self_attn.q_proj.weight", "F8_E4M3", [4, 64], b_f8),
            ("model.layers.0.self_attn.q_proj.weight_scale_inv", "F32", [2, 2], b_scinv_2d),
            ("model.ple.step_counter", "I64", [4], b_i64),
            ("model.layers.2.mlp.experts.w13_weight", "U8", [2, 4, 32], b_nv_w),
            ("model.layers.2.mlp.experts.w13_weight_scale", "F8_E4M3", [2, 4, 4], b_nv_sc),
            ("model.layers.2.mlp.experts.w13_weight_amax", "F32", [2], b_nv_amax),
            ("model.layers.2.mlp.experts.w13_weight_outer_scale_denominator", "F32", [1], b_nv_od),
            ("model.layers.20.mlp.experts.w13_weight", "F8_E4M3", [2, 4, 64], b_mxfp8_w),
            ("model.layers.20.mlp.experts.w13_weight_scale", "U8", [2, 4, 2], b_mxfp8_sc),
            ("model.layers.3.self_attn.k_proj.weight", "U8", [4, 32], b_nv2_w),
            ("model.layers.3.self_attn.k_proj.weight_scale", "F8_E4M3", [4, 4], b_nv2_sc),
            ("model.layers.3.self_attn.k_proj.weight_scale_2", "F32", [1], b_nv2_s2),
            ("model.layers.0.self_attn.q_l2_clip.scale", "F32", [64], b_norm),
            ("model.norm.weight", "F32", [64], b_norm),
            ("vision_tower.dummy.weight", "F32", [64], b_norm),
            ("model.vision_tower.encoder.weight", "F32", [64], b_norm),
            ("model.embed_vision.patch.weight", "F32", [64], b_norm),
            ("model.vision_adapter.proj.weight", "F32", [64], b_norm),
            ("model.vision_projection.linear.weight", "F32", [64], b_norm),
            ("multi_modal_projector.linear.weight", "F32", [64], b_norm),
            ("model.audio_tower.conv.weight", "F32", [64], b_norm),
            ("model.language_model.vision_tower.patch.weight", "F32", [64], b_norm),
            ("model.language_model.visual.patch.weight", "F32", [64], b_norm),
            ("model.language_model.vision_model.enc.weight", "F32", [64], b_norm),
            ("model.language_model.multi_modal_projector.lin.weight", "F32", [64], b_norm),
            ("model.language_model.audio_tower.enc.weight", "F32", [64], b_norm),
            ("model.language_model.embed_vision.tok.weight", "F32", [64], b_norm),
            ("mtp_head.proj.weight", "F32", [64], b_norm),
        ]
        st_meta_d: dict[str, Any] = {}
        st_buf = bytearray()
        for nm_s, dt_s, sh_s, raw_s in st_items:
            o_a = len(st_buf)
            st_buf.extend(raw_s)
            st_meta_d[nm_s] = {"dtype": dt_s, "shape": sh_s, "data_offsets": [o_a, len(st_buf)]}
        st_hdr = canonical_json_bytes(st_meta_d)
        (mock_src / "model-00001-of-00001.safetensors").write_bytes(struct.pack("<Q", len(st_hdr)) + st_hdr + bytes(st_buf))
        # Write a duplicate consolidated.safetensors that MUST be skipped via model.safetensors.index.json!
        (mock_src / "consolidated.safetensors").write_bytes(b"INVALID_IF_READ")
        (mock_src / "model.safetensors.index.json").write_text(json.dumps({
            "weight_map": {nm_s: "model-00001-of-00001.safetensors" for nm_s, _, _, _ in st_items}
        }), encoding="utf-8")

        hub_events: list[tuple[str, str]] = []
        hub_store: dict[str, dict[str, bytes]] = {}

        class _MockHubApi:
            def __init__(self, fail_upload_repo: str | None = None) -> None:
                self.fail_upload_repo = fail_upload_repo

            def create_repo(self, *, repo_id: str, repo_type: str = "model", private: bool = True, exist_ok: bool = True) -> None:
                require(private is True, "HUB_NOT_PRIVATE", repo_id)
                hub_events.append(("create_repo", repo_id))
                hub_store.setdefault(repo_id, {})

            def upload_folder(self, *, repo_id: str, repo_type: str = "model", folder_path: str, commit_message: str = "") -> dict[str, str]:
                hub_events.append(("upload_folder", repo_id))
                if self.fail_upload_repo and repo_id == self.fail_upload_repo:
                    raise RuntimeError("HTTP 502 Bad Gateway (simulated Stage-2 abort)")
                hub_store[repo_id] = {p.name: p.read_bytes() for p in Path(folder_path).iterdir() if p.is_file()}
                return {"oid": "a" * 40}

            def snapshot_download(self, *, repo_id: str, revision: str = "main", local_dir: str) -> str:
                hub_events.append(("snapshot_download", f"{repo_id}@{revision}"))
                for fn, data in hub_store[repo_id].items():
                    (Path(local_dir) / fn).write_bytes(data)
                return local_dir

            def delete_repo(self, *, repo_id: str, repo_type: str = "model", missing_ok: bool = True) -> None:
                hub_events.append(("delete_repo", repo_id))
                hub_store.pop(repo_id, None)

        mock_hub = _MockHubApi()
        td_hooks: list[dict[str, Any]] = []
        mock_out = tdir / "mock_out_s1"
        live_res = run_live_pack(
            slug="siligemma4_26b_a4b_v2", model_dir=mock_src, out_dir=mock_out, namespace="ahrazzle",
            confirm_paid_run=True, target_repo="ahrazzle/siligemma4-26b-a4b-v2",
            hub_client=mock_hub, prefer_torch=False, env={"HF_JOB_ID": "mock-job-ok", "HF_TOKEN": "tok"},
            teardown_hook=td_hooks.append,
        )
        # 14 packed tensors, 14 stripped (including R4 P2-4 & R5 P2-7 prefixes), 0 orphan scale tensors!
        require(live_res["stripped_tensors"] == 14 and live_res["tensor_count"] == 14 and live_res["sha256sums_entries"] == 5
                and live_res["delivery_mode"] == "stage1_direct_private_target"
                and live_res["stage2_standalone_verify_status"] == "NOT_RUN",
                "MOCK_LIVE_PACK_FAIL", f"unexpected mock pack: {live_res}")
        g4_card_s1 = (mock_out / "README.md").read_text(encoding="utf-8")
        require("Stage-2 standalone verify: NOT_RUN" in g4_card_s1 and "NOT_RUN_IN_STAGE1" in g4_card_s1
                and "Stage-2 standalone verification checked" not in g4_card_s1,
                "R5_P1_1_STAGE1_ONLY_CARD", g4_card_s1)
        _expect_err("R5-52_r5_p2_1_ambiguous_stage1_repo", "AMBIGUOUS_STAGE1_REPO",
                    lambda: run_live_pack(slug="siligemma4_26b_a4b_v2", model_dir=mock_src, out_dir=tdir / "o_ambig",
                                          confirm_paid_run=True, staging_repo="ahrazzle/a-staging", target_repo="ahrazzle/a",
                                          prefer_torch=False, env={"HF_JOB_ID": "j-amb"}))
        require(live_res["architecture"]["eos_token_id"] == 1, "P1_1_EOS_LIST_FAIL", str(live_res["architecture"]))
        require(live_res["hub_staging"]["uploaded"] is True, "P0_2_UPLOAD_MISSING", str(live_res["hub_staging"]))
        s1_arc = mock_out / "siligemma4_26b_a4b_v2.slqw"
        s1_ver = read_and_verify_slqw(s1_arc)
        exp_codecs = {e["name"]: e["codec_id"] for e in s1_ver["manifest"]["tensors"]}
        require(exp_codecs.get("model.layers.0.experts.down_proj.expert_0") == CODEC_ID_MAP["D4_SHIFT256_H64"]
                and exp_codecs.get("model.layers.0.experts.down_proj.expert_1") == CODEC_ID_MAP["D4_SHIFT256_H64"]
                and exp_codecs.get("model.ple.step_counter") == CODEC_ID_MAP["INT64_RAW"]
                and not any(k.endswith(("_weight_scale", "_weight_amax", "_scale_inv", "_scale_2", "_outer_scale_denominator")) for k in exp_codecs),
                "P1_1_P1_2_CODEC_OR_ORPHAN_SCALE_FAIL", str(exp_codecs))
        # Verify exact Inkling NVFP4 _amax 3x & L20 MXFP8 16x ratios survived into .slqw v5!
        _e_by_nm = {e["name"]: e for e in s1_ver["manifest"]["tensors"]}
        _fd_chk = os.open(str(s1_arc), os.O_RDONLY)
        try:
            _, _nv0 = _dequant_slqw_entry_fd(_fd_chk, int(s1_ver["payload_offset"]), _e_by_nm["model.layers.2.mlp.experts.w13_weight.expert_0"])
            _, _nv1 = _dequant_slqw_entry_fd(_fd_chk, int(s1_ver["payload_offset"]), _e_by_nm["model.layers.2.mlp.experts.w13_weight.expert_1"])
            _nv_rat = sum(abs(x) for x in _nv1) / max(sum(abs(x) for x in _nv0), 1e-12)
            require(2.4 <= _nv_rat <= 3.6, "R2_P1_2_AMAX_RATIO", f"got {_nv_rat}")
            _, _mx0 = _dequant_slqw_entry_fd(_fd_chk, int(s1_ver["payload_offset"]), _e_by_nm["model.layers.20.mlp.experts.w13_weight.expert_0"])
            _, _mx1 = _dequant_slqw_entry_fd(_fd_chk, int(s1_ver["payload_offset"]), _e_by_nm["model.layers.20.mlp.experts.w13_weight.expert_1"])
            _mx_rat = sum(abs(x) for x in _mx1) / max(sum(abs(x) for x in _mx0), 1e-12)
            require(13.0 <= _mx_rat <= 19.0, "R2_P1_2_MXFP8_RATIO", f"got {_mx_rat}")
        finally:
            os.close(_fd_chk)

        # R2 P0-1 + P1-4: Real HF Hub cache blobs symlink layout + immediate eviction + escape rejection
        fake_hf_home = tdir / "fake_hf_home"
        fake_blobs = fake_hf_home / "hub" / "models--google--gemma-4-26B-A4B-it" / "blobs"
        fake_snap = fake_hf_home / "hub" / "models--google--gemma-4-26B-A4B-it" / "snapshots" / g4_moe_sp.pinned_sha
        fake_blobs.mkdir(parents=True)
        fake_snap.mkdir(parents=True)
        for src_fn, b_id in (
            ("config.json", "blob_cfg"),
            ("model.safetensors.index.json", "blob_idx"),
            ("model-00001-of-00001.safetensors", "blob_shard0"),
            ("tokenizer.json", "blob_tok"),
        ):
            (fake_blobs / b_id).write_bytes((mock_src / src_fn).read_bytes())
            os.symlink(f"../../blobs/{b_id}", str(fake_snap / src_fn))

        def _mock_hf_dl(*, repo_id: str, revision: str, filename: str, token: str | None = None) -> str:
            cand = fake_snap / filename
            if not (cand.exists() or cand.is_symlink()):
                raise FileNotFoundError(filename)
            return str(cand)

        lp_rem = run_live_pack(
            slug="siligemma4_26b_a4b_v2", model_dir=None, out_dir=tdir / "mock_out_remote", namespace="ahrazzle",
            confirm_paid_run=True, hub_client=mock_hub, prefer_torch=False,
            env={"HF_JOB_ID": "mock-job-remote", "HF_TOKEN": "tok", "HF_HOME": str(fake_hf_home)},
            hf_download_fn=_mock_hf_dl,
        )
        require(
            lp_rem["tensor_count"] == 14 and lp_rem["evicted_remote_shards"] == 1
            and not (fake_snap / "model-00001-of-00001.safetensors").exists()
            and not (fake_snap / "model-00001-of-00001.safetensors").is_symlink()
            and not (fake_blobs / "blob_shard0").exists(),
            "R2_P0_1_P1_4_HF_CACHE_EVICT",
            str(lp_rem),
        )
        outside_p = tdir / "outside_escape.txt"
        outside_p.write_text("outside", encoding="utf-8")
        esc_p = fake_snap / "escape.safetensors"
        os.symlink(str(outside_p), str(esc_p))
        _expect_err("R5-37_p0_1_hf_cache_symlink_escape", "SAFE_OPEN_SYMLINK_ESCAPE",
                    lambda: _resolve_hf_hub_cache_path(esc_p, env={"HF_HOME": str(fake_hf_home)}))

        # R4 P2-2: Stage-1 upload_folder failure MUST preserve staging_repo even if cleanup_staging_repo_on_error=True!
        mock_hub_s1_fail = _MockHubApi(fail_upload_repo="ahrazzle/siligemma4-26b-a4b-v2-s1-timeout")
        s1_fail_hooks: list[dict[str, Any]] = []
        s1_timeout_ok = False
        try:
            run_live_pack(
                slug="siligemma4_26b_a4b_v2", model_dir=mock_src, out_dir=tdir / "mock_out_s1_fail", namespace="ahrazzle",
                confirm_paid_run=True, staging_repo="ahrazzle/siligemma4-26b-a4b-v2-s1-timeout",
                cleanup_staging_repo_on_error=True, hub_client=mock_hub_s1_fail, prefer_torch=False,
                env={"HF_JOB_ID": "mock-job-s1-fail", "HF_TOKEN": "tok"}, teardown_hook=s1_fail_hooks.append,
            )
        except RuntimeError as exc_s1:
            require("HTTP 502" in str(exc_s1), "R4_P2_2_UNEXPECTED", str(exc_s1))
            s1_timeout_ok = True
        require(
            s1_timeout_ok
            and ("delete_repo", "ahrazzle/siligemma4-26b-a4b-v2-s1-timeout") not in hub_events
            and "ahrazzle/siligemma4-26b-a4b-v2-s1-timeout" in hub_store
            and len(s1_fail_hooks) == 1 and s1_fail_hooks[0]["failed"] is True
            and "preserved_staging_repo_after_upload_start:ahrazzle/siligemma4-26b-a4b-v2-s1-timeout" in s1_fail_hooks[0]["events"],
            "R4_P2_2_STAGE1_DELETED",
            f"events={hub_events}, hooks={s1_fail_hooks}",
        )
        r5_results.append({"control": "R5-39_r4_p2_2_preserve_stage1_staging_on_upload_err", "caught_code": "PRESERVED_STAGING_REPO"})

        # R5 P2-3: Stage-2 verify MUST reject Stage-1-only slugs (`hf_job_stage2_flavor=None`) fail-closed!
        _expect_err("R5-53_r5_p2_3_stage2_not_configured", "STAGE2_NOT_CONFIGURED_FOR_SPEC",
                    lambda: run_live_stage2_verify(slug="siligemma4_26b_a4b_v2", model_dir=mock_src, out_dir=mock_out,
                                                   confirm_paid_run=True, prefer_torch=False, env={"HF_JOB_ID": "s2-notspec"}))

        # R5 P1-1: Calibrated positive SQNR gate negative controls (`-0.4683`, `NaN`, `+inf`, `0` tensors, D4* 6.0 floor, card guard)!
        g_neg = evaluate_stage2_sqnr_gate({
            "status": "VERIFIED", "tensors_verified_count": 1, "min_sqnr_db": -0.4683, "mean_sqnr_db": -0.4683,
            "per_tensor": [{"name": "w", "codec": "D4_SHIFT256_H64", "sqnr_db": -0.4683}],
        })
        require(g_neg["status"] == "FAIL" and g_neg["error_code"] == "STAGE2_SQNR_BELOW_THRESHOLD", "R5_P1_1_NEG_SQNR", str(g_neg))
        g_nan = evaluate_stage2_sqnr_gate({
            "status": "VERIFIED", "tensors_verified_count": 1, "min_sqnr_db": float("nan"), "mean_sqnr_db": 15.0,
            "per_tensor": [{"name": "w", "codec": "D4_SHIFT256_H64", "sqnr_db": float("nan")}],
        })
        require(g_nan["status"] == "FAIL" and g_nan["error_code"] == "STAGE2_NONFINITE_METRIC", "R5_P1_1_NAN_SQNR", str(g_nan))
        g_emp = evaluate_stage2_sqnr_gate({"status": "VERIFIED", "tensors_verified_count": 0, "min_sqnr_db": 20.0, "mean_sqnr_db": 20.0, "per_tensor": []})
        require(g_emp["status"] == "FAIL" and g_emp["error_code"] == "STAGE2_SQNR_EMPTY", "R5_P1_1_EMPTY_SQNR", str(g_emp))
        require(
            evaluate_stage2_sqnr_gate({"status": "VERIFIED", "tensors_verified_count": 1, "min_sqnr_db": 5.9, "mean_sqnr_db": 5.9,
                                       "per_tensor": [{"name": "w", "codec": "D4_4D4STAR_H64", "sqnr_db": 5.9}]})["status"] == "FAIL"
            and evaluate_stage2_sqnr_gate({"status": "VERIFIED", "tensors_verified_count": 1, "min_sqnr_db": 6.5, "mean_sqnr_db": 6.5,
                                           "per_tensor": [{"name": "w", "codec": "D4_4D4STAR_H64", "sqnr_db": 6.5}]})["status"] == "PASS",
            "R5_P1_1_D4STAR_FLOOR", "D4* floor mismatch",
        )
        _expect_err("R5-54_r5_p1_1_card_unverified_stage2_claim", "CARD_UNVERIFIED_STAGE2_CLAIM", lambda: render_hf_model_card(
            qwen4_sp, namespace="ahrazzle", repo_name="siliqwen4-v2-b2pro", archive_filename="siliqwen4_v2_b2pro.slqw",
            archive_sha256="a" * 64, archive_bytes=1024, nvml_receipt={}, stage2_verified=True,
            stage2_sqnr_summary={"status": "VERIFIED", "tensors_verified_count": 1, "min_sqnr_db": -0.4683, "mean_sqnr_db": -0.4683,
                                 "per_tensor": [{"name": "w", "codec": "D4_SHIFT256_H64", "sqnr_db": -0.4683}]},
        ))
        # R6 P1-1: Missing-codec negative controls against archive codec_histogram (`MXFP8_G32`, `FP32_RAW`, INT64-only)!
        g_miss_mx = evaluate_stage2_sqnr_gate(
            {
                "status": "VERIFIED", "tensors_verified_count": 3, "min_sqnr_db": 11.5, "mean_sqnr_db": 43.0,
                "per_tensor": [
                    {"name": "d", "codec": "D4_SHIFT256_H64", "sqnr_db": 11.5},
                    {"name": "e", "codec": "E8_H64", "sqnr_db": 20.5},
                    {"name": "n", "codec": "FP32_RAW", "sqnr_db": 99.0},
                ],
            },
            codec_histogram={"D4_SHIFT256_H64": 2, "E8_H64": 1, "MXFP8_G32": 1, "FP32_RAW": 1},
        )
        require(g_miss_mx["status"] == "FAIL" and g_miss_mx["error_code"] == "STAGE2_SQNR_CODEC_COVERAGE_INCOMPLETE" and g_miss_mx["missing_codecs"] == ["MXFP8_G32"],
                "R6_P1_1_MISSING_MXFP8", str(g_miss_mx))
        g_miss_fp32 = evaluate_stage2_sqnr_gate(
            {
                "status": "VERIFIED", "tensors_verified_count": 2, "min_sqnr_db": 11.5, "mean_sqnr_db": 22.0,
                "per_tensor": [
                    {"name": "d", "codec": "D4_SHIFT256_H64", "sqnr_db": 11.5},
                    {"name": "m", "codec": "MXFP8_G32", "sqnr_db": 32.5},
                ],
            },
            codec_histogram={"D4_SHIFT256_H64": 2, "MXFP8_G32": 1, "FP32_RAW": 1},
        )
        require(g_miss_fp32["status"] == "FAIL" and g_miss_fp32["error_code"] == "STAGE2_SQNR_CODEC_COVERAGE_INCOMPLETE" and g_miss_fp32["missing_codecs"] == ["FP32_RAW"],
                "R6_P1_1_MISSING_FP32", str(g_miss_fp32))
        _expect_err("R6-64_r6_p1_1_card_missing_codec_rejected", "CARD_UNVERIFIED_STAGE2_CLAIM", lambda: render_hf_model_card(
            qwen4_sp, namespace="ahrazzle", repo_name="siliqwen4-v2-b2pro", archive_filename="siliqwen4_v2_b2pro.slqw",
            archive_sha256="a" * 64, archive_bytes=1024, nvml_receipt={}, stage2_verified=True,
            stage2_sqnr_summary={
                "status": "VERIFIED", "tensors_verified_count": 2, "min_sqnr_db": 11.5, "mean_sqnr_db": 16.0,
                "per_tensor": [
                    {"name": "d", "codec": "D4_SHIFT256_H64", "sqnr_db": 11.5},
                    {"name": "e", "codec": "E8_H64", "sqnr_db": 20.5},
                ],
            },
            codec_histogram={"D4_SHIFT256_H64": 2, "E8_H64": 1, "MXFP8_G32": 1},
        ))

        # Build realistic zero-mean Qwen4 fixture for Stage-1 -> Stage-2 verify, SQNR floor, and conditional card lifecycle!
        mock_q4_src = tdir / "mock_qwen4_s2"
        mock_q4_src.mkdir()
        (mock_q4_src / "config.json").write_text(json.dumps({
            "model_type": "qwen4_moe", "bos_token_id": 2, "eos_token_id": 1,
            "num_hidden_layers": 40, "hidden_size": 64, "vocab_size": 64,
            "num_experts": 256, "num_experts_per_tok": 8, "moe_intermediate_size": 512,
        }), encoding="utf-8")
        (mock_q4_src / "tokenizer.json").write_text(_mock_tok_json, encoding="utf-8")
        _rq = random.Random(20261205)
        _qe = [_rq.gauss(0.0, 0.12) for _ in range(64 * 64)]
        _qo = [_rq.gauss(0.0, 0.12) for _ in range(64 * 64)]
        _ql = [_rq.gauss(0.0, 0.12) for _ in range(64 * 64)]
        _qm = [_rq.gauss(0.0, 0.12) for _ in range(2 * 64 * 64)]
        _q_ents = [
            ("model.embed_tokens.weight", "F32", [64, 64], struct.pack(f"<{len(_qe)}f", *_qe)),
            ("model.layers.0.self_attn.o_proj.weight", "F32", [64, 64], struct.pack(f"<{len(_qo)}f", *_qo)),
            ("lm_head.weight", "F32", [64, 64], struct.pack(f"<{len(_ql)}f", *_ql)),
            ("model.layers.0.experts.down_proj", "F32", [2, 64, 64], struct.pack(f"<{len(_qm)}f", *_qm)),
            ("model.norm.weight", "F32", [64], b_norm),
        ]
        _qmd: dict[str, Any] = {}
        _qbd = bytearray()
        for _n, _d, _s, _r in _q_ents:
            _o = len(_qbd)
            _qbd.extend(_r)
            _qmd[_n] = {"dtype": _d, "shape": _s, "data_offsets": [_o, len(_qbd)]}
        _qhb = canonical_json_bytes(_qmd)
        (mock_q4_src / "model-00001-of-00001.safetensors").write_bytes(struct.pack("<Q", len(_qhb)) + _qhb + bytes(_qbd))
        (mock_q4_src / "model.safetensors.index.json").write_text(json.dumps({"weight_map": {_n: "model-00001-of-00001.safetensors" for _n, _, _, _ in _q_ents}}), encoding="utf-8")

        mock_q4_out = tdir / "mock_q4_out_s1"
        lp_q4 = run_live_pack(
            slug="siliqwen4_v2_b2pro", model_dir=mock_q4_src, out_dir=mock_q4_out, namespace="ahrazzle",
            confirm_paid_run=True, staging_repo="ahrazzle/siliqwen4-v2-b2pro-staging",
            hub_client=mock_hub, prefer_torch=False, env={"HF_JOB_ID": "mock-q4-s1", "HF_TOKEN": "tok"},
        )
        q4_card_s1 = (mock_q4_out / "README.md").read_text(encoding="utf-8")
        require(lp_q4["delivery_mode"] == "stage1_plus_stage2_promote" and "Stage-2 standalone verify: PENDING_STAGE2" in q4_card_s1
                and "NOT_RUN_IN_STAGE1" in q4_card_s1 and "Stage-2 standalone verification checked" not in q4_card_s1,
                "R5_P1_1_Q4_S1_CARD", q4_card_s1)

        # R5 P1-1 End-to-End Corrupted `-dB` Archive Negative Control: MUST return FAIL receipt, NOT promote target, PRESERVE staging_repo!
        mock_q4_neg = tdir / "mock_qwen4_corrupt"
        mock_q4_neg.mkdir()
        (mock_q4_neg / "config.json").write_bytes((mock_q4_src / "config.json").read_bytes())
        (mock_q4_neg / "tokenizer.json").write_bytes((mock_q4_src / "tokenizer.json").read_bytes())
        _qn_ents = [
            ("model.embed_tokens.weight", "F32", [64, 64], struct.pack(f"<{len(_qe)}f", *[-x for x in _qe])),
            ("model.layers.0.self_attn.o_proj.weight", "F32", [64, 64], struct.pack(f"<{len(_qo)}f", *[-x for x in _qo])),
            ("lm_head.weight", "F32", [64, 64], struct.pack(f"<{len(_ql)}f", *[-x for x in _ql])),
            ("model.layers.0.experts.down_proj", "F32", [2, 64, 64], struct.pack(f"<{len(_qm)}f", *[-x for x in _qm])),
            ("model.norm.weight", "F32", [64], b_norm),
        ]
        _qnmd: dict[str, Any] = {}
        _qnbd = bytearray()
        for _n, _d, _s, _r in _qn_ents:
            _o = len(_qnbd)
            _qnbd.extend(_r)
            _qnmd[_n] = {"dtype": _d, "shape": _s, "data_offsets": [_o, len(_qnbd)]}
        _qnhb = canonical_json_bytes(_qnmd)
        (mock_q4_neg / "model-00001-of-00001.safetensors").write_bytes(struct.pack("<Q", len(_qnhb)) + _qnhb + bytes(_qnbd))
        (mock_q4_neg / "model.safetensors.index.json").write_text(json.dumps({"weight_map": {_n: "model-00001-of-00001.safetensors" for _n, _, _, _ in _qn_ents}}), encoding="utf-8")
        run_live_pack(
            slug="siliqwen4_v2_b2pro", model_dir=mock_q4_neg, out_dir=tdir / "mock_q4_corrupt_s1", namespace="ahrazzle",
            confirm_paid_run=True, staging_repo="ahrazzle/siliqwen4-corrupt-staging",
            hub_client=mock_hub, prefer_torch=False, env={"HF_JOB_ID": "q4-corrupt-s1", "HF_TOKEN": "tok"},
        )
        q4_corrupt_s2_dir = tdir / "mock_q4_corrupt_s2"
        q4_corrupt_hooks: list[dict[str, Any]] = []
        _expect_err("R5-55_r5_p1_1_corrupt_neg_sqnr_blocks_promote", "STAGE2_SQNR_BELOW_THRESHOLD", lambda: run_live_stage2_verify(
            slug="siliqwen4_v2_b2pro", model_dir=mock_q4_src, out_dir=q4_corrupt_s2_dir, namespace="ahrazzle",
            confirm_paid_run=True, staging_repo="ahrazzle/siliqwen4-corrupt-staging",
            staging_revision="a" * 40, target_repo="ahrazzle/siliqwen4-corrupt-target",
            cleanup_staging_repo=True, hub_client=mock_hub, prefer_torch=False,
            env={"HF_JOB_ID": "q4-corrupt-s2", "HF_TOKEN": "tok", "HF_JOB_FLAVOR": "cpu-basic"},
            teardown_hook=q4_corrupt_hooks.append,
        ))
        fail_s2_disk = json.loads((q4_corrupt_s2_dir / "stage2_verify_receipt.json").read_text(encoding="utf-8"))
        require(
            fail_s2_disk["status"] == "FAIL" and fail_s2_disk["zeroshot_dequant_sqnr"]["min_sqnr_db"] < 0.0
            and "ahrazzle/siliqwen4-corrupt-target" not in hub_store
            and "ahrazzle/siliqwen4-corrupt-staging" in hub_store
            and ("delete_repo", "ahrazzle/siliqwen4-corrupt-staging") not in hub_events
            and len(q4_corrupt_hooks) == 1 and q4_corrupt_hooks[0]["failed"] is True
            and q4_corrupt_hooks[0].get("preserved_staging_repo") == "ahrazzle/siliqwen4-corrupt-staging",
            "R5_P1_1_CORRUPT_ARCHIVE_PROMOTED",
            f"rec={fail_s2_disk}, events={hub_events}",
        )
        q4_skip_dir = tdir / "mock_q4_skip"
        _expect_err("R5-56_r5_p1_1_skip_sqnr_blocks_promote", "STAGE2_SQNR_REQUIRED_FOR_PROMOTION", lambda: run_live_stage2_verify(
            slug="siliqwen4_v2_b2pro", model_dir=mock_q4_src, out_dir=q4_skip_dir, namespace="ahrazzle",
            confirm_paid_run=True, staging_repo="ahrazzle/siliqwen4-v2-b2pro-staging",
            staging_revision="a" * 40, target_repo="ahrazzle/siliqwen4-v2-b2pro",
            verify_upstream_sqnr=False, hub_client=mock_hub, prefer_torch=False,
            env={"HF_JOB_ID": "q4-skip", "HF_TOKEN": "tok", "HF_JOB_FLAVOR": "cpu-basic"},
        ))
        # R6 P2-1: `--skip-upstream-sqnr` refusal MUST write clean local FAIL receipt!
        skip_s2_disk = json.loads((q4_skip_dir / "stage2_verify_receipt.json").read_text(encoding="utf-8"))
        require(
            skip_s2_disk["status"] == "FAIL"
            and skip_s2_disk["error_code"] == "STAGE2_SQNR_REQUIRED_FOR_PROMOTION"
            and skip_s2_disk["sqnr_gate"]["status"] == "FAIL"
            and skip_s2_disk["hub_upload"]["uploaded"] is False,
            "R6_P2_1_SKIP_SQNR_RECEIPT",
            str(skip_s2_disk),
        )
        # R6 P2-3: Missing Stage-1 verification_receipt.json MUST fail closed even when >= 5 SHA256SUMS entries exist!
        no_s1_d = tdir / "mock_q4_no_s1rec"
        no_s1_d.mkdir()
        for _fp in mock_q4_out.iterdir():
            if _fp.is_file() and _fp.name not in ("verification_receipt.json", "SHA256SUMS"):
                (no_s1_d / _fp.name).write_bytes(_fp.read_bytes())
        (no_s1_d / "extra_decoy.txt").write_text("decoy\n", encoding="utf-8")
        (no_s1_d / "SHA256SUMS").write_text(
            "".join(f"{hashlib.sha256((no_s1_d / fn).read_bytes()).hexdigest()}  {fn}\n" for fn in sorted(p.name for p in no_s1_d.iterdir() if p.is_file() and p.name != "SHA256SUMS")),
            encoding="utf-8",
        )
        _expect_err("R6-65_r6_p2_3_missing_stage1_receipt_rejected", "STAGE2_MISSING_STAGE1_RECEIPT", lambda: run_live_stage2_verify(
            slug="siliqwen4_v2_b2pro", model_dir=mock_q4_src, out_dir=no_s1_d, namespace="ahrazzle",
            confirm_paid_run=True, target_repo="ahrazzle/q4-nos1rec-target",
            hub_client=mock_hub, prefer_torch=False,
            env={"HF_JOB_ID": "q4-nos1rec", "HF_TOKEN": "tok", "HF_JOB_FLAVOR": "cpu-basic"},
        ))
        require("ahrazzle/q4-nos1rec-target" not in hub_store, "R6_P2_3_PROMOTED", "promoted without s1 receipt")

        # R6 P1-1 End-to-End 2-Shard >4M MXFP8_G32 Regression Test (corrupt FAIL + staging preserved, clean PASS + single-shard disk eviction)!
        r6_up_d = tdir / "r6_4m_up"
        r6_up_d.mkdir()
        (r6_up_d / "config.json").write_bytes((mock_q4_src / "config.json").read_bytes())
        (r6_up_d / "tokenizer.json").write_bytes((mock_q4_src / "tokenizer.json").read_bytes())
        _r6r = random.Random(20261206)
        _r6_rf = [_r6r.gauss(0.0, 0.25) for _ in range(256)]
        _r6_rf16 = struct.pack("<256e", *_r6_rf)
        _r6_rf16_v = list(struct.unpack("<256e", _r6_rf16))
        _r6_rows = 16000  # 16000 * 256 = 4,096,000 > 4,000,000 elems!
        _sha_ents = [
            ("model.layers.0.experts.down_proj", "F32", [2, 64, 64], struct.pack(f"<{len(_qm)}f", *_qm)),
            ("model.layers.0.self_attn.o_proj.weight", "F32", [64, 64], struct.pack(f"<{len(_qo)}f", *_qo)),
            ("model.norm.weight", "F32", [64], b_norm),
        ]
        _sha_m: dict[str, Any] = {}
        _sha_b = bytearray()
        for _n, _d, _s, _r in _sha_ents:
            _o = len(_sha_b)
            _sha_b.extend(_r)
            _sha_m[_n] = {"dtype": _d, "shape": _s, "data_offsets": [_o, len(_sha_b)]}
        _sha_hb = canonical_json_bytes(_sha_m)
        (r6_up_d / "model-00001-of-00002.safetensors").write_bytes(struct.pack("<Q", len(_sha_hb)) + _sha_hb + bytes(_sha_b))
        _shb_raw = _r6_rf16 * _r6_rows
        _shb_hb = canonical_json_bytes({"model.embed_tokens.weight": {"dtype": "F16", "shape": [_r6_rows, 256], "data_offsets": [0, len(_shb_raw)]}})
        (r6_up_d / "model-00002-of-00002.safetensors").write_bytes(struct.pack("<Q", len(_shb_hb)) + _shb_hb + _shb_raw)
        (r6_up_d / "model.safetensors.index.json").write_text(json.dumps({"weight_map": {
            "model.layers.0.experts.down_proj": "model-00001-of-00002.safetensors",
            "model.layers.0.self_attn.o_proj.weight": "model-00001-of-00002.safetensors",
            "model.norm.weight": "model-00001-of-00002.safetensors",
            "model.embed_tokens.weight": "model-00002-of-00002.safetensors",
        }}), encoding="utf-8")
        _r6_d4_0 = b"".join(_pack_d4_group(_qm[i : i + 64], codebook=_D4_SHIFT256, mults=(0.55, 0.75, 1.00), bits6=False) for i in range(0, 4096, 64))
        _r6_d4_1 = b"".join(_pack_d4_group(_qm[4096 + i : 4096 + i + 64], codebook=_D4_SHIFT256, mults=(0.55, 0.75, 1.00), bits6=False) for i in range(0, 4096, 64))
        _r6_e8_0 = b"".join(_pack_e8_64(_qo[i : i + 64]) for i in range(0, 4096, 64))
        _r6_mx_ok = _pack_mxfp8_g32(_r6_rf16_v)
        _r6_mx_bad = _pack_mxfp8_g32([-x for x in _r6_rf16_v])

        def _stage_r6_4m(repo_id: str, sdir: Path, *, corrupt_mx: bool) -> None:
            sdir.mkdir(parents=True, exist_ok=True)
            _pay = bytearray()
            _tm: list[dict[str, Any]] = []
            for _nm, _cid, _sh, _tb in (
                ("model.layers.0.experts.down_proj.expert_0", CODEC_ID_MAP["D4_SHIFT256_H64"], [64, 64], _r6_d4_0),
                ("model.layers.0.experts.down_proj.expert_1", CODEC_ID_MAP["D4_SHIFT256_H64"], [64, 64], _r6_d4_1),
                ("model.layers.0.self_attn.o_proj.weight", CODEC_ID_MAP["E8_H64"], [64, 64], _r6_e8_0),
                ("model.norm.weight", CODEC_ID_MAP["FP32_RAW"], [64], b_norm),
                ("model.embed_tokens.weight", CODEC_ID_MAP["MXFP8_G32"], [_r6_rows, 256], (_r6_mx_bad if corrupt_mx else _r6_mx_ok) * _r6_rows),
            ):
                _pd = (-len(_pay)) & 63
                if _pd:
                    _pay.extend(b"\x00" * _pd)
                _tm.append({"name": _nm, "offset": len(_pay), "nbytes": len(_tb), "codec_id": _cid, "shape": _sh})
                _pay.extend(_tb)
            _ap = sdir / "siliqwen4_v2_b2pro.slqw"
            write_slqw_v4_or_v5(_ap, bytes(_pay), _tm, qwen4_sp, version=SLQW_VERSION_V5)
            (sdir / "config.json").write_bytes((r6_up_d / "config.json").read_bytes())
            (sdir / "NOTICE_UPSTREAM_LICENSE.txt").write_text("Apache-2.0\n", encoding="utf-8")
            (sdir / "README.md").write_text("# Pending\n", encoding="utf-8")
            (sdir / "verification_receipt.json").write_text(json.dumps({
                "slug": qwen4_sp.slug, "base_model": qwen4_sp.repo_id, "base_model_sha": qwen4_sp.pinned_sha,
                "archive_sha256": hashlib.sha256(_ap.read_bytes()).hexdigest(),
            }, sort_keys=True), encoding="utf-8")
            (sdir / "SHA256SUMS").write_text(
                "".join(f"{hashlib.sha256((sdir / fn).read_bytes()).hexdigest()}  {fn}\n" for fn in sorted(p.name for p in sdir.iterdir() if p.is_file() and p.name != "SHA256SUMS")),
                encoding="utf-8",
            )
            mock_hub.create_repo(repo_id=repo_id, repo_type="model", private=True, exist_ok=True)
            mock_hub.upload_folder(repo_id=repo_id, repo_type="model", folder_path=str(sdir), commit_message="stage r6 4m")

        _stage_r6_4m("ahrazzle/q4-4m-corrupt-staging", tdir / "r6_4m_bad_s1", corrupt_mx=True)
        _stage_r6_4m("ahrazzle/q4-4m-clean-staging", tdir / "r6_4m_ok_s1", corrupt_mx=False)

        r6_cache = tdir / "r6_hf_cache"
        r6_cache.mkdir()
        r6_max_res = [0]
        def _r6_dl(*, repo_id: str, revision: str, filename: str, token: str | None = None) -> str:
            dst = r6_cache / filename
            dst.write_bytes((r6_up_d / filename).read_bytes())
            rc = sum(1 for p in r6_cache.iterdir() if p.is_file() and p.name.endswith(".safetensors"))
            if rc > r6_max_res[0]:
                r6_max_res[0] = rc
            return str(dst)

        r6_bad_s2 = tdir / "r6_4m_bad_s2"
        r6_bad_hooks: list[dict[str, Any]] = []
        _expect_err("R6-66_r6_p1_1_corrupt_4m_mxfp8_multishard_fail", "STAGE2_SQNR_BELOW_THRESHOLD", lambda: run_live_stage2_verify(
            slug="siliqwen4_v2_b2pro", model_dir=None, out_dir=r6_bad_s2, namespace="ahrazzle",
            confirm_paid_run=True, staging_repo="ahrazzle/q4-4m-corrupt-staging",
            staging_revision="d" * 40, target_repo="ahrazzle/q4-4m-corrupt-target",
            cleanup_staging_repo=True, hub_client=mock_hub, hf_download_fn=_r6_dl, prefer_torch=False,
            env={"HF_JOB_ID": "r6-bad-s2", "HF_TOKEN": "tok", "HF_JOB_FLAVOR": "cpu-basic", "HF_HUB_CACHE": str(r6_cache)},
            teardown_hook=r6_bad_hooks.append,
        ))
        r6_bad_rec = json.loads((r6_bad_s2 / "stage2_verify_receipt.json").read_text(encoding="utf-8"))
        r6_mx_b = next(e for e in r6_bad_rec["zeroshot_dequant_sqnr"]["per_tensor"] if e["name"] == "model.embed_tokens.weight")
        require(
            r6_bad_rec["status"] == "FAIL"
            and r6_bad_rec["sqnr_gate"]["codecs_covered"] == ["D4_SHIFT256_H64", "E8_H64", "FP32_RAW", "MXFP8_G32"]
            and r6_mx_b["sqnr_db"] < 0.0 and r6_mx_b["sampling_mode"] == "strided_first_mid_last"
            and r6_mx_b["sampled_elems"] <= 1_000_000 and len(r6_mx_b["sampled_row_ranges"]) == 3
            and r6_max_res[0] <= 1
            and "ahrazzle/q4-4m-corrupt-target" not in hub_store
            and "ahrazzle/q4-4m-corrupt-staging" in hub_store
            and ("delete_repo", "ahrazzle/q4-4m-corrupt-staging") not in hub_events
            and len(r6_bad_hooks) == 1 and r6_bad_hooks[0]["failed"] is True,
            "R6_P1_1_CORRUPT_4M_MXFP8_MISSED",
            f"rec={r6_bad_rec}",
        )
        r6_max_res[0] = 0
        r6_ok_s2 = tdir / "r6_4m_ok_s2"
        r6_ok_res = run_live_stage2_verify(
            slug="siliqwen4_v2_b2pro", model_dir=None, out_dir=r6_ok_s2, namespace="ahrazzle",
            confirm_paid_run=True, staging_repo="ahrazzle/q4-4m-clean-staging",
            staging_revision="e" * 40, target_repo="ahrazzle/q4-4m-clean-target",
            cleanup_staging_repo=True, hub_client=mock_hub, hf_download_fn=_r6_dl, prefer_torch=False,
            env={"HF_JOB_ID": "r6-ok-s2", "HF_TOKEN": "tok", "HF_JOB_FLAVOR": "cpu-basic", "HF_HUB_CACHE": str(r6_cache)},
        )
        require(
            r6_ok_res["status"] == "PASS"
            and r6_ok_res["sqnr_gate"]["codecs_covered"] == ["D4_SHIFT256_H64", "E8_H64", "FP32_RAW", "MXFP8_G32"]
            and r6_ok_res["zeroshot_dequant_sqnr"]["remote_ref_shards_checked"] == ["model-00001-of-00002.safetensors", "model-00002-of-00002.safetensors"]
            and r6_ok_res["zeroshot_dequant_sqnr"]["evicted_remote_ref_shards"] >= 2
            and r6_max_res[0] <= 1
            and "ahrazzle/q4-4m-clean-target" in hub_store
            and ("delete_repo", "ahrazzle/q4-4m-clean-staging") in hub_events,
            "R6_P1_1_CLEAN_4M_MULTISHARD_FAIL",
            str(r6_ok_res),
        )
        _expect_err("R5-57_r5_p2_2_unpinned_staging_rev_none", "UNPINNED_STAGING_REVISION", lambda: run_live_stage2_verify(
            slug="siliqwen4_v2_b2pro", model_dir=mock_q4_src, out_dir=tdir / "mock_q4_unpin", namespace="ahrazzle",
            confirm_paid_run=True, staging_repo="ahrazzle/siliqwen4-v2-b2pro-staging",
            staging_revision=None, target_repo="ahrazzle/siliqwen4-v2-b2pro",
            hub_client=mock_hub, prefer_torch=False, env={"HF_JOB_ID": "q4-unpin", "HF_TOKEN": "tok"},
        ))
        _expect_err("R5-58_r5_p2_2_unpinned_staging_rev_main", "UNPINNED_STAGING_REVISION", lambda: run_live_stage2_verify(
            slug="siliqwen4_v2_b2pro", model_dir=mock_q4_src, out_dir=tdir / "mock_q4_main", namespace="ahrazzle",
            confirm_paid_run=True, staging_repo="ahrazzle/siliqwen4-v2-b2pro-staging",
            staging_revision="main", target_repo="ahrazzle/siliqwen4-v2-b2pro",
            hub_client=mock_hub, prefer_torch=False, env={"HF_JOB_ID": "q4-main", "HF_TOKEN": "tok"},
        ))

        # R2 P0-2 + R4 P1-1: Stage-2 cpu-basic failure (simulated HTTP 502) MUST preserve Stage-1 staging_repo!
        mock_hub_fail = _MockHubApi(fail_upload_repo="ahrazzle/siliqwen4-v2-b2pro")
        s2_fail_hooks: list[dict[str, Any]] = []
        s2_abort_ok = False
        try:
            run_live_stage2_verify(
                slug="siliqwen4_v2_b2pro", model_dir=mock_q4_src, out_dir=tdir / "mock_out_s2_abort", namespace="ahrazzle",
                confirm_paid_run=True, staging_repo="ahrazzle/siliqwen4-v2-b2pro-staging",
                staging_revision="a" * 40, target_repo="ahrazzle/siliqwen4-v2-b2pro",
                cleanup_staging_repo=True, hub_client=mock_hub_fail, prefer_torch=False,
                env={"HF_JOB_ID": "mock-job-s2-fail", "HF_TOKEN": "tok", "HF_JOB_FLAVOR": "cpu-basic"},
                teardown_hook=s2_fail_hooks.append,
            )
        except RuntimeError as exc_ab:
            require("HTTP 502" in str(exc_ab), "R2_P0_2_UNEXPECTED", str(exc_ab))
            s2_abort_ok = True
        require(
            s2_abort_ok
            and ("delete_repo", "ahrazzle/siliqwen4-v2-b2pro-staging") not in hub_events
            and "ahrazzle/siliqwen4-v2-b2pro-staging" in hub_store
            and len(s2_fail_hooks) == 1 and s2_fail_hooks[0]["failed"] is True
            and s2_fail_hooks[0].get("preserved_staging_repo") == "ahrazzle/siliqwen4-v2-b2pro-staging",
            "R2_P0_2_STAGING_REPO_DELETED_ON_ABORT",
            f"events={hub_events}, hooks={s2_fail_hooks}",
        )
        r5_results.append({"control": "R5-38_p0_2_preserve_staging_repo_on_s2_abort", "caught_code": "PRESERVED_STAGING_REPO"})

        # R4 P1-1 + R5 P1-1: Honest cpu-basic Stage-2 verify + calibrated SQNR floor + conditional card upgrade + safe promotion!
        mock_out_s2 = tdir / "mock_out_s2_fresh"
        s2_hooks: list[dict[str, Any]] = []
        s2_res = run_live_stage2_verify(
            slug="siliqwen4_v2_b2pro", model_dir=mock_q4_src, out_dir=mock_out_s2, namespace="ahrazzle",
            confirm_paid_run=True, staging_repo="ahrazzle/siliqwen4-v2-b2pro-staging",
            staging_revision="a" * 40, target_repo="ahrazzle/siliqwen4-v2-b2pro",
            cleanup_staging_repo=True, hub_client=mock_hub, prefer_torch=False,
            env={"HF_JOB_ID": "mock-job-s2", "HF_TOKEN": "tok", "HF_JOB_FLAVOR": "cpu-basic"},
            teardown_hook=s2_hooks.append,
        )
        require(
            s2_res["status"] == "PASS"
            and s2_res["stage2_mode"] == "cpu_verify_sqnr_promote"
            and s2_res["stage2_hardware_flavor"] == "cpu-basic"
            and s2_res["real_causal_lm_nll_ppl_status"] == "NOT_RUN_IN_STAGE2"
            and s2_res["lora_k1_recovery_status"] == "NOT_RUN_IN_STAGE2"
            and s2_res["pulled_from_staging_repo"] == "ahrazzle/siliqwen4-v2-b2pro-staging"
            and s2_res["staging_revision"] == "a" * 40
            and s2_res["manifest_integrity"]["status"] == "PASS"
            and s2_res["zeroshot_dequant_sqnr"]["status"] == "VERIFIED"
            and s2_res["zeroshot_dequant_sqnr"]["tensors_verified_count"] >= 3
            and s2_res["sqnr_gate"]["status"] == "PASS"
            and math.isfinite(s2_res["zeroshot_dequant_sqnr"]["min_sqnr_db"])
            and s2_res["zeroshot_dequant_sqnr"]["min_sqnr_db"] >= STAGE2_CODEC_MIN_SQNR_DB["D4_SHIFT256_H64"]
            and s2_res["zeroshot_dequant_sqnr"]["mean_sqnr_db"] >= 10.0
            and (mock_out_s2 / "stage2_verify_receipt.json").is_file()
            and not (mock_out_s2 / "lora_k1_recovery.safetensors").exists()
            and ("delete_repo", "ahrazzle/siliqwen4-v2-b2pro-staging") in hub_events,
            "MOCK_STAGE2_FAIL",
            f"unexpected stage2: {s2_res}, events={hub_events}",
        )
        q4_card_s2 = (mock_out_s2 / "README.md").read_text(encoding="utf-8")
        require(
            q4_card_s2 != q4_card_s1 and q4_card_s2 != g4_card_s1
            and "Stage-2 standalone verification checked" in q4_card_s2
            and "NOT_RUN_IN_STAGE2" in q4_card_s2 and "PENDING_STAGE2" not in q4_card_s2,
            "R5_P1_1_Q4_S2_CARD",
            q4_card_s2,
        )
        _expect_err("R5-29_live_stage2_verify_spend_guard", "LIVE_SPEND_GUARD_BLOCKED",
                    lambda: run_live_stage2_verify(slug="siliqwen4_v2_b2pro", model_dir=mock_q4_src, out_dir=mock_out_s2, confirm_paid_run=True, env={}))

        # R4 P2-5: Stage-2 checks `safetensors` alongside `torch` and falls back cleanly to stdlib_cpu when absent!
        _saved_st_m = sys.modules.get("safetensors", ...)
        try:
            sys.modules["safetensors"] = None  # type: ignore[assignment]
            require(_can_use_torch_safetensors(True) is False, "R4_P2_5_CAN_USE", "must reject missing safetensors")
            s2_nost = run_live_stage2_verify(
                slug="siliqwen4_v2_b2pro", model_dir=mock_q4_src, out_dir=mock_q4_out, namespace="ahrazzle",
                confirm_paid_run=True, prefer_torch=True, device="cpu",
                env={"HF_JOB_ID": "mock-s2-nost", "HF_JOB_FLAVOR": "cpu-basic"},
            )
            require(s2_nost["status"] == "PASS" and s2_nost["zeroshot_dequant_sqnr"]["backend"] == "stdlib_cpu", "R4_P2_5_FALLBACK", str(s2_nost))
        finally:
            if _saved_st_m is ...:
                sys.modules.pop("safetensors", None)
            else:
                sys.modules["safetensors"] = _saved_st_m

        # R4 P1-1 fail-closed: missing upstream ref -> STAGE2_UPSTREAM_REF_UNAVAILABLE
        no_ref_src = tdir / "no_ref_src"
        no_ref_src.mkdir()
        (no_ref_src / "config.json").write_bytes((mock_q4_src / "config.json").read_bytes())
        _expect_err("R5-40_r4_p1_1_missing_upstream_ref", "STAGE2_UPSTREAM_REF_UNAVAILABLE",
                    lambda: run_live_stage2_verify(slug="siliqwen4_v2_b2pro", model_dir=no_ref_src, out_dir=mock_q4_out, confirm_paid_run=True, prefer_torch=False, env={"HF_JOB_ID": "j-noref"}))

        # R5 P2-8(A): Manifest audit rejects truncated nbytes(shape) & overlapping payload spans fail-closed!
        q4_v_man = read_and_verify_slqw(mock_q4_out / "siliqwen4_v2_b2pro.slqw")
        bad_nb_m = {"tensors": [dict(e) for e in q4_v_man["manifest"]["tensors"]]}
        bad_nb_m["tensors"][0]["nbytes"] = max(1, int(bad_nb_m["tensors"][0]["nbytes"]) - 1)
        _expect_err("R5-59_r5_p2_8_manifest_nbytes_mismatch", "STAGE2_MANIFEST_NBYTES_MISMATCH",
                    lambda: _verify_slqw_manifest_integrity(bad_nb_m, q4_v_man, qwen4_sp))
        bad_ov_m = {"tensors": [dict(e) for e in q4_v_man["manifest"]["tensors"]]}
        if len(bad_ov_m["tensors"]) >= 2:
            bad_ov_m["tensors"][1]["offset"] = int(bad_ov_m["tensors"][0]["offset"])
        _expect_err("R5-60_r5_p2_8_manifest_overlap", "STAGE2_MANIFEST_OVERLAP",
                    lambda: _verify_slqw_manifest_integrity(bad_ov_m, q4_v_man, qwen4_sp))

        # R4 P2-6: LoRA sidecar contract rejects lm_head & embed_tokens (matches Slqw4NativeRuntime._linear_packed)
        require(validate_lora_sidecar_contract(["model.layers.0.self_attn.o_proj.weight"], s1_ver["manifest"]["tensors"])["status"] == "PASS", "R4_P2_6_LORA_OK", "valid target rejected")
        _expect_err("R5-47_r4_p2_6_lora_lmhead_rejected", "LORA_UNSUPPORTED_TARGET",
                    lambda: validate_lora_sidecar_contract(["lm_head.weight"], s1_ver["manifest"]["tensors"]))
        _expect_err("R5-48_r4_p2_6_lora_embed_rejected", "LORA_UNSUPPORTED_TARGET",
                    lambda: validate_lora_sidecar_contract(["model.embed_tokens.weight"], s1_ver["manifest"]["tensors"]))

        def _mk_st(p_st: Path, ents: list[tuple[str, str, list[int], bytes]]) -> None:
            md_l: dict[str, Any] = {}
            bd_l = bytearray()
            for n_l, d_l, s_l, r_l in ents:
                o_l = len(bd_l)
                bd_l.extend(r_l)
                md_l[n_l] = {"dtype": d_l, "shape": s_l, "data_offsets": [o_l, len(bd_l)]}
            hb_l = canonical_json_bytes(md_l)
            p_st.write_bytes(struct.pack("<Q", len(hb_l)) + hb_l + bytes(bd_l))

        # R4 P1-2: Synthetic 2-shard `model.safetensors.index.json` cross-shard scale resolution + dequant parity + remote HF cache eviction!
        b_mx_blk_cs = bytes([0x21] * (1 * 4 * 2 * 16))
        b_mx_sc_cs = bytes([126] * (1 * 4 * 2))
        b_f8_rev_cs = bytes([0x38 + ((i * 3) % 8) for i in range(256)])
        b_scinv_rev_cs = struct.pack("<4f", 0.5, 1.5, 0.75, 1.25)
        cs_s1_e = [
            ("model.layers.0.self_attn.q_proj.weight", "F8_E4M3", [4, 64], b_f8),
            ("model.layers.1.mlp.experts.gate_up_proj_blocks", "U8", [1, 4, 2, 16], b_mx_blk_cs),
            ("model.layers.2.mlp.experts.w13_weight", "U8", [2, 4, 32], b_nv_w),
            ("model.layers.1.self_attn.k_proj.weight_scale_inv", "F32", [2, 2], b_scinv_rev_cs),
        ]
        cs_s2_e = [
            ("model.layers.0.self_attn.q_proj.weight_scale_inv", "F32", [2, 2], b_scinv_2d),
            ("model.layers.1.mlp.experts.gate_up_proj_scales", "U8", [1, 4, 2], b_mx_sc_cs),
            ("model.layers.2.mlp.experts.w13_weight_scale", "F8_E4M3", [2, 4, 4], b_nv_sc),
            ("model.layers.2.mlp.experts.w13_weight_amax", "F32", [2], b_nv_amax),
            ("model.layers.2.mlp.experts.w13_weight_outer_scale_denominator", "F32", [1], b_nv_od),
            ("model.layers.1.self_attn.k_proj.weight", "F8_E4M3", [4, 64], b_f8_rev_cs),
        ]
        cs_ref_d, cs_2sh_d = tdir / "cs_ref", tdir / "cs_2sh"
        cs_ref_d.mkdir(); cs_2sh_d.mkdir()
        (cs_ref_d / "config.json").write_bytes((mock_src / "config.json").read_bytes())
        (cs_2sh_d / "config.json").write_bytes((mock_src / "config.json").read_bytes())
        _mk_st(cs_ref_d / "model-00001-of-00001.safetensors", cs_s1_e + cs_s2_e)
        _mk_st(cs_2sh_d / "model-00001-of-00002.safetensors", cs_s1_e)
        _mk_st(cs_2sh_d / "model-00002-of-00002.safetensors", cs_s2_e)
        cs_wm_d = {
            **{n_: "model-00001-of-00002.safetensors" for n_, _, _, _ in cs_s1_e},
            **{n_: "model-00002-of-00002.safetensors" for n_, _, _, _ in cs_s2_e},
        }
        (cs_2sh_d / "model.safetensors.index.json").write_text(json.dumps({"weight_map": cs_wm_d}), encoding="utf-8")
        r_cs_ref = run_live_pack(slug="siligemma4_26b_a4b_v2", model_dir=cs_ref_d, out_dir=tdir / "cs_out_r", confirm_paid_run=True, prefer_torch=False, env={"HF_JOB_ID": "cs-r"})
        r_cs_2sh = run_live_pack(slug="siligemma4_26b_a4b_v2", model_dir=cs_2sh_d, out_dir=tdir / "cs_out_2", confirm_paid_run=True, prefer_torch=False, env={"HF_JOB_ID": "cs-2"})
        require(r_cs_2sh["tensor_count"] == r_cs_ref["tensor_count"] == 5 and r_cs_2sh["cross_shard_scales_resolved"] == 6,
                "R4_P1_2_CS_COUNT", f"{r_cs_2sh} vs {r_cs_ref}")
        # Verify exact dequantized values across all 5 tensors match single-shard reference!
        v_cs_ref = read_and_verify_slqw(tdir / "cs_out_r" / "siligemma4_26b_a4b_v2.slqw")
        v_cs_2sh = read_and_verify_slqw(tdir / "cs_out_2" / "siligemma4_26b_a4b_v2.slqw")
        e_ref_m = {e["name"]: e for e in v_cs_ref["manifest"]["tensors"]}
        e_2sh_m = {e["name"]: e for e in v_cs_2sh["manifest"]["tensors"]}
        require(sorted(e_ref_m.keys()) == sorted(e_2sh_m.keys()), "R4_P1_2_CS_KEYS", "key mismatch")
        fd_r_cs = os.open(str(tdir / "cs_out_r" / "siligemma4_26b_a4b_v2.slqw"), os.O_RDONLY)
        fd_2_cs = os.open(str(tdir / "cs_out_2" / "siligemma4_26b_a4b_v2.slqw"), os.O_RDONLY)
        try:
            for k_c in sorted(e_ref_m.keys()):
                require(
                    _dequant_slqw_entry_fd(fd_r_cs, int(v_cs_ref["payload_offset"]), e_ref_m[k_c])
                    == _dequant_slqw_entry_fd(fd_2_cs, int(v_cs_2sh["payload_offset"]), e_2sh_m[k_c]),
                    "R4_P1_2_CS_DEQUANT_PARITY",
                    k_c,
                )
        finally:
            os.close(fd_r_cs); os.close(fd_2_cs)

        # Remote HF cache 2-shard cross-shard resolution + clean eviction!
        cs_hf_h = tdir / "cs_hf_home"
        cs_blb = cs_hf_h / "hub" / "models--google--gemma-4-26B-A4B-it" / "blobs"
        cs_snp = cs_hf_h / "hub" / "models--google--gemma-4-26B-A4B-it" / "snapshots" / g4_moe_sp.pinned_sha
        cs_blb.mkdir(parents=True); cs_snp.mkdir(parents=True)
        cs_bytes_m = {fn_: (cs_2sh_d / fn_).read_bytes() for fn_ in ("config.json", "model.safetensors.index.json", "model-00001-of-00002.safetensors", "model-00002-of-00002.safetensors")}
        cs_dl_n = [0]
        def _cs_dl_f(*, repo_id: str, revision: str, filename: str, token: str | None = None) -> str:
            cs_dl_n[0] += 1
            bn = f"blob_{filename.replace('.', '_')}_{cs_dl_n[0]}"
            (cs_blb / bn).write_bytes(cs_bytes_m[filename])
            lp = cs_snp / filename
            if lp.exists() or lp.is_symlink():
                lp.unlink()
            os.symlink(f"../../blobs/{bn}", str(lp))
            return str(lp)
        r_cs_rem = run_live_pack(
            slug="siligemma4_26b_a4b_v2", model_dir=None, out_dir=tdir / "cs_out_rem", confirm_paid_run=True,
            hub_client=mock_hub, prefer_torch=False, env={"HF_JOB_ID": "cs-rem", "HF_TOKEN": "tok", "HF_HOME": str(cs_hf_h)},
            hf_download_fn=_cs_dl_f,
        )
        require(
            r_cs_rem["cross_shard_scales_resolved"] == 6 and r_cs_rem["payload_sha256"] == r_cs_2sh["payload_sha256"]
            and r_cs_rem["evicted_remote_shards"] >= 3
            and not any(p.name.startswith("blob_model-0000") for p in cs_blb.iterdir()),
            "R4_P1_2_REMOTE_CS_EVICT",
            str(r_cs_rem),
        )

        # R5 P2-4: 3-shard aux batch fetch (Shard 1 & Shard 2 both reference scales in Shard 3 -> Shard 3 fetched as aux ONCE, prefetched_raw empty!)
        cs3_d = tdir / "cs3_batch"
        cs3_d.mkdir()
        (cs3_d / "config.json").write_bytes((mock_src / "config.json").read_bytes())
        _mk_st(cs3_d / "model-00001-of-00003.safetensors", [("model.layers.0.q_proj.weight", "F8_E4M3", [4, 64], b_f8)])
        _mk_st(cs3_d / "model-00002-of-00003.safetensors", [("model.layers.1.k_proj.weight", "F8_E4M3", [4, 64], b_f8_rev_cs)])
        _mk_st(cs3_d / "model-00003-of-00003.safetensors", [
            ("model.layers.0.q_proj.weight_scale_inv", "F32", [2, 2], b_scinv_2d),
            ("model.layers.1.k_proj.weight_scale_inv", "F32", [2, 2], b_scinv_rev_cs),
            ("model.norm.weight", "F32", [64], b_norm),
        ])
        cs3_wm_d = {
            "model.layers.0.q_proj.weight": "model-00001-of-00003.safetensors",
            "model.layers.1.k_proj.weight": "model-00002-of-00003.safetensors",
            "model.layers.0.q_proj.weight_scale_inv": "model-00003-of-00003.safetensors",
            "model.layers.1.k_proj.weight_scale_inv": "model-00003-of-00003.safetensors",
            "model.norm.weight": "model-00003-of-00003.safetensors",
        }
        cs3_res = CrossShardScaleResolver(cs3_wm_d, shard_fetcher=lambda sf: (cs3_d / sf, None))
        for _sf3 in ("model-00001-of-00003.safetensors", "model-00002-of-00003.safetensors", "model-00003-of-00003.safetensors"):
            _ = list(_iter_safetensors_streaming(cs3_d / _sf3, g4_moe_sp, prefer_torch=False, cross_shard_resolver=cs3_res))
        cs3_res.verify_all_consumed()
        require(cs3_res.aux_shard_fetch_count.get("model-00003-of-00003.safetensors") == 1 and len(cs3_res.prefetched_raw) == 0,
                "R5_P2_4_AUX_BATCH", f"counts={cs3_res.aux_shard_fetch_count}, rem={list(cs3_res.prefetched_raw.keys())}")

        # R5 P2-5: Stdlib per-expert os.pread on 3-D F8_E4M3 + 3-D scale_inv MoE tensor!
        st_3df8 = tdir / "moe3d_f8.safetensors"
        _mk_st(st_3df8, [
            ("model.layers.0.experts.gate_proj", "F8_E4M3", [2, 4, 64], b_f8 + b_f8_rev_cs),
            ("model.layers.0.experts.gate_proj_scale_inv", "F32", [2, 2, 2], b_scinv_2d + b_scinv_rev_cs),
        ])
        o_3df8 = list(_iter_safetensors_streaming(st_3df8, g4_moe_sp, prefer_torch=False))
        require(len(o_3df8) == 2 and o_3df8[0][0].endswith(".expert_0") and o_3df8[1][0].endswith(".expert_1"), "R5_P2_5_3D_F8", "3d f8 mismatch")

        # R5 P2-6: Dual-scale F8 (`FP8_AMBIGUOUS_SCALE`) + up-front unsupported regex reject!
        st_df8 = tdir / "dual_f8.safetensors"
        _mk_st(st_df8, [
            ("model.layers.0.q_proj.weight", "F8_E4M3", [4, 64], b_f8),
            ("model.layers.0.q_proj.weight_scale_inv", "F32", [1], struct.pack("<f", 1.0)),
            ("model.layers.0.q_proj.weight_scale", "U8", [4, 2], bytes([127] * 8)),
        ])
        _expect_err("R5-61_r5_p2_6_fp8_ambiguous_scale", "FP8_AMBIGUOUS_SCALE", lambda: list(_iter_safetensors_streaming(st_df8, g4_moe_sp, prefer_torch=False)))
        _expect_err("R5-62_r5_p2_6_cross_shard_regex_reject", "UNCONSUMED_WEIGHT_SCALE", lambda: CrossShardScaleResolver({
            "model.layers.0.q_proj.weight": "s1.safetensors",
            "model.layers.0.q_proj.weight_scale_unknown": "s2.safetensors",
        }))

        # R4 P2-6: Golden NVFP4 numeric parity (`outer_denom=2688.0 + amax=0.12112` == `ModelOpt scale_2=0.12112/2688.0`)
        g_am, g_od, g_sb = 0.12112, 2688.0, 0x58
        g_wb, g_scb = bytes([0x72] * (4 * 32)), bytes([g_sb] * (4 * 4))
        st_gi, st_go = tdir / "gold_ink.safetensors", tdir / "gold_opt.safetensors"
        _mk_st(st_gi, [
            ("model.layers.0.w.weight", "U8", [4, 32], g_wb),
            ("model.layers.0.w.weight_scale", "F8_E4M3", [4, 4], g_scb),
            ("model.layers.0.w.weight_amax", "F32", [1], struct.pack("<f", g_am)),
            ("model.layers.0.w.weight_outer_scale_denominator", "F32", [1], struct.pack("<f", g_od)),
        ])
        _mk_st(st_go, [
            ("model.layers.0.w.weight", "U8", [4, 32], g_wb),
            ("model.layers.0.w.weight_scale", "F8_E4M3", [4, 4], g_scb),
            ("model.layers.0.w.weight_scale_2", "F32", [1], struct.pack("<f", g_am / g_od)),
        ])
        vi_g = next(_iter_safetensors_streaming(st_gi, ink_sp, prefer_torch=False))[3]
        vo_g = next(_iter_safetensors_streaming(st_go, ink_sp, prefer_torch=False))[3]
        e_lo, e_hi = 1.0 * _FP8_LUT[g_sb] * (g_am / g_od), 6.0 * _FP8_LUT[g_sb] * (g_am / g_od)
        require(max(abs(a - b) for a, b in zip(vi_g, vo_g)) <= 1e-6 and abs(vi_g[0] - e_lo) <= 1e-6 and abs(vi_g[1] - e_hi) <= 1e-6,
                "R4_P2_6_GOLDEN_NVFP4", f"{vi_g[:2]} vs {(e_lo, e_hi)}")

        # R4 P1-2 fail-closed negative controls:
        _expect_err("R5-49_r4_p1_2_cross_shard_no_fetcher", "ST_SCALE_COMPANION_CROSS_SHARD",
                    lambda: list(_iter_safetensors_streaming(cs_2sh_d / "model-00001-of-00002.safetensors", g4_moe_sp, prefer_torch=False, weight_map=cs_wm_d)))
        st_ru8 = tdir / "raw_u8.safetensors"
        _mk_st(st_ru8, [("model.layers.0.mlp.w.weight", "U8", [4, 64], bytes([42] * 256))])
        _expect_err("R5-50_r4_p1_2_unscaled_u8_weight", "UNSCALED_U8_WEIGHT", lambda: list(_iter_safetensors_streaming(st_ru8, ink_sp, prefer_torch=False)))
        cs_bd = tdir / "cs_bad"
        cs_bd.mkdir()
        (cs_bd / "config.json").write_bytes((mock_src / "config.json").read_bytes())
        _mk_st(cs_bd / "model-00001-of-00002.safetensors", [("model.layers.0.w.weight", "F32", [4, 64], b"\x00" * 1024)])
        _mk_st(cs_bd / "model-00002-of-00002.safetensors", [("model.layers.0.w.weight_scale", "F32", [1], struct.pack("<f", 1.0))])
        (cs_bd / "model.safetensors.index.json").write_text(json.dumps({"weight_map": {
            "model.layers.0.w.weight": "model-00001-of-00002.safetensors",
            "model.layers.0.w.weight_scale": "model-00002-of-00002.safetensors",
        }}), encoding="utf-8")
        _expect_err("R5-51_r4_p1_2_cross_shard_unconsumed_scale", "UNCONSUMED_WEIGHT_SCALE",
                    lambda: run_live_pack(slug="siligemma4_26b_a4b_v2", model_dir=cs_bd, out_dir=tdir / "cs_bad_o", confirm_paid_run=True, prefer_torch=False, env={"HF_JOB_ID": "cs-bad"}))

        st_u = tdir / "uncons.safetensors"
        _mk_st(st_u, [("model.layers.0.w.weight", "F32", [4, 64], b"\x00" * 1024), ("model.layers.0.w.weight_scale_unknown", "F32", [1], struct.pack("<f", 1.0))])
        _expect_err("R5-41_p1_2_unconsumed_scale", "UNCONSUMED_WEIGHT_SCALE", lambda: list(_iter_safetensors_streaming(st_u, ink_sp, prefer_torch=False)))
        st_mn = tdir / "mxnan.safetensors"
        _mk_st(st_mn, [("model.layers.20.mlp.experts.w13_weight", "F8_E4M3", [1, 4, 64], bytes([0x38] * 256)), ("model.layers.20.mlp.experts.w13_weight_scale", "U8", [1, 4, 2], bytes([255] * 8))])
        _expect_err("R5-42_p1_2_mxfp8_nan_scale", "MXFP8_NAN_SCALE", lambda: list(_iter_safetensors_streaming(st_mn, ink_sp, prefer_torch=False)))
        st_b2 = tdir / "bad2d.safetensors"
        _mk_st(st_b2, [("model.layers.0.q_proj.weight", "F8_E4M3", [4, 64], bytes([0x38] * 256)), ("model.layers.0.q_proj.weight_scale_inv", "F32", [3, 3], struct.pack("<9f", *[1.0] * 9))])
        _expect_err("R5-43_p1_2_bad_2d_scale_inv", "FP8_SCALE_SHAPE", lambda: list(_iter_safetensors_streaming(st_b2, g4_moe_sp, prefer_torch=False)))
        st_am = tdir / "ambig.safetensors"
        _mk_st(st_am, [
            ("model.layers.0.w.weight", "U8", [4, 32], bytes([0x22] * 128)),
            ("model.layers.0.w.weight_scale", "F8_E4M3", [4, 4], bytes([0x38] * 16)),
            ("model.layers.0.w.weight_amax", "F32", [1], struct.pack("<f", 1.0)),
            ("model.layers.0.w.weight_scale_2", "F32", [1], struct.pack("<f", 1.0)),
        ])
        _expect_err("R5-44_p1_2_ambiguous_nvfp4_scale", "NVFP4_AMBIGUOUS_GLOBAL_SCALE", lambda: list(_iter_safetensors_streaming(st_am, ink_sp, prefer_torch=False)))

        _dl_none: list[str] = []
        _cuda_up_s = False
        try:
            import torch as _t_s
            _cuda_up_s = bool(_t_s.cuda.is_available())
        except ImportError:
            _cuda_up_s = False
        if not _cuda_up_s:
            _expect_err("R5-45_p1_5_cuda_unavailable_before_dl", "CUDA_UNAVAILABLE_ON_GPU_JOB",
                        lambda: run_live_pack(slug="siliqwen4_v2_b2pro", model_dir=None, out_dir=tdir / "o_nc", confirm_paid_run=True,
                                              prefer_torch=True, device=None, env={"HF_JOB_ID": "gpu-j1", "HF_JOB_FLAVOR": "rtx-pro-6000"},
                                              hf_download_fn=lambda **kw: (_dl_none.append(str(kw)), "")[1]))
        else:
            _expect_err("R5-45_p1_5_cuda_oom_guard_before_dl", "CUDA_OOM_GUARD",
                        lambda: run_live_pack(slug="siliqwen4_v2_b2pro", model_dir=None, out_dir=tdir / "o_nc", confirm_paid_run=True,
                                              prefer_torch=True, device="cuda:99", env={"HF_JOB_ID": "gpu-j1", "HF_JOB_FLAVOR": "rtx-pro-6000"},
                                              hf_download_fn=lambda **kw: (_dl_none.append(str(kw)), "")[1]))
        require(len(_dl_none) == 0, "R2_P1_5_DOWNLOADED_BEFORE_GUARD", str(_dl_none))

        _fd_big = os.open(str(s1_arc), os.O_RDONLY)
        try:
            _expect_err("R5-46_p2_3_stdlib_dequant_4m_cap", "STAGE2_TORCH_REQUIRED",
                        lambda: _dequant_slqw_entry_fd(_fd_big, 0, {"name": "huge.weight", "offset": 0, "nbytes": 16, "codec_id": CODEC_ID_MAP["D4_SHIFT256_H64"], "shape": [4096, 4096]}))
        finally:
            os.close(_fd_big)

        # R5-27: Non-finite weight in safetensors fails closed & triggers error teardown!
        bad_src = tdir / "mock_nan_src"
        bad_src.mkdir()
        (bad_src / "config.json").write_text(json.dumps({"model_type": "gemma4"}), encoding="utf-8")
        b_nan = struct.pack("<4f", 1.0, float("nan"), 0.0, 0.0)
        sh_nan = canonical_json_bytes({"w": {"dtype": "F32", "shape": [4], "data_offsets": [0, len(b_nan)]}})
        (bad_src / "model.safetensors").write_bytes(struct.pack("<Q", len(sh_nan)) + sh_nan + b_nan)
        td_fail_hooks: list[dict[str, Any]] = []
        _expect_err("R5-27_live_pack_nan_weight_teardown", "WEIGHT_NONFINITE",
                    lambda: run_live_pack(slug="siligemma4_31b_v2", model_dir=bad_src, out_dir=tdir / "mock_out_fail",
                                          confirm_paid_run=True, prefer_torch=False, env={"HF_JOB_ID": "mock-job-nan"}, teardown_hook=td_fail_hooks.append))
        require(len(td_fail_hooks) == 1 and td_fail_hooks[0]["failed"] is True and "teardown_complete" in td_fail_hooks[0]["events"],
                "MOCK_ERR_TEARDOWN_FAIL", "error teardown did not fire")

        # R5-28: Detached submit + real JSON job ID parsing + inspect polling + cancel with --namespace on error (P0-5)
        seen_cmds: list[list[str]] = []
        def _mock_cancel_runner(argv: list[str]) -> tuple[int, str, str]:
            seen_cmds.append(argv)
            if argv[:3] == ["hf", "jobs", "cancel"]:
                return 0, '{"id":"6b13d18b5f905d980059e3ad"}', ""
            if argv[:3] == ["hf", "jobs", "inspect"]:
                return 0, '{"id":"6b13d18b5f905d980059e3ad","status":{"stage":"RUNNING"}}', ""
            if argv[:4] == ["hf", "jobs", "uv", "run"]:
                require("--detach" in argv and "--" in argv and "--dry-run" not in argv, "P0_5_BAD_CMD", str(argv))
                return 0, '{"id":"6b13d18b5f905d980059e3ad","url":"https://huggingface.co/jobs/M-Labs/6b13d18b5f905d980059e3ad"}', ""
            return 1, "", "unexpected"
        clk = [0.0]
        def _adv_clk() -> float:
            v = clk[0]
            clk[0] += 10000.0  # Simulate timeout breach on poll!
            return v
        _expect_err("R5-28_launcher_detach_timeout_cancel_ns", "HF_JOB_TIMEOUT",
                    lambda: launch_hf_jobs_batch(["siliqwen4_v2_b2pro"], namespace="M-Labs", dry_run=False, confirm_paid_run=True,
                                                 runner=_mock_cancel_runner, sleep_fn=lambda _: None, monotonic_fn=_adv_clk))
        require(["hf", "jobs", "cancel", "--namespace", "M-Labs", "6b13d18b5f905d980059e3ad"] in seen_cmds,
                "CANCEL_TEARDOWN_MISSING", f"cmds={seen_cmds}")

        # R5 P2-2 + P2-8(B): Live Stage-1 -> pinned 40-char staging_revision Stage-2 handoff + submit-timeout orphan `hf jobs ps` cancel!
        seen_s12: list[list[str]] = []
        def _mock_s12_run(argv: list[str]) -> tuple[int, str, str]:
            seen_s12.append(argv)
            if argv[:4] == ["hf", "jobs", "uv", "run"]:
                return 0, '{"id":"job-s12-001"}', ""
            if argv[:3] == ["hf", "jobs", "inspect"]:
                return 0, '{"id":"job-s12-001","status":{"stage":"COMPLETED"}}', ""
            return 1, "", "unexpected"
        res_s12 = launch_hf_jobs_batch(
            ["siliqwen4_v2_b2pro"], namespace="M-Labs", dry_run=False, confirm_paid_run=True,
            runner=_mock_s12_run, resolve_staging_revision_fn=lambda _r: "c" * 40,
            sleep_fn=lambda _: None, monotonic_fn=lambda: 1.0,
        )
        s2_argv_c = next(a for a in seen_s12 if "--live-stage2-verify" in a)
        require(res_s12["jobs_executed"] == 2 and "--staging-revision" in s2_argv_c and s2_argv_c[s2_argv_c.index("--staging-revision") + 1] == "c" * 40,
                "R5_P2_2_PINNED_S2_HANDOFF", str(s2_argv_c))

        seen_orph_c: list[list[str]] = []
        def _mock_to_orph(argv: list[str]) -> tuple[int, str, str]:
            seen_orph_c.append(argv)
            if argv[:4] == ["hf", "jobs", "uv", "run"]:
                raise Track2BError("HF_JOB_SUBMIT_TIMEOUT", "simulated client submit timeout")
            if argv[:3] == ["hf", "jobs", "ps"]:
                return 0, '[{"id":"orphan-job-999","name":"sili-v5-siliqwen4_v2_b2pro-s1","status":{"stage":"RUNNING"}}]', ""
            if argv[:3] == ["hf", "jobs", "cancel"]:
                return 0, '{"id":"orphan-job-999"}', ""
            return 1, "", "unexpected"
        _expect_err("R5-63_r5_p2_8_submit_timeout_orphan_cancel", "HF_JOB_SUBMIT_TIMEOUT", lambda: launch_hf_jobs_batch(
            ["siliqwen4_v2_b2pro"], namespace="M-Labs", dry_run=False, confirm_paid_run=True,
            runner=_mock_to_orph, sleep_fn=lambda _: None, monotonic_fn=lambda: 0.0,
        ))
        require(["hf", "jobs", "cancel", "--namespace", "M-Labs", "orphan-job-999"] in seen_orph_c,
                "R5_P2_8_ORPHAN_CANCEL", str(seen_orph_c))
        # R6 P2-2: Fail-closed `parse_hf_jobs_ps_active_ids` on r_name=None & real CLI string `status` shapes!
        require(
            parse_hf_jobs_ps_active_ids(
                '[{"id":"unnamed-foreign","status":"RUNNING"},{"id":"done-str","name":"sili-v5-siliqwen4_v2_b2pro-s1","status":"COMPLETED"},'
                '{"id":"match-str","name":"sili-v5-siliqwen4_v2_b2pro-s1","status":"RUNNING"},'
                '{"id":"match-lbl","labels":{"name":"sili-v5-siliqwen4_v2_b2pro-s1"},"status":"PENDING"}]',
                expected_name="sili-v5-siliqwen4_v2_b2pro-s1",
            ) == ["match-str", "match-lbl"]
            and parse_hf_job_stage('{"id":"j1","status":"COMPLETED"}') == "COMPLETED",
            "R6_P2_2_PS_FAIL_CLOSED",
            "failed to reject unnamed row or parse string status",
        )
        r5_results.append({"control": "R6-67_r6_p2_2_ps_fail_closed_name_and_str_status", "caught_code": "FILTERED_STRICT"})

        # R5-30..36: Real CLI job ID formats, P2-1 bit 5 mask reject, P2-5 truncated tensor, P1-7 uE5M3 0xFF reject, P1-1 wrong SHA reject, P2-6 Mamba-2 overflow
        require(parse_hf_job_id('{"id": "6b13d18b5f905d980059e3ad"}') == "6b13d18b5f905d980059e3ad", "P0_5_JSON", "json")
        require(parse_hf_job_id("Job started\nid: 6b13d18b5f905d980059e3ad\nurl: https://huggingface.co/jobs/ahrazzle/6b13d18b5f905d980059e3ad") == "6b13d18b5f905d980059e3ad", "P0_5_HUMAN", "human")
        require(parse_hf_job_id("ahrazzle/6b13d18b5f905d980059e3ad\n") == "6b13d18b5f905d980059e3ad", "P0_5_QUIET", "quiet")
        r5_results.append({"control": "R5-30_real_hf_job_id_formats_parsed", "caught_code": "PARSED_ALL_FORMATS"})

        bad_mask_p = tdir / "bad_bit5_mask.slqw"
        raw_v5 = bytearray(_safe_open_read_bytes(tdir / f"synth_{PHASE1_FAMILIES[0].slug}.slqw"))
        raw_v5[168:172] = struct.pack("<I", 0x20)
        _safe_atomic_write_bytes(bad_mask_p, bytes(raw_v5))
        _expect_err("R5-31_p2_1_attn_mask_bit5_rejected", "SLQW_BAD_HEADER", lambda: read_and_verify_slqw(bad_mask_p))
        _expect_err("R5-32_p1_7_ue5m3_0xff_rejected", "FP8_NAN_SCALE", lambda: nvfp4_unpack_ref(b"\x00" * 8, 255))
        _expect_err("R5-33_p1_1_unpinned_rev_rejected", "PINNED_SHA_MISMATCH",
                    lambda: run_live_pack(slug="silimistral_24b_v2", model_dir=mock_src, out_dir=tdir / "o_rev",
                                          confirm_paid_run=True, revision="main", env={"HF_JOB_ID": "j"}))
        _expect_err("R5-34_p2_6_mamba2_acc_overflow", "MAMBA2_NONFINITE",
                    lambda: adapter_mamba2_step_ref([[1e307, 1e307]], [0.0], [1.0, 1.0], [1e2, 1e2], 1.0, -0.0, 0.0))
        _expect_err("R5-35_p2_7_bad_sv_src_fails_loudly", "SV_CROSS_PARSE_MISSING",
                    lambda: _locate_sili_vertical_src(str(tdir / "does_not_exist")))
        # R5-36: P2-5 truncated safetensors byte length rejected
        trunc_st = tdir / "trunc.safetensors"
        sh_tr = canonical_json_bytes({"w": {"dtype": "F32", "shape": [4], "data_offsets": [0, 8]}})
        trunc_st.write_bytes(struct.pack("<Q", len(sh_tr)) + sh_tr + b"\x00" * 8)
        _expect_err("R5-36_p2_5_st_truncated_len", "ST_LEN",
                    lambda: list(_iter_safetensors_streaming(trunc_st, PHASE1_FAMILIES[0], prefer_torch=False)))

        # Optional PyTorch parity checks (P1-5 FP32 E8 + P2-6 -0.0/1e-12 + P2-3 vectorized dequant) when torch is present
        torch_vec_ok: bool | None = None
        try:
            import torch as _tv
            _gv = _tv.Generator(device="cpu").manual_seed(20261205)
            _wv = _tv.randn((4, 256), generator=_gv, dtype=_tv.float32) * 0.25
            _wl = _wv.reshape(-1).tolist()
            # FP32 E8_H64 bit-exact parity vs scalar
            _, _e8_v = pack_tensor_vectorized_torch(_wv, "E8_H64", device="cpu")
            _e8_s = b"".join(_pack_e8_64(_wl[i : i + 64]) for i in range(0, len(_wl), 64))
            require(_e8_v == _e8_s, "R2_P1_5_E8_FP32_PARITY", "FP32 E8_H64 torch vs scalar mismatch")
            # R2 P2-6: MXFP8 -0.0/-1e-10 + D4 1e-12 0-byte-diff parity
            _wm = _tv.tensor([-0.0, -1e-10, 0.0, 1e-10] * 16, dtype=_tv.float32).reshape(2, 32)
            _, _mv = pack_tensor_vectorized_torch(_wm, "MXFP8_G32", device="cpu")
            require(_mv == _pack_mxfp8_g32(_wm.reshape(-1).tolist()), "R2_P2_6_MXFP8_NEGZERO", "MXFP8 -0.0 mismatch")
            _wt = _tv.full((2, 128), 1e-12, dtype=_tv.float32)
            _wtl = _wt.reshape(-1).tolist()
            for _cn_d, _cb_d, _ml_d, _b6_d, _gs_d in (
                ("D4_SHIFT256_H64", _D4_SHIFT256, (0.55, 0.75, 1.00), False, 64),
                ("D4_4D4STAR_H64", _D4_STAR64, (0.65, 0.90, 1.25), True, 128),
                ("D4_SHIFT256_H128", _D4_SHIFT256, (0.55, 0.75, 1.00), False, 128),
            ):
                _, _dv = pack_tensor_vectorized_torch(_wt, _cn_d, device="cpu")
                _ds = b"".join(_pack_d4_group(_wtl[i : i + _gs_d], codebook=_cb_d, mults=_ml_d, bits6=_b6_d) for i in range(0, len(_wtl), _gs_d))
                require(_dv == _ds, "R2_P2_6_D4_TINY", f"{_cn_d} 1e-12 mismatch")
            # R2 P2-3: Torch vectorized dequant matches scalar dequant on packed archive
            _fd_tv = os.open(str(s1_arc), os.O_RDONLY)
            try:
                for _en_t in s1_ver["manifest"]["tensors"]:
                    _, _dpy = _dequant_slqw_entry_fd(_fd_tv, int(s1_ver["payload_offset"]), _en_t)
                    _, _dth = _dequant_slqw_entry_torch_fd(_fd_tv, int(s1_ver["payload_offset"]), _en_t, device="cpu")
                    require(max(abs(a - b) for a, b in zip(_dpy, _dth.reshape(-1).tolist())) <= 1e-5, "R2_P2_3_DEQUANT_PARITY", _en_t["name"])
            finally:
                os.close(_fd_tv)
            # R4 P1-2: Torch cross-shard 2-shard parity check
            r_cs_t1 = run_live_pack(slug="siligemma4_26b_a4b_v2", model_dir=cs_ref_d, out_dir=tdir / "cs_t_r", confirm_paid_run=True, prefer_torch=True, device="cpu", env={"HF_JOB_ID": "cs-tr"})
            r_cs_t2 = run_live_pack(slug="siligemma4_26b_a4b_v2", model_dir=cs_2sh_d, out_dir=tdir / "cs_t_2", confirm_paid_run=True, prefer_torch=True, device="cpu", env={"HF_JOB_ID": "cs-t2"})
            require(r_cs_t2["cross_shard_scales_resolved"] == 6 and r_cs_t2["tensor_count"] == r_cs_t1["tensor_count"] == 5,
                    "R4_P1_2_TORCH_CS", f"{r_cs_t1} vs {r_cs_t2}")
            # R6 P1-1 Torch path: >4M MXFP8_G32 multi-shard strided slice catches corrupt AND passes clean!
            _r6t_ok = run_live_stage2_verify(
                slug="siliqwen4_v2_b2pro", model_dir=r6_up_d, out_dir=tdir / "r6_4m_ok_s1", namespace="ahrazzle",
                confirm_paid_run=True, prefer_torch=True, device="cpu",
                env={"HF_JOB_ID": "r6-torch-ok", "HF_JOB_FLAVOR": "cpu-basic"},
            )
            require(
                _r6t_ok["status"] == "PASS" and _r6t_ok["zeroshot_dequant_sqnr"]["backend"] == "torch_cpu"
                and _r6t_ok["sqnr_gate"]["codecs_covered"] == ["D4_SHIFT256_H64", "E8_H64", "FP32_RAW", "MXFP8_G32"],
                "R6_P1_1_TORCH_4M_OK",
                str(_r6t_ok),
            )
            _r6t_bad_hit = False
            try:
                run_live_stage2_verify(
                    slug="siliqwen4_v2_b2pro", model_dir=r6_up_d, out_dir=tdir / "r6_4m_bad_s1", namespace="ahrazzle",
                    confirm_paid_run=True, prefer_torch=True, device="cpu",
                    env={"HF_JOB_ID": "r6-torch-bad", "HF_JOB_FLAVOR": "cpu-basic"},
                )
            except Track2BError as _r6t_ex:
                require(_r6t_ex.code == "STAGE2_SQNR_BELOW_THRESHOLD", "R6_P1_1_TORCH_4M_BAD_CODE", _r6t_ex.code)
                _r6t_bad_hit = True
            require(_r6t_bad_hit, "R6_P1_1_TORCH_4M_BAD_MISSED", "torch path missed >4M corrupt MXFP8_G32")
            torch_vec_ok = True
        except ImportError:
            torch_vec_ok = None

    require(len(r5_results) == 67, "R5_COUNT_MISMATCH", f"expected 67 R5/R6 controls, got {len(r5_results)}")

    payload = {
        "schema": "track2b_converged_v2_selftest.v5",
        "phase1_model_count": len(budgets),
        "blocked_or_phase2_count": len(BLOCKED_OR_PHASE2_MODELS),
        "sili_vertical_v4_cross_parse_ok": sili_vert_v4_cross_ok,
        "ue5m3_production_parity_ok": ue5m3_cross_parity_ok,
        "torch_vectorized_parity_ok": torch_vec_ok,
        "d4_exact_moments": d4_moments,
        "adapter_activations": act_checks,
        "kbias_separation_oracle": kbias_oracle,
        "ple_r2_clustered": ple_clustered,
        "ple_r2_isotropic": ple_iso,
        "phase1_cost_all_10": cost_all,
        "phase1_cost_core_7_plus_inkling_reuse": cost_core,
        "budgets": budgets,
        "roundtrip_digests": roundtrip_digests,
        "r5_controls_passed": len(r5_results),
        "r5_controls": r5_results,
    }
    payload_sha = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    return {"status": "PASS", "payload_sha256": payload_sha, "payload": payload}


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track 2B Converged Multi-Family sili-vertical v2 GPU Packer & Stager")
    parser.add_argument("--cpu-selftest", action="store_true", help="Run $0 CPU exact oracle, round-trip, and 67 R5/R6 controls")
    parser.add_argument("--sili-vertical-src", default="", help="Optional path to sili-vertical/src for cross-parse verification")
    parser.add_argument("--require-cross-parse", action="store_true", help="Fail loudly if sili-vertical cross-parse cannot run")
    parser.add_argument("--plan-hf-jobs", action="store_true", help="Emit separated dry_run_commands & live_commands plan")
    parser.add_argument("--dry-run-all", action="store_true", help="Execute live $0 hf jobs uv run --dry-run across target families")
    parser.add_argument("--live-batch", default="", choices=("", "core8", "full10"), help="Submit live detached HF Jobs batch (requires --confirm-paid-run)")
    parser.add_argument("--namespace", default="ahrazzle", choices=("ahrazzle", "M-Labs"))
    parser.add_argument("--core-only", action="store_true", help="Include only PHASE1_CORE models (exclude siblings)")
    parser.add_argument("--live-pack", action="store_true", help="Live streaming GPU pack mode (HF Jobs ONLY; fail-closed locally)")
    parser.add_argument("--live-stage2-verify", "--live-verify-promote", dest="live_stage2_verify", action="store_true", help="Stage-2 cpu-basic verify, manifest audit, zero-shot SQNR & promotion (HF Jobs ONLY)")
    parser.add_argument("--confirm-paid-run", action="store_true", help="Explicit guard flag required alongside HF_JOB_ID")
    parser.add_argument("--slug", default="", help="Target model slug")
    parser.add_argument("--family", default="", help="Alias for --slug (accepts slug or family name)")
    parser.add_argument("--revision", default="", help="Exact 40-char pinned upstream commit SHA")
    parser.add_argument("--model-dir", default="", help="Optional local source model directory (defaults to Hub revision pull)")
    parser.add_argument("--out-dir", default="", help="Output staging directory (e.g. /outputs/<slug>)")
    parser.add_argument("--staging-repo", default="", help="Private HF Hub staging repo")
    parser.add_argument("--staging-revision", default="", help="Exact Stage-1 commit SHA on staging repo")
    parser.add_argument("--target-repo", default="", help="Target HF Hub repo for verified Stage-2 upload")
    parser.add_argument("--cleanup-staging-repo", "--cleanup-staging", dest="cleanup_staging_repo", action="store_true", help="Delete temporary staging repo ONLY after verified promotion to distinct target-repo")
    parser.add_argument("--device", default="", help="Optional device override (cuda, cpu)")
    parser.add_argument("--skip-upstream-sqnr", action="store_true", help="Skip upstream ref download in Stage-2 (local finite dequant & manifest checks only)")
    parser.add_argument("--portable-home", action="store_true", help="Emit portable $HOME/... plan templates (expand $HOME via shell or expand_plan_command_argv before subprocess.run)")
    parser.add_argument("--max-budget-usd", default="", help="Optional stricter budget cap in USD")
    parser.add_argument("--timeout-min", type=int, default=0, help="Optional timeout override (<= per-family hard cap)")
    args = parser.parse_args(list(argv) if argv is not None else None)

    eff_slug = args.slug or args.family

    if args.live_pack:
        max_b = Fraction(args.max_budget_usd) if args.max_budget_usd else None
        t_lim = args.timeout_min if args.timeout_min > 0 else None
        out_p = Path(args.out_dir) if args.out_dir else Path(f"/outputs/{eff_slug}")
        mod_p = Path(args.model_dir) if args.model_dir else None
        res = run_live_pack(
            slug=eff_slug, model_dir=mod_p, out_dir=out_p, namespace=args.namespace,
            confirm_paid_run=args.confirm_paid_run, max_budget_usd=max_b, timeout_min=t_lim,
            revision=args.revision or None, staging_repo=args.staging_repo or None,
            target_repo=args.target_repo or None,
            device=args.device or None,
        )
        sys.stdout.write(json.dumps(res, sort_keys=True, indent=2) + "\n")
        return 0

    if args.live_stage2_verify:
        max_b = Fraction(args.max_budget_usd) if args.max_budget_usd else None
        t_lim = args.timeout_min if args.timeout_min > 0 else None
        out_p = Path(args.out_dir) if args.out_dir else Path(f"/outputs/{eff_slug}")
        mod_p = Path(args.model_dir) if args.model_dir else None
        res = run_live_stage2_verify(
            slug=eff_slug, model_dir=mod_p, out_dir=out_p, namespace=args.namespace,
            confirm_paid_run=args.confirm_paid_run, max_budget_usd=max_b, timeout_min=t_lim,
            staging_repo=args.staging_repo or None, staging_revision=args.staging_revision or None,
            target_repo=args.target_repo or None, cleanup_staging_repo=args.cleanup_staging_repo,
            device=args.device or None, verify_upstream_sqnr=not args.skip_upstream_sqnr,
        )
        sys.stdout.write(json.dumps(res, sort_keys=True, indent=2) + "\n")
        return 0

    if args.live_batch:
        max_b = Fraction(args.max_budget_usd) if args.max_budget_usd else None
        only_core = args.live_batch == "core8"
        slugs = [s.slug for s in PHASE1_FAMILIES if (not only_core or s.status == "PHASE1_CORE")]
        res = launch_hf_jobs_batch(slugs, namespace=args.namespace, dry_run=False, confirm_paid_run=args.confirm_paid_run, max_total_budget_usd=max_b)
        sys.stdout.write(json.dumps(res, sort_keys=True, indent=2) + "\n")
        return 0

    if args.dry_run_all:
        slugs = [s.slug for s in PHASE1_FAMILIES if (not args.core_only or s.status == "PHASE1_CORE")]
        res = launch_hf_jobs_batch(slugs, namespace=args.namespace, dry_run=True)
        sys.stdout.write(json.dumps(res, sort_keys=True, indent=2) + "\n")
        return 0

    if args.plan_hf_jobs:
        plan = {
            "schema": "track2b_hf_jobs_plan.v5",
            "namespace": args.namespace,
            "command_argv_mode": "portable_home_template" if args.portable_home else "resolved_absolute_argv",
            "portable_home_note": (
                "Commands use $HOME/... placeholders for leak-free portability; expand $HOME via shell or "
                "expand_plan_command_argv() before subprocess.run(argv)."
                if args.portable_home
                else "Commands carry resolved absolute script paths suitable for direct subprocess.run(argv)."
            ),
            "staging_revision_note": (
                "Stage-2 commands require an exact 40-char --staging-revision SHA; launch_hf_jobs_batch resolves "
                "the Stage-1 commit SHA automatically after Stage-1 completes."
            ),
            "cost_summary": compute_phase1_cost_summary(include_siblings=not args.core_only),
            "dry_run_commands": generate_hf_jobs_commands(namespace=args.namespace, include_siblings=not args.core_only, dry_run=True, portable_home=args.portable_home),
            "live_commands": generate_hf_jobs_commands(namespace=args.namespace, include_siblings=not args.core_only, dry_run=False, portable_home=args.portable_home),
        }
        sys.stdout.write(json.dumps(plan, sort_keys=True, indent=2) + "\n")
        return 0

    if args.cpu_selftest:
        res = run_cpu_selftest(sili_vertical_src=args.sili_vertical_src or None, require_cross_parse=args.require_cross_parse)
        sys.stdout.write(json.dumps(res, sort_keys=True, indent=2) + "\n")
        return 0

    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
