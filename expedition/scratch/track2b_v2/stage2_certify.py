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
"""Standalone cpu-basic Stage-2 `.slqw v5` SQNR certification & private HF card updater.

Self-contained PEP 723 UV script (`hf jobs uv run ... -- stage2_certify.py ...`) with
zero top-level numpy/torch imports and zero bare asserts. Uses exact calibrated per-codec
SQNR floors and full `codec_histogram` coverage matching `converged_v2_packer.py`.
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
import re
import stat
import struct
import sys
import time
from typing import Any, Callable, Iterator, Mapping, Sequence
import urllib.error
import urllib.request
import zlib

MIB = 1024 * 1024
GIB = 1024 * 1024 * 1024

SLQW_MAGIC = 0x534C5157
SLQW_VERSION_V4 = 4
SLQW_VERSION_V5 = 5
SLQW_HEADER_BYTES = 256
MAX_SAFETENSORS_SHARD_BYTES = 64 * GIB
MAX_SLQW_ARCHIVE_BYTES = 32 * GIB
MAX_STDLIB_DEQUANT_ELEMS = 4 * 1024 * 1024

_SLQW4_HDR_STRUCT = struct.Struct("<21I4Q4I32s92s")
_SLQW5_HDR_STRUCT = struct.Struct("<21I4Q4I32s8I60s")

ATTN_MASK_VALID = 0x1F

FAMILY_IDS: dict[str, int] = {
    "qwen4_moe": 1,
    "gemma4_dense": 2,
    "gemma4_moe": 3,
    "gpt_oss_moe": 4,
    "muse_glimmer_dense": 5,
    "mistral_dense": 6,
    "nemotron_h_moe": 7,
    "inkling2_loop_moe": 8,
    "goedel_gdn_dense": 9,
}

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
_ALL_VALID_CODEC_IDS: set[int] = set(CODEC_ID_MAP.values())
_CID_TO_NAME: dict[int, str] = {v: k for k, v in CODEC_ID_MAP.items()}

STAGE2_CODEC_MIN_SQNR_DB: dict[str, float] = {
    "D4_4D4STAR_H64": 6.0,
    "D4_SHIFT256_H128": 8.0,
    "D4_SHIFT256_H64": 8.0,
    "E8_H64": 14.0,
    "E8_PLE_OFFLINE": 14.0,
    "MXFP8_G32": 20.0,
    "FP32_RAW": 60.0,
}

SOP22B_BANNED_OPERATORS: dict[str, str] = {
    "QSI_MOE_ROUTER": "KILLED",
    "ZERO_SHOT_CATAGLYPHIS_QSA": "KILLED",
    "SINGLE_SHELL_D4_NAV": "KILLED",
    "COLD_START_JERK_BRAKE": "KILLED",
    "UNSEPARATED_K_BIAS_KV": "KILLED",
    "NAIVE_L2_PURE_PLE": "KILLED",
}

ENERGY_DISCLAIMER_VERBATIM = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable "
    "variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."
)

_RX_COMMIT_SHA40 = re.compile(r"^[0-9a-f]{40}$")
_RX_LEAK_PATH_OR_SECRET = re.compile(
    r"(?:/ho" + r"me/|/Us" + r"ers/"
    r"|hf_[A-Za-z0-9]{20}|ghp_[A-Za-z0-9]{20}|gho_[A-Za-z0-9]{20}"
    r"|github_pat_[A-Za-z0-9_]{20}|sk-[A-Za-z0-9]{20}|AKIA[0-9A-Z]{16})"
)
_RX_INTERNAL_ID = re.compile(
    r"(?:(?i:\btrack[-_ ]?(?:s\d+|2b)[a-z0-9_.-]*\b)"
    r"|\bEXP-" + r"Q\d+[A-Za-z0-9_-]*\b"
    r"|\bKG-[A-Z0-9][A-Z0-9_-]*\b"
    r"|\bSO" + r"P-\d+[A-Za-z0-9-]*\b"
    r"|\bCS-\d+[A-Za-z0-9-]*\b"
    r"|\bAUD" + r"IT-(?:S\d+|\d+)[A-Za-z0-9._-]*\b"
    r"|\bWave-\d+\b|\bPass #\d+\b|\bPor" + r"tal \d+\b"
    r"|\bCLAIMS-RULING\b|expedi" + r"tion/track-|Projects/expedi" + r"tion"
    r"|\bapros_[A-Za-z0-9_]+\b"
    r"|\bbudget_usd_exact\b"
    r"|\bdelivery_mode\b"
    r"|\bpulled_from_staging_repo\b"
    r"|\bstaging_revision\b"
    r"|[A-Za-z0-9]-staging\b"
    r"|\bPRE-AUDIT\b"
    r"|\bTEAM-OPEN\b"
    r"|\bNOT_RUN\b"
    r"|\bPENDING_STAGE2\b"
    r"|\b(?:kaizen-v\d+|cartographer-p\d+|corpus-p\d+|council-router|swarm_wait|aletheia-snaps|aletheia_mut_|fast_mut_|peer-weaver|corpus-compiler|session-cartographer|PREREG_W\d+)\b"
    r"|(?<![/A-Za-z0-9_])#[3456]\d{3}\b)"
)
_RX_VENDOR_LEAK = re.compile(
    r"(?i:\b(?:anthropic|claude(?:[-_ ]?\d|\b)|antigravity|gemini-[34]-(?:neon|carbon|hydrogen|argon)|gemini-3\.8-flash|mistral-large-\d|qwen4-max)\b|\bvibe\s+--model\b)"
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
_RX_WEIGHT_SCALE_COMPANION = re.compile(
    r"^(.*(?:_weight|\.weight|_proj))_(?:scale(?:_[A-Za-z0-9]+)?|scales|amax(?:_[A-Za-z0-9]+)?|outer_scale_denominator)$"
)


class Track2BError(ValueError):
    """Fail-closed verification error carrying an explicit machine error code."""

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


@dataclass(frozen=True)
class ModelFamilySpec:
    """Canonical model family specification for `.slqw v5` verification & HF card rendering."""

    slug: str
    family_name: str
    family_id: int
    repo_id: str
    pinned_sha: str
    status: str
    license: str
    license_name: str | None
    gated: bool
    is_moe: bool
    num_layers: int
    hidden_size: int
    vocab_size: int
    num_experts: int
    top_k: int
    vram_hot_experts: int
    params_total: int
    params_stripped_vis_mtp: int
    params_embed_cpu: int
    params_lm_head: int
    params_dense_sensitive: int
    params_dense_mlp: int
    params_moe_routed: int
    params_ple_cpu: int
    linear_gcd: int
    codec_sensitive: str
    codec_mlp: str
    codec_moe: str
    codec_lm_head: str
    n_global_attn_layers: int
    global_kv_heads: int
    global_head_dim: int
    global_k_eq_v: bool
    n_swa_layers: int
    swa_kv_heads: int
    swa_head_dim: int
    swa_window: int
    kv_mode: str
    extra_kv_bytes_per_tok: int
    const_recurrent_state_bytes: int
    gpu_ple_cache_bytes: int
    ple_cpu_bytes_v2: int
    target_ctx_tokens: int
    required_adapters: tuple[str, ...]
    hf_job_flavor: str
    hf_job_hours_num: int
    hf_job_hours_den: int
    n_ssm_layers: int = 0
    hf_job_stage2_flavor: str | None = None
    hf_job_stage2_hours_num: int = 0
    hf_job_stage2_hours_den: int = 1
    moe_intermediate_size: int = 0
    notes: str = ""
    license_link: str = ""
    stripped_modalities: tuple[str, ...] = ()


PHASE1_FAMILIES: tuple[ModelFamilySpec, ...] = (
    ModelFamilySpec(
        "siliqwen4_v2_b2pro", "SiliQwen-4 v2", 1, "Qwen/Qwen4-35B-A3B", "849378c8db0d4537b7c6731738147378729d8920",
        "PHASE1_CORE", "apache-2.0", None, False, True, 40, 2048, 248320, 256, 8, 184,
        56823261843, 1305196016, 508559360, 508559360, 1806417920, 0, 32212254720, 20480458752,
        256, "E8_H64", "D4_SHIFT256_H64", "D4_SHIFT256_H64", "E8_H64",
        10, 2, 256, False, 0, 0, 0, 0, "nvfp4", 85, 65028096, 167759744, 5440121856, 32768,
        ("TR_harmony_TokenPage_PLE", "packed_q5_QSA", "AsyncDeltaWCtx_5p5MiB"), "rtx-pro-6000", 3, 2, 30, "cpu-basic", 1, 1, 512,
        "Planned runtime design pairs tiered PLE page permutation (targeting an R^2_adj >= 0.30 centroid gate), NVFP4 KV cache, and Block-4 QSA sparse indexing; those runtime kernels remain unverified pending Stage-3 GPU evaluation.",
        "https://huggingface.co/Qwen/Qwen4-35B-A3B/blob/849378c8db0d4537b7c6731738147378729d8920/LICENSE",
        ("vision", "mtp"),
    ),
    ModelFamilySpec(
        "siligemma4_31b_v2", "SiliGemma-4 31B v2", 2, "google/gemma-4-31B-it", "842da3794eaa0b77d5f08bae87a17459d91ff475",
        "PHASE1_CORE", "apache-2.0", None, False, False, 60, 5376, 262144, 0, 0, 0,
        31273088876, 576000000, 1409286144, 1409286144, 8478000000, 20809000000, 0, 0,
        256, "D4_SHIFT256_H64", "D4_4D4STAR_H64", "D4_SHIFT256_H64", "MXFP8_G32",
        10, 4, 512, True, 50, 16, 256, 1024, "nvfp4", 0, 0, 0, 0, 16384,
        ("A1_GeGLU_Softcap", "A3_SWA_KeV_DualHD", "A4_D4_4D4Star_1p5625"), "rtx-pro-6000", 9, 5, 0, "cpu-basic", 1, 1, 0,
        "Dense 31B text-only packaging using 1.5625 bpw D4_4D4STAR_H64 (25 B per 128 weights) MLP projections, 2.125 bpw D4_SHIFT256_H64 (17 B per 64 weights) attention projections, tied MXFP8_G32 (8.25 bpw) embeddings/LM head, and target k_eq_v shared global KV.",
        "https://ai.google.dev/gemma/docs/gemma_4_license",
        ("vision", "multimodal_projector"),
    ),
    ModelFamilySpec(
        "siligemma4_26b_a4b_v2", "SiliGemma-4 26B-A4B v2", 3, "google/gemma-4-26B-A4B-it", "4d7ae4984b7db7de8f8457170b3f1a419ee76d52",
        "PHASE1_SIBLING", "apache-2.0", None, False, True, 30, 2816, 262144, 128, 8, 128,
        25805936206, 573000000, 738197504, 738197504, 1656000000, 0, 22838000000, 0,
        64, "E8_H64", "D4_SHIFT256_H64", "D4_SHIFT256_H64", "E8_H64",
        5, 2, 512, True, 25, 8, 256, 1024, "nvfp4", 0, 0, 0, 0, 32768,
        ("A1_GeGLU_Softcap", "A3_SWA_KeV_DualHD"), "rtx-pro-6000", 6, 5, 0, None, 0, 1, 704,
        "128-expert MoE sibling packed at 2.125 bpw with target k_eq_v shared global KV.",
        "https://ai.google.dev/gemma/docs/gemma_4_license",
        ("vision", "multimodal_projector"),
    ),
    ModelFamilySpec(
        "silinemotron35_30b_v2", "SiliNemotron-3.5 30B-A3B v2", 7, "nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16", "a9904d24bcc1d289a1950fa9d2b978c47cf903b9",
        "PHASE1_CORE", "other", "openmdw-1.1", False, True, 52, 2688, 131072, 128, 6, 96,
        31577937344, 1335328896, 352321536, 352321536, 1039000000, 0, 29834000000, 0,
        64, "E8_H64", "D4_SHIFT256_H64", "D4_SHIFT256_H64", "E8_H64",
        6, 2, 128, False, 0, 0, 0, 0, "nvfp4", 0, 49364992, 0, 0, 65536,
        ("A1_ReLU2_2MatMoE", "A2_Mamba2_SSM_Step"), "rtx-pro-6000", 8, 5, 23, "cpu-basic", 1, 1, 1856,
        "23 Mamba-2 + 23 ReLU^2 MoE + 6 GQA hybrid; bundles the upstream OpenMDW-1.1 agreement and NVIDIA copyright notice verbatim in LICENSE and NOTICE_UPSTREAM_LICENSE.txt.",
        "https://huggingface.co/nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16/blob/a9904d24bcc1d289a1950fa9d2b978c47cf903b9/LICENSE",
        ("mtp",),
    ),
    ModelFamilySpec(
        "siligptoss_20b_v2", "SiliGPT-OSS 20B v2", 4, "openai/gpt-oss-20b", "6cee5e81ee83917806bbde320786a8fb61efebee",
        "PHASE1_CORE", "apache-2.0", None, False, True, 24, 2880, 201088, 32, 4, 32,
        20914757184, 0, 579133440, 579133440, 639000000, 0, 19117000000, 0,
        64, "E8_H64", "D4_SHIFT256_H64", "D4_SHIFT256_H64", "E8_H64",
        12, 8, 64, False, 12, 8, 64, 128, "nvfp4", 0, 0, 0, 0, 32768,
        ("A1_ClampedSwiGLU_Bias", "A3_KBiasSep_AttnSink_SWA"), "rtx-pro-6000", 6, 5, 0, "cpu-basic", 1, 1, 2880,
        "32-expert MoE packaging designed for analytic query-side k_proj.bias handling alongside per-head attention sinks.",
        "https://huggingface.co/openai/gpt-oss-20b/blob/6cee5e81ee83917806bbde320786a8fb61efebee/LICENSE",
        (),
    ),
    ModelFamilySpec(
        "silimistral_24b_v2", "SiliMistral Devstral-24B v2", 6, "mistralai/Devstral-Small-2-24B-Instruct-2512", "d9ff3a2e073c5593f4d4fef4513eb067e862839f",
        "PHASE1_CORE", "apache-2.0", None, False, False, 40, 5120, 131072, 0, 0, 0,
        24011361280, 439000000, 671088640, 671088640, 2097152000, 20132659200, 0, 0,
        1024, "E8_H64", "D4_SHIFT256_H64", "D4_SHIFT256_H64", "E8_H64",
        40, 8, 128, False, 0, 0, 0, 0, "nvfp4", 0, 0, 0, 0, 16384,
        ("ZeroNewKernels_DenseSwiGLU",), "rtx-pro-6000", 7, 5, 0, "cpu-basic", 1, 1, 0,
        "Dense 40-layer GQA and SwiGLU text-only packaging using 4.125 bpw E8_H64 (33 B per 64 weights) attention and 2.125 bpw D4_SHIFT256_H64 (17 B per 64 weights) MLP projections.",
        "https://www.apache.org/licenses/LICENSE-2.0.txt",
        ("vision", "multimodal_projector"),
    ),
    ModelFamilySpec(
        "siliministral_14b_v2", "SiliMinistral-14B v2", 6, "mistralai/Ministral-3-14B-Reasoning-2512", "5d85865c0abc856c74b7e34088d66660f3d6db40",
        "PHASE1_SIBLING", "apache-2.0", None, False, False, 40, 5120, 131072, 0, 0, 0,
        13945031680, 439000000, 671088640, 671088640, 2097152000, 10066329600, 0, 0,
        1024, "E8_H64", "E8_H64", "D4_SHIFT256_H64", "E8_H64",
        40, 8, 128, False, 0, 0, 0, 0, "nvfp4", 0, 0, 0, 0, 16384,
        ("ZeroNewKernels_DenseSwiGLU",), "rtx-pro-6000", 1, 1, 0, None, 0, 1, 0,
        "Dense 4.125 bpw E8_H64 reasoning sibling targeting an 8 GiB VRAM footprint.",
        "https://www.apache.org/licenses/LICENSE-2.0.txt",
        ("vision", "multimodal_projector"),
    ),
    ModelFamilySpec(
        "silimuse_30b_v2", "SiliMuse-Glimmer-30B v2", 5, "meta-models/Muse-Glimmer-30B", "1297fd7dfeac4598948a5d15886968435c81c2b7",
        "PHASE1_CORE", "apache-2.0", None, False, False, 52, 6656, 202048, 0, 0, 0,
        29776626688, 1922000000, 1344831488, 1344831488, 4430000000, 20733000000, 0, 0,
        256, "D4_SHIFT256_H64", "D4_SHIFT256_H64", "D4_SHIFT256_H64", "E8_H64",
        13, 2, 128, False, 39, 2, 128, 2048, "nvfp4", 0, 0, 0, 0, 32768,
        ("A1_LogitSoftcap", "A3_SWA_NoPE_QKScale"), "rtx-pro-6000", 8, 5, 0, "cpu-basic", 1, 1, 0,
        "Dense 52-layer 3:1 SWA-2048 and global NoPE text-only packaging with 2.125 bpw D4_SHIFT256_H64 linear projections, 4.125 bpw E8_H64 LM head, and 8.25 bpw MXFP8_G32 embeddings.",
        "https://huggingface.co/meta-models/Muse-Glimmer-30B/blob/1297fd7dfeac4598948a5d15886968435c81c2b7/LICENSE",
        ("vision", "multimodal_projector"),
    ),
    ModelFamilySpec(
        "siliinkling2_mini_v2", "SiliInkling-2-Mini v2", 8, "thinkingmachines/Inkling-2-Mini", "fcd43a4241eb71e9f56f5f4d4bb125438cc613d9",
        "PHASE1_SIBLING", "apache-2.0", None, False, True, 24, 2304, 201024, 128, 8, 128,
        26388646440, 318000000, 463159296, 463159296, 668000000, 0, 24476000000, 0,
        64, "E8_H64", "D4_SHIFT256_H64", "D4_SHIFT256_H64", "E8_H64",
        4, 8, 128, False, 20, 8, 128, 1024, "nvfp4", 0, 0, 0, 0, 32768,
        ("A1_LogitSoftcap", "A3_SWA_RelBias", "LoopScheduler_L6_18_3Pass"), "rtx-pro-6000", 13, 10, 0, None, 0, 1, 1152,
        "Optional .slqw v5 unification sibling for Inkling-2-Mini looped MoE.",
        "https://huggingface.co/thinkingmachines/Inkling-2-Mini/blob/fcd43a4241eb71e9f56f5f4d4bb125438cc613d9/LICENSE",
        ("vision",),
    ),
    ModelFamilySpec(
        "siligoedel_v3_v2", "SiliGoedel-V3 v2", 9, "PrincetonPLI/Goedel-Prover-V3", "a3c768ef80fa584bee63777bc68eecaf6c0858ca",
        "PHASE1_CORE", "apache-2.0", None, False, False, 64, 5120, 248320, 0, 0, 0,
        27356728560, 460730096, 1271398400, 1271398400, 5956083712, 18397112832, 0, 0,
        1024, "D4_SHIFT256_H128", "D4_SHIFT256_H128", "D4_SHIFT256_H64", "E8_H64",
        16, 4, 256, False, 0, 0, 0, 0, "had16_2p0625", 0, 153942016, 0, 0, 32768,
        ("ZeroNewKernels_GDN_DenseSwiGLU",), "rtx-pro-6000", 9, 5, 48, None, 0, 1, 0,
        "48 GDN + 16 GQA formal prover packed at 2.0625 bpw (per-128 scale) with vision tower stripped.",
        "https://www.apache.org/licenses/LICENSE-2.0.txt",
        ("vision",),
    ),
)
SLUG_TO_SPEC: dict[str, ModelFamilySpec] = {s.slug: s for s in PHASE1_FAMILIES}
CORE6_STAGE2_SLUGS: tuple[str, ...] = (
    "siligptoss_20b_v2",
    "silimistral_24b_v2",
    "silinemotron35_30b_v2",
    "silimuse_30b_v2",
    "siligemma4_31b_v2",
    "siliqwen4_v2_b2pro",
)
REMAINING_STAGE2_SLUGS: tuple[str, ...] = (
    "siligptoss_20b_v2",
    "silimistral_24b_v2",
    "silinemotron35_30b_v2",
    "silimuse_30b_v2",
    "siligemma4_31b_v2",
)


def validate_no_banned_operators(operators: Sequence[str]) -> None:
    for op in operators:
        require(type(op) is str and len(op) > 0, "BAD_OPERATOR", "operator name must be non-empty str")
        if op in SOP22B_BANNED_OPERATORS:
            raise Track2BError("SOP22B_BANNED_OPERATOR", f"banned operator {op!r} rejected")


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


def _resolve_hf_hub_cache_path(
    path: Path,
    *,
    env: Mapping[str, str] | None = None,
    allowed_roots: Sequence[Path] | None = None,
    max_bytes: int = MAX_SAFETENSORS_SHARD_BYTES,
) -> Path:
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
_E2M1_SIGNED_LUT = (
    0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0,
    -0.0, -0.5, -1.0, -1.5, -2.0, -3.0, -4.0, -6.0,
)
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
    (2.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0),
    (-1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0),
    (0.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0),
    (0.0, 0.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0),
    (0.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0, 0.0),
    (0.0, 0.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0),
    (0.0, 0.0, 0.0, 0.0, 0.0, -1.0, 1.0, 0.0),
    (0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5),
)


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


def _murmur3_fmix32(h: int) -> int:
    h &= 0xFFFFFFFF
    h ^= (h >> 16)
    h = (h * 0x85EBCA6B) & 0xFFFFFFFF
    h ^= (h >> 13)
    h = (h * 0xC2B2AE35) & 0xFFFFFFFF
    h ^= (h >> 16)
    return h


def _unpack_e8_64(buf33: bytes | memoryview, *, apply_fwht: bool = True) -> list[float]:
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
    return _fwht64_py(dec) if apply_fwht else dec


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


def read_and_verify_slqw(path: Path, *, max_bytes: int = MAX_SLQW_ARCHIVE_BYTES, chunk_bytes: int = 16 * MIB) -> dict[str, Any]:
    """Fail-closed streaming reader verifying magic, version (4/5), bounds, CRC-32, and SHA-256."""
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
                "family_id": unpacked[30],
                "attn_mask": unpacked[31],
                "ssm_kind": unpacked[32],
                "ffn_act": unpacked[33],
                "n_global_attn_layers": unpacked[34],
                "n_ssm_layers": unpacked[35],
                "swa_window": unpacked[36],
                "global_head_dim": unpacked[37],
            }

        m_off, m_len, p_off, p_len = unpacked[21], unpacked[22], unpacked[23], unpacked[24]
        p_crc_exp, iris_step_exp, iris_full_exp, m_crc_exp = unpacked[25], unpacked[26], unpacked[27], unpacked[28]
        p_sha_exp = unpacked[29]

        require(m_off == SLQW_HEADER_BYTES and 0 < m_len <= 64 * MIB and m_off + m_len <= file_size, "SLQW_BAD_BOUNDS", "manifest OOB")
        require(p_off >= m_off + m_len and (p_off % 64) == 0 and (p_off - (m_off + m_len)) < 64 and p_off + p_len == file_size, "SLQW_BAD_BOUNDS", "payload OOB")

        m_bytes = os.pread(fd, m_len, m_off)
        pad_len = p_off - (m_off + m_len)
        pad_bytes = os.pread(fd, pad_len, m_off + m_len) if pad_len > 0 else b""
        require(all(b == 0 for b in pad_bytes), "SLQW_BAD_HEADER", "non-zero alignment pad")
        require((zlib.crc32(m_bytes) & 0xFFFFFFFF) == m_crc_exp, "SLQW_BAD_CRC32", "manifest CRC-32 mismatch")
        exp_step = _murmur3_fmix32(p_crc_exp ^ m_crc_exp)
        exp_full = _murmur3_fmix32(exp_step ^ p_len)
        require(iris_step_exp == exp_step and iris_full_exp == exp_full, "SLQW_BAD_HEADER", "Murmur3-fmix32 header mix mismatch")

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


def _is_moe_3d_tensor(name: str, shape: tuple[int, ...], spec: ModelFamilySpec) -> bool:
    if len(shape) != 3:
        return False
    low = name.lower()
    if "experts" in low or ".expert" in low:
        return True
    return bool(spec.is_moe and spec.num_experts > 0 and shape[0] == spec.num_experts and shape[1] >= 16 and shape[2] >= 16)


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
    """Resolve and evict cross-shard companion scale tensors via `model.safetensors.index.json` `weight_map`."""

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
                raise Track2BError("UNCONSUMED_WEIGHT_SCALE", f"unsupported weight scale companion suffix {k!r} for base tensor {base_k!r}")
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
            require(self.shard_fetcher is not None, "ST_SCALE_COMPANION_CROSS_SHARD", f"companion scale(s) {req_keys} live in shard {sf_name!r} without fetcher")
            req_set = set(req_keys)
            batch_keys = list(req_keys)
            for sibling_k in self.aux_keys_by_shard.get(sf_name, ()):
                if sibling_k not in req_set and sibling_k not in self.consumed_cross_shard_aux and sibling_k not in self.prefetched_raw:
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
            require(not (has_sc_inv and has_u8_sc), "FP8_AMBIGUOUS_SCALE", f"{k} carries both _scale_inv and U8 _scale")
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
        ext_torch: dict[str, Any] = {ek: _raw_bytes_to_torch_tensor(em, eraw) for ek, (em, eraw) in ext_loaded.items()}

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
            wu, su = w_f8.view(torch.uint8), s_u8.view(torch.uint8)
            require(wu.ndim == su.ndim and tuple(wu.shape[:-1]) == tuple(su.shape[:-1]) and int(wu.shape[-1]) == int(su.shape[-1]) * 32, "MXFP8_SCALE_SHAPE", f"MXFP8 shape mismatch {tuple(wu.shape)} vs {tuple(su.shape)}")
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
                    require(len(shape) < 2, "UNSCALED_U8_WEIGHT", f"{name}: U8 weight tensor shape {shape} lacks MXFP4/NVFP4 companion scales")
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
            if only_emit_names is not None and not _is_moe_3d_tensor(name, sh, spec) and name not in only_emit_names:
                continue
            if dt == "I64":
                if only_emit_names is not None and name not in only_emit_names:
                    continue
                _, _, rb = _rd(name)
                yield (name, sh if sh else (1,), "py_i64", rb)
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


def _codec_group_layout(cid: int) -> tuple[int, int]:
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
    if cid == CODEC_ID_MAP["D4_SHIFT256_H64"]:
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
    raise Track2BError("UNKNOWN_CODEC", f"{tensor_name}: unsupported codec_id={cid}")


def _verify_slqw_manifest_integrity(manifest: Mapping[str, Any], parsed: Mapping[str, Any], spec: ModelFamilySpec) -> dict[str, Any]:
    require(
        parsed.get("version") == SLQW_VERSION_V5
        and isinstance(parsed.get("v5_ext"), Mapping)
        and int(parsed["v5_ext"].get("family_id", -1)) == spec.family_id,
        "STAGE2_ARCHIVE_MISMATCH",
        "staged .slqw v5 archive family mismatch",
    )
    hdr_layers = require_exact_int(parsed.get("num_layers"), "STAGE2_HEADER_GEOM_MISMATCH", "header.num_layers")
    hdr_hidden = require_exact_int(parsed.get("hidden_size"), "STAGE2_HEADER_GEOM_MISMATCH", "header.hidden_size")
    hdr_vocab = require_exact_int(parsed.get("vocab_size"), "STAGE2_HEADER_GEOM_MISMATCH", "header.vocab_size")
    require(
        hdr_layers == spec.num_layers and hdr_hidden == spec.hidden_size and hdr_vocab == spec.vocab_size,
        "STAGE2_HEADER_GEOM_MISMATCH",
        f"header geometry ({hdr_layers}, {hdr_hidden}, {hdr_vocab}) != spec ({spec.num_layers}, {spec.hidden_size}, {spec.vocab_size})",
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
    embed_tensor: str | None = None
    embed_codec: str | None = None
    lm_head_tensor: str | None = None
    lm_head_codec: str | None = None
    for ent in tensors_list:
        require(isinstance(ent, Mapping), "STAGE2_MANIFEST_MISMATCH", "entry must be mapping")
        nm = str(ent.get("name", ""))
        require(bool(nm) and nm not in seen_names, "STAGE2_MANIFEST_MISMATCH", f"invalid/duplicate tensor {nm!r}")
        seen_names.add(nm)
        cid = require_exact_int(ent.get("codec_id"), "STAGE2_MANIFEST_MISMATCH", f"{nm}.codec_id")
        require(cid in _ALL_VALID_CODEC_IDS, "STAGE2_MANIFEST_MISMATCH", f"{nm}: unknown codec_id={cid}")
        off = require_exact_int(ent.get("offset"), "STAGE2_MANIFEST_MISMATCH", f"{nm}.offset")
        nb = require_exact_int(ent.get("nbytes"), "STAGE2_MANIFEST_MISMATCH", f"{nm}.nbytes")
        require(off >= 0 and (off % 64) == 0 and nb > 0 and off + nb <= payload_bytes, "STAGE2_MANIFEST_MISMATCH", f"{nm}: invalid bounds off={off} nb={nb}")
        sh = ent.get("shape")
        require(isinstance(sh, list) and len(sh) >= 1, "STAGE2_MANIFEST_MISMATCH", f"{nm}: missing shape")
        for d in sh:
            require(type(d) is int and d > 0, "STAGE2_MANIFEST_MISMATCH", f"{nm}: bad dim {d!r}")
        exp_nb = _expected_codec_nbytes(cid, sh, nm)
        require(nb == exp_nb, "STAGE2_MANIFEST_NBYTES_MISMATCH", f"{nm}: nbytes={nb} != expected {exp_nb} for codec {_CID_TO_NAME[cid]} shape={sh}")
        spans.append((off, off + nb, nm))
        cname = _CID_TO_NAME[cid]
        codec_hist[cname] = codec_hist.get(cname, 0) + 1
        low_nm = nm.lower()
        if embed_tensor is None and len(sh) == 2 and (low_nm.endswith("embed_tokens.weight") or low_nm.endswith("embeddings.weight")):
            embed_tensor, embed_codec = nm, cname
        if lm_head_tensor is None and len(sh) == 2 and (low_nm == "lm_head.weight" or low_nm.endswith(".lm_head.weight")):
            lm_head_tensor, lm_head_codec = nm, cname

    spans.sort(key=lambda t: (t[0], t[1]))
    prev_end, prev_nm = 0, ""
    for s0, s1, nm in spans:
        require(s0 >= prev_end, "STAGE2_MANIFEST_OVERLAP", f"tensor {nm!r} [{s0}, {s1}) overlaps {prev_nm!r} ending at {prev_end}")
        require((s0 - prev_end) < 64, "STAGE2_MANIFEST_GAP", f"unaligned payload gap of {s0 - prev_end} B before {nm!r}")
        prev_end, prev_nm = s1, nm
    require(0 <= payload_bytes - prev_end < 64, "STAGE2_MANIFEST_GAP", f"trailing unreferenced payload of {payload_bytes - prev_end} B")

    return {
        "status": "PASS",
        "version": SLQW_VERSION_V5,
        "family_id": spec.family_id,
        "num_layers": hdr_layers,
        "hidden_size": hdr_hidden,
        "vocab_size": hdr_vocab,
        "tensor_count": len(tensors_list),
        "codec_histogram": codec_hist,
        "embed_tensor": embed_tensor,
        "embed_codec": embed_codec,
        "lm_head_tensor": lm_head_tensor,
        "lm_head_codec": lm_head_codec,
    }


def _compute_sqnr_slice_plan(
    shape: Sequence[int],
    cid: int,
    *,
    max_elems: int = 4_000_000,
    target_sample_elems: int = 262_144,
) -> list[tuple[int, int]] | None:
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
        require(n_el <= MAX_STDLIB_DEQUANT_ELEMS, "STAGE2_TORCH_REQUIRED", f"{entry['name']} has {n_el} elems (> {MAX_STDLIB_DEQUANT_ELEMS})")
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
            use_fwht = cid == CODEC_ID_MAP["E8_H64"]
            for g in range(ng):
                vals.extend(_unpack_e8_64(buf[g * 33 : (g + 1) * 33], apply_fwht=use_fwht))
        else:
            raise Track2BError("UNKNOWN_CODEC", f"unsupported codec_id={cid}")
    return out_shape, vals


def _dequant_slqw_entry_torch_fd(
    fd: int,
    p_off: int,
    entry: Mapping[str, Any],
    *,
    device: str = "cpu",
    out_dtype: Any | None = None,
    chunk_groups: int = 32768,
    row_ranges: Sequence[tuple[int, int]] | None = None,
) -> tuple[tuple[int, ...], Any]:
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


def _tensor_candidate_stats(ent: Mapping[str, Any]) -> tuple[int, bool, bool, bool, bool]:
    sh = [int(d) for d in ent["shape"]]
    numel = 1
    for d in sh:
        numel *= d
    nm_l = str(ent["name"]).lower()
    is_real_2d = len(sh) >= 2 and min(sh) >= 2 and numel >= 256
    is_nontrivial = numel >= 256
    is_bias_or_scale = ("bias" in nm_l) or ("scale" in nm_l)
    is_routed_moe = (".expert_" in nm_l) or (".experts." in nm_l)
    return numel, is_real_2d, is_nontrivial, is_bias_or_scale, is_routed_moe


def _select_sqnr_candidates(
    tensors_list: Sequence[Mapping[str, Any]],
    *,
    max_tensors: int = 4,
    max_elems: int = 4_000_000,
    prefer_names: set[str] | None = None,
) -> list[dict[str, Any]]:
    """Select real multi-dimensional weight matrices per active codec (+ routed MoE weight when present).

    Never hides behind [1] scalar norms/scales or degenerate [1, D] vectors when nontrivial
    weight tensors (ndim >= 2, min_dim >= 2, numel >= 256; or numel >= 256 for 1D FP32_RAW norms) exist.
    """
    pool = [dict(e) for e in tensors_list if int(e["codec_id"]) != CODEC_ID_MAP["INT64_RAW"]]
    if not pool:
        return []

    def _rank_key(ent: Mapping[str, Any]) -> tuple[int, int, int, int, int, str]:
        nm = str(ent["name"])
        numel, is_real_2d, is_nontrivial, is_bias_or_scale, _ = _tensor_candidate_stats(ent)
        tier = 0 if is_real_2d else (1 if is_nontrivial else 2)
        bias_pen = 1 if is_bias_or_scale else 0
        in_pref = 0 if (prefer_names is None or nm in prefer_names) else 1
        over_cap = 1 if numel > max_elems else 0
        return (tier, bias_pen, in_pref, over_cap, numel, nm)

    by_codec: dict[int, list[dict[str, Any]]] = {}
    for ent in pool:
        by_codec.setdefault(int(ent["codec_id"]), []).append(ent)

    chosen: list[dict[str, Any]] = []
    chosen_names: set[str] = set()
    for cid in sorted(by_codec.keys()):
        best = sorted(by_codec[cid], key=_rank_key)[0]
        chosen.append(best)
        chosen_names.add(str(best["name"]))

    # Ensure MoE archives always certify at least one real 2D routed expert weight matrix.
    has_routed_selected = any(
        _tensor_candidate_stats(e)[1] and not _tensor_candidate_stats(e)[3] and _tensor_candidate_stats(e)[4]
        for e in chosen
    )
    if not has_routed_selected:
        routed_pool = [
            e for e in pool
            if str(e["name"]) not in chosen_names
            and _tensor_candidate_stats(e)[1]
            and not _tensor_candidate_stats(e)[3]
            and _tensor_candidate_stats(e)[4]
        ]
        if routed_pool:
            best_routed = sorted(routed_pool, key=_rank_key)[0]
            chosen.append(best_routed)
            chosen_names.add(str(best_routed["name"]))

    eff_max = max(max_tensors, len(chosen))
    if len(chosen) < eff_max:
        extras = [e for e in pool if str(e["name"]) not in chosen_names]
        if prefer_names is not None:
            pref_extras = [e for e in extras if str(e["name"]) in prefer_names]
            if pref_extras:
                extras = pref_extras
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


def _resolve_hub_client(hub_client: Any | None, eff_env: Mapping[str, str]) -> Any:
    if hub_client is not None:
        return hub_client
    token = str(eff_env.get("HF_TOKEN", "")).strip()
    require(bool(token), "MISSING_HF_TOKEN", "HF_TOKEN secret is required for Stage-2 verification")
    from huggingface_hub import HfApi
    return HfApi(token=token)


def _http_range_read_exact(
    url: str,
    start: int,
    end_inclusive: int,
    *,
    token: str | None = None,
    timeout_s: float = 60.0,
    max_chunk_bytes: int = 64 * MIB,
) -> tuple[bytes, int | None]:
    require(0 <= start <= end_inclusive, "HTTP_RANGE_BAD_BOUNDS", f"invalid HTTP byte range [{start}, {end_inclusive}]")
    want = end_inclusive - start + 1
    require(want <= max_chunk_bytes, "HTTP_RANGE_TOO_LARGE", f"range read {want} B > {max_chunk_bytes} B")
    hdrs: dict[str, str] = {"Range": f"bytes={start}-{end_inclusive}"}
    if token:
        hdrs["Authorization"] = f"Bearer {token}"
    req = urllib.request.Request(url, headers=hdrs)
    with urllib.request.urlopen(req, timeout=timeout_s) as resp:
        status = int(getattr(resp, "status", 0) or resp.getcode())
        require(status == 206, "HTTP_RANGE_UNSUPPORTED", f"expected HTTP 206 Partial Content, got {status}")
        cr = str(resp.headers.get("Content-Range", "") or "").strip()
        m_cr = re.match(r"^bytes\s+(\d+)-(\d+)/(\d+|\*)$", cr)
        require(m_cr is not None, "HTTP_RANGE_MISMATCH", f"missing or malformed Content-Range header: {cr!r}")
        cr_start = int(m_cr.group(1))
        cr_end = int(m_cr.group(2))
        require(
            cr_start == start and cr_end == end_inclusive,
            "HTTP_RANGE_MISMATCH",
            f"Content-Range bytes {cr_start}-{cr_end} != requested {start}-{end_inclusive}",
        )
        total_size: int | None = None
        tot_s = m_cr.group(3)
        if tot_s != "*":
            total_size = int(tot_s)
            require(0 < total_size <= MAX_SAFETENSORS_SHARD_BYTES, "ST_TOO_LARGE", f"remote shard size {total_size} > limit")
            require(end_inclusive < total_size, "HTTP_RANGE_MISMATCH", f"range end {end_inclusive} >= total {total_size}")
        raw = resp.read()
    require(len(raw) == want, "ST_TRUNCATED", f"HTTP range read expected {want} B, got {len(raw)} B")
    return raw, total_size


def _decode_raw_tensor_bytes(raw: bytes, dt: str, shape: tuple[int, ...], tname: str, *, use_torch: bool) -> Any:
    isz = {"F32": 4, "F16": 2, "BF16": 2}.get(dt)
    require(isz is not None, "ST_UNSUPPORTED_DTYPE", f"{tname}: unsupported HTTP-range dtype {dt!r}")
    n_el = 1
    for d in shape:
        n_el *= d
    require(len(raw) == n_el * int(isz), "ST_LEN", f"{tname}: byte length {len(raw)} != {n_el * int(isz)}")
    if use_torch:
        import torch

        dt_map = {"F32": torch.float32, "F16": torch.float16, "BF16": torch.bfloat16}
        t = torch.frombuffer(bytearray(raw), dtype=dt_map[dt]).reshape(shape).clone().to(torch.float32)
        require(bool(torch.isfinite(t).all().item()), "WEIGHT_NONFINITE", f"{tname} non-finite")
        return t
    if dt == "F32":
        vals = list(struct.unpack(f"<{n_el}f", raw))
    elif dt == "F16":
        vals = list(struct.unpack(f"<{n_el}e", raw))
    else:
        vals = [struct.unpack("<f", struct.pack("<I", (raw[2 * i] | (raw[2 * i + 1] << 8)) << 16))[0] for i in range(n_el)]
    for v in vals:
        require(math.isfinite(v), "WEIGHT_NONFINITE", f"{tname} non-finite")
    return (shape, vals)


def _fetch_remote_shard_tensors_via_http_range(
    *,
    repo_id: str,
    rev: str,
    shard_name: str,
    selected_names: set[str],
    row_slices_by_name: Mapping[str, Sequence[tuple[int, int]]],
    weight_map: Mapping[str, str],
    token: str | None,
    use_torch: bool,
    url_builder: Callable[[str, str, str], str] | None = None,
) -> dict[str, Any] | None:
    """Stream ONLY selected `F32`/`F16`/`BF16` tensor byte ranges via HTTP 206 (`0` full-shard disk usage)."""
    url = (
        url_builder(repo_id, rev, shard_name)
        if url_builder is not None
        else f"https://huggingface.co/{repo_id}/resolve/{rev}/{shard_name}"
    )
    try:
        raw8, total_size = _http_range_read_exact(url, 0, 7, token=token)
    except (urllib.error.URLError, Track2BError):
        return None
    (hdr_len,) = struct.unpack("<Q", raw8)
    if hdr_len <= 0 or hdr_len > 64 * MIB or (total_size is not None and 8 + hdr_len > total_size):
        raise Track2BError("ST_BAD_HDR", f"invalid remote safetensors header length {hdr_len}")
    hdr_bytes, _ = _http_range_read_exact(url, 8, 8 + hdr_len - 1, token=token)
    hdr = load_json_strict_bytes(hdr_bytes)
    require(isinstance(hdr, dict), "ST_BAD_HDR", "remote safetensors header must be dict")
    base = 8 + hdr_len

    for nm in sorted(selected_names):
        ub = _upstream_base_name(nm)
        if ub != nm or ub not in hdr or not isinstance(hdr[ub], dict):
            return None
        if str(hdr[ub].get("dtype", "")) not in ("F32", "F16", "BF16"):
            return None
        for suf in ("_scale_inv", "_scale", "_scales", "_blocks", "_amax", "_scale_2", "_outer_scale_denominator"):
            if f"{ub}{suf}" in hdr or f"{ub}{suf}" in weight_map:
                return None

    out: dict[str, Any] = {}
    for nm in sorted(selected_names):
        meta = hdr[nm]
        dt = str(meta["dtype"])
        sh = tuple(require_exact_int(d, "ST_BAD_SHAPE", f"{nm}.shape") for d in meta["shape"])
        for d in sh:
            require(d > 0, "ST_BAD_SHAPE", nm)
        s0 = require_exact_int(meta["data_offsets"][0], "ST_BAD_OFF", "s0")
        s1 = require_exact_int(meta["data_offsets"][1], "ST_BAD_OFF", "s1")
        require(0 <= s0 <= s1 and (total_size is None or base + s1 <= total_size), "ST_BOUNDS", f"{nm} OOB")
        isz = {"F32": 4, "F16": 2, "BF16": 2}[dt]
        n_el = 1
        for d in sh:
            n_el *= d
        require((s1 - s0) == n_el * isz, "ST_LEN", f"{nm}: offsets mismatch")
        rr = row_slices_by_name.get(nm)
        if rr:
            row_stride = n_el // sh[0]
            row_b = row_stride * isz
            if use_torch:
                import torch

                parts_t: list[Any] = []
                for r0, r1 in rr:
                    require(0 <= r0 < r1 <= sh[0], "STAGE2_BAD_SLICE", nm)
                    sl_raw, _ = _http_range_read_exact(url, base + s0 + r0 * row_b, base + s0 + r1 * row_b - 1, token=token)
                    parts_t.append(_decode_raw_tensor_bytes(sl_raw, dt, (r1 - r0, *sh[1:]), nm, use_torch=True))
                out[nm] = torch.cat(parts_t, dim=0)
            else:
                vals_all: list[float] = []
                tot_r = 0
                for r0, r1 in rr:
                    require(0 <= r0 < r1 <= sh[0], "STAGE2_BAD_SLICE", nm)
                    sl_raw, _ = _http_range_read_exact(url, base + s0 + r0 * row_b, base + s0 + r1 * row_b - 1, token=token)
                    _, v_part = _decode_raw_tensor_bytes(sl_raw, dt, (r1 - r0, *sh[1:]), nm, use_torch=False)
                    vals_all.extend(v_part)
                    tot_r += r1 - r0
                out[nm] = ((tot_r, *sh[1:]), vals_all)
        else:
            full_raw, _ = _http_range_read_exact(url, base + s0, base + s1 - 1, token=token)
            out[nm] = _decode_raw_tensor_bytes(full_raw, dt, sh, nm, use_torch=use_torch)
    return out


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
    http_range_url_builder: Callable[[str, str, str], str] | None = None,
    codec_histogram: Mapping[str, int] | None = None,
) -> dict[str, Any]:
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

    require(verify_upstream_sqnr, "STAGE2_SQNR_REQUIRED_FOR_PROMOTION", "upstream SQNR verification cannot be skipped")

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
            by_shard_nontrivial_codecs: dict[str, set[int]] = {}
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
                    numel_e, is_2d_e, is_nt_e, is_bs_e, _ = _tensor_candidate_stats(ent)
                    if (is_2d_e or (cid_e == CODEC_ID_MAP["FP32_RAW"] and is_nt_e)) and not is_bs_e:
                        by_shard_nontrivial_codecs.setdefault(sf_hit, set()).add(cid_e)
                        if numel_e <= max_sqnr_elems:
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
                            -len(by_shard_nontrivial_codecs.get(sf, set()) & uncovered),
                            -len(by_shard_codecs[sf] & uncovered),
                            -len(by_shard_compact_codecs.get(sf, set()) & uncovered),
                            -len(by_shard_cands[sf]),
                            sf,
                        ),
                    )[0]
                    chosen_shards.append(best_sf)
                    chosen_set.add(best_sf)
                    uncovered -= by_shard_nontrivial_codecs.get(best_sf, set()) or by_shard_codecs[best_sf]
                cover_names: set[str] = set()
                for sf in chosen_shards:
                    cover_names.update(by_shard_cands.get(sf, set()))
                selected = _select_sqnr_candidates(tensors_list, max_tensors=max_sqnr_tensors, max_elems=max_sqnr_elems, prefer_names=cover_names)
        except Track2BError:
            raise
        except Exception:
            api = _resolve_hub_client(hub_client, eff_env)
            rfs = sorted(
                fn for fn in api.list_repo_files(repo_id=spec.repo_id, revision=eff_rev)
                if fn.endswith(".safetensors") and "/" not in fn and not fn.startswith("consolidated") and fn != "mtp.safetensors"
            )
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

        range_shards_checked: list[str] = []
        for sf_name, sf_sel_names in fetch_plan:
            remaining_needed = {nm for nm in sf_sel_names if nm not in (ref_torch if use_torch else ref_py)}
            if not remaining_needed:
                continue
            if hf_download_fn is None or http_range_url_builder is not None:
                range_res = _fetch_remote_shard_tensors_via_http_range(
                    repo_id=spec.repo_id,
                    rev=eff_rev,
                    shard_name=sf_name,
                    selected_names=remaining_needed,
                    row_slices_by_name=row_slices_by_name,
                    weight_map=weight_map_rem,
                    token=tok,
                    use_torch=use_torch,
                    url_builder=http_range_url_builder,
                )
                if range_res is not None:
                    remote_shards_checked.append(sf_name)
                    range_shards_checked.append(sf_name)
                    for tn, val in range_res.items():
                        if use_torch:
                            ref_torch[tn] = val
                        else:
                            ref_py[tn] = val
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
        ref_prefix = "hub_upstream_range_ref" if (range_shards_checked and len(range_shards_checked) == len(remote_shards_checked)) else "hub_upstream_ref"
        ref_source = f"{ref_prefix}:{spec.repo_id}@{eff_rev[:12]}:{','.join(remote_shards_checked)}"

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
                tot_el = _entry_numel(ent)
                ent_rec: dict[str, Any] = {
                    "name": nm,
                    "shape": list(sh_dq),
                    "full_shape": [int(d) for d in ent["shape"]],
                    "codec": _CID_TO_NAME[int(ent["codec_id"])],
                    "sqnr_db": round(sqnr_db, 4),
                    "max_abs_err": round(max_ae, 6),
                    "rmse": round(rmse, 6),
                    "sampling_mode": "strided_first_mid_last" if rr is not None else "full",
                    "sampled_elems": int(ref64.numel()),
                    "total_elems": int(tot_el),
                }
                if rr is not None:
                    ent_rec["sampled_row_ranges"] = [[int(a), int(b)] for a, b in rr]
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
                tot_el = _entry_numel(ent)
                ent_rec = {
                    "name": nm,
                    "shape": list(sh_dq),
                    "full_shape": [int(d) for d in ent["shape"]],
                    "codec": _CID_TO_NAME[int(ent["codec_id"])],
                    "sqnr_db": round(sqnr_db, 4),
                    "max_abs_err": round(max_ae, 6),
                    "rmse": round(rmse, 6),
                    "sampling_mode": "strided_first_mid_last" if rr is not None else "full",
                    "sampled_elems": len(v_ref),
                    "total_elems": int(tot_el),
                }
                if rr is not None:
                    ent_rec["sampled_row_ranges"] = [[int(a), int(b)] for a, b in rr]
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


def evaluate_stage2_sqnr_gate(
    sqnr_verify: Mapping[str, Any] | None,
    *,
    codec_histogram: Mapping[str, int] | None = None,
    min_sqnr_floor_db: float | None = None,
    mean_sqnr_floor_db: float | None = None,
    require_upstream_sqnr: bool = True,
) -> dict[str, Any]:
    """Fail-closed Stage-2 SQNR acceptance gate enforcing calibrated per-codec floors & full codec_histogram coverage."""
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
    quant_floors: list[float] = []
    quant_sqnrs: list[float] = []
    fp32_sqnrs: list[float] = []
    failed_tensors: list[dict[str, Any]] = []
    codecs_covered: set[str] = set()
    tensor_sqnrs: list[float] = []
    for ent in per_tensor:
        if not isinstance(ent, Mapping):
            return {"status": "FAIL", "passed": False, "error_code": "STAGE2_NONFINITE_METRIC", "reason": "malformed per_tensor SQNR entry"}
        cname = str(ent.get("codec", ""))
        if cname == "INT64_RAW":
            rmse_i = ent.get("rmse", 0.0)
            if type(rmse_i) is bool or not isinstance(rmse_i, (int, float)) or not math.isfinite(float(rmse_i)) or float(rmse_i) != 0.0:
                return {"status": "FAIL", "passed": False, "error_code": "STAGE2_SQNR_BELOW_THRESHOLD", "reason": f"INT64_RAW tensor {ent.get('name')!r} non-exact rmse={rmse_i!r}"}
            continue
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
        if cname == "FP32_RAW":
            fp32_sqnrs.append(sv_f)
        else:
            quant_floors.append(eff_t_floor)
            quant_sqnrs.append(sv_f)
        if sv_f <= 0.0 or sv_f < eff_t_floor:
            failed_tensors.append({"name": str(ent.get("name", "")), "codec": cname, "sqnr_db": round(sv_f, 4), "required_floor_db": round(eff_t_floor, 4)})

    if not tensor_sqnrs:
        return {"status": "FAIL", "passed": False, "error_code": "STAGE2_SQNR_EMPTY", "reason": "Stage-2 SQNR checked 0 floating-point tensors"}

    eff_min_floor = max(min(codec_floors), float(min_sqnr_floor_db)) if min_sqnr_floor_db is not None else min(codec_floors)
    eff_mean_floor = max(sum(codec_floors) / float(len(codec_floors)), float(mean_sqnr_floor_db)) if mean_sqnr_floor_db is not None else (sum(codec_floors) / float(len(codec_floors)))
    actual_min = min(float(min_v), min(tensor_sqnrs))
    actual_mean = min(float(mean_v), sum(tensor_sqnrs) / float(len(tensor_sqnrs)))

    quant_mean: float | None = (sum(quant_sqnrs) / float(len(quant_sqnrs))) if quant_sqnrs else None
    quant_mean_floor: float | None = None
    if quant_floors:
        q_base = sum(quant_floors) / float(len(quant_floors))
        quant_mean_floor = max(q_base, float(mean_sqnr_floor_db)) if mean_sqnr_floor_db is not None else q_base
    fp32_min: float | None = min(fp32_sqnrs) if fp32_sqnrs else None
    quant_mean_failed = (quant_mean is not None and quant_mean_floor is not None and (quant_mean <= 0.0 or quant_mean < quant_mean_floor))

    missing_codecs = sorted(required_codecs - codecs_covered) if required_codecs is not None else []
    req_codecs_list = sorted(required_codecs) if required_codecs is not None else sorted(codecs_covered)

    if failed_tensors or actual_min <= 0.0 or actual_mean <= 0.0 or actual_min < eff_min_floor or actual_mean < eff_mean_floor or quant_mean_failed:
        return {
            "status": "FAIL", "passed": False, "error_code": "STAGE2_SQNR_BELOW_THRESHOLD",
            "min_sqnr_db": round(actual_min, 4), "mean_sqnr_db": round(actual_mean, 4),
            "min_sqnr_floor_db": round(eff_min_floor, 4), "mean_sqnr_floor_db": round(eff_mean_floor, 4),
            "quantized_mean_sqnr_db": round(quant_mean, 4) if quant_mean is not None else None,
            "quantized_mean_sqnr_floor_db": round(quant_mean_floor, 4) if quant_mean_floor is not None else None,
            "fp32_raw_min_sqnr_db": round(fp32_min, 4) if fp32_min is not None else None,
            "tensors_checked": len(tensor_sqnrs), "required_codecs": req_codecs_list,
            "codecs_covered": sorted(codecs_covered), "missing_codecs": missing_codecs, "failed_tensors": failed_tensors,
            "reason": (
                f"Stage-2 SQNR below calibrated positive floor: min_sqnr_db={actual_min:.4f} "
                f"(floor >= {eff_min_floor:.2f} dB), quantized_mean_sqnr_db={f'{quant_mean:.4f}' if quant_mean is not None else 'N/A'} "
                f"(floor >= {f'{quant_mean_floor:.2f}' if quant_mean_floor is not None else 'N/A'} dB), "
                f"mean_sqnr_db={actual_mean:.4f} (floor >= {eff_mean_floor:.2f} dB), failed_tensors={len(failed_tensors)}"
            ),
        }

    if missing_codecs:
        return {
            "status": "FAIL", "passed": False, "error_code": "STAGE2_SQNR_CODEC_COVERAGE_INCOMPLETE",
            "min_sqnr_db": round(actual_min, 4), "mean_sqnr_db": round(actual_mean, 4),
            "min_sqnr_floor_db": round(eff_min_floor, 4), "mean_sqnr_floor_db": round(eff_mean_floor, 4),
            "quantized_mean_sqnr_db": round(quant_mean, 4) if quant_mean is not None else None,
            "quantized_mean_sqnr_floor_db": round(quant_mean_floor, 4) if quant_mean_floor is not None else None,
            "fp32_raw_min_sqnr_db": round(fp32_min, 4) if fp32_min is not None else None,
            "tensors_checked": len(tensor_sqnrs), "required_codecs": req_codecs_list,
            "codecs_covered": sorted(codecs_covered), "missing_codecs": missing_codecs, "failed_tensors": [],
            "reason": f"Stage-2 SQNR missing active codec(s) from archive codec_histogram: missing={missing_codecs}, covered={sorted(codecs_covered)}",
        }

    return {
        "status": "PASS", "passed": True, "error_code": None,
        "min_sqnr_db": round(actual_min, 4), "mean_sqnr_db": round(actual_mean, 4),
        "min_sqnr_floor_db": round(eff_min_floor, 4), "mean_sqnr_floor_db": round(eff_mean_floor, 4),
        "quantized_mean_sqnr_db": round(quant_mean, 4) if quant_mean is not None else None,
        "quantized_mean_sqnr_floor_db": round(quant_mean_floor, 4) if quant_mean_floor is not None else None,
        "fp32_raw_min_sqnr_db": round(fp32_min, 4) if fp32_min is not None else None,
        "tensors_checked": len(tensor_sqnrs), "required_codecs": req_codecs_list,
        "codecs_covered": sorted(codecs_covered), "missing_codecs": [], "failed_tensors": [],
    }


def compute_nvml_energy_fields(
    *,
    avg_power_w: float | None,
    elapsed_s: float,
    tokens_processed: int,
    temp_c: int | None = None,
    throttle_mask: str = "0x0",
    status_tag: str = "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
) -> dict[str, Any]:
    if avg_power_w is None or not math.isfinite(avg_power_w) or avg_power_w <= 0.0 or elapsed_s <= 0.0:
        return {
            "nvml_avg_power_w": None,
            "energy_j_per_tok": None,
            "energy_tok_per_j": None,
            "energy_wh_run": None,
            "gpu_temp_c": temp_c,
            "throttle_mask": throttle_mask,
            "energy_power_status": status_tag,
            "energy_disclaimer": ENERGY_DISCLAIMER_VERBATIM,
        }
    tot_j = avg_power_w * elapsed_s
    return {
        "nvml_avg_power_w": round(avg_power_w, 3),
        "energy_j_per_tok": round(tot_j / tokens_processed, 6) if tokens_processed > 0 else None,
        "energy_tok_per_j": round(tokens_processed / tot_j, 6) if tokens_processed > 0 else None,
        "energy_wh_run": round(tot_j / 3600.0, 6),
        "gpu_temp_c": temp_c,
        "throttle_mask": throttle_mask,
        "energy_power_status": status_tag,
        "energy_disclaimer": ENERGY_DISCLAIMER_VERBATIM,
    }


def _extract_tie_word_embeddings(config_obj: Mapping[str, Any] | None) -> bool | None:
    if not isinstance(config_obj, Mapping):
        return None
    if isinstance(config_obj.get("tie_word_embeddings"), bool):
        return bool(config_obj["tie_word_embeddings"])
    tc = config_obj.get("text_config")
    if isinstance(tc, Mapping) and isinstance(tc.get("tie_word_embeddings"), bool):
        return bool(tc["tie_word_embeddings"])
    return None


def _build_stripped_disclosure(spec: ModelFamilySpec, stripped_tensors: int) -> str:
    if stripped_tensors <= 0:
        return "0 tensors stripped (upstream base checkpoint is text-only)."
    mods = ", ".join(spec.stripped_modalities) if spec.stripped_modalities else "non-text auxiliary"
    return (
        f"{stripped_tensors} upstream {mods} tensors were omitted during `.slqw v5` packing; "
        f"this checkpoint is text-only and does not accept image, video, or audio inputs or run omitted auxiliary heads."
    )


def render_stage2_model_card(
    spec: ModelFamilySpec,
    *,
    namespace: str,
    repo_name: str,
    archive_filename: str,
    archive_sha256: str,
    archive_bytes: int,
    nvml_receipt: Mapping[str, Any],
    sqnr_verify: Mapping[str, Any],
    sqnr_gate: Mapping[str, Any],
    receipt_filename: str,
    receipt_sha256: str,
    manifest_integrity: Mapping[str, Any] | None = None,
    config_obj: Mapping[str, Any] | None = None,
    stripped_tensors: int = 0,
) -> str:
    """Render an apros-composed HF model card with verified Stage-2 SQNR metrics and honest scope limits."""
    require(_RX_COMMIT_SHA40.match(spec.pinned_sha) is not None, "UNPINNED_SHA", spec.slug)
    require(bool(receipt_sha256) and len(receipt_sha256) == 64, "BAD_RECEIPT_SHA", "receipt_sha256 must be 64 hex chars")
    lic_link = spec.license_link or f"https://huggingface.co/{spec.repo_id}/blob/{spec.pinned_sha}/LICENSE"

    mi = manifest_integrity if isinstance(manifest_integrity, Mapping) else {}
    hdr_layers = int(mi.get("num_layers", spec.num_layers))
    hdr_hidden = int(mi.get("hidden_size", spec.hidden_size))
    hdr_vocab = int(mi.get("vocab_size", spec.vocab_size))
    tensor_count = int(mi.get("tensor_count", 0))
    codec_hist = mi.get("codec_histogram") if isinstance(mi.get("codec_histogram"), Mapping) else (
        sqnr_verify.get("codec_histogram") if isinstance(sqnr_verify.get("codec_histogram"), Mapping) else {}
    )
    hist_summary = ", ".join(f"`{k}`: {v}" for k, v in sorted(codec_hist.items())) if codec_hist else "see receipt"

    embed_codec = str(mi.get("embed_codec") or ("MXFP8_G32" if "MXFP8_G32" in codec_hist else "see receipt"))
    lm_head_codec = mi.get("lm_head_codec")
    tie_emb = _extract_tie_word_embeddings(config_obj)
    if lm_head_codec:
        lm_head_desc = f"`{lm_head_codec}`"
    elif tie_emb is True:
        lm_head_desc = f"tied to `embed_tokens` (`{embed_codec}`)"
    else:
        lm_head_desc = f"`{spec.codec_lm_head}`" if spec.codec_lm_head in codec_hist else f"tied / shared (`{embed_codec}`)"
    moe_desc = f"`{spec.codec_moe}` (`{spec.num_experts}` experts, top-`{spec.top_k}`)" if spec.is_moe else "N/A (dense)"
    stripped_note = _build_stripped_disclosure(spec, stripped_tensors)
    packed_stripped_cell = (
        f"`{tensor_count:,}` packed / `{stripped_tensors:,}` stripped ({', '.join(spec.stripped_modalities) if spec.stripped_modalities and stripped_tensors > 0 else 'text-only'})"
        if tensor_count > 0
        else f"`{stripped_tensors:,}` stripped"
    )

    per_tensor = sqnr_verify.get("per_tensor") or []
    rows_md: list[str] = []
    if sqnr_gate.get("status") == "PASS":
        codecs_csv = ", ".join(f"`{c}`" for c in sqnr_gate.get("codecs_covered", []))
        q_mean = sqnr_gate.get("quantized_mean_sqnr_db")
        q_floor = sqnr_gate.get("quantized_mean_sqnr_floor_db")
        fp32_min = sqnr_gate.get("fp32_raw_min_sqnr_db")
        q_clause = (
            f"quantized-only mean SQNR is `{q_mean:.4f} dB` (calibrated floor `>= {q_floor:.2f} dB`, "
            f"computed strictly without `FP32_RAW`), "
            if (q_mean is not None and q_floor is not None)
            else ""
        )
        fp_clause = f"`FP32_RAW` exactness min SQNR is `{fp32_min:.4f} dB` (`>= 60.0 dB`), " if fp32_min is not None else ""
        scope_para = (
            f"Standalone CPU verification checked `.slqw v5` binary header geometry, payload CRC-32 and SHA-256, "
            f"`SHA256SUMS` parity, and zero-shot dequantization SQNR against pinned upstream safetensors weights "
            f"(`{receipt_filename}`, SHA-256 `{receipt_sha256}`). Across `{sqnr_gate['tensors_checked']}` non-scalar "
            f"checked tensors covering every active archive codec ({codecs_csv}), minimum SQNR is "
            f"`{sqnr_gate['min_sqnr_db']:.4f} dB` (calibrated floor `>= {sqnr_gate['min_sqnr_floor_db']:.1f} dB`), "
            f"{q_clause}{fp_clause}and overall mean SQNR is `{sqnr_gate['mean_sqnr_db']:.4f} dB`, with zero non-finite values. "
            f"Full-model causal LM perplexity (NLL/PPL), `K=1` LoRA recovery, and 8 GiB Ampere GPU execution remain "
            f"`NOT_RUN_IN_STAGE2` and are deferred to full-model runtime evaluation."
        )
        rows_md.append("| Codec | Tensor | Full Shape (Sampling) | Sampled / Total Elems | SQNR (dB) | RMSE | Max Abs Err |")
        rows_md.append("| --- | --- | --- | :---: | :---: | :---: | :---: |")
        for ent in per_tensor:
            fsh = ent.get("full_shape", ent.get("shape", []))
            sh_s = "x".join(str(d) for d in fsh)
            tot_el = int(ent.get("total_elems") or math.prod(int(d) for d in fsh))
            samp_el = int(ent.get("sampled_elems") or math.prod(int(d) for d in ent.get("shape", fsh)))
            pct = (100.0 * samp_el / float(max(1, tot_el)))
            mode = str(ent.get("sampling_mode", "full"))
            rows_md.append(
                f"| `{ent['codec']}` | `{ent['name']}` | `{sh_s}` (`{mode}`) | `{samp_el:,} / {tot_el:,}` (`{pct:.2f}%`) | `{ent['sqnr_db']:.4f}` | `{ent['rmse']:.6f}` | `{ent['max_abs_err']:.6f}` |"
            )
    else:
        err_code = str(sqnr_gate.get("error_code") or "STAGE2_SQNR_FAIL")
        reason = str(sqnr_gate.get("reason") or "Stage-2 SQNR verification failed")
        scope_para = (
            f"Header routing metadata, payload CRC-32, and `SHA256SUMS` parity verified, whereas standalone zero-shot "
            f"dequantization SQNR **FAILED** (`{err_code}`, `{receipt_filename}` SHA-256 `{receipt_sha256}`): {reason}. "
            f"Full-model causal LM perplexity (NLL/PPL), `K=1` LoRA recovery, and 8 GiB Ampere GPU execution remain "
            f"`NOT_RUN_IN_STAGE2`."
        )
        rows_md.append("| Codec | Tensor | Full Shape (Sampling) | Sampled / Total Elems | SQNR (dB) | Required Floor (dB) | Gate |")
        rows_md.append("| --- | --- | --- | :---: | :---: | :---: | :---: |")
        for ent in per_tensor:
            cname = str(ent.get("codec", ""))
            floor_v = STAGE2_CODEC_MIN_SQNR_DB.get(cname, 0.0)
            sv = float(ent.get("sqnr_db", float("nan")))
            st_t = "PASS" if (math.isfinite(sv) and sv > 0.0 and sv >= floor_v) else "FAIL"
            fsh = ent.get("full_shape", ent.get("shape", []))
            sh_s = "x".join(str(d) for d in fsh)
            tot_el = int(ent.get("total_elems") or math.prod(int(d) for d in fsh))
            samp_el = int(ent.get("sampled_elems") or math.prod(int(d) for d in ent.get("shape", fsh)))
            mode = str(ent.get("sampling_mode", "full"))
            rows_md.append(
                f"| `{cname}` | `{ent.get('name', '')}` | `{sh_s}` (`{mode}`) | `{samp_el:,} / {tot_el:,}` | `{sv:.4f}` | `>= {floor_v:.1f}` | `{st_t}` |"
            )

    lic_lines = [f"license: {spec.license}"]
    if spec.license_name:
        lic_lines.append(f"license_name: {spec.license_name}")
    lic_lines.append(f"license_link: {lic_link}")
    fm = "\n".join([
        "---",
        *lic_lines,
        "base_model:",
        f"- {spec.repo_id}",
        "base_model_relation: quantized",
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
    table_block = "\n".join(rows_md)
    gib = archive_bytes / float(GIB)

    return f"""{fm}

# {spec.family_name} (`.slqw v5`)

`{spec.repo_id}` (pinned upstream commit `{spec.pinned_sha}`) is packed here into a single `.slqw v5` binary archive ({gib:.4f} GiB) designed to target an 8 GiB VRAM and 31 GiB host-RAM execution envelope. {spec.notes} Packing ran on a cloud GPU and zero-shot dequantization SQNR checks ran on CPU; runtime VRAM fit, decode throughput, KV-cache behaviour, and end-to-end accuracy on 8 GiB Ampere hardware remain unverified pending Stage-3 runtime evaluation.

## Archive Specification

| Field | Value |
| --- | --- |
| Base model | `{spec.repo_id}` (`{spec.pinned_sha}`) |
| Archive file | `{archive_filename}` (`{archive_bytes:,} B`, `{gib:.4f} GiB`) |
| Archive SHA-256 | `{archive_sha256}` |
| Header geometry (Layers / Hidden / Vocab) | `{hdr_layers}` / `{hdr_hidden}` / `{hdr_vocab}` |
| Tensors packed / stripped | {packed_stripped_cell} |
| Active codec histogram | {hist_summary} |
| Embedding / LM head codecs | `{embed_codec}` / {lm_head_desc} |
| Linear codecs (Sensitive / MLP / MoE) | `{spec.codec_sensitive}` / `{spec.codec_mlp}` / {moe_desc} |
| Block storage rates (incl. scale byte) | `D4_4D4STAR_H64`: `1.5625` bpw (`25 B / 128`); `D4_SHIFT256_H64`: `2.125` bpw (`17 B / 64`); `E8_H64` & `E8_PLE_OFFLINE`: `4.125` bpw (`33 B / 64`); `MXFP8_G32`: `8.25` bpw (`33 B / 32`) |
| Target runtime context / KV mode *(unverified in Stage-2)* | `{spec.target_ctx_tokens}` tokens / `{spec.kv_mode}` |
| Inherited license | `{spec.license}`{f" (`{spec.license_name}`)" if spec.license_name else ""} — full text in [`LICENSE`](./LICENSE) and [`NOTICE_UPSTREAM_LICENSE.txt`](./NOTICE_UPSTREAM_LICENSE.txt) |

## Getting Started

Pull the complete repository so `config.json`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, receipts, and `SHA256SUMS` stay alongside the binary archive:

```bash
hf download {full_repo} --local-dir ./{repo_name}
cd ./{repo_name} && sha256sum -c SHA256SUMS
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

{scope_para}

{table_block}

## Scope & Limitations

- **Text-only modality scope:** {stripped_note}
- **Unverified runtime & downstream metrics:** Weight quantization trades parameter precision for memory footprint; full-model causal LM perplexity, task accuracy, `K=1` LoRA recovery, and 8 GiB Ampere VRAM fit/throughput are `NOT_RUN_IN_STAGE2` and depend on both the runtime kernel implementation and prompt distribution.
- **Upstream licensing:** All redistributed weights remain governed by the upstream license bundled in `LICENSE` and summarized in `NOTICE_UPSTREAM_LICENSE.txt` ({lic_link}).
"""


def scan_dir_no_internal_ids_or_leaks(root_dir: Path) -> dict[str, Any]:
    binary_exts = {".slqw", ".slqi", ".slgb", ".slhs", ".safetensors", ".bin", ".pt", ".so", ".o"}
    scanned = 0
    for cur_root, dirs, files in os.walk(str(root_dir)):
        dirs[:] = sorted(d for d in dirs if d not in (".git", ".cache", "__pycache__"))
        for fn in sorted(files):
            fp = Path(cur_root) / fn
            if fp.suffix.lower() in binary_exts:
                continue
            rel = str(fp.relative_to(root_dir))
            for rx in (_RX_LEAK_PATH_OR_SECRET, _RX_INTERNAL_ID, _RX_VENDOR_LEAK):
                mp = rx.search(rel)
                if mp is not None:
                    raise Track2BError("INTERNAL_ID_OR_LEAK_DETECTED", f"{rel}: path leak {mp.group(0)!r}")
            text = _safe_open_read_bytes(fp, max_bytes=16 * MIB).decode("utf-8")
            scanned += 1
            m1 = _RX_LEAK_PATH_OR_SECRET.search(text)
            if m1 is not None:
                raise Track2BError("INTERNAL_ID_OR_LEAK_DETECTED", f"{fn}: leak {m1.group(0)!r}")
            m2 = _RX_INTERNAL_ID.search(text)
            if m2 is not None:
                raise Track2BError("INTERNAL_ID_OR_LEAK_DETECTED", f"{fn}: internal ID {m2.group(0)!r}")
            m_v = _RX_VENDOR_LEAK.search(text)
            if m_v is not None:
                raise Track2BError("INTERNAL_ID_OR_LEAK_DETECTED", f"{fn}: vendor leak {m_v.group(0)!r}")
            if fn.lower() == "readme.md":
                m3 = _RX_GENERIC_MARKETING_SLOP.search(text)
                if m3 is not None:
                    raise Track2BError("APROS_PROSE_GATE_FAILED", f"{fn}: generic hype {m3.group(0)!r}")
    return {"files_scanned": scanned, "leaks": 0, "internal_ids": 0, "apros_prose_clean": True}


def run_stage2_certify(
    *,
    slug: str,
    target_repo: str,
    repo_revision: str,
    out_dir: Path,
    model_dir: Path | None = None,
    namespace: str = "ahrazzle",
    confirm_paid_run: bool = False,
    device: str = "cpu",
    prefer_torch: bool = True,
    max_sqnr_tensors: int = 4,
    min_sqnr_floor_db: float | None = None,
    mean_sqnr_floor_db: float | None = None,
    hub_client: Any | None = None,
    hf_download_fn: Callable[..., str] | None = None,
    env: Mapping[str, str] | None = None,
) -> dict[str, Any]:
    """Fail-closed cpu-basic Stage-2 `.slqw v5` verification, synced receipt upload, and README update."""
    eff_env = os.environ if env is None else env
    t_start = time.monotonic()
    out_resolved = out_dir.resolve()
    canonical_slug = resolve_slug_or_family(slug) if slug else ""
    receipt_filename = "stage2_sqnr_receipt.json"

    job_id = str(eff_env.get("HF_JOB_ID", "")).strip()
    require(confirm_paid_run and bool(job_id), "LIVE_SPEND_GUARD_BLOCKED", "Refusing Stage-2 certify without --confirm-paid-run and active HF_JOB_ID.")
    require(namespace in ("ahrazzle", "M-Labs"), "BAD_NAMESPACE", f"unsupported namespace {namespace!r}")
    require(canonical_slug in SLUG_TO_SPEC, "UNKNOWN_SLUG", f"unknown slug {slug!r}")
    require("/Projects/expedi" + "tion" not in str(out_resolved), "EXPEDITION_WEIGHTS_FORBIDDEN", "cannot stage weights inside expedition")
    require(device.strip().lower() == "cpu", "CPU_BASIC_ONLY", f"Stage-2 certification requires cpu device, got {device!r}")

    eff_rev = repo_revision.strip()
    require(_RX_COMMIT_SHA40.match(eff_rev) is not None, "UNPINNED_REPO_REVISION", f"expected 40-char --repo-revision, got {repo_revision!r}")
    require(bool(target_repo) and target_repo.startswith(f"{namespace}/"), "BAD_TARGET_REPO", f"target_repo {target_repo!r} must live under {namespace}/")

    spec = SLUG_TO_SPEC[canonical_slug]
    validate_no_banned_operators(spec.required_adapters)

    active_hub_api = _resolve_hub_client(hub_client, eff_env)
    info = active_hub_api.repo_info(repo_id=target_repo, repo_type="model")
    require(getattr(info, "private", None) is True, "REPO_NOT_PRIVATE", f"refusing Stage-2 certify on non-private repo {target_repo!r}")
    live_sha = str(getattr(info, "sha", "") or "").strip()
    if live_sha:
        require(live_sha == eff_rev, "REPO_REVISION_MISMATCH", f"live {target_repo} sha {live_sha} != pinned {eff_rev}")

    out_resolved.mkdir(parents=True, exist_ok=True)
    archive_path = out_resolved / f"{canonical_slug}.slqw"
    if not archive_path.is_file():
        active_hub_api.snapshot_download(repo_id=target_repo, revision=eff_rev, local_dir=str(out_resolved))

    cfg_raw = _safe_open_read_bytes(out_resolved / "config.json", max_bytes=4 * MIB)
    cfg_obj = load_json_strict_bytes(cfg_raw)
    require(isinstance(cfg_obj, dict), "BAD_CONFIG_JSON", "config.json must be JSON object")
    notice_raw = _safe_open_read_bytes(out_resolved / "NOTICE_UPSTREAM_LICENSE.txt", max_bytes=4 * MIB)
    require(len(notice_raw.strip()) > 0, "MISSING_NOTICE_FILE", "NOTICE_UPSTREAM_LICENSE.txt is empty")
    lic_path = out_resolved / "LICENSE"
    require(lic_path.is_file() and not lic_path.is_symlink(), "MISSING_LICENSE_FILE", "missing canonical LICENSE file")
    lic_raw = _safe_open_read_bytes(lic_path, max_bytes=4 * MIB)
    require(len(lic_raw.strip()) > 0, "MISSING_LICENSE_FILE", "LICENSE file is empty")

    parsed = read_and_verify_slqw(archive_path)
    manifest_integrity = _verify_slqw_manifest_integrity(parsed["manifest"], parsed, spec)

    s1_rec_path = out_resolved / "verification_receipt.json"
    require(s1_rec_path.is_file() and not s1_rec_path.is_symlink(), "STAGE2_MISSING_STAGE1_RECEIPT", "missing verification_receipt.json")
    s1_rec = load_json_strict_bytes(_safe_open_read_bytes(s1_rec_path, max_bytes=4 * MIB))
    require(isinstance(s1_rec, dict), "STAGE2_RECEIPT_MISMATCH", "verification_receipt.json must be dict")
    require(s1_rec.get("slug") == spec.slug, "STAGE2_RECEIPT_MISMATCH", "Stage-1 receipt slug mismatch")
    require(s1_rec.get("base_model") == spec.repo_id, "STAGE2_RECEIPT_MISMATCH", "Stage-1 receipt base_model mismatch")
    require(s1_rec.get("base_model_sha") == spec.pinned_sha, "STAGE2_RECEIPT_MISMATCH", "Stage-1 receipt base_model_sha mismatch")
    require(s1_rec.get("archive_sha256") == parsed["archive_sha256"], "STAGE2_RECEIPT_MISMATCH", "Stage-1 receipt archive_sha256 mismatch")
    stage1_nvml = s1_rec["nvml_telemetry"] if isinstance(s1_rec.get("nvml_telemetry"), Mapping) else None
    stripped_count = int(s1_rec.get("stripped_tensors", 0) or 0)

    sums_raw = _safe_open_read_bytes(out_resolved / "SHA256SUMS", max_bytes=4 * MIB).decode("utf-8")
    verified_files = 0
    verified_names: set[str] = set()
    for line in sums_raw.splitlines():
        if not line.strip():
            continue
        parts = line.split("  ", 1)
        require(len(parts) == 2, "SHA256SUMS_MALFORMED", "malformed SHA256SUMS entry")
        exp_h, fn = parts
        require(
            bool(fn) and "/" not in fn and "\\" not in fn and ".." not in fn and not fn.startswith("."),
            "SHA256SUMS_UNSAFE_PATH",
            f"unsafe SHA256SUMS filename {fn!r}",
        )
        cand_p = out_resolved / fn
        require(not cand_p.is_symlink() and cand_p.resolve().parent == out_resolved, "SHA256SUMS_UNSAFE_PATH", f"path escapes staging dir: {fn!r}")
        if fn == archive_path.name:
            got_h = str(parsed["archive_sha256"])
        else:
            got_h, _ = _sha256_file_streaming(cand_p)
        require(got_h == exp_h, "SHA256SUMS_MISMATCH", f"digest mismatch for {fn}")
        verified_names.add(fn)
        verified_files += 1
    required_input_files = {"LICENSE", "NOTICE_UPSTREAM_LICENSE.txt", "README.md", "config.json", "verification_receipt.json", archive_path.name}
    missing_req_sums = sorted(required_input_files - verified_names)
    require(
        len(missing_req_sums) == 0,
        "SHA256SUMS_INCOMPLETE",
        f"missing required SHA256SUMS entries: {missing_req_sums}",
    )

    sqnr_verify = _run_zeroshot_dequant_sqnr_verify(
        archive_path=archive_path,
        manifest=parsed["manifest"],
        p_off=int(parsed["payload_offset"]),
        model_dir=model_dir,
        spec=spec,
        eff_rev=spec.pinned_sha,
        eff_env=eff_env,
        prefer_torch=prefer_torch,
        device="cpu",
        verify_upstream_sqnr=True,
        max_sqnr_tensors=max_sqnr_tensors,
        hub_client=active_hub_api,
        hf_download_fn=hf_download_fn,
        codec_histogram=manifest_integrity["codec_histogram"],
    )

    elapsed_s = round(max(time.monotonic() - t_start, 1e-6), 3)
    nvml_receipt = compute_nvml_energy_fields(
        avg_power_w=None, elapsed_s=elapsed_s, tokens_processed=0, status_tag="UNCONTROLLED_LAPTOP_NOT_CLAIMED",
    )
    sqnr_gate = evaluate_stage2_sqnr_gate(
        sqnr_verify,
        codec_histogram=manifest_integrity["codec_histogram"],
        min_sqnr_floor_db=min_sqnr_floor_db,
        mean_sqnr_floor_db=mean_sqnr_floor_db,
        require_upstream_sqnr=True,
    )

    # Remove obsolete legacy Stage-2 receipt if present (e.g. unified siliqwen4 migration).
    legacy_verify_receipt = out_resolved / "stage2_verify_receipt.json"
    had_legacy_verify_receipt = legacy_verify_receipt.is_file() and not legacy_verify_receipt.is_symlink()
    if had_legacy_verify_receipt:
        legacy_verify_receipt.unlink()

    existing_final_names = {
        p.name for p in out_resolved.iterdir()
        if p.is_file() and not p.is_symlink() and p.name != "SHA256SUMS" and not p.name.startswith(".")
    }
    expected_final_files = sorted(existing_final_names | {"README.md", receipt_filename, "verification_receipt.json"})

    passed = sqnr_gate["status"] == "PASS"
    receipt_obj: dict[str, Any] = {
        "schema": "siliquant.slqw5_stage2_receipt.v1",
        "status": "PASS" if passed else "FAIL",
        "error_code": None if passed else sqnr_gate.get("error_code"),
        "failure_reason": None if passed else sqnr_gate.get("reason"),
        "stage2_mode": "cpu_verify_sqnr_certify",
        "stage2_hardware_flavor": "cpu-basic",
        "real_causal_lm_nll_ppl_status": "NOT_RUN_IN_STAGE2",
        "lora_k1_recovery_status": "NOT_RUN_IN_STAGE2",
        "ampere_8gb_runtime_status": "NOT_RUN_IN_STAGE2",
        "deferred_stage3_scope": (
            "Full-model causal LM NLL/PPL, K=1 LoRA recovery (targeting _linear_packed projections only), "
            "and 8 GiB Ampere VRAM/runtime execution are deferred to Stage-3 evaluation and are never fabricated in Stage-2."
        ),
        "slug": spec.slug,
        "namespace": namespace,
        "repo_id": target_repo,
        "source_repo_revision": eff_rev,
        "base_model": spec.repo_id,
        "base_model_sha": spec.pinned_sha,
        "license": spec.license,
        "license_name": spec.license_name,
        "license_link": spec.license_link,
        "stripped_tensors": stripped_count,
        "stripped_tensors_disclosure": _build_stripped_disclosure(spec, stripped_count),
        "input_sha256sums_verified_entries": verified_files,
        "verified_sha256sums_entries": len(expected_final_files),
        "archive_file": archive_path.name,
        "archive_bytes": int(parsed["file_bytes"]),
        "archive_sha256": str(parsed["archive_sha256"]),
        "payload_sha256": str(parsed["payload_sha256"]),
        "cuda_guard": {"cuda_required": False, "cuda_available": False, "device": "cpu"},
        "manifest_integrity": manifest_integrity,
        "zeroshot_dequant_sqnr": sqnr_verify,
        "sqnr_gate": sqnr_gate,
        "nvml_telemetry": nvml_receipt,
        "duration_s": elapsed_s,
    }

    rec_bytes = json.dumps(receipt_obj, sort_keys=True, indent=2).encode("utf-8") + b"\n"
    _safe_atomic_write_bytes(out_resolved / receipt_filename, rec_bytes)
    rec_sha256 = hashlib.sha256(rec_bytes).hexdigest()

    # Sync verification_receipt.json cleanly: remove internal workflow keys and record verified Stage-2 status.
    updated_s1 = dict(s1_rec)
    for internal_k in ("apros_external_writing_gate", "budget_usd_exact", "delivery_mode", "pulled_from_staging_repo", "staging_revision"):
        updated_s1.pop(internal_k, None)
    updated_s1["license_link"] = spec.license_link
    updated_s1["stage2_standalone_verify_status"] = "PASS" if passed else "FAIL"
    updated_s1["stage2_sqnr_receipt_file"] = receipt_filename
    updated_s1["stage2_sqnr_receipt_sha256"] = rec_sha256
    updated_s1["stage2_min_sqnr_db"] = sqnr_gate["min_sqnr_db"]
    updated_s1["stage2_quantized_mean_sqnr_db"] = sqnr_gate.get("quantized_mean_sqnr_db")
    updated_s1["stage2_mean_sqnr_db"] = sqnr_gate["mean_sqnr_db"]
    updated_s1["text_only_quantized"] = True
    updated_s1["stripped_tensors"] = stripped_count
    updated_s1["stripped_tensors_disclosure"] = _build_stripped_disclosure(spec, stripped_count)
    updated_s1["real_causal_lm_nll_ppl_status"] = "NOT_RUN_IN_STAGE2"
    updated_s1["lora_k1_recovery_status"] = "NOT_RUN_IN_STAGE2"
    updated_s1["ampere_8gb_runtime_status"] = "NOT_RUN_IN_STAGE2"
    _safe_atomic_write_bytes(s1_rec_path, json.dumps(updated_s1, sort_keys=True, indent=2).encode("utf-8") + b"\n")

    repo_name = target_repo.split("/", 1)[1]
    card_nvml = stage1_nvml if (nvml_receipt.get("nvml_avg_power_w") is None and stage1_nvml is not None) else nvml_receipt
    card_md = render_stage2_model_card(
        spec,
        namespace=namespace,
        repo_name=repo_name,
        archive_filename=archive_path.name,
        archive_sha256=str(parsed["archive_sha256"]),
        archive_bytes=int(parsed["file_bytes"]),
        nvml_receipt=card_nvml,
        sqnr_verify=sqnr_verify,
        sqnr_gate=sqnr_gate,
        receipt_filename=receipt_filename,
        receipt_sha256=rec_sha256,
        manifest_integrity=manifest_integrity,
        config_obj=cfg_obj,
        stripped_tensors=stripped_count,
    )
    _safe_atomic_write_bytes(out_resolved / "README.md", card_md.encode("utf-8"))

    actual_final_files = sorted(
        p.name for p in out_resolved.iterdir()
        if p.is_file() and not p.is_symlink() and p.name != "SHA256SUMS" and not p.name.startswith(".")
    )
    require(
        actual_final_files == expected_final_files,
        "SHA256SUMS_COUNT_MISMATCH",
        f"final file set {actual_final_files} != expected {expected_final_files}",
    )
    new_sums: list[str] = []
    for fn in actual_final_files:
        if fn == archive_path.name:
            dh = str(parsed["archive_sha256"])
        else:
            dh, _ = _sha256_file_streaming(out_resolved / fn)
        new_sums.append(f"{dh}  {fn}\n")
    _safe_atomic_write_bytes(out_resolved / "SHA256SUMS", "".join(new_sums).encode("utf-8"))

    hygiene = scan_dir_no_internal_ids_or_leaks(out_resolved)
    info_pre_push = active_hub_api.repo_info(repo_id=target_repo, repo_type="model")
    require(getattr(info_pre_push, "private", None) is True, "REPO_NOT_PRIVATE", f"repo {target_repo!r} became non-private")

    upload_files = ["README.md", receipt_filename, "verification_receipt.json", "SHA256SUMS"]
    commit_msg = (
        f"Stage-2 verified 2D-weight .slqw v5 SQNR ({sqnr_gate['min_sqnr_db']:.2f} dB min / {sqnr_gate.get('quantized_mean_sqnr_db', sqnr_gate['mean_sqnr_db']):.2f} dB q-mean) & synced receipts for {spec.slug}"
        if passed
        else f"Stage-2 FAIL diagnostic for {spec.slug}: {sqnr_gate.get('error_code')}"
    )
    if hasattr(active_hub_api, "create_commit"):
        from huggingface_hub import CommitOperationAdd, CommitOperationDelete

        ops: list[Any] = [
            CommitOperationAdd(path_in_repo=fn, path_or_fileobj=_safe_open_read_bytes(out_resolved / fn, max_bytes=16 * MIB))
            for fn in upload_files
        ]
        if had_legacy_verify_receipt:
            ops.append(CommitOperationDelete(path_in_repo="stage2_verify_receipt.json"))
        cr = active_hub_api.create_commit(
            repo_id=target_repo,
            repo_type="model",
            operations=ops,
            commit_message=commit_msg,
            parent_commit=eff_rev,
        )
    else:
        cr = active_hub_api.upload_folder(
            repo_id=target_repo,
            repo_type="model",
            folder_path=str(out_resolved),
            allow_patterns=upload_files,
            commit_message=commit_msg,
        )

    c_oid = getattr(cr, "oid", None) or (cr.get("oid") if isinstance(cr, Mapping) else None)
    hub_up = {
        "uploaded": True,
        "repo_id": target_repo,
        "private": True,
        "commit_sha": str(c_oid) if c_oid else None,
        "files": upload_files,
        "deleted_legacy_files": ["stage2_verify_receipt.json"] if had_legacy_verify_receipt else [],
    }
    ret_obj = dict(receipt_obj)
    ret_obj["receipt_sha256"] = rec_sha256
    ret_obj["hygiene"] = hygiene
    ret_obj["hub_upload"] = hub_up
    gc.collect()
    return ret_obj


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Stage-2 cpu-basic SQNR certification for private .slqw v5 repos")
    parser.add_argument("--slug", required=True, help="Target model slug")
    parser.add_argument("--target-repo", required=True, help="Private HF repo ID (e.g. ahrazzle/siligptoss-20b-v2)")
    parser.add_argument("--repo-revision", required=True, help="Pinned 40-char Stage-1 commit SHA on target repo")
    parser.add_argument("--out-dir", default="", help="Staging workdir (defaults to /outputs/<slug>)")
    parser.add_argument("--namespace", default="ahrazzle", choices=("ahrazzle", "M-Labs"))
    parser.add_argument("--confirm-paid-run", action="store_true", help="Required alongside HF_JOB_ID")
    parser.add_argument("--device", default="cpu", help="Must be cpu")
    parser.add_argument("--max-sqnr-tensors", type=int, default=4, help="Minimum/target tensors per run (covers all active codecs)")
    args = parser.parse_args(list(argv) if argv is not None else None)

    eff_slug = resolve_slug_or_family(args.slug)
    out_p = Path(args.out_dir) if args.out_dir else Path(f"/outputs/{eff_slug}")
    res = run_stage2_certify(
        slug=eff_slug,
        target_repo=args.target_repo,
        repo_revision=args.repo_revision,
        out_dir=out_p,
        namespace=args.namespace,
        confirm_paid_run=args.confirm_paid_run,
        device=args.device,
        max_sqnr_tensors=args.max_sqnr_tensors,
    )
    sys.stdout.write(json.dumps(res, sort_keys=True, indent=2) + "\n")
    return 0 if res.get("status") == "PASS" else 2


if __name__ == "__main__":
    raise SystemExit(main())
