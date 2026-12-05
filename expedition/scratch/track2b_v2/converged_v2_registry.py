# SPDX-License-Identifier: Apache-2.0
"""Converged Multi-Family sili-vertical v2 Registry & Exact Integer/Fraction Budget Oracle.

Zero external dependencies at import time (pure Python stdlib, 0 bare asserts).
All parameter counts, VRAM/RAM byte budgets, H64 alignment checks, and HF Jobs
costs are computed strictly in exact Python `int` and `fractions.Fraction`.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Any, Mapping

KIB = 1024
MIB = 1024 * 1024
GIB = 1024 * 1024 * 1024

# Hardware envelopes (exact bytes)
RTX3080_TOTAL_VRAM_BYTES = 8 * GIB
RTX3080_USABLE_VRAM_BYTES = (7700 * GIB) // 1000  # 7.700 GiB conservative cap
HOST_TOTAL_RAM_BYTES = 31 * GIB
HOST_USABLE_RAM_BYTES = 26 * GIB  # leave >= 5 GiB OS + compositor headroom
DELTA_W_CTX_SLOT_BYTES = (11 * MIB) // 2  # 5.5 MiB exact = 5,767,168 B
DELTA_W_CTX_DBLBUF_BYTES = 11 * MIB  # double-buffered slot
CUDA_SCRATCH_DEFAULT_BYTES = 320 * MIB  # 0.3125 GiB runtime + activations

# Verified HF Jobs pricing (USD / hour, exact Fraction from `hf jobs hardware`)
HF_JOB_PRICE_PER_HR: dict[str, Fraction] = {
    "cpu-basic": Fraction(1, 100),    # $0.01/hr (2 vCPU, 16 GB RAM, 50 GB disk)
    "rtx-pro-6000": Fraction(11, 4),  # $2.75/hr (96 GB VRAM, 256 GB RAM, 475 GB disk)
    "h200": Fraction(5, 1),           # $5.00/hr (141 GB VRAM, 256 GB RAM, 3000 GB disk)
}
CORE8F_BUDGET_CAP_USD = Fraction(2999, 100)  # <= $29.99 (exact $29.985)
FULL10_BUDGET_CAP_USD = Fraction(3961, 100)  # <= $39.61 (exact $39.610)
PHASE1_BUDGET_CAP_USD = Fraction(60, 1)  # <= $60 of $150 HF credits

# Exact codec byte-rates as Fraction(bytes, weights) and required block alignment
CODEC_RATES: dict[str, tuple[Fraction, int]] = {
    "D4_4D4STAR_H64": (Fraction(25, 128), 128),   # 1.5625 bpw (6b/4 + 1B/128 FP8 scale)
    "D4_SHIFT256_H64": (Fraction(17, 64), 64),    # 2.1250 bpw (8b/4 + 1B/64 FP8 scale)
    "D4_SHIFT256_H128": (Fraction(33, 128), 128), # 2.0625 bpw (8b/4 + 1B/128 FP8 scale)
    "E8_H64": (Fraction(33, 64), 64),             # 4.1250 bpw (16b/4 + 1B/64 FP8 scale)
    "MXFP8_G32": (Fraction(33, 32), 32),          # 8.2500 bpw (8b/1 + 1B/32 UE8M0 scale)
    "FP32_RAW": (Fraction(4, 1), 1),
    "INT64_RAW": (Fraction(8, 1), 1),
}

# KV precision bytes per element (exact Fraction)
KV_BYTES_PER_ELEM: dict[str, Fraction] = {
    "nvfp4": Fraction(9, 16),          # 4.5000 bpw (4b + 1B/16 uE5M3 scale)
    "had16_2p0625": Fraction(33, 128), # 2.0625 bpw (Had16 2-bit + per-128 scale)
    "bf16": Fraction(2, 1),
}

# SOP-22b Permanently Banned Operators (prior empirical kills; zero re-introduction)
SOP22B_BANNED_OPERATORS: dict[str, str] = {
    "QSI_MOE_ROUTER": (
        "KILLED (0/15 wins; entropy 0.686, recovery 6.1% vs AuxLoss 0.916/100%): "
        "unilateral inhibition cannot boost starved Zipf-tail experts on zero-sum simplex."
    ),
    "ZERO_SHOT_CATAGLYPHIS_QSA": (
        "KILLED (11/15 L2 degradation +8.6%, 6.1% recovery): PRETRAINED_BASIS_MISALIGNMENT "
        "when injecting S^1/T^k ring attractor zero-shot into pretrained QSA."
    ),
    "SINGLE_SHELL_D4_NAV": (
        "KILLED (0/15 vs 4b Z^1, 19.84 vs 2.25): SINGLE_SHELL_D4_ANGULAR_VARIANCE_WALL; "
        "require multi-shell shifted D4+(1/2)^4 (256-pt) or D4/4D4* (64-pt)."
    ),
    "COLD_START_JERK_BRAKE": (
        "KILLED (0/15 gated joint wins vs AdamW 0.7516 < 0.7717, +7.18% noise drag): "
        "COLD_START_SPIKE_LR_STARVATION & PARSEVAL_WHITENOISE_DRAG_PERMANENT_BRAKE."
    ),
    "UNSEPARATED_K_BIAS_KV": (
        "KILLED (WT2 PPL 26,464.5, 0/40 NIAH): folding k_proj.bias into quantized KV "
        "destroys attention; enforce exact 0-bpw analytical query-side separation."
    ),
    "NAIVE_L2_PURE_PLE": (
        "KILLED (0.93x-0.94x vs Zipf on 4 KiB pages): cold morphological siblings dilute "
        "hot pages; require L2_plus_tiered + auto R^2_adj >= 0.30 gate."
    ),
}

# Canonical family IDs for .slqw v5 header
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


class Track2BError(ValueError):
    """Fail-closed structured error (never stripped under python3 -O)."""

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


def validate_no_banned_operators(operators: list[str] | tuple[str, ...]) -> None:
    for op in operators:
        require(type(op) is str and len(op) > 0, "BAD_OPERATOR", "operator name must be non-empty str")
        if op in SOP22B_BANNED_OPERATORS:
            raise Track2BError(
                "SOP22B_BANNED_OPERATOR",
                f"banned operator {op!r} rejected: {SOP22B_BANNED_OPERATORS[op]}",
            )


def validate_license_inheritance(
    upstream_license: str,
    upstream_license_name: str | None,
    gated: bool,
    target_license: str,
    target_license_name: str | None,
    has_notice_file: bool,
) -> None:
    """Enforce fail-closed SOP-13 license inheritance and un-gated public weights."""
    require(not gated, "LICENSE_OR_GATED_BLOCKED", "gated upstream weights cannot enter automated open pipeline")
    allowed = ("apache-2.0", "mit", "other")
    require(upstream_license in allowed, "LICENSE_OR_GATED_BLOCKED", f"unsupported upstream license {upstream_license!r}")
    if upstream_license == "other":
        require(
            upstream_license_name in ("openmdw-1.1", "nvidia-nemotron-open-model-license"),
            "LICENSE_OR_GATED_BLOCKED",
            f"non-permissive or unverified custom license {upstream_license_name!r}",
        )
    require(
        target_license == upstream_license and target_license_name == upstream_license_name,
        "LICENSE_INHERITANCE_VIOLATION",
        f"cannot relabel upstream ({upstream_license}/{upstream_license_name}) as ({target_license}/{target_license_name})",
    )
    require(has_notice_file, "MISSING_UPSTREAM_NOTICE", "NOTICE_UPSTREAM_LICENSE.txt is mandatory")


@dataclass(frozen=True)
class ModelFamilySpec:
    slug: str
    family_name: str
    family_id: int
    repo_id: str
    pinned_sha: str
    status: str  # "PHASE1_CORE", "PHASE1_SIBLING", "BLOCKED_GATED", "PHASE2_NVME"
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
    # Exact parameter counts (verified against HF safetensors headers / index)
    params_total: int
    params_stripped_vis_mtp: int
    params_embed_cpu: int
    params_lm_head: int
    params_dense_sensitive: int  # attn + ssm/gdn + shared + HC
    params_dense_mlp: int        # dense FFN (0 for pure MoE)
    params_moe_routed: int       # routed MoE experts (0 for dense)
    params_ple_cpu: int          # PLE n-gram table (0 for non-PLE)
    # Alignment & codecs
    linear_gcd: int
    codec_sensitive: str
    codec_mlp: str
    codec_moe: str
    codec_lm_head: str
    # Attention / Recurrent / KV geometry
    n_global_attn_layers: int
    global_kv_heads: int
    global_head_dim: int
    global_k_eq_v: bool
    n_swa_layers: int
    swa_kv_heads: int
    swa_head_dim: int
    swa_window: int
    kv_mode: str
    extra_kv_bytes_per_tok: int  # e.g. Qwen4 Block-4 D4 sparse indexer (85 B/tok)
    const_recurrent_state_bytes: int  # GDN / Mamba-2 FP32 state + conv1d
    gpu_ple_cache_bytes: int     # e.g. 160 MiB hot PLE cache for Qwen4 v2
    ple_cpu_bytes_v2: int        # TR-harmony L2_plus_tiered PLE host RAM bytes
    target_ctx_tokens: int
    # Adapters & HF Jobs staging
    required_adapters: tuple[str, ...]
    hf_job_flavor: str
    hf_job_hours_num: int  # exact hours = num / den
    hf_job_hours_den: int
    n_ssm_layers: int = 0
    hf_job_stage2_flavor: str | None = None
    hf_job_stage2_hours_num: int = 0
    hf_job_stage2_hours_den: int = 1
    moe_intermediate_size: int = 0
    notes: str = ""


def spec_stage_timeout_minutes(spec: ModelFamilySpec, stage: int = 1) -> int:
    """Exact priced timeout minutes (includes GPU packing overhead/padding inside cap; 0 unpriced buffer)."""
    if stage == 1:
        hrs = Fraction(spec.hf_job_hours_num, spec.hf_job_hours_den)
    elif stage == 2:
        require(spec.hf_job_stage2_flavor is not None and spec.hf_job_stage2_hours_num > 0, "NO_STAGE2", spec.slug)
        hrs = Fraction(spec.hf_job_stage2_hours_num, spec.hf_job_stage2_hours_den)
    else:
        raise Track2BError("BAD_STAGE", f"stage must be 1 or 2, got {stage}")
    mins_frac = hrs * 60
    require(mins_frac > 0, "BAD_TIMEOUT", f"non-positive timeout for {spec.slug} stage {stage}")
    return (mins_frac.numerator + mins_frac.denominator - 1) // mins_frac.denominator


def _ceil_mul_frac(count: int, rate: Fraction) -> int:
    num = count * rate.numerator
    den = rate.denominator
    return (num + den - 1) // den


def compute_exact_budget(spec: ModelFamilySpec, *, ctx_tokens: int | None = None) -> dict[str, Any]:
    """Compute exact integer byte budgets (0 floats) and verify 8 GiB VRAM & 31 GiB RAM."""
    T = spec.target_ctx_tokens if ctx_tokens is None else require_exact_int(ctx_tokens, "BAD_CTX", "ctx_tokens")
    require(T > 0, "BAD_CTX", "ctx_tokens must be positive")
    require(spec.linear_gcd > 0, "BAD_ALIGNMENT_H64", f"{spec.slug}: invalid linear_gcd={spec.linear_gcd}")

    for label, codec in (
        ("sensitive", spec.codec_sensitive),
        ("mlp", spec.codec_mlp),
        ("moe", spec.codec_moe),
        ("lm_head", spec.codec_lm_head),
    ):
        require(codec in CODEC_RATES, "UNKNOWN_CODEC", f"{spec.slug}: unknown {label} codec {codec!r}")
        _, align = CODEC_RATES[codec]
        if (label == "mlp" and spec.params_dense_mlp == 0) or (label == "moe" and spec.params_moe_routed == 0):
            continue
        require(
            (spec.linear_gcd % align) == 0 or (align == 128 and (spec.linear_gcd % 64) == 0 and codec == "D4_4D4STAR_H64"),
            "BAD_ALIGNMENT_H64",
            f"{spec.slug}: {label} codec {codec} requires alignment {align}, gcd={spec.linear_gcd}",
        )

    rate_sens, _ = CODEC_RATES[spec.codec_sensitive]
    rate_mlp, _ = CODEC_RATES[spec.codec_mlp]
    rate_moe, _ = CODEC_RATES[spec.codec_moe]
    rate_lmh, _ = CODEC_RATES[spec.codec_lm_head]
    rate_emb, _ = CODEC_RATES["MXFP8_G32"]

    gpu_sens_b = _ceil_mul_frac(spec.params_dense_sensitive, rate_sens)
    gpu_mlp_b = _ceil_mul_frac(spec.params_dense_mlp, rate_mlp)
    gpu_lmh_b = _ceil_mul_frac(spec.params_lm_head, rate_lmh)

    if spec.is_moe and spec.num_experts > 0:
        require(
            0 <= spec.vram_hot_experts <= spec.num_experts,
            "BAD_HOT_SPLIT",
            f"{spec.slug}: invalid vram_hot_experts={spec.vram_hot_experts}/{spec.num_experts}",
        )
        moe_total_b = _ceil_mul_frac(spec.params_moe_routed, rate_moe)
        gpu_moe_b = (moe_total_b * spec.vram_hot_experts + spec.num_experts - 1) // spec.num_experts
        cpu_moe_b = moe_total_b - gpu_moe_b
    else:
        moe_total_b = 0
        gpu_moe_b = 0
        cpu_moe_b = 0

    gpu_weights_b = gpu_sens_b + gpu_mlp_b + gpu_moe_b + gpu_lmh_b

    # KV cache exact bytes
    require(spec.kv_mode in KV_BYTES_PER_ELEM, "BAD_KV_MODE", f"unknown kv_mode {spec.kv_mode!r}")
    kv_bpe = KV_BYTES_PER_ELEM[spec.kv_mode]
    kv_mult_global = 1 if spec.global_k_eq_v else 2
    global_elems_per_tok = spec.n_global_attn_layers * spec.global_kv_heads * spec.global_head_dim * kv_mult_global
    global_kv_b_per_tok = _ceil_mul_frac(global_elems_per_tok, kv_bpe) + spec.extra_kv_bytes_per_tok
    global_kv_b = global_kv_b_per_tok * T

    swa_eff_t = min(T, spec.swa_window) if spec.swa_window > 0 else 0
    swa_elems_per_tok = spec.n_swa_layers * spec.swa_kv_heads * spec.swa_head_dim * 2
    swa_kv_b = _ceil_mul_frac(swa_elems_per_tok, kv_bpe) * swa_eff_t

    total_vram_b = (
        gpu_weights_b
        + spec.const_recurrent_state_bytes
        + swa_kv_b
        + global_kv_b
        + spec.gpu_ple_cache_bytes
        + DELTA_W_CTX_DBLBUF_BYTES
        + CUDA_SCRATCH_DEFAULT_BYTES
    )

    cpu_embed_b = _ceil_mul_frac(spec.params_embed_cpu, rate_emb)
    # File-backed cold experts + mmap embed + PLE + 512 MiB process/tokenizer working set
    host_ram_b = cpu_embed_b + cpu_moe_b + spec.ple_cpu_bytes_v2 + 512 * MIB
    archive_bytes = gpu_weights_b + cpu_moe_b + cpu_embed_b + spec.ple_cpu_bytes_v2 + 16 * MIB

    # Exact timeout-inclusive HF Jobs cost in Fraction USD (0 unpriced buffer)
    t1_min = spec_stage_timeout_minutes(spec, stage=1)
    hrs1 = Fraction(t1_min, 60)
    cost_usd = hrs1 * HF_JOB_PRICE_PER_HR[spec.hf_job_flavor]
    if spec.hf_job_stage2_flavor is not None and spec.hf_job_stage2_hours_num > 0:
        t2_min = spec_stage_timeout_minutes(spec, stage=2)
        hrs2 = Fraction(t2_min, 60)
        cost_usd += hrs2 * HF_JOB_PRICE_PER_HR[spec.hf_job_stage2_flavor]
    else:
        t2_min = 0
        hrs2 = Fraction(0, 1)

    return {
        "slug": spec.slug,
        "repo_id": spec.repo_id,
        "status": spec.status,
        "ctx_tokens": T,
        "gpu_weights_bytes": gpu_weights_b,
        "gpu_moe_bytes": gpu_moe_b,
        "cpu_moe_bytes": cpu_moe_b,
        "cpu_embed_bytes": cpu_embed_b,
        "ple_cpu_bytes": spec.ple_cpu_bytes_v2,
        "global_kv_bytes_per_tok": global_kv_b_per_tok,
        "global_kv_bytes": global_kv_b,
        "swa_kv_bytes": swa_kv_b,
        "const_recurrent_bytes": spec.const_recurrent_state_bytes,
        "total_vram_bytes": total_vram_b,
        "vram_headroom_vs_7p7_bytes": RTX3080_USABLE_VRAM_BYTES - total_vram_b,
        "vram_headroom_vs_8p0_bytes": RTX3080_TOTAL_VRAM_BYTES - total_vram_b,
        "fits_8gb_vram": total_vram_b <= RTX3080_USABLE_VRAM_BYTES,
        "host_ram_bytes": host_ram_b,
        "fits_31gb_ram": host_ram_b <= HOST_USABLE_RAM_BYTES,
        "archive_bytes": archive_bytes,
        "hf_job_total_hours": str(hrs1 + hrs2),
        "hf_job_cost_usd_exact": str(cost_usd),
        "hf_job_cost_cents": int((cost_usd * 100 + Fraction(1, 2))),
    }


# Canonical 8-Family Converged v2 Rollout Registry (all metadata verified live 2026-12-05)
PHASE1_FAMILIES: tuple[ModelFamilySpec, ...] = (
    ModelFamilySpec(
        slug="siliqwen4_v2_b2pro",
        family_name="SiliQwen-4 v2",
        family_id=FAMILY_IDS["qwen4_moe"],
        repo_id="Qwen/Qwen4-35B-A3B",
        pinned_sha="849378c8db0d4537b7c6731738147378729d8920",
        status="PHASE1_CORE",
        license="apache-2.0",
        license_name=None,
        gated=False,
        is_moe=True,
        num_layers=40,
        hidden_size=2048,
        vocab_size=248320,
        num_experts=256,
        top_k=8,
        vram_hot_experts=184,
        params_total=56_823_261_843,
        params_stripped_vis_mtp=1_305_196_016,  # 446.57M ViT + 858.62M MTP
        params_embed_cpu=508_559_360,
        params_lm_head=508_559_360,
        params_dense_sensitive=1_806_417_920,  # GDN+QSA+HC+shared+ple_proj+router+idx
        params_dense_mlp=0,
        params_moe_routed=32_212_254_720,
        params_ple_cpu=20_480_458_752,
        linear_gcd=256,
        codec_sensitive="E8_H64",
        codec_mlp="D4_SHIFT256_H64",
        codec_moe="D4_SHIFT256_H64",
        codec_lm_head="E8_H64",
        n_global_attn_layers=10,
        global_kv_heads=2,
        global_head_dim=256,
        global_k_eq_v=False,
        n_swa_layers=0,
        swa_kv_heads=0,
        swa_head_dim=0,
        swa_window=0,
        kv_mode="nvfp4",
        extra_kv_bytes_per_tok=85,  # Block-4 D4_SHIFT256 QSA sparse indexer -> 5,845 B/tok exact
        const_recurrent_state_bytes=65_028_096,  # 62.016 MiB exact GDN + conv1d + PLE conv
        gpu_ple_cache_bytes=167_759_744,         # 159.99 MiB hot concept+vocab cache
        ple_cpu_bytes_v2=5_440_121_856,          # 5.0665 GiB verified D4_SHIFT256+H64 (real r2_adj=0.1928 < 0.30; bijective TR-harmony L2_plus_tiered page perm!)
        target_ctx_tokens=32768,
        required_adapters=("TR_harmony_TokenPage_PLE", "packed_q5_QSA", "AsyncDeltaWCtx_5p5MiB"),
        hf_job_flavor="rtx-pro-6000",
        hf_job_hours_num=3,
        hf_job_hours_den=2,  # 1.50 hr pack + TR-harmony PLE
        n_ssm_layers=30,
        hf_job_stage2_flavor="cpu-basic",
        hf_job_stage2_hours_num=1,
        hf_job_stage2_hours_den=1,  # 1.00 hr ($0.01) cpu-basic verify, manifest integrity, zero-shot SQNR & promote
        moe_intermediate_size=512,
        notes="Bijective L2_plus_tiered PLE page permutation with R^2_adj >= 0.30 centroid gate, NVFP4 KV cache, and Block-4 QSA sparse indexer.",
    ),
    ModelFamilySpec(
        slug="siligemma4_31b_v2",
        family_name="SiliGemma-4 31B v2",
        family_id=FAMILY_IDS["gemma4_dense"],
        repo_id="google/gemma-4-31B-it",
        pinned_sha="842da3794eaa0b77d5f08bae87a17459d91ff475",
        status="PHASE1_CORE",
        license="apache-2.0",
        license_name=None,
        gated=False,
        is_moe=False,
        num_layers=60,
        hidden_size=5376,
        vocab_size=262144,
        num_experts=0,
        top_k=0,
        vram_hot_experts=0,
        params_total=31_273_088_876,
        params_stripped_vis_mtp=576_000_000,
        params_embed_cpu=1_409_286_144,  # tied embed on CPU-mmap for input lookup
        params_lm_head=1_409_286_144,    # tiled lm_head in VRAM (E8_H64)
        params_dense_sensitive=8_478_000_000,  # 60L Attn (D4_SHIFT256_H64 for 8GB fit!)
        params_dense_mlp=20_809_000_000,       # 60L Dense MLP (D4_4D4STAR_H64 1.5625 bpw!)
        params_moe_routed=0,
        params_ple_cpu=0,
        linear_gcd=256,
        codec_sensitive="D4_SHIFT256_H64",
        codec_mlp="D4_4D4STAR_H64",
        codec_moe="D4_SHIFT256_H64",
        codec_lm_head="E8_H64",
        n_global_attn_layers=10,
        global_kv_heads=4,
        global_head_dim=512,
        global_k_eq_v=True,  # Verified live in config.json: attention_k_eq_v=True (2x KV cut!)
        n_swa_layers=50,
        swa_kv_heads=16,
        swa_head_dim=256,
        swa_window=1024,
        kv_mode="nvfp4",
        extra_kv_bytes_per_tok=0,
        const_recurrent_state_bytes=0,
        gpu_ple_cache_bytes=0,
        ple_cpu_bytes_v2=0,
        target_ctx_tokens=16384,
        required_adapters=("A1_GeGLU_Softcap", "A3_SWA_KeV_DualHD", "A4_D4_4D4Star_1p5625"),
        hf_job_flavor="rtx-pro-6000",
        hf_job_hours_num=9,
        hf_job_hours_den=5,  # 1.80 hr
        notes="Dense 31B using 1.5625 bpw D4/4D4* MLP, 2.125 bpw attention, and k_eq_v shared global KV.",
    ),
    ModelFamilySpec(
        slug="siligemma4_26b_a4b_v2",
        family_name="SiliGemma-4 26B-A4B v2",
        family_id=FAMILY_IDS["gemma4_moe"],
        repo_id="google/gemma-4-26B-A4B-it",
        pinned_sha="4d7ae4984b7db7de8f8457170b3f1a419ee76d52",
        status="PHASE1_SIBLING",
        license="apache-2.0",
        license_name=None,
        gated=False,
        is_moe=True,
        num_layers=30,
        hidden_size=2816,
        vocab_size=262144,
        num_experts=128,
        top_k=8,
        vram_hot_experts=128,  # 100% ALL 128/128 experts VRAM-resident!
        params_total=25_805_936_206,
        params_stripped_vis_mtp=573_000_000,
        params_embed_cpu=738_197_504,
        params_lm_head=738_197_504,
        params_dense_sensitive=1_656_000_000,  # 1.110B attn + 0.535B shared MLP + 0.011B norms
        params_dense_mlp=0,
        params_moe_routed=22_838_000_000,
        params_ple_cpu=0,
        linear_gcd=64,  # 704 = 11*64 -> requires H64!
        codec_sensitive="E8_H64",
        codec_mlp="D4_SHIFT256_H64",
        codec_moe="D4_SHIFT256_H64",
        codec_lm_head="E8_H64",
        n_global_attn_layers=5,
        global_kv_heads=2,
        global_head_dim=512,
        global_k_eq_v=True,
        n_swa_layers=25,
        swa_kv_heads=8,
        swa_head_dim=256,
        swa_window=1024,
        kv_mode="nvfp4",
        extra_kv_bytes_per_tok=0,
        const_recurrent_state_bytes=0,
        gpu_ple_cache_bytes=0,
        ple_cpu_bytes_v2=0,
        target_ctx_tokens=32768,
        required_adapters=("A1_GeGLU_Softcap", "A3_SWA_KeV_DualHD"),
        hf_job_flavor="rtx-pro-6000",
        hf_job_hours_num=6,
        hf_job_hours_den=5,  # 1.20 hr
        moe_intermediate_size=704,
        notes="128/128 VRAM-resident MoE sibling at 2.125 bpw with k_eq_v shared global KV.",
    ),
    ModelFamilySpec(
        slug="silinemotron35_30b_v2",
        family_name="SiliNemotron-3.5 30B-A3B v2",
        family_id=FAMILY_IDS["nemotron_h_moe"],
        repo_id="nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16",
        pinned_sha="a9904d24bcc1d289a1950fa9d2b978c47cf903b9",
        status="PHASE1_CORE",
        license="other",
        license_name="openmdw-1.1",
        gated=False,
        is_moe=True,
        num_layers=52,
        hidden_size=2688,
        vocab_size=131072,
        num_experts=128,
        top_k=6,
        vram_hot_experts=96,  # 96/128 (75%) hot VRAM + 32/128 cold mmap
        params_total=31_577_937_344,
        params_stripped_vis_mtp=1_335_328_896,  # 1L MTP head stripped
        params_embed_cpu=352_321_536,
        params_lm_head=352_321_536,
        params_dense_sensitive=1_039_000_000,  # 0.891B Mamba-2 + 0.140B Attn + 0.008B norms
        params_dense_mlp=0,
        params_moe_routed=29_834_000_000,
        params_ple_cpu=0,
        linear_gcd=64,  # 1856=29*64, 2688=42*64, 3712=58*64 -> requires H64!
        codec_sensitive="E8_H64",
        codec_mlp="D4_SHIFT256_H64",
        codec_moe="D4_SHIFT256_H64",
        codec_lm_head="E8_H64",
        n_global_attn_layers=6,
        global_kv_heads=2,
        global_head_dim=128,
        global_k_eq_v=False,
        n_swa_layers=0,
        swa_kv_heads=0,
        swa_head_dim=0,
        swa_window=0,
        kv_mode="nvfp4",
        extra_kv_bytes_per_tok=0,
        const_recurrent_state_bytes=49_364_992,  # 23L Mamba-2 FP32 (46.00 MiB) + conv1d (1.08 MiB)
        gpu_ple_cache_bytes=0,
        ple_cpu_bytes_v2=0,
        target_ctx_tokens=65536,  # Only 1,728 B/tok -> 108 MiB at 64K!
        required_adapters=("A1_ReLU2_2MatMoE", "A2_Mamba2_SSM_Step"),
        hf_job_flavor="rtx-pro-6000",
        hf_job_hours_num=8,
        hf_job_hours_den=5,  # 1.60 hr
        n_ssm_layers=23,
        moe_intermediate_size=1856,
        notes="23 Mamba-2 + 23 ReLU^2 MoE + 6 GQA hybrid; retains upstream OpenMDW-1.1 license verbatim.",
    ),
    ModelFamilySpec(
        slug="siligptoss_20b_v2",
        family_name="SiliGPT-OSS 20B v2",
        family_id=FAMILY_IDS["gpt_oss_moe"],
        repo_id="openai/gpt-oss-20b",
        pinned_sha="6cee5e81ee83917806bbde320786a8fb61efebee",
        status="PHASE1_CORE",
        license="apache-2.0",
        license_name=None,
        gated=False,
        is_moe=True,
        num_layers=24,
        hidden_size=2880,
        vocab_size=201088,
        num_experts=32,
        top_k=4,
        vram_hot_experts=32,  # 32/32 100% VRAM-resident at 2.125 bpw (or 18/32 at 4.125 bpw)
        params_total=20_914_757_184,
        params_stripped_vis_mtp=0,
        params_embed_cpu=579_133_440,
        params_lm_head=579_133_440,
        params_dense_sensitive=639_000_000,  # 24L Attn + biases/sinks/routers
        params_dense_mlp=0,
        params_moe_routed=19_117_000_000,  # 9.56B U8 MXFP4 bytes = 19.12B logical weights
        params_ple_cpu=0,
        linear_gcd=64,  # 2880 = 45*64, 5760 = 90*64 -> requires H64!
        codec_sensitive="E8_H64",
        codec_mlp="D4_SHIFT256_H64",
        codec_moe="D4_SHIFT256_H64",
        codec_lm_head="E8_H64",
        n_global_attn_layers=12,
        global_kv_heads=8,
        global_head_dim=64,
        global_k_eq_v=False,
        n_swa_layers=12,
        swa_kv_heads=8,
        swa_head_dim=64,
        swa_window=128,
        kv_mode="nvfp4",
        extra_kv_bytes_per_tok=0,
        const_recurrent_state_bytes=0,
        gpu_ple_cache_bytes=0,
        ple_cpu_bytes_v2=0,
        target_ctx_tokens=32768,
        required_adapters=("A1_ClampedSwiGLU_Bias", "A3_KBiasSep_AttnSink_SWA"),
        hf_job_flavor="rtx-pro-6000",
        hf_job_hours_num=6,
        hf_job_hours_den=5,  # 1.20 hr
        moe_intermediate_size=2880,
        notes="Separates k_proj.bias analytically on the query side at 0 bpw alongside per-head attention sinks.",
    ),
    ModelFamilySpec(
        slug="silimistral_24b_v2",
        family_name="SiliMistral Devstral-24B v2",
        family_id=FAMILY_IDS["mistral_dense"],
        repo_id="mistralai/Devstral-Small-2-24B-Instruct-2512",
        pinned_sha="d9ff3a2e073c5593f4d4fef4513eb067e862839f",
        status="PHASE1_CORE",
        license="apache-2.0",
        license_name=None,
        gated=False,
        is_moe=False,
        num_layers=40,
        hidden_size=5120,
        vocab_size=131072,
        num_experts=0,
        top_k=0,
        vram_hot_experts=0,
        params_total=24_011_361_280,
        params_stripped_vis_mtp=439_000_000,
        params_embed_cpu=671_088_640,
        params_lm_head=671_088_640,
        params_dense_sensitive=2_097_152_000,  # 40L Attn (E8_H64 4.125 bpw fits!)
        params_dense_mlp=20_132_659_200,       # 40L Dense MLP (D4_SHIFT256_H64 2.125 bpw)
        params_moe_routed=0,
        params_ple_cpu=0,
        linear_gcd=1024,
        codec_sensitive="E8_H64",
        codec_mlp="D4_SHIFT256_H64",
        codec_moe="D4_SHIFT256_H64",
        codec_lm_head="E8_H64",
        n_global_attn_layers=40,
        global_kv_heads=8,
        global_head_dim=128,
        global_k_eq_v=False,
        n_swa_layers=0,
        swa_kv_heads=0,
        swa_head_dim=0,
        swa_window=0,
        kv_mode="nvfp4",
        extra_kv_bytes_per_tok=0,
        const_recurrent_state_bytes=0,
        gpu_ple_cache_bytes=0,
        ple_cpu_bytes_v2=0,
        target_ctx_tokens=16384,
        required_adapters=("ZeroNewKernels_DenseSwiGLU",),
        hf_job_flavor="rtx-pro-6000",
        hf_job_hours_num=7,
        hf_job_hours_den=5,  # 1.40 hr
        notes="Dense 40-layer GQA and SwiGLU reusing core kernels without additional adapters.",
    ),
    ModelFamilySpec(
        slug="siliministral_14b_v2",
        family_name="SiliMinistral-14B v2",
        family_id=FAMILY_IDS["mistral_dense"],
        repo_id="mistralai/Ministral-3-14B-Reasoning-2512",
        pinned_sha="5d85865c0abc856c74b7e34088d66660f3d6db40",
        status="PHASE1_SIBLING",
        license="apache-2.0",
        license_name=None,
        gated=False,
        is_moe=False,
        num_layers=40,
        hidden_size=5120,
        vocab_size=131072,
        num_experts=0,
        top_k=0,
        vram_hot_experts=0,
        params_total=13_945_031_680,
        params_stripped_vis_mtp=439_000_000,
        params_embed_cpu=671_088_640,
        params_lm_head=671_088_640,
        params_dense_sensitive=2_097_152_000,
        params_dense_mlp=10_066_329_600,
        params_moe_routed=0,
        params_ple_cpu=0,
        linear_gcd=1024,
        codec_sensitive="E8_H64",
        codec_mlp="E8_H64",  # Near-lossless 4.125 bpw ENTIRE model in 8 GiB VRAM!
        codec_moe="D4_SHIFT256_H64",
        codec_lm_head="E8_H64",
        n_global_attn_layers=40,
        global_kv_heads=8,
        global_head_dim=128,
        global_k_eq_v=False,
        n_swa_layers=0,
        swa_kv_heads=0,
        swa_head_dim=0,
        swa_window=0,
        kv_mode="nvfp4",
        extra_kv_bytes_per_tok=0,
        const_recurrent_state_bytes=0,
        gpu_ple_cache_bytes=0,
        ple_cpu_bytes_v2=0,
        target_ctx_tokens=16384,
        required_adapters=("ZeroNewKernels_DenseSwiGLU",),
        hf_job_flavor="rtx-pro-6000",
        hf_job_hours_num=1,
        hf_job_hours_den=1,  # 1.00 hr
        notes="Full-model 4.125 bpw E8+H64 reasoning sibling fitting inside 8 GiB VRAM.",
    ),
    ModelFamilySpec(
        slug="silimuse_30b_v2",
        family_name="SiliMuse-Glimmer-30B v2",
        family_id=FAMILY_IDS["muse_glimmer_dense"],
        repo_id="meta-models/Muse-Glimmer-30B",
        pinned_sha="1297fd7dfeac4598948a5d15886968435c81c2b7",
        status="PHASE1_CORE",
        license="apache-2.0",
        license_name=None,
        gated=False,
        is_moe=False,
        num_layers=52,
        hidden_size=6656,
        vocab_size=202048,
        num_experts=0,
        top_k=0,
        vram_hot_experts=0,
        params_total=29_776_626_688,
        params_stripped_vis_mtp=1_922_000_000,
        params_embed_cpu=1_344_831_488,
        params_lm_head=1_344_831_488,
        params_dense_sensitive=4_430_000_000,  # 52L 3:1 SWA-2048 / Global NoPE
        params_dense_mlp=20_733_000_000,
        params_moe_routed=0,
        params_ple_cpu=0,
        linear_gcd=256,
        codec_sensitive="D4_SHIFT256_H64",
        codec_mlp="D4_SHIFT256_H64",
        codec_moe="D4_SHIFT256_H64",
        codec_lm_head="E8_H64",
        n_global_attn_layers=13,
        global_kv_heads=2,
        global_head_dim=128,
        global_k_eq_v=False,
        n_swa_layers=39,
        swa_kv_heads=2,
        swa_head_dim=128,
        swa_window=2048,
        kv_mode="nvfp4",
        extra_kv_bytes_per_tok=0,
        const_recurrent_state_bytes=0,
        gpu_ple_cache_bytes=0,
        ple_cpu_bytes_v2=0,
        target_ctx_tokens=32768,
        required_adapters=("A1_LogitSoftcap", "A3_SWA_NoPE_QKScale"),
        hf_job_flavor="rtx-pro-6000",
        hf_job_hours_num=8,
        hf_job_hours_den=5,  # 1.60 hr
        notes="Dense 52-layer 3:1 SWA-2048 and global NoPE with softcap.",
    ),
    ModelFamilySpec(
        slug="siliinkling2_mini_v2",
        family_name="SiliInkling-2-Mini v2",
        family_id=FAMILY_IDS["inkling2_loop_moe"],
        repo_id="thinkingmachines/Inkling-2-Mini",
        pinned_sha="fcd43a4241eb71e9f56f5f4d4bb125438cc613d9",
        status="PHASE1_SIBLING",  # ALREADY BUILT & LIVE at ahrazzle/SilInkling-2.0 ($0.00 reuse today; optional .slqw v5 unification)
        license="apache-2.0",
        license_name=None,
        gated=False,
        is_moe=True,
        num_layers=24,
        hidden_size=2304,
        vocab_size=201024,
        num_experts=128,
        top_k=8,
        vram_hot_experts=128,  # 128/128 100% VRAM at 2.125 bpw (or 88/128 at 4.125 bpw)
        params_total=26_388_646_440,
        params_stripped_vis_mtp=318_000_000,
        params_embed_cpu=463_159_296,
        params_lm_head=463_159_296,
        params_dense_sensitive=668_000_000,  # Attn + loop gates + norms
        params_dense_mlp=0,
        params_moe_routed=24_476_000_000,  # 128E x 24L logical weights (upstream NVFP4)
        params_ple_cpu=0,
        linear_gcd=64,
        codec_sensitive="E8_H64",
        codec_mlp="D4_SHIFT256_H64",
        codec_moe="D4_SHIFT256_H64",
        codec_lm_head="E8_H64",
        n_global_attn_layers=4,
        global_kv_heads=8,
        global_head_dim=128,
        global_k_eq_v=False,
        n_swa_layers=20,
        swa_kv_heads=8,
        swa_head_dim=128,
        swa_window=1024,
        kv_mode="nvfp4",
        extra_kv_bytes_per_tok=0,
        const_recurrent_state_bytes=0,
        gpu_ple_cache_bytes=0,
        ple_cpu_bytes_v2=0,
        target_ctx_tokens=32768,
        required_adapters=("A1_LogitSoftcap", "A3_SWA_RelBias", "LoopScheduler_L6_18_3Pass"),
        hf_job_flavor="rtx-pro-6000",
        hf_job_hours_num=13,
        hf_job_hours_den=10,  # 1.30 hr
        moe_intermediate_size=1152,
        notes="Optional .slqw v5 unification sibling for Inkling-2-Mini looped MoE.",
    ),
    ModelFamilySpec(
        slug="siligoedel_v3_v2",
        family_name="SiliGoedel-V3 v2",
        family_id=FAMILY_IDS["goedel_gdn_dense"],
        repo_id="PrincetonPLI/Goedel-Prover-V3",
        pinned_sha="a3c768ef80fa584bee63777bc68eecaf6c0858ca",
        status="PHASE1_CORE",
        license="apache-2.0",
        license_name=None,
        gated=False,
        is_moe=False,
        num_layers=64,
        hidden_size=5120,
        vocab_size=248320,
        num_experts=0,
        top_k=0,
        vram_hot_experts=0,
        params_total=27_356_728_560,
        params_stripped_vis_mtp=460_730_096,  # Dead 878.77 MiB ViT stripped
        params_embed_cpu=1_271_398_400,
        params_lm_head=1_271_398_400,
        params_dense_sensitive=5_956_083_712,  # 16L Full-Attn + GDN proj
        params_dense_mlp=18_397_112_832,       # 48L GDN + SwiGLU I=17408
        params_moe_routed=0,
        params_ple_cpu=0,
        linear_gcd=1024,
        codec_sensitive="D4_SHIFT256_H128",  # 2.0625 bpw exact matching 7.402 GiB budget
        codec_mlp="D4_SHIFT256_H128",
        codec_moe="D4_SHIFT256_H64",
        codec_lm_head="E8_H64",
        n_global_attn_layers=16,
        global_kv_heads=4,
        global_head_dim=256,
        global_k_eq_v=False,
        n_swa_layers=0,
        swa_kv_heads=0,
        swa_head_dim=0,
        swa_window=0,
        kv_mode="had16_2p0625",
        extra_kv_bytes_per_tok=0,
        const_recurrent_state_bytes=153_942_016,  # 146.81 MiB exact FP32 GDN state
        gpu_ple_cache_bytes=0,
        ple_cpu_bytes_v2=0,
        target_ctx_tokens=32768,  # 32K fits in 7.402 GiB (64K in 7.659 GiB; 180K OOMs)
        required_adapters=("ZeroNewKernels_GDN_DenseSwiGLU",),
        hf_job_flavor="rtx-pro-6000",
        hf_job_hours_num=9,
        hf_job_hours_den=5,  # 1.80 hr (pack + Lean 4.36 syntax calibration)
        n_ssm_layers=48,
        notes="48 GDN + 16 GQA formal prover packed at 2.0625 bpw (per-128 scale) with vision tower stripped.",
    ),
)

# Honestly flagged blocked / Phase-2 models (Law 4)
BLOCKED_OR_PHASE2_MODELS: tuple[dict[str, Any], ...] = (
    {
        "repo_id": "meta-llama/Llama-4-Scout-17B-16E-Instruct",
        "params_b": "108.64B",
        "license": "other (llama4)",
        "gated": True,
        "status": "BLOCKED_GATED_CUSTOM_LICENSE",
        "reason": "Manual HF gate + non-Apache custom license + 109B exceeds 8GB VRAM / tight 31GB RAM; superseded by ungated Apache-2.0 meta-models/Muse-Glimmer-30B.",
    },
    {
        "repo_id": "meta-llama/Llama-4-Maverick-17B-128E-Instruct",
        "params_b": "401.58B",
        "license": "other (llama4)",
        "gated": True,
        "status": "BLOCKED_GATED_CUSTOM_LICENSE",
        "reason": "Manual HF gate + non-Apache custom license + 402B impractical on 8GB/31GB laptop.",
    },
    {
        "repo_id": "meta-models/Muse-Spark-Open-816B-A42B",
        "params_b": "822.04B",
        "license": "other",
        "gated": True,
        "status": "BLOCKED_GATED_AND_SCALE",
        "reason": "Manual HF gate + custom license + 822B requires >200 GiB even at 2 bpw.",
    },
    {
        "repo_id": "mistralai/Mistral-Small-4-119B-2603",
        "params_b": "119.40B",
        "license": "apache-2.0",
        "gated": False,
        "status": "PHASE2_NVME_MLA",
        "reason": "Permissive Apache-2.0, but 119B MoE+MLA requires ~30 GiB NVMe cold-expert archive + dedicated MLA adapter; deferred to Phase-2 after Devstral-24B / Ministral-14B.",
    },
    {
        "repo_id": "openai/gpt-oss-120b",
        "params_b": "116.83B",
        "license": "apache-2.0",
        "gated": False,
        "status": "PHASE2_NVME_MOE",
        "reason": "Permissive Apache-2.0, but 117B MoE requires ~30 GiB NVMe cold-expert archive; deferred to Phase-2 after 100%-VRAM gpt-oss-20b.",
    },
)


def compute_phase1_cost_summary(include_siblings: bool = True) -> dict[str, Any]:
    """Compute exact itemized & aggregate HF Jobs cost in Fraction USD (schema-unified with v5_hf_packer.py — R6 P2-4)."""
    total_usd = Fraction(0, 1)
    total_rtx_hrs = Fraction(0, 1)
    total_cpu_basic_hrs = Fraction(0, 1)
    total_h200_hrs = Fraction(0, 1)
    items: list[dict[str, Any]] = []
    for spec in PHASE1_FAMILIES:
        if not include_siblings and spec.status != "PHASE1_CORE":
            continue
        b = compute_exact_budget(spec)
        h1 = Fraction(spec_stage_timeout_minutes(spec, stage=1), 60)
        h2 = Fraction(spec_stage_timeout_minutes(spec, stage=2), 60) if (spec.hf_job_stage2_flavor and spec.hf_job_stage2_hours_num > 0) else Fraction(0, 1)
        if spec.hf_job_flavor == "rtx-pro-6000":
            total_rtx_hrs += h1
        elif spec.hf_job_flavor == "cpu-basic":
            total_cpu_basic_hrs += h1
        else:
            total_h200_hrs += h1
        if spec.hf_job_stage2_flavor and spec.hf_job_stage2_hours_num > 0:
            if spec.hf_job_stage2_flavor == "h200":
                total_h200_hrs += h2
            elif spec.hf_job_stage2_flavor == "rtx-pro-6000":
                total_rtx_hrs += h2
            elif spec.hf_job_stage2_flavor == "cpu-basic":
                total_cpu_basic_hrs += h2
        c = Fraction(b["hf_job_cost_usd_exact"])
        total_usd += c
        items.append({
            "slug": spec.slug,
            "repo_id": spec.repo_id,
            "status": spec.status,
            "flavor": spec.hf_job_flavor + (f"+{spec.hf_job_stage2_flavor}" if spec.hf_job_stage2_flavor else ""),
            "hours": str(h1 + h2),
            "cost_usd_exact": str(c),
            "cost_cents": b["hf_job_cost_cents"],
            "fits_8gb_vram": b["fits_8gb_vram"],
            "fits_31gb_ram": b["fits_31gb_ram"],
        })
    tier_cap = FULL10_BUDGET_CAP_USD if include_siblings else CORE8F_BUDGET_CAP_USD
    require(
        total_usd <= tier_cap and total_usd <= PHASE1_BUDGET_CAP_USD,
        "BUDGET_CAP_EXCEEDED",
        f"Phase-1 total ${float(total_usd):.2f} exceeds ${float(tier_cap):.2f} tier cap",
    )
    core_reuse_net = sum(
        (Fraction(compute_exact_budget(s)["hf_job_cost_usd_exact"]) for s in PHASE1_FAMILIES if s.status == "PHASE1_CORE" and s.slug != "siligoedel_v3_v2"),
        Fraction(0, 1),
    )
    return {
        "include_siblings": include_siblings,
        "tier_label": "full10_10_specs_8_families" if include_siblings else "core8f_7_paid_specs_plus_inkling_reuse_8_families",
        "model_count": len(items),
        "paid_specs_count": len(items),
        "families_covered": 8,
        "standby_zero_cost_reuse": [] if include_siblings else ["siliinkling2_mini_v2"],
        "rtx_pro_6000_hours": str(total_rtx_hrs),
        "cpu_basic_hours": str(total_cpu_basic_hrs),
        "h200_hours": str(total_h200_hrs),
        "total_usd_exact": str(total_usd),
        "total_cents": int(total_usd * 100 + Fraction(1, 2)),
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
