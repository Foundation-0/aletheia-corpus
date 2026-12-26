"""Architecture-agnostic introspection for standard HuggingFace CausalLMs.

Supports Llama / SmolLM2 / Mistral / Qwen2 / Qwen3 / Gemma / Gemma 4 / DeepSeek-V2 MLA
and GPT-2 style architectures without hard-coding model classes.
"""

from __future__ import annotations

from dataclasses import dataclass, asdict
import math
from typing import Any

import torch
import torch.nn as nn


@dataclass(frozen=True)
class ModelGeometrySpec:
    """Measured structural & rotary-geometry specification of a transformer model."""

    model_type: str
    num_layers: int
    hidden_size: int
    num_attention_heads: int
    num_key_value_heads: int
    head_dim: int
    num_kv_groups: int
    has_qk_norm: bool
    has_rope: bool
    is_mla: bool
    rope_theta: float
    rotary_dim: int
    block_size: int
    ir_dim_count: int
    uv_dim_count: int
    recommended_radar: str
    global_layer_indices: tuple[int, ...]
    sliding_layer_indices: tuple[int, ...]

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d["global_layer_indices"] = list(self.global_layer_indices)
        d["sliding_layer_indices"] = list(self.sliding_layer_indices)
        return d

    def project_virtual_memory_stats(
        self,
        seq_len: int,
        *,
        sink_tokens: int = 4,
        window_size: int = 256,
        k_unfold: int = 8,
        cold_bits: int = 3,
        kivi_group_size: int = 64,
        bytes_per_elem: int = 2,
    ) -> dict[str, float]:
        """Exact analytical whole-cache memory accounting for global attention layers.

        Always reports BOTH hot VRAM ratio and cold archive bytes honestly
        (never hides sinks, sliding window, cold archive, or radar index bytes).
        """
        n_glob = max(len(self.global_layer_indices), 1)
        kv_factor = 1 if self.is_mla else 2  # MLA stores compressed latent once; GQA stores K and V
        d_store = self.head_dim * self.num_key_value_heads

        native_bytes = float(n_glob * kv_factor * seq_len * d_store * bytes_per_elem)
        archived_tokens = max(0, seq_len - sink_tokens - window_size)
        n_blocks = archived_tokens // self.block_size
        hot_exact_tokens = min(seq_len, sink_tokens + window_size)
        active_unfolded_tokens = min(archived_tokens, k_unfold * self.block_size)

        # Hot GPU cache: sinks + sliding window + active unfolded blocks + 4-bit IR centroid radar
        hot_kv_bytes = float(
            n_glob * kv_factor * (hot_exact_tokens + active_unfolded_tokens) * d_store * bytes_per_elem
        )
        # 4-bit quantized IR dims + 2x FP16 (min, scale) = 4 bytes overhead per head per block
        radar_bytes_per_head_block = math.ceil(self.ir_dim_count * 0.5) + 4
        radar_index_bytes = float(n_glob * self.num_key_value_heads * n_blocks * radar_bytes_per_head_block)
        hot_total_bytes = hot_kv_bytes + radar_index_bytes

        # Cold 3-bit KIVI archive (payload + groupwise min/scale metadata)
        n_groups_k = max(1, math.ceil(archived_tokens / kivi_group_size)) if archived_tokens > 0 else 0
        cold_payload_bytes = float(n_glob * kv_factor * archived_tokens * d_store * cold_bits / 8.0)
        cold_meta_k = float(n_glob * n_groups_k * d_store * 4)  # FP16 min + scale per group
        cold_meta_v = float(n_glob * archived_tokens * self.num_key_value_heads * 4) if not self.is_mla else 0.0
        cold_total_bytes = cold_payload_bytes + cold_meta_k + cold_meta_v

        whole_cache_bytes = hot_total_bytes + cold_total_bytes
        return {
            "seq_len": float(seq_len),
            "global_layers": float(n_glob),
            "archived_blocks": float(n_blocks),
            "native_kv_mib": native_bytes / (1024.0**2),
            "hot_vram_mib": hot_total_bytes / (1024.0**2),
            "radar_index_mib": radar_index_bytes / (1024.0**2),
            "cold_archive_mib": cold_total_bytes / (1024.0**2),
            "hot_vram_compression_ratio": native_bytes / max(hot_total_bytes, 1.0),
            "whole_cache_compression_ratio": native_bytes / max(whole_cache_bytes, 1.0),
            "active_token_fraction": (hot_exact_tokens + active_unfolded_tokens) / max(float(seq_len), 1.0),
        }


def get_transformer_layers(model: nn.Module) -> list[nn.Module]:
    """Locate the ordered list of decoder transformer blocks on a HuggingFace CausalLM."""
    for attr_path in (
        ("model", "layers"),
        ("language_model", "model", "layers"),
        ("transformer", "h"),
        ("gpt_neox", "layers"),
        ("layers",),
    ):
        cur: Any = model
        ok = True
        for part in attr_path:
            if hasattr(cur, part):
                cur = getattr(cur, part)
            else:
                ok = False
                break
        if ok and isinstance(cur, (nn.ModuleList, list, tuple)) and len(cur) > 0:
            return list(cur)
    raise ValueError(
        f"Could not locate decoder layers on {type(model).__name__}. "
        "Expected model.model.layers, model.transformer.h, or model.gpt_neox.layers."
    )


def get_attention_module(layer: nn.Module) -> nn.Module:
    """Return the self-attention submodule of a decoder block."""
    for name in ("self_attn", "attn", "attention"):
        if hasattr(layer, name):
            return getattr(layer, name)
    raise ValueError(f"Could not locate attention module on layer {type(layer).__name__}")


def get_output_projection(attn: nn.Module) -> nn.Module:
    """Return the attention output projection (o_proj / c_proj / dense)."""
    for name in ("o_proj", "c_proj", "dense", "out_proj"):
        if hasattr(attn, name):
            return getattr(attn, name)
    raise ValueError(f"Could not locate attention output projection on {type(attn).__name__}")


def extract_linear_weight_out_in(module: nn.Module) -> torch.Tensor:
    """Return a projection weight normalized to [out_features, in_features] float32.

    Explicitly distinguishes nn.Linear (out, in) from GPT-2 Conv1D (in, out)
    without ever guessing from square matrix shapes.
    """
    if isinstance(module, nn.Linear):
        return module.weight.detach().float()
    if type(module).__name__ == "Conv1D":
        return module.weight.detach().float().T
    if hasattr(module, "weight") and isinstance(module.weight, torch.Tensor) and module.weight.ndim == 2:
        return module.weight.detach().float()
    raise ValueError(f"Unsupported projection module type: {type(module).__name__}")


def extract_inv_freq(model: nn.Module, config: Any | None = None) -> torch.Tensor | None:
    """Extract the base RoPE inverse-frequency vector `inv_freq` if the model uses RoPE."""
    # 1. Check module-level rotary_emb (Llama/Qwen/Gemma/Mistral in Transformers 4.45+ / 5.x)
    candidates = [
        getattr(getattr(model, "model", None), "rotary_emb", None),
        getattr(getattr(getattr(model, "language_model", None), "model", None), "rotary_emb", None),
    ]
    try:
        layers = get_transformer_layers(model)
        attn0 = get_attention_module(layers[0])
        candidates.append(getattr(attn0, "rotary_emb", None))
    except ValueError:
        pass

    for rot in candidates:
        if rot is None:
            continue
        if hasattr(rot, "inv_freq") and isinstance(rot.inv_freq, torch.Tensor):
            return rot.inv_freq.detach().float().clone()
        # Hybrid models (e.g. Gemma 4) may expose full_attention_inv_freq
        for alt in ("full_attention_inv_freq", "default_inv_freq"):
            if hasattr(rot, alt) and isinstance(getattr(rot, alt), torch.Tensor):
                return getattr(rot, alt).detach().float().clone()

    # 2. Fall back to analytical RoPE formula from config if model declares RoPE
    cfg = config if config is not None else getattr(model, "config", None)
    if cfg is None:
        return None
    return inv_freq_from_config(cfg)


def _get_rope_theta(cfg: Any) -> float:
    if hasattr(cfg, "rope_theta") and cfg.rope_theta is not None:
        return float(cfg.rope_theta)
    rp = getattr(cfg, "rope_parameters", None)
    if isinstance(rp, dict):
        if "rope_theta" in rp:
            return float(rp["rope_theta"])
        for v in rp.values():
            if isinstance(v, dict) and "rope_theta" in v:
                return float(v["rope_theta"])
    return 10000.0


def inv_freq_from_config(cfg: Any) -> torch.Tensor | None:
    """Construct standard RoPE inverse frequencies analytically from a HF config."""
    text_cfg = getattr(cfg, "text_config", cfg)
    model_type = str(getattr(text_cfg, "model_type", "")).lower()
    if model_type in ("gpt2", "gpt_bigcode", "opt", "bloom"):
        return None

    n_q = int(getattr(text_cfg, "num_attention_heads", getattr(text_cfg, "n_head", 0)))
    hidden = int(getattr(text_cfg, "hidden_size", getattr(text_cfg, "n_embd", 0)))
    if n_q <= 0 or hidden <= 0:
        return None

    head_dim = int(getattr(text_cfg, "head_dim", hidden // n_q))
    partial = float(getattr(text_cfg, "partial_rotary_factor", 1.0) or 1.0)
    rotary_dim = int(getattr(text_cfg, "qk_rope_head_dim", 0) or round(head_dim * partial))
    if rotary_dim <= 0:
        return None
    theta = _get_rope_theta(text_cfg)
    return 1.0 / (theta ** (torch.arange(0, rotary_dim, 2, dtype=torch.float32) / float(rotary_dim)))


def compute_rope_ir_mask(
    inv_freq: torch.Tensor | None,
    head_dim: int,
    block_size: int = 32,
) -> torch.Tensor:
    """Compute the analytical U(1) RoPE infrared (IR) dimension mask.

    A rotary plane `m` with frequency `theta_m` smears across a block of width `B`
    when `theta_m * (B - 1) >= pi / 2` (UV / Nyquist-smeared planes). Planes with
    `theta_m * (B - 1) < pi / 2` — plus any unrotated (NoPE) dimensions — survive
    coherent block averaging (IR planes).

    Matches Gate 11A-v2 / Gate 15 / Gate 16A / Gate 17D exactly.
    """
    if inv_freq is None:
        return torch.ones(head_dim, dtype=torch.bool)
    n_pairs = int(inv_freq.numel())
    rotary_dim = 2 * n_pairs
    is_ir_pair = (inv_freq.detach().float() * float(max(block_size - 1, 1))) < (math.pi / 2.0)
    rot_mask = torch.cat([is_ir_pair, is_ir_pair], dim=0)
    if rotary_dim >= head_dim:
        return rot_mask[:head_dim]
    # Models with partial RoPE (e.g., Gemma 4, Phi, DeepSeek MLA) keep NoPE dims as IR
    nope_mask = torch.ones(head_dim - rotary_dim, dtype=torch.bool, device=rot_mask.device)
    return torch.cat([rot_mask, nope_mask], dim=0)


def inspect_config(cfg: Any, *, block_size: int = 32) -> ModelGeometrySpec:
    """Inspect a HuggingFace PretrainedConfig without loading model weights."""
    text_cfg = getattr(cfg, "text_config", cfg)
    model_type = str(getattr(text_cfg, "model_type", "unknown"))
    num_layers = int(getattr(text_cfg, "num_hidden_layers", getattr(text_cfg, "n_layer", 0)))
    hidden_size = int(getattr(text_cfg, "hidden_size", getattr(text_cfg, "n_embd", 0)))
    num_heads = int(getattr(text_cfg, "num_attention_heads", getattr(text_cfg, "n_head", 1)))
    num_kv_heads = int(getattr(text_cfg, "num_key_value_heads", num_heads))
    head_dim = int(getattr(text_cfg, "head_dim", hidden_size // max(num_heads, 1)))
    num_kv_groups = max(1, num_heads // max(num_kv_heads, 1))

    is_mla = hasattr(text_cfg, "kv_lora_rank") and getattr(text_cfg, "kv_lora_rank") is not None
    has_qk_norm = bool(
        getattr(text_cfg, "qk_norm", False)
        or getattr(text_cfg, "use_qk_norm", False)
        or model_type.lower() in ("qwen3", "qwen3_moe", "gemma3", "gemma3_text", "gemma4", "gemma4_text")
    )

    inv_freq = inv_freq_from_config(text_cfg)
    has_rope = inv_freq is not None
    rotary_dim = int(inv_freq.numel() * 2) if inv_freq is not None else 0
    if is_mla:
        kv_lora = int(getattr(text_cfg, "kv_lora_rank"))
        rope_d = int(getattr(text_cfg, "qk_rope_head_dim", 0))
        eff_dim = kv_lora + rope_d
        ir_mask = compute_rope_ir_mask(inv_freq, eff_dim, block_size=block_size)
        ir_dim_count = int(ir_mask.sum().item())
        uv_dim_count = int(eff_dim - ir_dim_count)
    else:
        ir_mask = compute_rope_ir_mask(inv_freq, head_dim, block_size=block_size)
        ir_dim_count = int(ir_mask.sum().item())
        uv_dim_count = int(head_dim - ir_dim_count)

    # Identify hybrid sliding vs global attention layers if specified
    layer_types = getattr(text_cfg, "layer_types", None)
    if isinstance(layer_types, (list, tuple)) and len(layer_types) == num_layers:
        global_idx = tuple(i for i, t in enumerate(layer_types) if "sliding" not in str(t).lower())
        sliding_idx = tuple(i for i, t in enumerate(layer_types) if "sliding" in str(t).lower())
    else:
        global_idx = tuple(range(num_layers))
        sliding_idx = ()

    # Architecture-aware radar policy certified by Gates 11A-v2 / 15A / 16B / 17A
    if is_mla:
        recommended_radar = "mla_latent_centroid"
    elif has_qk_norm or head_dim >= 256:
        recommended_radar = "ir_centroid_clean"
    else:
        recommended_radar = "content_ir_box"

    return ModelGeometrySpec(
        model_type=model_type,
        num_layers=num_layers,
        hidden_size=hidden_size,
        num_attention_heads=num_heads,
        num_key_value_heads=num_kv_heads,
        head_dim=head_dim,
        num_kv_groups=num_kv_groups,
        has_qk_norm=has_qk_norm,
        has_rope=has_rope,
        is_mla=is_mla,
        rope_theta=_get_rope_theta(text_cfg),
        rotary_dim=rotary_dim,
        block_size=block_size,
        ir_dim_count=ir_dim_count,
        uv_dim_count=uv_dim_count,
        recommended_radar=recommended_radar,
        global_layer_indices=global_idx,
        sliding_layer_indices=sliding_idx,
    )


def inspect_model(model: nn.Module, *, block_size: int = 32) -> ModelGeometrySpec:
    """Inspect a live HuggingFace CausalLM, verifying QK-Norm, MLA, and actual inv_freq."""
    spec = inspect_config(model.config, block_size=block_size)
    layers = get_transformer_layers(model)
    attn0 = get_attention_module(layers[0])
    has_qk_norm = bool(
        hasattr(attn0, "q_norm")
        or hasattr(attn0, "k_norm")
        or hasattr(attn0, "q_layernorm")
        or hasattr(attn0, "k_layernorm")
    )
    is_mla = bool(hasattr(attn0, "kv_a_proj_with_mqa") or spec.is_mla)
    inv_freq = extract_inv_freq(model)
    has_rope = inv_freq is not None
    rotary_dim = int(inv_freq.numel() * 2) if inv_freq is not None else 0
    ir_mask = compute_rope_ir_mask(inv_freq, spec.head_dim, block_size=block_size)
    ir_dim_count = int(ir_mask.sum().item())
    uv_dim_count = int(spec.head_dim - ir_dim_count)

    if is_mla:
        recommended_radar = "mla_latent_centroid"
    elif has_qk_norm or spec.head_dim >= 256:
        recommended_radar = "ir_centroid_clean"
    else:
        recommended_radar = "content_ir_box"

    return ModelGeometrySpec(
        model_type=spec.model_type,
        num_layers=len(layers),
        hidden_size=spec.hidden_size,
        num_attention_heads=spec.num_attention_heads,
        num_key_value_heads=spec.num_key_value_heads,
        head_dim=spec.head_dim,
        num_kv_groups=spec.num_kv_groups,
        has_qk_norm=has_qk_norm,
        has_rope=has_rope,
        is_mla=is_mla,
        rope_theta=spec.rope_theta,
        rotary_dim=rotary_dim,
        block_size=block_size,
        ir_dim_count=ir_dim_count,
        uv_dim_count=uv_dim_count,
        recommended_radar=recommended_radar,
        global_layer_indices=spec.global_layer_indices,
        sliding_layer_indices=spec.sliding_layer_indices,
    )
