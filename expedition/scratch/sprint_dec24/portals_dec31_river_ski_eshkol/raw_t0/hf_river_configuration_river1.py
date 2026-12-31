"""River-1 model configuration for Hugging Face Transformers."""

from __future__ import annotations

import math
from typing import Any

from transformers import PretrainedConfig

DEFAULT_NUMERICAL_CONTRACT: dict[str, Any] = {
    "fp8_gemms": "dense_experts",
    "dense_nvfp4_projections": True,
    "per_row_dense_nvfp4": True,
    "expert_nvfp4_native": True,
    "expert_down_nvfp4": False,
    "mla_latent_bf16": True,
    "nvfp4_last_sixth": False,
    "expert_megakernel_bf16_act": True,
    "engram_gate_smooth": True,
}


class River1Config(PretrainedConfig):
    """Configuration class for the River-1 Base model family.

    Architecture summary:
    - 4-stream doubly-stochastic manifold hyper-connections (DS-mHC) residual.
    - Conditional n-gram memory (Engram) on configured layers.
    - Hybrid attention: local sliding-window GQA with partial adjacent-pair RoPE
      and periodic global projected-MLA layers with NoPE + clipped SSMax.
    - 4-tap causal depthwise short convolutions on local K / global MLA latent,
      attention branch outputs, and MLP branch outputs.
    - Exclusive self-attention (XSA) + per-head ``2 * sigmoid`` attention gate.
    - Gated RMSNorm at embedding, attention, MLP, and readout sites.
    - Latent MoE (routed experts in RMS-normed latent space + shared experts)
      with quantile-balanced router bias and unbiased sigmoid combination.
    - Selective NVFP4 (Four-Over-Six) + MXFP8 forward numerical contract.
    """

    model_type = "river_1"
    keys_to_ignore_at_inference = ["past_key_values"]

    def __init__(
        self,
        vocab_size: int = 128256,
        hidden_size: int = 8192,
        num_hidden_layers: int = 62,
        num_attention_heads: int = 64,
        head_dim: int = 128,
        local_kv_heads: int = 16,
        global_kv_heads: int = 8,
        num_key_value_heads: int | None = None,
        sliding_window: int = 2048,
        global_every: int = 4,
        final_layer_global: bool = True,
        global_mla_projected: bool = True,
        global_mla_latent_dim: int | None = None,
        global_mla_kv_heads: int | None = None,
        global_mla_head_dim: int = 128,
        global_ssmax: bool = True,
        global_ssmax_clipped: bool = True,
        rope_theta: float = 10000.0,
        rotary_dim: int = 64,
        rope_on_global_layers: bool = False,
        rotary_pairs: str = "adjacent",
        qk_norm_eps: float = 1e-6,
        qk_mult: float = 1.3,
        exclusive_self_attention_eps: float = 1e-6,
        short_conv_kernel: int = 4,
        layer_norm_eps: float = 1e-5,
        gated_norm_rank: int = 128,
        gated_norm_sites: list[str] | tuple[str, ...] = (
            "embedding",
            "attention",
            "mlp",
            "readout",
        ),
        mhc_streams: int = 4,
        mhc_sinkhorn_iters: int = 20,
        mhc_eps: float = 1e-6,
        mhc_pre_simplex: bool = True,
        mhc_post_softcap: float | None = 3.0,
        mhc_pre_softcap: float | None = None,
        num_experts: int = 1536,
        num_experts_per_token: int = 16,
        expert_intermediate_size: int = 2048,
        latent_dim: int = 4096,
        num_shared_experts: int = 2,
        shared_expert_intermediate_size: int = 4096,
        dense_layers: int = 0,
        dense_ffn_intermediate_dim: int | None = None,
        router_fp32_first_layers: int = 1,
        router_combine_sum: float = 2.5,
        router_combine_eps: float = 1e-9,
        max_position_embeddings: int = 1048576,
        engram_config: dict[str, Any] | None = None,
        engram_file: str = "engram.json",
        tanh_bf16_file: str = "tanh_bf16.npz",
        numerical_contract: dict[str, Any] | None = None,
        use_cache: bool = True,
        tie_word_embeddings: bool = False,
        bos_token_id: int = 128000,
        eos_token_id: int = 128001,
        pad_token_id: int = 128001,
        **kwargs: Any,
    ):
        self.vocab_size = int(vocab_size)
        self.hidden_size = int(hidden_size)
        self.num_hidden_layers = int(num_hidden_layers)
        self.num_attention_heads = int(num_attention_heads)
        self.head_dim = int(head_dim)
        self.local_kv_heads = int(local_kv_heads)
        self.global_kv_heads = int(global_kv_heads)
        self.num_key_value_heads = (
            int(num_key_value_heads)
            if num_key_value_heads is not None
            else self.local_kv_heads
        )
        self.sliding_window = int(sliding_window)
        self.global_every = int(global_every)
        self.final_layer_global = bool(final_layer_global)
        self.global_mla_projected = bool(global_mla_projected)
        self.global_mla_latent_dim = (
            int(global_mla_latent_dim)
            if global_mla_latent_dim is not None
            else self.hidden_size // 16
        )
        self.global_mla_kv_heads = (
            int(global_mla_kv_heads)
            if global_mla_kv_heads is not None
            else self.hidden_size // 256
        )
        self.global_mla_head_dim = int(global_mla_head_dim)
        self.global_ssmax = bool(global_ssmax)
        self.global_ssmax_clipped = bool(global_ssmax_clipped)
        self.rope_theta = float(rope_theta)
        self.rotary_dim = int(rotary_dim)
        self.rope_on_global_layers = bool(rope_on_global_layers)
        self.rotary_pairs = str(rotary_pairs)
        self.qk_norm_eps = float(qk_norm_eps)
        self.qk_mult = float(qk_mult)
        self.exclusive_self_attention_eps = float(exclusive_self_attention_eps)
        self.short_conv_kernel = int(short_conv_kernel)
        self.layer_norm_eps = float(layer_norm_eps)
        self.gated_norm_rank = int(gated_norm_rank)
        self.gated_norm_sites = list(gated_norm_sites)
        self.mhc_streams = int(mhc_streams)
        self.mhc_sinkhorn_iters = int(mhc_sinkhorn_iters)
        self.mhc_eps = float(mhc_eps)
        self.mhc_pre_simplex = bool(mhc_pre_simplex)
        self.mhc_post_softcap = (
            None if mhc_post_softcap is None else float(mhc_post_softcap)
        )
        self.mhc_pre_softcap = (
            None if mhc_pre_softcap is None else float(mhc_pre_softcap)
        )
        self.num_experts = int(num_experts)
        self.num_experts_per_token = int(num_experts_per_token)
        self.expert_intermediate_size = int(expert_intermediate_size)
        self.latent_dim = int(latent_dim)
        self.num_shared_experts = int(num_shared_experts)
        self.shared_expert_intermediate_size = int(shared_expert_intermediate_size)
        self.dense_layers = int(dense_layers)
        self.dense_ffn_intermediate_dim = (
            None
            if dense_ffn_intermediate_dim is None
            else int(dense_ffn_intermediate_dim)
        )
        self.router_fp32_first_layers = int(router_fp32_first_layers)
        self.router_combine_sum = float(router_combine_sum)
        self.router_combine_eps = float(router_combine_eps)
        self.max_position_embeddings = int(max_position_embeddings)
        self.engram_config = dict(engram_config) if engram_config is not None else None
        self.engram_file = str(engram_file)
        self.tanh_bf16_file = str(tanh_bf16_file)
        self.numerical_contract = (
            dict(numerical_contract)
            if numerical_contract is not None
            else dict(DEFAULT_NUMERICAL_CONTRACT)
        )
        self.use_cache = bool(use_cache)

        super().__init__(
            bos_token_id=bos_token_id,
            eos_token_id=eos_token_id,
            pad_token_id=pad_token_id,
            tie_word_embeddings=tie_word_embeddings,
            **kwargs,
        )

    # --- Derived layer geometry helpers ---

    def is_global_layer(self, layer_idx: int) -> bool:
        return (layer_idx + 1) % self.global_every == 0 or (
            self.final_layer_global and layer_idx + 1 == self.num_hidden_layers
        )

    def is_mla_layer(self, layer_idx: int) -> bool:
        return self.global_mla_projected and self.is_global_layer(layer_idx)

    def is_dense_layer(self, layer_idx: int) -> bool:
        return layer_idx < self.dense_layers

    def is_fp32_router_layer(self, layer_idx: int) -> bool:
        return layer_idx < self.router_fp32_first_layers

    def layer_num_heads(self, layer_idx: int) -> int:
        if self.is_mla_layer(layer_idx):
            return self.hidden_size // self.global_mla_head_dim
        return self.num_attention_heads

    def layer_num_kv_heads(self, layer_idx: int) -> int:
        if self.is_mla_layer(layer_idx):
            return self.global_mla_kv_heads
        return (
            self.global_kv_heads
            if self.is_global_layer(layer_idx)
            else self.local_kv_heads
        )

    def layer_head_dim(self, layer_idx: int) -> int:
        return (
            self.global_mla_head_dim if self.is_mla_layer(layer_idx) else self.head_dim
        )

    @property
    def stored_kv_heads(self) -> int:
        return max(self.local_kv_heads, self.global_kv_heads)

    def layer_rotary_dim(self, layer_idx: int) -> int:
        if not self.is_global_layer(layer_idx) or self.rope_on_global_layers:
            return self.rotary_dim
        return 0

    @property
    def resolved_dense_dim(self) -> int:
        if self.dense_ffn_intermediate_dim is not None:
            return self.dense_ffn_intermediate_dim
        h = self.hidden_size
        moe_active = (
            h * self.num_experts
            + self.num_experts_per_token
            * 3
            * self.latent_dim
            * self.expert_intermediate_size
            + 2 * h * self.latent_dim
            + self.num_shared_experts * 3 * h * self.shared_expert_intermediate_size
        )
        width = moe_active / (3 * h)
        return max(1, int(math.floor(width / 128.0 + 0.5))) * 128

    @property
    def engram_layers(self) -> tuple[int, ...]:
        if not self.engram_config:
            return ()
        return tuple(int(i) for i in self.engram_config["layers"])

    def engram_table_rows(self, layer_idx: int) -> int:
        if not self.engram_config:
            raise ValueError("engram_config is not set")
        rows_map = self.engram_config.get("table_rows", {})
        if layer_idx in rows_map:
            return int(rows_map[layer_idx])
        if str(layer_idx) in rows_map:
            return int(rows_map[str(layer_idx)])
        raise KeyError(
            f"engram_config['table_rows'] is missing row count for layer {layer_idx}"
        )
