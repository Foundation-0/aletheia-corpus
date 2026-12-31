"""PyTorch / Hugging Face Transformers reference implementation of River-1 Base.

Every parameter name and shape matches the published safetensors checkpoint
1:1 (including the ``[in, out]`` linear weight convention and host-offloadable
Engram conditional memory tables).

Supports both:
- Exact evaluation numerics (``numerical_contract["fp8_gemms"] == "dense_experts"``,
  the default in ``config.json``): selective NVFP4 (Four-Over-Six) + MXFP8 GEMMs
  and BF16-pair SwiGLU (with FP32 DS-mHC controllers, Layer-0 router, router
  biases, and FP32 output logits).
- BF16 projection execution (disabling NVFP4/MXFP8 GEMM quantization while
  retaining FP32 DS-mHC controllers, Layer-0 router, router biases, and FP32
  logits): pass
  ``numerical_contract={"fp8_gemms": "off", "engram_gate_smooth": True}``
  or call ``model.set_eval_numerics(False)``.
"""

from __future__ import annotations

import json
import math
import os
from collections.abc import Mapping
from pathlib import Path
from typing import Any

import torch
import torch.nn as nn
import torch.nn.functional as F
from transformers import GenerationMixin, PreTrainedModel
from transformers.modeling_outputs import CausalLMOutputWithPast

from .configuration_river1 import River1Config
from .numerics_river1 import (
    NumericalContract,
    e4m3_satfinite,
    engram_gate,
    mx_linear,
    mx_weight,
    nvfp4_linear,
    nvfp4_operand,
    nvfp4_weight,
    swiglu_bf16_pairs,
)

SSMAX_LENGTH = 2048.0
SSMAX_EXPONENT = 0.1
SSMAX_CLIP_DIVISOR = 3.0
ROUTER_CHUNK_ROWS = 2048


# ------------------------------------------------------------------ Math helpers


def rms_norm(x: torch.Tensor, weight: torch.Tensor | None, eps: float) -> torch.Tensor:
    xf = x.float()
    y = xf * torch.rsqrt(xf.pow(2).mean(-1, keepdim=True) + eps)
    if weight is not None:
        y = y * weight.float()
    return y.to(x.dtype)


def algebraic_softcap(z: torch.Tensor, cap: float | None) -> torch.Tensor:
    """Algebraic softcap ``z / sqrt(1 + (z / cap)^2)``."""
    if cap is None:
        return z
    u = z * (1.0 / cap)
    return z * torch.rsqrt(u * u + 1.0)


def apply_ssmax(
    q: torch.Tensor, positions: torch.Tensor, *, clipped: bool = True
) -> torch.Tensor:
    """Tenth-root query scaling on global NoPE layers (document-relative positions)."""
    base = 1.0 + (positions.float() + 1.0) / SSMAX_LENGTH
    scale = (
        (base / SSMAX_CLIP_DIVISOR).pow(SSMAX_EXPONENT).clamp_min(1.0)
        if clipped
        else base.pow(SSMAX_EXPONENT)
    )
    return (q.float() * scale[:, None, None]).to(q.dtype)


def fp32_ieee_mm(x: torch.Tensor, w: torch.Tensor) -> torch.Tensor:
    """Exact IEEE FP32 matrix multiply immune to global TF32 cuBLAS overrides."""
    if x.shape[0] > ROUTER_CHUNK_ROWS:
        return torch.cat(
            [fp32_ieee_mm(chunk, w) for chunk in x.split(ROUTER_CHUNK_ROWS)]
        )
    return torch.mm(x.double(), w.double()).float()


def apply_partial_adjacent_rope(
    x: torch.Tensor,
    positions: torch.Tensor,
    rotary_dim: int,
    rope_theta: float,
) -> torch.Tensor:
    """Partial RoPE over adjacent even/odd channel pairs ``(2i, 2i+1)``."""
    half = rotary_dim // 2
    pos64 = positions.to(dtype=torch.float64)[:, None]
    freq = rope_theta ** (
        -torch.arange(half, dtype=torch.float64, device=positions.device) / half
    )
    angles = pos64 * freq
    cos = angles.cos().float().to(x.device)[:, None, :]
    sin = angles.sin().float().to(x.device)[:, None, :]

    xf = x.float()
    pairs = xf[..., :rotary_dim].reshape(*x.shape[:-1], half, 2)
    even, odd = pairs[..., 0], pairs[..., 1]
    rotated = torch.stack([even * cos - odd * sin, odd * cos + even * sin], dim=-1)
    return torch.cat(
        [rotated.reshape(*x.shape[:-1], rotary_dim), xf[..., rotary_dim:]], dim=-1
    ).to(x.dtype)


def _is_mla_latent_weight(config: River1Config, name: str) -> bool:
    parts = name.split(".")
    return (
        len(parts) == 4
        and parts[0] == "layers"
        and parts[2:] in (["attn", "w_c"], ["attn", "w_k"], ["attn", "w_v"])
        and config.is_mla_layer(int(parts[1]))
    )


# ---------------------------------------------------------------- Engram hashing


class EngramHash:
    """Document-aware multiplicative-XOR n-gram table address generator.

    Loaded from ``engram.json``: compressed token map, pad token ID, and per-layer
    multipliers, primes, and row offsets. All intermediate products stay below
    ``2**63`` so standard signed int64 arithmetic is exact.
    """

    SUPPORTED_ALGORITHMS = ("splitmix64-multiplicative-xor-v1",)

    def __init__(self, asset: Mapping[str, Any], device: torch.device | str = "cpu"):
        algo = asset.get("hash_algorithm")
        if algo not in self.SUPPORTED_ALGORITHMS:
            raise ValueError(f"Unsupported Engram hash_algorithm {algo!r}")
        self.max_ngram = int(asset["max_ngram"])
        self.heads = int(asset["heads"])
        self.layers = [int(layer["layer"]) for layer in asset["layers"]]
        self.layer_to_pos = {layer_id: idx for idx, layer_id in enumerate(self.layers)}
        self.pad = int(asset["pad_compressed_id"])
        self.token_map = torch.tensor(
            asset["token_map"], dtype=torch.int64, device=device
        )
        self.multipliers = torch.tensor(
            [layer["multipliers"] for layer in asset["layers"]],
            dtype=torch.int64,
            device=device,
        )
        self.primes = torch.tensor(
            [layer["primes"] for layer in asset["layers"]],
            dtype=torch.int64,
            device=device,
        )
        self.offsets = torch.tensor(
            [layer["offsets"] for layer in asset["layers"]],
            dtype=torch.int64,
            device=device,
        )

    def to(self, device: torch.device | str) -> EngramHash:
        self.token_map = self.token_map.to(device)
        self.multipliers = self.multipliers.to(device)
        self.primes = self.primes.to(device)
        self.offsets = self.offsets.to(device)
        return self

    @classmethod
    def from_file(
        cls, path: str | Path, device: torch.device | str = "cpu"
    ) -> EngramHash:
        return cls(json.loads(Path(path).read_text()), device=device)

    @property
    def history(self) -> int:
        return self.max_ngram - 1

    def grams(
        self,
        tokens: torch.Tensor,
        docs: torch.Tensor | None = None,
        *,
        history_tokens: torch.Tensor | None = None,
        history_docs: torch.Tensor | None = None,
    ) -> torch.Tensor:
        """Mapped n-gram tokens ``[T, max_ngram]`` (newest first), padded across
        sequence start and document boundaries."""
        dev = self.token_map.device
        tok = tokens.long().to(dev)
        doc = docs.long().to(dev) if docs is not None else None
        h_len = 0
        if history_tokens is not None and history_tokens.numel() > 0:
            ht = history_tokens.long().to(dev)
            h_len = ht.shape[0]
            tok = torch.cat([ht, tok], dim=0)
            if doc is not None:
                hd = (
                    history_docs.long().to(dev)
                    if history_docs is not None
                    else torch.full(
                        (h_len,), int(doc[0].item()), dtype=torch.int64, device=dev
                    )
                )
                doc = torch.cat([hd, doc], dim=0)

        mapped = self.token_map[tok]
        positions = torch.arange(tok.shape[0], device=dev)
        open_ = torch.ones_like(positions, dtype=torch.bool)
        cols = []
        for shift in range(self.max_ngram):
            source = (positions - shift).clamp(min=0)
            if shift:
                after = (positions - shift + 1).clamp(min=0)
                open_ = open_ & (positions >= shift)
                if doc is not None:
                    open_ = open_ & (doc[after] == doc[source])
            cols.append(torch.where(open_, mapped[source], self.pad))
        full = torch.stack(cols, dim=1)
        return full[h_len:] if h_len else full

    def addresses(self, grams: torch.Tensor) -> torch.Tensor:
        """Return table row indices ``[T, num_engram_layers, lookups]``."""
        out = []
        for idx in range(len(self.layers)):
            mults = self.multipliers[idx]
            rolling = grams[:, 0] * mults[0]
            cols = []
            for shift in range(1, self.max_ngram):
                rolling = rolling ^ (grams[:, shift] * mults[shift])
                cols.append(rolling[:, None].expand(-1, self.heads))
            primes = self.primes[idx]
            out.append(torch.cat(cols, dim=1) % primes + self.offsets[idx])
        return torch.stack(out, dim=1)


# ------------------------------------------------------- Incremental Decode Cache


class _River1LayerCache:
    """Mutable per-layer cache holder opaque to Accelerate's container device walker."""

    __slots__ = (
        "k",
        "v",
        "positions",
        "docs",
        "sconv_kv",
        "sconv_attn",
        "sconv_mlp",
    )

    def __init__(self) -> None:
        self.k: torch.Tensor | None = None
        self.v: torch.Tensor | None = None
        self.positions: torch.Tensor | None = None
        self.docs: torch.Tensor | None = None
        self.sconv_kv: tuple[torch.Tensor, torch.Tensor] | None = None
        self.sconv_attn: tuple[torch.Tensor, torch.Tensor] | None = None
        self.sconv_mlp: tuple[torch.Tensor, torch.Tensor] | None = None


class River1Cache:
    """Per-batch incremental serving state for River-1 (KV + short convs + Engram).

    Each batch item maintains:
    - Per-layer projected KV cache (bounded to ``sliding_window - 1`` entries on
      local layers, full context on global layers),
    - Rolling ``kernel - 1`` token tails for all four causal short convolutions
      (``sconv_c`` on global MLA layers or ``sconv_k`` on local layers,
      ``sconv_attn``, and ``sconv_mlp``),
    - Rolling ``max_ngram - 1`` previous token IDs and document IDs for Engram hashing.
    """

    def __init__(self, num_layers: int):
        self.num_layers = num_layers
        self.seen_tokens = 0
        self.batch_states: list[dict[str, Any]] | None = None

    def ensure_batch(self, batch_size: int) -> None:
        if self.batch_states is None:
            self.batch_states = [
                {
                    "seen": 0,
                    "engram_tokens": None,
                    "engram_docs": None,
                    "layers": [_River1LayerCache() for _ in range(self.num_layers)],
                }
                for _ in range(batch_size)
            ]

    def get_seq_length(self, layer_idx: int = 0) -> int:
        return self.seen_tokens

    def get_max_cache_shape(self) -> int | None:
        return None


# --------------------------------------------------------------------------- Submodules


class River1RMSNorm(nn.Module):
    def __init__(self, dim: int, eps: float):
        super().__init__()
        self.eps = eps
        self.weight = nn.Parameter(torch.ones(dim, dtype=torch.bfloat16))

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        dev = self.weight.device
        if x.device != dev:
            x = x.to(dev)
        return rms_norm(x, self.weight, self.eps)


class River1NormGate(nn.Module):
    """Low-rank SiLU-sigmoid gate: ``sigmoid(silu(y @ w_down) @ w_up)``."""

    def __init__(self, dim: int, rank: int):
        super().__init__()
        self.w_down = nn.Parameter(torch.empty(dim, rank, dtype=torch.bfloat16))
        self.w_up = nn.Parameter(torch.empty(rank, dim, dtype=torch.bfloat16))

    def forward(self, y: torch.Tensor) -> torch.Tensor:
        dev = self.w_down.device
        if y.device != dev:
            y = y.to(dev)
        return torch.sigmoid(F.silu(y @ self.w_down) @ self.w_up)


class River1GatedRMSNorm(nn.Module):
    """RMSNorm followed by optional low-rank gated scaling."""

    def __init__(self, dim: int, eps: float, gate_rank: int | None):
        super().__init__()
        self.norm = River1RMSNorm(dim, eps)
        self.gated_norm = (
            River1NormGate(dim, gate_rank) if gate_rank is not None else None
        )

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        y = self.norm(x)
        if self.gated_norm is None:
            return y
        return y * self.gated_norm(y).to(y.device)


class _River1TapWeights(nn.Module):
    """Hook-compatible parameter container preserving ``weight.{0..k-1}`` keys."""

    def __init__(self, channels: int, kernel_size: int):
        super().__init__()
        self.kernel_size = kernel_size
        for i in range(kernel_size):
            self.register_parameter(
                str(i), nn.Parameter(torch.empty(channels, dtype=torch.bfloat16))
            )

    def __len__(self) -> int:
        return self.kernel_size

    def __getitem__(self, idx: int) -> nn.Parameter:
        if idx < 0:
            idx += self.kernel_size
        if not 0 <= idx < self.kernel_size:
            raise IndexError(idx)
        param = self._parameters[str(idx)]
        assert param is not None
        return param

    def forward(
        self,
        x: torch.Tensor,
        docs: torch.Tensor,
        state: tuple[torch.Tensor, torch.Tensor] | None = None,
    ) -> tuple[torch.Tensor, tuple[torch.Tensor, torch.Tensor]]:
        w0 = self[0]
        dev = w0.device
        if x.device != dev:
            x = x.to(dev)
        if docs.device != dev:
            docs = docs.to(dev)
        t = x.shape[0]
        hist = self.kernel_size - 1
        if state is not None and state[0].shape[0] > 0:
            prev_x, prev_docs = state
            full_x = torch.cat([prev_x.to(x.device, x.dtype), x], dim=0)
            full_docs = torch.cat([prev_docs.to(docs.device), docs], dim=0)
            offset = prev_x.shape[0]
        else:
            full_x = x
            full_docs = docs
            offset = 0

        y = x * w0.to(x.dtype)
        zero = torch.zeros((), dtype=x.dtype, device=x.device)
        for lag in range(1, self.kernel_size):
            # Source index in full_x for output i in 0..t-1 is offset + i - lag.
            src_idx = torch.arange(t, device=x.device) + offset - lag
            valid = src_idx >= 0
            clamped = src_idx.clamp(min=0)
            same = valid & (full_docs[clamped] == docs)
            shifted = full_x[clamped]
            y = y + torch.where(same[:, None], shifted * self[lag].to(x.dtype), zero)

        tail_len = min(hist, full_x.shape[0])
        tail_x = full_x[-tail_len:].detach()
        tail_docs = full_docs[-tail_len:].detach()
        if full_x.shape[0] > tail_len:
            tail_x = tail_x.clone()
            tail_docs = tail_docs.clone()
        new_state = (tail_x, tail_docs)
        return y, new_state


class River1ShortConv(nn.Module):
    """Document-causal 4-tap depthwise 1D conv with ``weight.{0..k-1}`` params."""

    def __init__(self, channels: int, kernel_size: int = 4):
        super().__init__()
        self.kernel_size = kernel_size
        self.weight = _River1TapWeights(channels, kernel_size)

    def forward(
        self,
        x: torch.Tensor,
        docs: torch.Tensor,
        state: tuple[torch.Tensor, torch.Tensor] | None = None,
    ) -> tuple[torch.Tensor, tuple[torch.Tensor, torch.Tensor]]:
        """Apply causal short conv over ``x [T, C]``, returning ``(y, new_tail)``."""
        return self.weight(x, docs, state)


class River1MHC(nn.Module):
    """4-stream DS-mHC pre/post/comb residual controller (kept in FP32)."""

    def __init__(self, hidden_size: int, streams: int = 4):
        super().__init__()
        self.streams = streams
        self.projection = nn.Parameter(
            torch.empty(
                2 * streams + streams * streams,
                streams * hidden_size,
                dtype=torch.float32,
            )
        )
        self.scale = nn.Parameter(torch.empty(3, dtype=torch.float32))
        self.pre_bias = nn.Parameter(torch.empty(streams, dtype=torch.float32))
        self.post_bias = nn.Parameter(torch.empty(streams, dtype=torch.float32))
        self.residual_bias = nn.Parameter(
            torch.empty(streams, streams, dtype=torch.float32)
        )

    def forward(
        self,
        x: torch.Tensor,
        *,
        norm_eps: float,
        hc_eps: float,
        sinkhorn_iters: int,
        pre_simplex: bool,
        post_softcap: float | None,
        pre_softcap: float | None,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        dev = self.projection.device
        if x.device != dev:
            x = x.to(dev)
        n = self.streams
        flat = x.float().reshape(x.shape[0], -1)
        inverse = torch.rsqrt(flat.pow(2).mean(-1, keepdim=True) + norm_eps)
        mixes = (flat @ self.projection.float().T) * inverse
        scale = self.scale.float()

        pre_logits = mixes[:, :n] * scale[0] + self.pre_bias.float()
        if pre_simplex:
            pre = torch.softmax(pre_logits, dim=-1)
        else:
            pre = torch.sigmoid(algebraic_softcap(pre_logits, pre_softcap)) + hc_eps

        post_logits = mixes[:, n : 2 * n] * scale[1] + self.post_bias.float()
        post = 2.0 * torch.sigmoid(algebraic_softcap(post_logits, post_softcap))

        comb = (
            mixes[:, 2 * n :] * scale[2] + self.residual_bias.float().reshape(-1)
        ).reshape(-1, n, n)
        comb = torch.softmax(comb, dim=-1) + hc_eps
        comb = comb / (comb.sum(1, keepdim=True) + hc_eps)
        for _ in range(sinkhorn_iters - 1):
            comb = comb / (comb.sum(2, keepdim=True) + hc_eps)
            comb = comb / (comb.sum(1, keepdim=True) + hc_eps)

        read = (x.float() * pre[:, :, None]).sum(dim=1).to(x.dtype)
        return read, post, comb

    def pre(
        self,
        x: torch.Tensor,
        *,
        norm_eps: float,
        hc_eps: float,
        sinkhorn_iters: int,
        pre_simplex: bool,
        post_softcap: float | None,
        pre_softcap: float | None,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        return self(
            x,
            norm_eps=norm_eps,
            hc_eps=hc_eps,
            sinkhorn_iters=sinkhorn_iters,
            pre_simplex=pre_simplex,
            post_softcap=post_softcap,
            pre_softcap=pre_softcap,
        )

    @staticmethod
    def post(
        x: torch.Tensor,
        branch: torch.Tensor,
        post: torch.Tensor,
        comb: torch.Tensor,
    ) -> torch.Tensor:
        dev = post.device
        if x.device != dev:
            x = x.to(dev)
        if branch.device != dev:
            branch = branch.to(dev)
        if comb.device != dev:
            comb = comb.to(dev)
        transported = comb.transpose(1, 2) @ x.float()
        return (transported + post[:, :, None] * branch.float()[:, None, :]).to(x.dtype)


class River1FinalMHC(nn.Module):
    """Final head collapse of 4 residual streams ``[T, 4, H] -> [T, H]`` (FP32)."""

    def __init__(self, hidden_size: int, streams: int = 4):
        super().__init__()
        self.projection = nn.Parameter(
            torch.empty(streams, streams * hidden_size, dtype=torch.float32)
        )
        self.scale = nn.Parameter(torch.empty(1, dtype=torch.float32))
        self.bias = nn.Parameter(torch.empty(streams, dtype=torch.float32))

    def forward(
        self,
        x: torch.Tensor,
        *,
        norm_eps: float,
        hc_eps: float,
        pre_simplex: bool,
        pre_softcap: float | None,
    ) -> torch.Tensor:
        dev = self.projection.device
        if x.device != dev:
            x = x.to(dev)
        flat = x.float().reshape(x.shape[0], -1)
        inverse = torch.rsqrt(flat.pow(2).mean(-1, keepdim=True) + norm_eps)
        logits = (
            flat @ self.projection.float().T
        ) * inverse * self.scale.float() + self.bias.float()
        if pre_simplex:
            pre = torch.softmax(logits, dim=-1)
        else:
            pre = torch.sigmoid(algebraic_softcap(logits, pre_softcap)) + hc_eps
        return (x.float() * pre[:, :, None]).sum(dim=1).to(x.dtype)


class River1FinalBlock(nn.Module):
    def __init__(self, config: River1Config):
        super().__init__()
        self.mhc = River1FinalMHC(config.hidden_size, config.mhc_streams)
        self.norm = River1RMSNorm(config.hidden_size, config.layer_norm_eps)
        self.gated_norm = (
            River1NormGate(config.hidden_size, config.gated_norm_rank)
            if "readout" in config.gated_norm_sites
            else None
        )

    def forward(self, x: torch.Tensor, config: River1Config) -> torch.Tensor:
        h = self.mhc(
            x,
            norm_eps=config.layer_norm_eps,
            hc_eps=config.mhc_eps,
            pre_simplex=config.mhc_pre_simplex,
            pre_softcap=config.mhc_pre_softcap,
        )
        y = self.norm(h)
        if self.gated_norm is not None:
            y = y * self.gated_norm(y).to(y.device)
        return y


class River1Engram(nn.Module):
    """Conditional n-gram memory lookup and smooth-gated stream injection."""

    def __init__(self, config: River1Config, layer_idx: int):
        super().__init__()
        assert config.engram_config is not None
        dim = int(config.engram_config["dim"])
        lookups = (int(config.engram_config["max_ngram"]) - 1) * int(
            config.engram_config["heads"]
        )
        rows = config.engram_table_rows(layer_idx)
        streams = config.mhc_streams
        h = config.hidden_size

        self.layer_idx = layer_idx
        self.table = nn.Parameter(torch.empty(rows, dim, dtype=torch.bfloat16))
        self.wkv = nn.Parameter(
            torch.empty(lookups * dim, (streams + 1) * h, dtype=torch.bfloat16)
        )
        self.q = nn.Parameter(torch.empty(streams, h, dtype=torch.bfloat16))
        self.k = nn.Parameter(torch.empty(streams, h, dtype=torch.bfloat16))

    def forward(
        self,
        x: torch.Tensor,
        rows: torch.Tensor,
        *,
        linear_fn,
        qk_norm_eps: float,
        smooth: bool,
    ) -> torch.Tensor:
        wkv_dev = self.wkv.device
        if x.device != wkv_dev:
            x = x.to(wkv_dev)
        streams, d = x.shape[1], x.shape[2]
        looked = self.table[rows.to(self.table.device)].to(wkv_dev)
        kv = linear_fn(
            looked.reshape(x.shape[0], -1),
            self.wkv,
            f"layers.{self.layer_idx}.engram.wkv",
        )
        key = kv[:, : streams * d].float().reshape(-1, streams, d)
        value = kv[:, streams * d : (streams + 1) * d].float().reshape(-1, 1, d)
        xf = x.float()

        def inv_rms(v: torch.Tensor) -> torch.Tensor:
            return 1.0 / torch.sqrt(v.pow(2).mean(-1) + qk_norm_eps)

        scale = inv_rms(xf) * inv_rms(key)
        gains = self.q.to(wkv_dev).float() * self.k.to(wkv_dev).float()
        dot = (xf * gains * key).sum(-1) * scale * (d**-0.5)
        gate = engram_gate(dot, smooth=smooth)[..., None]
        return (xf + gate * value).to(x.dtype)


class River1Attention(nn.Module):
    """Hybrid attention: local SWA GQA (partial adjacent RoPE) or global
    projected-MLA (NoPE + clipped SSMax)."""

    def __init__(self, config: River1Config, layer_idx: int):
        super().__init__()
        self.config = config
        self.layer_idx = layer_idx
        self.is_global = config.is_global_layer(layer_idx)
        self.is_mla = config.is_mla_layer(layer_idx)
        self.num_heads = config.layer_num_heads(layer_idx)
        self.num_kv_heads = config.layer_num_kv_heads(layer_idx)
        self.head_dim = config.layer_head_dim(layer_idx)
        self.rotary_dim = config.layer_rotary_dim(layer_idx)

        h = config.hidden_size
        self.mhc = River1MHC(h, config.mhc_streams)
        self.norm = River1RMSNorm(h, config.layer_norm_eps)
        self.gated_norm = (
            River1NormGate(h, config.gated_norm_rank)
            if "attention" in config.gated_norm_sites
            else None
        )

        self.w_q = nn.Parameter(
            torch.empty(h, self.num_heads * self.head_dim, dtype=torch.bfloat16)
        )
        if self.is_mla:
            latent = config.global_mla_latent_dim
            kv_width = self.num_kv_heads * self.head_dim
            self.w_c = nn.Parameter(torch.empty(h, latent, dtype=torch.bfloat16))
            self.sconv_c = River1ShortConv(latent, config.short_conv_kernel)
            self.w_k = nn.Parameter(torch.empty(latent, kv_width, dtype=torch.bfloat16))
            self.w_v = nn.Parameter(torch.empty(latent, kv_width, dtype=torch.bfloat16))
        else:
            stored_kv_width = config.stored_kv_heads * self.head_dim
            self.w_k = nn.Parameter(
                torch.empty(h, stored_kv_width, dtype=torch.bfloat16)
            )
            self.sconv_k = River1ShortConv(stored_kv_width, config.short_conv_kernel)
            self.w_v = nn.Parameter(
                torch.empty(h, stored_kv_width, dtype=torch.bfloat16)
            )

        self.attn_gate = nn.Parameter(
            torch.empty(h, self.num_heads, dtype=torch.bfloat16)
        )
        self.w_o = nn.Parameter(
            torch.empty(self.num_heads * self.head_dim, h, dtype=torch.bfloat16)
        )

    def _norm(self, x: torch.Tensor) -> torch.Tensor:
        y = self.norm(x)
        if self.gated_norm is not None:
            y = y * self.gated_norm(y).to(y.device)
        return y

    def _qk_norm_rope(
        self,
        x: torch.Tensor,
        positions: torch.Tensor,
        scale: float | None,
    ) -> torch.Tensor:
        y = rms_norm(x, None, self.config.qk_norm_eps)
        if self.rotary_dim:
            y = apply_partial_adjacent_rope(
                y, positions, self.rotary_dim, self.config.rope_theta
            )
        if scale is not None:
            y = y * scale
        return y

    def forward(
        self,
        read: torch.Tensor,
        positions: torch.Tensor,
        docs: torch.Tensor,
        *,
        linear_fn,
        contract: NumericalContract,
        layer_cache: _River1LayerCache | None = None,
    ) -> torch.Tensor:
        c = self.config
        p = f"layers.{self.layer_idx}.attn"
        x = self._norm(read)
        attn_dev = self.w_q.device
        if x.device != attn_dev:
            x = x.to(attn_dev)
        if positions.device != attn_dev:
            positions = positions.to(attn_dev)
        if docs.device != attn_dev:
            docs = docs.to(attn_dev)
        t = x.shape[0]
        heads, kv, hd = self.num_heads, self.num_kv_heads, self.head_dim

        q = linear_fn(x, self.w_q, f"{p}.w_q").reshape(t, heads, hd)
        prev_sconv = layer_cache.sconv_kv if layer_cache is not None else None
        if self.is_mla:
            latent_in = linear_fn(x, self.w_c, f"{p}.w_c")
            latent, new_sconv = self.sconv_c(latent_in, docs, prev_sconv)
            latent = latent.to(attn_dev)
            if contract.fp8_kv_fake_quant:
                latent = e4m3_satfinite(latent).to(latent.dtype)
            k = linear_fn(latent, self.w_k, f"{p}.w_k").reshape(t, kv, hd)
            v = linear_fn(latent, self.w_v, f"{p}.w_v").reshape(t, kv, hd)
        else:
            k_in = linear_fn(x, self.w_k, f"{p}.w_k")
            k_conv, new_sconv = self.sconv_k(k_in, docs, prev_sconv)
            k = k_conv.to(attn_dev).reshape(t, -1, hd)[:, :kv]
            v = linear_fn(x, self.w_v, f"{p}.w_v").reshape(t, -1, hd)[:, :kv]

        if layer_cache is not None:
            layer_cache.sconv_kv = new_sconv

        gate = (x @ self.attn_gate.to(x.dtype)).reshape(t, heads, 1)
        q = self._qk_norm_rope(q, positions, c.qk_mult)
        k = self._qk_norm_rope(k, positions, None)

        if layer_cache is not None and layer_cache.k is not None:
            assert (
                layer_cache.v is not None
                and layer_cache.positions is not None
                and layer_cache.docs is not None
            )
            k_all = torch.cat([layer_cache.k.to(k.device, k.dtype), k], dim=0)
            v_all = torch.cat([layer_cache.v.to(v.device, v.dtype), v], dim=0)
            pos_all = torch.cat(
                [layer_cache.positions.to(positions.device), positions], dim=0
            )
            doc_all = torch.cat([layer_cache.docs.to(docs.device), docs], dim=0)
        else:
            k_all, v_all, pos_all, doc_all = k, v, positions, docs

        if self.is_global and c.global_ssmax:
            boundaries = torch.cat([doc_all.new_ones(1), (doc_all[1:] != doc_all[:-1])])
            starts = torch.where(boundaries.bool(), pos_all, 0).cummax(0).values
            doc_pos = (pos_all - starts)[-t:]
            q = apply_ssmax(q, doc_pos, clipped=c.global_ssmax_clipped)

        if layer_cache is not None:
            if not self.is_global:
                keep = max(c.sliding_window - 1, 0)
                if keep == 0:
                    layer_cache.k = None
                    layer_cache.v = None
                    layer_cache.positions = None
                    layer_cache.docs = None
                elif k_all.shape[0] > keep:
                    layer_cache.k = k_all[-keep:].detach().clone()
                    layer_cache.v = v_all[-keep:].detach().clone()
                    layer_cache.positions = pos_all[-keep:].detach().clone()
                    layer_cache.docs = doc_all[-keep:].detach().clone()
                else:
                    layer_cache.k = k_all.detach()
                    layer_cache.v = v_all.detach()
                    layer_cache.positions = pos_all.detach()
                    layer_cache.docs = doc_all.detach()
            else:
                layer_cache.k = k_all.detach()
                layer_cache.v = v_all.detach()
                layer_cache.positions = pos_all.detach()
                layer_cache.docs = doc_all.detach()

        group = heads // kv
        if contract.fp8_attn_fwd:
            qf = e4m3_satfinite(q).float().transpose(0, 1)
            kf = (
                e4m3_satfinite(k_all)
                .float()
                .repeat_interleave(group, 1)
                .transpose(0, 1)
            )
            vf = (
                e4m3_satfinite(v_all)
                .float()
                .repeat_interleave(group, 1)
                .transpose(0, 1)
            )
        elif contract.fp8_kv_fake_quant and not self.is_mla:
            qf = q.float().transpose(0, 1)
            kf = (
                e4m3_satfinite(k_all)
                .float()
                .repeat_interleave(group, 1)
                .transpose(0, 1)
            )
            vf = (
                e4m3_satfinite(v_all)
                .float()
                .repeat_interleave(group, 1)
                .transpose(0, 1)
            )
        else:
            qf = q.float().transpose(0, 1)
            kf = k_all.float().repeat_interleave(group, 1).transpose(0, 1)
            vf = v_all.float().repeat_interleave(group, 1).transpose(0, 1)

        visible = (pos_all[None, :] <= positions[:, None]) & (
            doc_all[None, :] == docs[:, None]
        )
        if not self.is_global:
            visible &= pos_all[None, :] > positions[:, None] - c.sliding_window

        scores = (qf @ kf.transpose(1, 2)) * (1.0 / math.sqrt(hd))
        scores = scores.masked_fill(~visible, float("-inf"))
        if contract.fp8_attn_fwd:
            row_max = scores.amax(dim=-1, keepdim=True)
            unnorm = torch.exp(scores - row_max)
            p_fp8 = e4m3_satfinite(unnorm * 256.0).float() / (
                unnorm.sum(dim=-1, keepdim=True) * 256.0
            )
            y = (p_fp8 @ vf).transpose(0, 1).to(q.dtype)
        else:
            y = (torch.softmax(scores, dim=-1) @ vf).transpose(0, 1).to(q.dtype)

        # Exclusive self-attention (remove component along token's own value vector)
        own = v.repeat_interleave(group, 1)
        dot = (y * own).sum(-1, keepdim=True)
        along = (
            dot
            / ((own * own).sum(-1, keepdim=True) + c.exclusive_self_attention_eps)
            * own
        )
        y = (y - along) * (torch.sigmoid(gate) * 2.0)
        return linear_fn(y.reshape(t, -1), self.w_o, f"{p}.w_o")


class River1ExpertMLP(nn.Module):
    def __init__(self, num_experts: int, latent_dim: int, expert_dim: int):
        super().__init__()
        self.latent_dim = latent_dim
        self.w_gate = nn.Parameter(
            torch.empty(num_experts, latent_dim, expert_dim, dtype=torch.bfloat16)
        )
        self.w_up = nn.Parameter(
            torch.empty(num_experts, latent_dim, expert_dim, dtype=torch.bfloat16)
        )
        self.w_down = nn.Parameter(
            torch.empty(num_experts, expert_dim, latent_dim, dtype=torch.bfloat16)
        )

    def forward(
        self,
        latent: torch.Tensor,
        ids: torch.Tensor,
        *,
        layer_idx: int,
        num_layers: int,
        expert_operand_fn,
        contract: NumericalContract,
        use_mx: bool,
        tanh_table_path: str | Path | None,
        allow_approx_tanh: bool = False,
    ) -> torch.Tensor:
        dev = self.w_gate.device
        if latent.device != dev:
            latent = latent.to(dev)
        if ids.device != dev:
            ids = ids.to(dev)

        flat = ids.reshape(-1)
        token_idx = torch.arange(latent.shape[0], device=dev).repeat_interleave(
            ids.shape[1]
        )
        rows = latent[token_idx]

        eprec = contract.experts(layer_idx, num_layers) if use_mx else "bf16"
        dprec = contract.expert_down(layer_idx, num_layers) if use_mx else "bf16"

        if eprec == "nvfp4":
            all_vals, all_g = nvfp4_operand(latent, per_row=True, four_over_six=True)
            all_vals, all_g = all_vals[token_idx], all_g[token_idx]

        out = torch.empty(
            rows.shape[0], self.latent_dim, dtype=latent.dtype, device=dev
        )
        ep = f"layers.{layer_idx}.mlp.expert_mlp"
        for expert in flat.unique().tolist():
            sel = flat == expert
            x_e = rows[sel]
            gate_w = self.w_gate[expert]
            up_w = self.w_up[expert]
            down_w = self.w_down[expert]

            if eprec == "bf16":
                gate = x_e @ gate_w.to(x_e.dtype)
                up = x_e @ up_w.to(x_e.dtype)
                act = F.silu(gate) * up
                out[sel] = act @ down_w.to(act.dtype)
                continue

            if eprec == "nvfp4":
                vals_e, g_e = all_vals[sel], all_g[sel]
                wg_v, wg_g = expert_operand_fn(f"{ep}.w_gate", expert, "nvfp4", gate_w)
                wu_v, wu_g = expert_operand_fn(f"{ep}.w_up", expert, "nvfp4", up_w)
                gate = ((vals_e @ wg_v.float().T) * wg_g * g_e[:, None]).to(x_e.dtype)
                up = ((vals_e @ wu_v.float().T) * wu_g * g_e[:, None]).to(x_e.dtype)
            else:
                gate = mx_linear(
                    x_e, expert_operand_fn(f"{ep}.w_gate", expert, "mxfp8", gate_w)
                )
                up = mx_linear(
                    x_e, expert_operand_fn(f"{ep}.w_up", expert, "mxfp8", up_w)
                )

            if contract.bf16_act:
                act = swiglu_bf16_pairs(
                    gate,
                    up,
                    tanh_table_path=tanh_table_path,
                    allow_approx_fallback=allow_approx_tanh,
                )
            else:
                act = F.silu(gate) * up

            if dprec == "nvfp4":
                h_v, h_g = nvfp4_operand(act, per_row=True, four_over_six=True)
                wd_v, wd_g = expert_operand_fn(
                    f"{ep}.w_down", expert, "nvfp4_4o6", down_w
                )
                out[sel] = ((h_v @ wd_v.float().T) * wd_g * h_g[:, None]).to(x_e.dtype)
            else:
                out[sel] = mx_linear(
                    act, expert_operand_fn(f"{ep}.w_down", expert, "mxfp8", down_w)
                )

        return out.reshape(*ids.shape, -1)


class River1SharedExpert(nn.Module):
    def __init__(self, hidden_size: int, shared_dim: int):
        super().__init__()
        self.w_gate = nn.Parameter(
            torch.empty(hidden_size, shared_dim, dtype=torch.bfloat16)
        )
        self.w_up = nn.Parameter(
            torch.empty(hidden_size, shared_dim, dtype=torch.bfloat16)
        )
        self.w_down = nn.Parameter(
            torch.empty(shared_dim, hidden_size, dtype=torch.bfloat16)
        )

    def forward(self, h: torch.Tensor, *, prefix: str, linear_fn) -> torch.Tensor:
        dev = self.w_gate.device
        if h.device != dev:
            h = h.to(dev)
        s_act = F.silu(linear_fn(h, self.w_gate, f"{prefix}.w_gate")) * linear_fn(
            h, self.w_up, f"{prefix}.w_up"
        )
        return linear_fn(s_act, self.w_down, f"{prefix}.w_down")


class River1DenseFFN(nn.Module):
    def __init__(self, hidden_size: int, intermediate_size: int):
        super().__init__()
        self.w_gate = nn.Parameter(
            torch.empty(hidden_size, intermediate_size, dtype=torch.bfloat16)
        )
        self.w_up = nn.Parameter(
            torch.empty(hidden_size, intermediate_size, dtype=torch.bfloat16)
        )
        self.w_down = nn.Parameter(
            torch.empty(intermediate_size, hidden_size, dtype=torch.bfloat16)
        )

    def forward(self, h: torch.Tensor, *, prefix: str, linear_fn) -> torch.Tensor:
        dev = self.w_gate.device
        if h.device != dev:
            h = h.to(dev)
        act = F.silu(linear_fn(h, self.w_gate, f"{prefix}.w_gate")) * linear_fn(
            h, self.w_up, f"{prefix}.w_up"
        )
        return linear_fn(act, self.w_down, f"{prefix}.w_down")


class River1MLP(nn.Module):
    """Latent MoE block (or dense SwiGLU on leading dense layers)."""

    def __init__(self, config: River1Config, layer_idx: int):
        super().__init__()
        self.config = config
        self.layer_idx = layer_idx
        self.is_dense = config.is_dense_layer(layer_idx)
        self.is_fp32_router = config.is_fp32_router_layer(layer_idx)

        h = config.hidden_size
        self.mhc = River1MHC(h, config.mhc_streams)
        self.norm = River1RMSNorm(h, config.layer_norm_eps)
        self.gated_norm = (
            River1NormGate(h, config.gated_norm_rank)
            if "mlp" in config.gated_norm_sites
            else None
        )

        if self.is_dense:
            self.dense = River1DenseFFN(h, config.resolved_dense_dim)
        else:
            router_dtype = torch.float32 if self.is_fp32_router else torch.bfloat16
            self.router = nn.Parameter(
                torch.empty(h, config.num_experts, dtype=router_dtype)
            )
            self.router_bias = nn.Parameter(
                torch.empty(config.num_experts, dtype=torch.float32)
            )
            self.w_latent_down = nn.Parameter(
                torch.empty(h, config.latent_dim, dtype=torch.bfloat16)
            )
            self.latent_norm = River1RMSNorm(config.latent_dim, config.layer_norm_eps)
            self.expert_mlp = River1ExpertMLP(
                config.num_experts, config.latent_dim, config.expert_intermediate_size
            )
            self.w_latent_up = nn.Parameter(
                torch.empty(config.latent_dim, h, dtype=torch.bfloat16)
            )

    def _norm(self, x: torch.Tensor) -> torch.Tensor:
        y = self.norm(x)
        if self.gated_norm is not None:
            y = y * self.gated_norm(y).to(y.device)
        return y

    def forward(
        self,
        read: torch.Tensor,
        *,
        linear_fn,
        expert_operand_fn,
        contract: NumericalContract,
        use_mx: bool,
        tanh_table_path: str | Path | None,
        allow_approx_tanh: bool = False,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        c = self.config
        i = self.layer_idx
        h = self._norm(read)

        if self.is_dense:
            return (
                self.dense(h, prefix=f"layers.{i}.mlp.dense", linear_fn=linear_fn),
                h,
            )

        mlp_dev = self.router.device
        if h.device != mlp_dev:
            h = h.to(mlp_dev)

        p = f"layers.{i}"
        if self.is_fp32_router:
            logits = fp32_ieee_mm(h, self.router.float())
            bias = self.router_bias.float()
        else:
            logits = (h @ self.router.to(h.dtype)).float()
            bias = self.router_bias.to(torch.bfloat16).float()

        biased = logits + bias
        ids = torch.sort(biased, dim=-1, descending=True, stable=True).indices[
            :, : c.num_experts_per_token
        ]
        weights = torch.sigmoid(torch.gather(logits, 1, ids))
        weights = (
            weights
            * (
                c.router_combine_sum
                / (weights.sum(-1, keepdim=True) + c.router_combine_eps)
            )
        ).to(h.dtype)

        latent = self.latent_norm(
            linear_fn(h, self.w_latent_down, f"{p}.mlp.w_latent_down")
        )
        out = self.expert_mlp(
            latent,
            ids,
            layer_idx=i,
            num_layers=c.num_hidden_layers,
            expert_operand_fn=expert_operand_fn,
            contract=contract,
            use_mx=use_mx,
            tanh_table_path=tanh_table_path,
            allow_approx_tanh=allow_approx_tanh,
        ).to(mlp_dev)
        combined = (out.float() * weights.float()[:, :, None]).sum(dim=1).to(h.dtype)
        y = linear_fn(combined, self.w_latent_up, f"{p}.mlp.w_latent_up")
        return y, h


class River1Layer(nn.Module):
    def __init__(self, config: River1Config, layer_idx: int):
        super().__init__()
        self.config = config
        self.layer_idx = layer_idx
        self.engram = (
            River1Engram(config, layer_idx)
            if layer_idx in config.engram_layers
            else None
        )
        self.attn = River1Attention(config, layer_idx)
        self.sconv_attn = River1ShortConv(config.hidden_size, config.short_conv_kernel)
        self.mlp = River1MLP(config, layer_idx)
        self.shared = (
            nn.ModuleList(
                [
                    River1SharedExpert(
                        config.hidden_size, config.shared_expert_intermediate_size
                    )
                    for _ in range(config.num_shared_experts)
                ]
            )
            if not config.is_dense_layer(layer_idx)
            else nn.ModuleList()
        )
        self.sconv_mlp = River1ShortConv(config.hidden_size, config.short_conv_kernel)

    def forward(
        self,
        x: torch.Tensor,
        positions: torch.Tensor,
        docs: torch.Tensor,
        *,
        engram_rows: torch.Tensor | None = None,
        linear_fn,
        expert_operand_fn,
        contract: NumericalContract,
        use_mx: bool,
        tanh_table_path: str | Path | None = None,
        allow_approx_tanh: bool = False,
        layer_cache: _River1LayerCache | None = None,
    ) -> torch.Tensor:
        c = self.config
        if self.engram is not None and engram_rows is not None:
            x = self.engram(
                x,
                engram_rows,
                linear_fn=linear_fn,
                qk_norm_eps=c.qk_norm_eps,
                smooth=contract.engram_gate_smooth,
            )

        read, post, comb = self.attn.mhc(
            x,
            norm_eps=c.layer_norm_eps,
            hc_eps=c.mhc_eps,
            sinkhorn_iters=c.mhc_sinkhorn_iters,
            pre_simplex=c.mhc_pre_simplex,
            post_softcap=c.mhc_post_softcap,
            pre_softcap=c.mhc_pre_softcap,
        )
        branch = self.attn(
            read,
            positions,
            docs,
            linear_fn=linear_fn,
            contract=contract,
            layer_cache=layer_cache,
        )
        prev_sa = layer_cache.sconv_attn if layer_cache is not None else None
        branch, new_sa = self.sconv_attn(branch, docs, prev_sa)
        if layer_cache is not None:
            layer_cache.sconv_attn = new_sa
        x = self.attn.mhc.post(x, branch, post, comb)

        read, post, comb = self.mlp.mhc(
            x,
            norm_eps=c.layer_norm_eps,
            hc_eps=c.mhc_eps,
            sinkhorn_iters=c.mhc_sinkhorn_iters,
            pre_simplex=c.mhc_pre_simplex,
            post_softcap=c.mhc_post_softcap,
            pre_softcap=c.mhc_pre_softcap,
        )
        y, mlp_in = self.mlp(
            read,
            linear_fn=linear_fn,
            expert_operand_fn=expert_operand_fn,
            contract=contract,
            use_mx=use_mx,
            tanh_table_path=tanh_table_path,
            allow_approx_tanh=allow_approx_tanh,
        )
        for j, shared in enumerate(self.shared):
            y = y + shared(
                mlp_in,
                prefix=f"layers.{self.layer_idx}.shared.{j}",
                linear_fn=linear_fn,
            ).to(y.device)
        prev_sm = layer_cache.sconv_mlp if layer_cache is not None else None
        y, new_sm = self.sconv_mlp(y, docs, prev_sm)
        if layer_cache is not None:
            layer_cache.sconv_mlp = new_sm
        return self.mlp.mhc.post(x, y, post, comb)


# --------------------------------------------------------------------------- Model


def _iter_hf_hooks(hook: Any) -> list[Any]:
    """Flatten a direct hook or arbitrarily nested ``SequentialHook``."""
    if hook is None:
        return []
    sub_hooks = getattr(hook, "hooks", None)
    if sub_hooks is not None:
        out: list[Any] = []
        for child in sub_hooks:
            out.extend(_iter_hf_hooks(child))
        return out
    return [hook]


def _get_cpu_resident_tensor(weights_map: Any, key: str) -> torch.Tensor | None:
    """Return ``weights_map[key]`` iff it is already an in-memory CPU tensor
    (without triggering disk reads on an ``OffloadedWeightsLoader``)."""
    if weights_map is None:
        return None
    cur = weights_map
    full_key = key
    while hasattr(cur, "dataset") and hasattr(cur, "prefix"):
        full_key = f"{cur.prefix}{full_key}"
        cur = cur.dataset
    if hasattr(cur, "state_dict") and isinstance(cur.state_dict, Mapping):
        tensor = cur.state_dict.get(full_key)
    elif isinstance(cur, Mapping):
        tensor = cur.get(full_key)
    else:
        return None
    if isinstance(tensor, torch.Tensor) and tensor.device.type == "cpu":
        return tensor
    return None


class _PinEngramTableCPUHook:
    """Wrapper around an ``AlignDevicesHook`` that keeps ``engram.table``
    permanently materialized on CPU while letting ``wkv``/``q``/``k`` offload
    to ``execution_device`` normally."""

    def __init__(self, base_hook: Any, cpu_table_param: nn.Parameter) -> None:
        self._base_hook = base_hook
        self._cpu_table_param = cpu_table_param
        self.offload = getattr(base_hook, "offload", True)
        self.no_grad = getattr(base_hook, "no_grad", False)
        self.execution_device = getattr(base_hook, "execution_device", None)
        self.io_same_device = getattr(base_hook, "io_same_device", False)
        self.weights_map = getattr(base_hook, "weights_map", None)
        self.tied_params_map = getattr(base_hook, "tied_params_map", None)
        self.skip_keys = getattr(base_hook, "skip_keys", None)

    def init_hook(self, module: nn.Module) -> nn.Module:
        return module

    def pre_forward(self, module: nn.Module, *args: Any, **kwargs: Any):
        module._parameters.pop("table", None)
        try:
            return self._base_hook.pre_forward(module, *args, **kwargs)
        finally:
            module._parameters["table"] = self._cpu_table_param

    def post_forward(self, module: nn.Module, output: Any) -> Any:
        module._parameters.pop("table", None)
        try:
            return self._base_hook.post_forward(module, output)
        finally:
            module._parameters["table"] = self._cpu_table_param

    def detach_hook(self, module: nn.Module) -> nn.Module:
        module._parameters.pop("table", None)
        orig_devices = getattr(self._base_hook, "original_devices", None)
        saved_table_dev = None
        had_table_dev = isinstance(orig_devices, dict) and "table" in orig_devices
        if had_table_dev:
            saved_table_dev = orig_devices.pop("table")
        try:
            return self._base_hook.detach_hook(module)
        finally:
            if had_table_dev:
                orig_devices["table"] = saved_table_dev
            module._parameters["table"] = self._cpu_table_param


def _wrap_engram_cpu_hook(engram: River1Engram, hook: Any) -> Any:
    if hook is None or isinstance(hook, _PinEngramTableCPUHook):
        return hook
    sub_hooks = getattr(hook, "hooks", None)
    if sub_hooks is not None:
        hook.hooks = tuple(_wrap_engram_cpu_hook(engram, h) for h in sub_hooks)
        return hook
    if getattr(hook, "offload", False):
        cpu_table = _get_cpu_resident_tensor(
            getattr(hook, "weights_map", None), "table"
        )
        if cpu_table is not None:
            existing = engram._parameters.get("table")
            req_grad = (
                bool(existing.requires_grad)
                if isinstance(existing, nn.Parameter)
                else False
            ) and cpu_table.is_floating_point()
            cpu_param = nn.Parameter(cpu_table, requires_grad=req_grad)
            engram._parameters["table"] = cpu_param
            return _PinEngramTableCPUHook(hook, cpu_param)
    return hook


def _clone_seq_cache(seq_cache: dict[str, Any]) -> dict[str, Any]:
    """Shallow-copy one sequence's cache containers so ``use_cache=False``
    can read a passed prefix cache without mutating the caller's state."""
    cloned_layers: list[_River1LayerCache] = []
    for lc in seq_cache["layers"]:
        nlc = _River1LayerCache()
        nlc.k = lc.k
        nlc.v = lc.v
        nlc.positions = lc.positions
        nlc.docs = lc.docs
        nlc.sconv_kv = lc.sconv_kv
        nlc.sconv_attn = lc.sconv_attn
        nlc.sconv_mlp = lc.sconv_mlp
        cloned_layers.append(nlc)
    return {
        "seen": seq_cache["seen"],
        "engram_tokens": seq_cache["engram_tokens"],
        "engram_docs": seq_cache["engram_docs"],
        "layers": cloned_layers,
    }


class River1PreTrainedModel(PreTrainedModel):
    config_class = River1Config
    base_model_prefix = ""
    supports_gradient_checkpointing = False
    _no_split_modules = ["River1Layer"]
    _keep_in_fp32_modules = ["mhc", "router_bias"]
    _keep_in_fp32_modules_strict = ["mhc", "router_bias"]

    def _init_weights(self, module: nn.Module) -> None:
        if isinstance(module, River1RMSNorm):
            nn.init.ones_(module.weight)


class River1ForCausalLM(River1PreTrainedModel, GenerationMixin):
    """River-1 Causal Language Model matching the checkpoint safetensors layout 1:1."""

    def __init__(self, config: River1Config):
        super().__init__(config)
        self.config = config
        self.contract = NumericalContract.from_dict(config.numerical_contract)
        self.use_eval_numerics = self.contract.fp8_gemms != "off"
        self.allow_approx_tanh = False
        self.engram_hash: EngramHash | None = None
        self.tanh_table_path: Path | None = None
        self._quant_operands: dict[
            tuple[str, int, str], tuple[Any, torch.device, int, int]
        ] = {}

        fp32_routers = [
            f"layers.{i}.mlp.router" for i in range(config.router_fp32_first_layers)
        ]
        self._keep_in_fp32_modules = [*self._keep_in_fp32_modules, *fp32_routers]
        self._keep_in_fp32_modules_strict = [
            *self._keep_in_fp32_modules_strict,
            *fp32_routers,
        ]

        self.token_embed = nn.Parameter(
            torch.empty(config.vocab_size, config.hidden_size, dtype=torch.bfloat16)
        )
        self.embed = River1GatedRMSNorm(
            config.hidden_size,
            config.layer_norm_eps,
            config.gated_norm_rank if "embedding" in config.gated_norm_sites else None,
        )
        self.layers = nn.ModuleList(
            [River1Layer(config, i) for i in range(config.num_hidden_layers)]
        )
        self.final = River1FinalBlock(config)
        self.output_proj = nn.Parameter(
            torch.empty(config.hidden_size, config.vocab_size, dtype=torch.bfloat16)
        )
        self.post_init()

    def get_input_embeddings(self) -> nn.Parameter:
        return self.token_embed

    def get_output_embeddings(self) -> nn.Parameter:
        return self.output_proj

    def set_eval_numerics(
        self, enabled: bool, *, allow_approx_tanh: bool | None = None
    ) -> None:
        """Toggle selective NVFP4/MXFP8 GEMM eval numerics (``True``) vs BF16
        projections (``False``; DS-mHC, Layer-0 router, router biases, and
        output logits remain FP32).

        Pass ``allow_approx_tanh=True`` to explicitly opt into approximate
        ``torch.tanh`` when ``tanh_bf16.npz`` is unavailable under exact numerics.
        """
        self.use_eval_numerics = bool(enabled) and self.contract.fp8_gemms != "off"
        if not self.use_eval_numerics:
            self.clear_quantized_cache()
        if allow_approx_tanh is not None:
            self.allow_approx_tanh = bool(allow_approx_tanh)

    def clear_quantized_cache(self) -> None:
        """Release cached quantized GEMM weight operands."""
        self._quant_operands.clear()

    def pin_engram_tables_to_cpu(self) -> None:
        """Keep CPU-offloaded Engram tables pinned on CPU so ``accelerate``
        hooks never copy full ``~218.6 GiB`` tables onto GPU HBM during forward."""
        for layer in self.layers:
            if layer.engram is None:
                continue
            hook = getattr(layer.engram, "_hf_hook", None)
            if hook is not None:
                layer.engram._hf_hook = _wrap_engram_cpu_hook(layer.engram, hook)

    def attach_engram_asset(
        self, asset_or_path: str | Path | Mapping[str, Any]
    ) -> None:
        """Attach ``engram.json`` (as a file path or parsed dict) for Engram lookups."""
        if isinstance(asset_or_path, Mapping):
            self.engram_hash = EngramHash(asset_or_path, device="cpu")
        else:
            self.engram_hash = EngramHash.from_file(asset_or_path, device="cpu")

    @staticmethod
    def _resolve_companion_file(
        pretrained_model_name_or_path: str | os.PathLike | None,
        filename: str,
        *,
        revision: str = "main",
        subfolder: str = "",
        cache_dir: str | os.PathLike | None = None,
        token: str | bool | None = None,
        local_files_only: bool = False,
        required: bool = False,
    ) -> Path | None:
        if pretrained_model_name_or_path is None:
            sibling = Path(__file__).with_name(filename)
            if sibling.is_file():
                return sibling
            if required:
                raise FileNotFoundError(
                    f"Required companion asset {filename!r} was not found."
                )
            return None

        base = Path(pretrained_model_name_or_path)
        local = (base / subfolder / filename) if subfolder else (base / filename)
        if local.is_file():
            return local
        if os.path.isdir(pretrained_model_name_or_path):
            if required:
                raise FileNotFoundError(
                    f"Required companion asset {filename!r} was not found in "
                    f"{str(local.parent)!r}."
                )
            return None

        try:
            from huggingface_hub import hf_hub_download

            downloaded = hf_hub_download(
                repo_id=str(pretrained_model_name_or_path),
                filename=filename,
                revision=revision,
                subfolder=subfolder or None,
                cache_dir=cache_dir,
                token=token,
                local_files_only=local_files_only,
            )
            return Path(downloaded)
        except Exception as exc:
            if required:
                raise FileNotFoundError(
                    f"Failed to resolve required companion asset {filename!r} "
                    f"from {str(pretrained_model_name_or_path)!r}: {exc}"
                ) from exc
            return None

    @classmethod
    def from_pretrained(
        cls,
        pretrained_model_name_or_path: str | os.PathLike | None,
        *model_args: Any,
        **kwargs: Any,
    ) -> River1ForCausalLM:
        revision = kwargs.get("revision", "main")
        subfolder = str(kwargs.get("subfolder") or "")
        cache_dir = kwargs.get("cache_dir")
        token = kwargs.get("token")
        local_files_only = bool(kwargs.get("local_files_only", False))
        allow_approx_tanh = bool(kwargs.pop("allow_approx_tanh", False))

        model = super().from_pretrained(
            pretrained_model_name_or_path, *model_args, **kwargs
        )
        model.allow_approx_tanh = allow_approx_tanh
        model.pin_engram_tables_to_cpu()

        if model.config.engram_layers:
            engram_path = cls._resolve_companion_file(
                pretrained_model_name_or_path,
                model.config.engram_file,
                revision=revision,
                subfolder=subfolder,
                cache_dir=cache_dir,
                token=token,
                local_files_only=local_files_only,
                required=True,
            )
            assert engram_path is not None
            model.attach_engram_asset(engram_path)

        tanh_required = (
            model.use_eval_numerics
            and model.contract.bf16_act
            and not model.allow_approx_tanh
        )
        tanh_path = cls._resolve_companion_file(
            pretrained_model_name_or_path,
            model.config.tanh_bf16_file,
            revision=revision,
            subfolder=subfolder,
            cache_dir=cache_dir,
            token=token,
            local_files_only=local_files_only,
            required=tanh_required,
        )
        if tanh_path is not None:
            model.tanh_table_path = tanh_path
        return model

    # --- Precision dispatch ---

    def _projection_precision(self, name: str, w: torch.Tensor) -> str:
        if not self.use_eval_numerics:
            return "bf16"
        if _is_mla_latent_weight(self.config, name):
            return "bf16"
        layer = int(name.split(".")[1]) if name.startswith("layers.") else 0
        return self.contract.projection(
            layer, self.config.num_hidden_layers, w.shape[0], w.shape[1]
        )

    def _is_module_offloaded(self, name: str) -> bool:
        mod: nn.Module = self
        if any(
            getattr(h, "offload", False)
            for h in _iter_hf_hooks(getattr(mod, "_hf_hook", None))
        ):
            return True
        for part in name.split(".")[:-1]:
            if part.isdigit() and isinstance(mod, (nn.ModuleList, nn.Sequential)):
                idx = int(part)
                if idx >= len(mod):
                    break
                mod = mod[idx]
            else:
                child = getattr(mod, part, None)
                if not isinstance(child, nn.Module):
                    break
                mod = child
            if any(
                getattr(h, "offload", False)
                for h in _iter_hf_hooks(getattr(mod, "_hf_hook", None))
            ):
                return True
        return False

    def _get_operand(
        self, name: str, expert: int, precision: str, w: torch.Tensor
    ) -> Any:
        key = (name, expert, precision)
        cacheable = (
            expert < 0 and not self.training and not self._is_module_offloaded(name)
        )
        w_dev = w.device
        w_ptr = w.data_ptr()
        w_ver = -1 if w.is_inference() else w._version
        if cacheable and key in self._quant_operands:
            cached_op, cached_dev, cached_ptr, cached_ver = self._quant_operands[key]
            if cached_dev == w_dev and cached_ptr == w_ptr and cached_ver == w_ver:
                return cached_op

        if precision == "nvfp4":
            op = nvfp4_weight(w, four_over_six=False)
        elif precision == "nvfp4_4o6":
            op = nvfp4_weight(w, four_over_six=True)
        else:
            op = mx_weight(w)
        if cacheable:
            self._quant_operands[key] = (op, w_dev, w_ptr, w_ver)
        return op

    def _linear(self, x: torch.Tensor, w: torch.Tensor, name: str) -> torch.Tensor:
        if x.device != w.device:
            x = x.to(w.device)
        precision = self._projection_precision(name, w)
        if precision == "nvfp4":
            return nvfp4_linear(
                x,
                self._get_operand(name, -1, "nvfp4", w),
                per_row=self.contract.per_row_dense_nvfp4,
            )
        if precision == "mxfp8":
            return mx_linear(x, self._get_operand(name, -1, "mxfp8", w))
        return x @ w.to(x.dtype)

    # --- Single-sequence forward (exact match to training/evaluation reference) ---

    def _forward_sequence(
        self,
        tokens: torch.Tensor | None,
        positions: torch.Tensor,
        docs: torch.Tensor,
        *,
        inputs_embeds: torch.Tensor | None = None,
        seq_cache: dict[str, Any] | None = None,
    ) -> torch.Tensor:
        c = self.config
        embed_dev = self.token_embed.device
        if inputs_embeds is not None:
            raw_emb = inputs_embeds.to(device=embed_dev, dtype=self.token_embed.dtype)
        else:
            assert tokens is not None
            raw_emb = self.token_embed[tokens.long().to(embed_dev)]

        x = self.embed(raw_emb)
        x = x[:, None, :].expand(-1, c.mhc_streams, -1).contiguous()

        addresses = None
        if c.engram_layers:
            if tokens is None:
                raise ValueError(
                    f"Engram layers {c.engram_layers} require input_ids for n-gram "
                    "hashing; pass input_ids alongside inputs_embeds."
                )
            if self.engram_hash is None:
                raise RuntimeError(
                    f"Engram layers {c.engram_layers} require {c.engram_file}; "
                    "call model.attach_engram_asset(path) or load via "
                    "from_pretrained()."
                )
            hist_tok = seq_cache["engram_tokens"] if seq_cache is not None else None
            hist_doc = seq_cache["engram_docs"] if seq_cache is not None else None
            grams = self.engram_hash.grams(
                tokens, docs, history_tokens=hist_tok, history_docs=hist_doc
            )
            addresses = self.engram_hash.addresses(grams)
            if seq_cache is not None:
                all_tok = (
                    torch.cat([hist_tok, tokens.detach().cpu()], dim=0)
                    if hist_tok is not None
                    else tokens.detach().cpu()
                )
                all_doc = (
                    torch.cat([hist_doc, docs.detach().cpu()], dim=0)
                    if hist_doc is not None
                    else docs.detach().cpu()
                )
                keep = self.engram_hash.history
                seq_cache["engram_tokens"] = (
                    all_tok[-keep:].clone() if all_tok.shape[0] > keep else all_tok
                )
                seq_cache["engram_docs"] = (
                    all_doc[-keep:].clone() if all_doc.shape[0] > keep else all_doc
                )

        for i, layer in enumerate(self.layers):
            lcache = seq_cache["layers"][i] if seq_cache is not None else None
            engram_rows = (
                addresses[:, self.engram_hash.layer_to_pos[i]]
                if layer.engram is not None and addresses is not None
                else None
            )
            x = layer(
                x,
                positions,
                docs,
                engram_rows=engram_rows,
                linear_fn=self._linear,
                expert_operand_fn=self._get_operand,
                contract=self.contract,
                use_mx=self.use_eval_numerics,
                tanh_table_path=self.tanh_table_path,
                allow_approx_tanh=self.allow_approx_tanh,
                layer_cache=lcache,
            )

        h = self.final(x, c)
        out_dev = self.output_proj.device
        if h.device != out_dev:
            h = h.to(out_dev)
        if h.device.type == "cuda":
            return torch.mm(h, self.output_proj, out_dtype=torch.float32)
        return h.float() @ self.output_proj.float()

    def forward(
        self,
        input_ids: torch.LongTensor | None = None,
        attention_mask: torch.Tensor | None = None,
        position_ids: torch.LongTensor | None = None,
        past_key_values: River1Cache | None = None,
        inputs_embeds: torch.FloatTensor | None = None,
        labels: torch.LongTensor | None = None,
        use_cache: bool | None = None,
        doc_ids: torch.LongTensor | None = None,
        return_dict: bool | None = None,
        **kwargs: Any,
    ) -> CausalLMOutputWithPast:
        use_cache = self.config.use_cache if use_cache is None else use_cache
        return_dict = (
            getattr(self.config, "return_dict", True)
            if return_dict is None
            else return_dict
        )
        if input_ids is None and inputs_embeds is None:
            raise ValueError("Specify either input_ids or inputs_embeds")
        if (
            inputs_embeds is not None
            and input_ids is None
            and self.config.engram_layers
        ):
            raise ValueError(
                f"inputs_embeds without input_ids is not supported when Engram "
                f"layers {self.config.engram_layers} are enabled; pass matching "
                "input_ids alongside inputs_embeds for Engram n-gram hashing."
            )

        if input_ids is not None and input_ids.ndim == 1:
            input_ids = input_ids.unsqueeze(0)
        if inputs_embeds is not None and inputs_embeds.ndim == 2:
            inputs_embeds = inputs_embeds.unsqueeze(0)
        if input_ids is not None and inputs_embeds is not None:
            if tuple(input_ids.shape) != tuple(inputs_embeds.shape[:2]):
                raise ValueError(
                    f"input_ids shape {tuple(input_ids.shape)} does not match "
                    f"inputs_embeds leading shape {tuple(inputs_embeds.shape[:2])}"
                )

        if inputs_embeds is not None:
            bsz, seqlen = inputs_embeds.shape[:2]
            device = inputs_embeds.device
        else:
            assert input_ids is not None
            bsz, seqlen = input_ids.shape
            device = input_ids.device

        step_mask: torch.Tensor | None = None
        if attention_mask is not None:
            if attention_mask.ndim == 1:
                attention_mask = attention_mask.unsqueeze(0)
            if attention_mask.shape[0] != bsz or attention_mask.shape[1] < seqlen:
                raise ValueError(
                    f"attention_mask shape {tuple(attention_mask.shape)} is "
                    f"incompatible with batch size {bsz} and sequence length {seqlen}"
                )
            step_mask = attention_mask[:, -seqlen:]

        cache: River1Cache | None = None
        if use_cache:
            cache = (
                past_key_values
                if isinstance(past_key_values, River1Cache)
                else River1Cache(self.config.num_hidden_layers)
            )
            cache.ensure_batch(bsz)
        elif (
            isinstance(past_key_values, River1Cache)
            and past_key_values.batch_states is not None
        ):
            cache = past_key_values

        logits_list = []
        for b in range(bsz):
            seq_cache: dict[str, Any] | None = None
            if cache is not None:
                assert cache.batch_states is not None
                seq_cache = (
                    cache.batch_states[b]
                    if use_cache
                    else _clone_seq_cache(cache.batch_states[b])
                )
            seen = seq_cache["seen"] if seq_cache is not None else 0

            tok_b = input_ids[b] if input_ids is not None else None
            emb_b = inputs_embeds[b] if inputs_embeds is not None else None
            if position_ids is not None:
                pos_b = position_ids[b].long()
            else:
                pos_b = torch.arange(
                    seen, seen + seqlen, device=device, dtype=torch.long
                )
            if doc_ids is not None:
                doc_b = doc_ids[b].long()
            else:
                doc_b = torch.zeros(seqlen, device=device, dtype=torch.long)

            mask_b = step_mask[b].bool() if step_mask is not None else None
            if mask_b is not None and not bool(mask_b.all()):
                valid_count = int(mask_b.sum().item())
                if valid_count == 0:
                    logits_list.append(
                        torch.zeros(
                            seqlen,
                            self.config.vocab_size,
                            dtype=torch.float32,
                            device=self.output_proj.device,
                        )
                    )
                    continue
                v_tok = tok_b[mask_b] if tok_b is not None else None
                v_emb = emb_b[mask_b] if emb_b is not None else None
                v_pos = (
                    position_ids[b][mask_b].long()
                    if position_ids is not None
                    else torch.arange(
                        seen, seen + valid_count, device=device, dtype=torch.long
                    )
                )
                v_doc = doc_b[mask_b]
                v_logits = self._forward_sequence(
                    v_tok,
                    v_pos,
                    v_doc,
                    inputs_embeds=v_emb,
                    seq_cache=seq_cache,
                )
                full_logits = torch.zeros(
                    seqlen,
                    self.config.vocab_size,
                    dtype=v_logits.dtype,
                    device=v_logits.device,
                )
                full_logits[mask_b.to(v_logits.device)] = v_logits
                logits_list.append(full_logits)
                if seq_cache is not None:
                    seq_cache["seen"] += valid_count
            else:
                seq_logits = self._forward_sequence(
                    tok_b,
                    pos_b,
                    doc_b,
                    inputs_embeds=emb_b,
                    seq_cache=seq_cache,
                )
                logits_list.append(seq_logits)
                if seq_cache is not None:
                    seq_cache["seen"] += seqlen

        if use_cache and cache is not None:
            cache.seen_tokens += seqlen

        logits = torch.stack(logits_list, dim=0)
        loss = None
        if labels is not None:
            shift_logits = logits[..., :-1, :].contiguous()
            shift_labels = labels[..., 1:].contiguous().to(shift_logits.device)
            loss = F.cross_entropy(
                shift_logits.view(-1, self.config.vocab_size),
                shift_labels.view(-1),
                ignore_index=-100,
            )

        if not return_dict:
            output = (logits, cache)
            return (loss,) + output if loss is not None else output

        return CausalLMOutputWithPast(
            loss=loss,
            logits=logits,
            past_key_values=cache if use_cache else None,
        )

    def prepare_inputs_for_generation(
        self,
        input_ids: torch.LongTensor,
        past_key_values: River1Cache | None = None,
        attention_mask: torch.Tensor | None = None,
        inputs_embeds: torch.FloatTensor | None = None,
        **kwargs: Any,
    ) -> dict[str, Any]:
        is_decode = (
            isinstance(past_key_values, River1Cache) and past_key_values.seen_tokens > 0
        )
        if is_decode:
            input_ids = input_ids[:, -1:]
            inputs_embeds = None
            if attention_mask is not None:
                attention_mask = attention_mask[:, -1:]

        model_inputs: dict[str, Any] = {
            "past_key_values": past_key_values,
            "use_cache": kwargs.get("use_cache", True),
        }
        if inputs_embeds is not None:
            model_inputs["inputs_embeds"] = inputs_embeds
            if input_ids is not None:
                model_inputs["input_ids"] = input_ids
        else:
            model_inputs["input_ids"] = input_ids
        if attention_mask is not None:
            model_inputs["attention_mask"] = attention_mask
        return model_inputs
