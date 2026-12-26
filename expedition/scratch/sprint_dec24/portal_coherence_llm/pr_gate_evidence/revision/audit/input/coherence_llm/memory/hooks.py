"""Plug-and-play HuggingFace CausalLM runtime hook for M7+M8 FoldKVCache.

Attaches reversible virtual-memory attention (streaming prefill + decode unfold,
clean post-quant pre-RoPE IR radar, Semantic IVF, and Gate 17D 64K window-anchored
content-frame position re-basing) to any standard RoPE HuggingFace CausalLM
(Llama, SmolLM2, Mistral, Qwen2, Qwen3, Gemma) via a reversible context manager
or explicit attach/detach handle.

When ``k_unfold >= num_archived_blocks``, ``cold_bits=None``, and
``rebase_positions=False``, reproduces stock unpatched HuggingFace attention
to floating-point precision.
"""

from __future__ import annotations

import math
import types
from typing import Any

import torch
import torch.nn as nn
import torch.nn.functional as F

from coherence_llm.memory.fold_cache import FoldKVCache, FoldKVConfig, FoldKVLayer
from coherence_llm.memory.rope import apply_rope, rope_cos_sin
from coherence_llm.model_adapter import (
    get_attention_module,
    get_transformer_layers,
)


def _apply_norm_tensor(norm: nn.Module, x: torch.Tensor) -> torch.Tensor:
    """Apply either per-head QK-Norm (Qwen3/Gemma4: dim=d_h) or full-width QK-Norm (OLMo-2: dim=n_h*d_h)."""
    w = getattr(norm, "weight", None)
    if w is not None and w.ndim >= 1 and int(w.shape[-1]) != int(x.shape[-1]):
        B_sz, n_h, L_c, d_h = x.shape
        if int(w.shape[-1]) == n_h * d_h:
            return norm(x.transpose(1, 2).reshape(B_sz, L_c, n_h * d_h)).reshape(B_sz, L_c, n_h, d_h).transpose(1, 2)
    return norm(x)


def _apply_optional_qk_norm(attn: nn.Module, q: torch.Tensor, k: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
    if hasattr(attn, "q_norm") and attn.q_norm is not None:
        q = _apply_norm_tensor(attn.q_norm, q)
    elif hasattr(attn, "q_layernorm") and attn.q_layernorm is not None:
        q = _apply_norm_tensor(attn.q_layernorm, q)
    if hasattr(attn, "k_norm") and attn.k_norm is not None:
        k = _apply_norm_tensor(attn.k_norm, k)
    elif hasattr(attn, "k_layernorm") and attn.k_layernorm is not None:
        k = _apply_norm_tensor(attn.k_layernorm, k)
    return q, k


def _make_fold_attention_forward(
    orig_forward: Any,
    layer_idx: int,
    bound_cache: FoldKVCache | None,
):
    """Create a drop-in attention forward that activates whenever past_key_values is a FoldKVCache."""

    def fold_forward(
        self: nn.Module,
        hidden_states: torch.Tensor,
        position_embeddings: tuple[torch.Tensor, torch.Tensor] | None = None,
        attention_mask: torch.Tensor | None = None,
        past_key_values: Any = None,
        past_key_value: Any = None,
        cache: Any = None,
        cache_position: torch.Tensor | None = None,
        **kwargs: Any,
    ):
        pkv = cache if cache is not None else (past_key_values if past_key_values is not None else past_key_value)
        if pkv is None:
            pkv = bound_cache
        if not isinstance(pkv, FoldKVCache):
            fwd_kwargs = dict(
                position_embeddings=position_embeddings,
                attention_mask=attention_mask,
                cache_position=cache_position,
                **kwargs,
            )
            if cache is not None:
                fwd_kwargs["cache"] = cache
            if past_key_values is not None:
                fwd_kwargs["past_key_values"] = past_key_values
            return orig_forward(hidden_states, **fwd_kwargs)

        layer_cache: FoldKVLayer = pkv.get_layer(layer_idx)
        if not layer_cache.is_global:
            fwd_kwargs = dict(
                position_embeddings=position_embeddings,
                attention_mask=attention_mask,
                cache_position=cache_position,
                **kwargs,
            )
            if cache is not None:
                fwd_kwargs["cache"] = cache
            if past_key_values is not None:
                fwd_kwargs["past_key_values"] = past_key_values
            return orig_forward(hidden_states, **fwd_kwargs)

        B_batch, L_q, _ = hidden_states.shape
        dev, dt = hidden_states.device, hidden_states.dtype
        d_h = int(getattr(self, "head_dim", pkv.head_dim))
        n_groups = int(getattr(self, "num_key_value_groups", 1))
        scaling = float(getattr(self, "scaling", 1.0 / math.sqrt(d_h)))

        # Project Q, K, V in pre-RoPE content frame
        q_pre = self.q_proj(hidden_states).view(B_batch, L_q, -1, d_h)
        k_pre = self.k_proj(hidden_states).view(B_batch, L_q, -1, d_h)
        v_raw = self.v_proj(hidden_states).view(B_batch, L_q, -1, d_h)
        q_pre, k_pre = _apply_optional_qk_norm(self, q_pre, k_pre)

        q_pre = q_pre.transpose(1, 2)  # [B, n_q, L_q, d_h]
        k_pre = k_pre.transpose(1, 2)  # [B, n_kv, L_q, d_h]
        v_raw = v_raw.transpose(1, 2)  # [B, n_kv, L_q, d_h]
        n_q = int(q_pre.shape[1])
        n_kv = int(k_pre.shape[1])
        n_groups = max(1, n_q // n_kv)

        # Compute RoPE (cos, sin) for this chunk
        if position_embeddings is not None:
            cos, sin = position_embeddings
            cos_4 = cos.unsqueeze(1) if cos.ndim == 3 else cos
            sin_4 = sin.unsqueeze(1) if sin.ndim == 3 else sin
        elif layer_cache.inv_freq is not None:
            pos = (
                cache_position.to(device=dev, dtype=torch.float32)
                if cache_position is not None
                else torch.arange(layer_cache.total_tokens, layer_cache.total_tokens + L_q, device=dev, dtype=torch.float32)
            )
            c, s = rope_cos_sin(layer_cache.inv_freq.to(device=dev), pos)
            rot_d = int(c.shape[-1])
            cos_4 = c.view(1, 1, L_q, rot_d).to(dtype=dt)
            sin_4 = s.view(1, 1, L_q, rot_d).to(dtype=dt)
        else:
            cos_4 = sin_4 = None

        if cos_4 is not None and sin_4 is not None:
            q_lab = apply_rope(q_pre, cos_4, sin_4)
            k_lab = apply_rope(k_pre, cos_4, sin_4)
        else:
            q_lab, k_lab = q_pre, k_pre

        # Streaming chunked prefill when L_q > window_size (Gate 16A Part 2: 100% compressed prefill!)
        W_chunk = max(layer_cache.config.block_size, layer_cache.config.window_size)
        if L_q > W_chunk:
            out_parts = []
            start_pos = layer_cache.total_tokens
            for c0 in range(0, L_q, W_chunk):
                c1 = min(L_q, c0 + W_chunk)
                pos_c = torch.arange(start_pos + c0, start_pos + c1, device=dev, dtype=torch.float32)
                out_c = _step_chunk_attention(
                    layer_cache=layer_cache,
                    q_lab_c=q_lab[:, :, c0:c1, :],
                    q_pre_c=q_pre[:, :, c0:c1, :],
                    k_lab_c=k_lab[:, :, c0:c1, :],
                    k_pre_c=k_pre[:, :, c0:c1, :],
                    v_c=v_raw[:, :, c0:c1, :],
                    pos_c=pos_c,
                    n_q=n_q,
                    n_kv=n_kv,
                    n_groups=n_groups,
                    d_h=d_h,
                    scaling=scaling,
                )
                out_parts.append(out_c)
            attn_out = torch.cat(out_parts, dim=2)
        else:
            pos_c = (
                cache_position.to(device=dev, dtype=torch.float32)
                if cache_position is not None
                else torch.arange(layer_cache.total_tokens, layer_cache.total_tokens + L_q, device=dev, dtype=torch.float32)
            )
            attn_out = _step_chunk_attention(
                layer_cache=layer_cache,
                q_lab_c=q_lab,
                q_pre_c=q_pre,
                k_lab_c=k_lab,
                k_pre_c=k_pre,
                v_c=v_raw,
                pos_c=pos_c,
                n_q=n_q,
                n_kv=n_kv,
                n_groups=n_groups,
                d_h=d_h,
                scaling=scaling,
            )

        attn_out = attn_out.transpose(1, 2).reshape(B_batch, L_q, -1).contiguous()
        return self.o_proj(attn_out), None

    return fold_forward


def _step_chunk_attention(
    *,
    layer_cache: FoldKVLayer,
    q_lab_c: torch.Tensor,
    q_pre_c: torch.Tensor,
    k_lab_c: torch.Tensor,
    k_pre_c: torch.Tensor,
    v_c: torch.Tensor,
    pos_c: torch.Tensor,
    n_q: int,
    n_kv: int,
    n_groups: int,
    d_h: int,
    scaling: float,
) -> torch.Tensor:
    """Execute one causal chunk/decode step against FoldKVLayer (standard or Gate 17D re-based).

    Computes exact causal attention over ``[prior_sinks | prior_window | new_chunk]`` plus
    selected strictly-preceding cold blocks BEFORE evicting overflow from the window so that
    every token in ``new_chunk`` retains an uninterrupted ``W``-token exact local window.
    """
    B_batch, _, L_c, _ = q_lab_c.shape
    dev, dt = q_lab_c.device, q_lab_c.dtype

    n_b = layer_cache.num_archived_blocks
    if not layer_cache.config.rebase_positions or layer_cache.inv_freq is None:
        # --- Standard M7+M8 reversible virtual memory ---
        parts_k: list[torch.Tensor] = []
        parts_v: list[torch.Tensor] = []
        if layer_cache.k_sink is not None and layer_cache.v_sink is not None:
            parts_k.append(layer_cache.k_sink)
            parts_v.append(layer_cache.v_sink)
        if layer_cache.k_window is not None and layer_cache.v_window is not None:
            parts_k.append(layer_cache.k_window)
            parts_v.append(layer_cache.v_window)
        parts_k.append(k_lab_c)
        parts_v.append(v_c)

        k_sw = torch.cat(parts_k, dim=2)
        v_sw = torch.cat(parts_v, dim=2)
        L_sw = int(k_sw.shape[2])
        k_sw_e = k_sw.repeat_interleave(n_groups, dim=1)
        v_sw_e = v_sw.repeat_interleave(n_groups, dim=1)

        sc_sw = torch.matmul(q_lab_c.float(), k_sw_e.float().transpose(-2, -1)) * scaling
        if L_c > 1:
            tail_start = L_sw - L_c
            causal_triu = torch.triu(
                torch.full((L_c, L_c), float("-inf"), device=dev, dtype=torch.float32), diagonal=1
            )
            sc_sw[:, :, :, tail_start:] = sc_sw[:, :, :, tail_start:] + causal_triu

        if n_b == 0 or layer_cache.config.k_unfold == 0:
            probs = F.softmax(sc_sw, dim=-1)
            out = torch.matmul(probs, v_sw_e.float()).to(dtype=dt)
        else:
            top_blk = layer_cache.select_blocks(q_lab_c, q_pre=q_pre_c, scaling=scaling)
            k_unf, v_unf = layer_cache.unfold_blocks(top_blk, device=dev, dtype=torch.float32, content_frame=False)
            U_len = int(k_unf.shape[3])
            q_g = q_lab_c.float().reshape(B_batch, n_kv, n_groups, L_c, d_h)
            sc_unf = (torch.einsum("bhgld,bhlud->bhglu", q_g, k_unf) * scaling).reshape(B_batch, n_q, L_c, U_len)

            probs = F.softmax(torch.cat([sc_sw, sc_unf], dim=-1), dim=-1)
            out_sw = torch.matmul(probs[:, :, :, :L_sw], v_sw_e.float())
            out_unf = torch.einsum(
                "bhglu,bhlud->bhgld",
                probs[:, :, :, L_sw:].reshape(B_batch, n_kv, n_groups, L_c, U_len),
                v_unf,
            ).reshape(B_batch, n_q, L_c, d_h)
            out = (out_sw + out_unf).to(dtype=dt)

        layer_cache.append_tokens(k_lab_c, v_c, k_pre=k_pre_c, positions=pos_c)
        return out

    # --- Gate 17D / Lean Module 22: Window-Anchored Content-Frame Position Re-Basing ---
    # Every active rotary position stays strictly inside [0 .. S + U_len + W_prev + L_c),
    # completely independent of total sequence length T!
    inv_f = layer_cache.inv_freq.to(device=dev)
    rot_d = int(inv_f.numel() * 2)
    S_len = 0 if layer_cache.k_sink_pre is None else int(layer_cache.k_sink_pre.shape[2])
    W_prev = 0 if layer_cache.k_window_pre is None else int(layer_cache.k_window_pre.shape[2])
    k_eff = min(layer_cache.config.k_unfold, n_b)
    U_len = k_eff * layer_cache.config.block_size

    cs_parts: list[torch.Tensor] = []
    sn_parts: list[torch.Tensor] = []
    k_loc_parts: list[torch.Tensor] = []
    v_loc_parts: list[torch.Tensor] = []
    if S_len > 0 and layer_cache.k_sink_pre is not None and layer_cache.v_sink is not None:
        pos_s = torch.arange(0, S_len, device=dev, dtype=torch.float32)
        cs_s, sn_s = rope_cos_sin(inv_f, pos_s)
        cs_parts.append(cs_s)
        sn_parts.append(sn_s)
        k_loc_parts.append(
            apply_rope(
                layer_cache.k_sink_pre.float(),
                cs_s.view(1, 1, S_len, rot_d),
                sn_s.view(1, 1, S_len, rot_d),
            )
        )
        v_loc_parts.append(layer_cache.v_sink)

    # Prior local window + new chunk positioned contiguously at [S_len + U_len .. S_len + U_len + W_prev + L_c)
    w_pre_parts: list[torch.Tensor] = []
    if W_prev > 0 and layer_cache.k_window_pre is not None and layer_cache.v_window is not None:
        w_pre_parts.append(layer_cache.k_window_pre)
        v_loc_parts.append(layer_cache.v_window)
    w_pre_parts.append(k_pre_c)
    v_loc_parts.append(v_c)

    k_w_all_pre = torch.cat(w_pre_parts, dim=2)
    W_total = int(k_w_all_pre.shape[2])
    pos_w = torch.arange(S_len + U_len, S_len + U_len + W_total, device=dev, dtype=torch.float32)
    cs_w, sn_w = rope_cos_sin(inv_f, pos_w)
    cs_parts.append(cs_w)
    sn_parts.append(sn_w)
    k_loc_parts.append(
        apply_rope(k_w_all_pre.float(), cs_w.view(1, 1, W_total, rot_d), sn_w.view(1, 1, W_total, rot_d))
    )

    q_re = apply_rope(
        q_pre_c.float(),
        cs_w[-L_c:].view(1, 1, L_c, rot_d),
        sn_w[-L_c:].view(1, 1, L_c, rot_d),
    )

    k_loc = torch.cat(k_loc_parts, dim=2)
    v_loc = torch.cat(v_loc_parts, dim=2)
    L_loc = int(k_loc.shape[2])
    k_loc_e = k_loc.repeat_interleave(n_groups, dim=1)
    v_loc_e = v_loc.float().repeat_interleave(n_groups, dim=1)

    sc_loc = torch.matmul(q_re, k_loc_e.transpose(-2, -1)) * scaling
    if L_c > 1:
        tail_start = L_loc - L_c
        causal_triu = torch.triu(
            torch.full((L_c, L_c), float("-inf"), device=dev, dtype=torch.float32), diagonal=1
        )
        sc_loc[:, :, :, tail_start:] = sc_loc[:, :, :, tail_start:] + causal_triu

    if U_len == 0:
        probs = F.softmax(sc_loc, dim=-1)
        out = torch.matmul(probs, v_loc_e).to(dtype=dt)
    else:
        top_blk = layer_cache.select_blocks(q_re, q_pre=q_pre_c, scaling=scaling)
        k_unf_pre, v_unf = layer_cache.unfold_blocks(top_blk, device=dev, dtype=torch.float32, content_frame=True)
        pos_u = torch.arange(S_len, S_len + U_len, device=dev, dtype=torch.float32)
        cs_u, sn_u = rope_cos_sin(inv_f, pos_u)
        k_unf_re = apply_rope(
            k_unf_pre,
            cs_u.view(1, 1, 1, U_len, rot_d),
            sn_u.view(1, 1, 1, U_len, rot_d),
        )
        q_re_g = q_re.reshape(B_batch, n_kv, n_groups, L_c, d_h)
        sc_unf = (torch.einsum("bhgld,bhlud->bhglu", q_re_g, k_unf_re) * scaling).reshape(B_batch, n_q, L_c, U_len)

        probs = F.softmax(torch.cat([sc_loc, sc_unf], dim=-1), dim=-1)
        out_loc = torch.matmul(probs[:, :, :, :L_loc], v_loc_e)
        out_unf = torch.einsum(
            "bhglu,bhlud->bhgld",
            probs[:, :, :, L_loc:].reshape(B_batch, n_kv, n_groups, L_c, U_len),
            v_unf,
        ).reshape(B_batch, n_q, L_c, d_h)
        out = (out_loc + out_unf).to(dtype=dt)

    layer_cache.append_tokens(k_lab_c, v_c, k_pre=k_pre_c, positions=pos_c)
    return out


class FoldMemoryHandle:
    """Reversible handle / context manager attaching M7+M8 FoldKVCache to a HuggingFace model."""

    def __init__(self, model: nn.Module, cache: FoldKVCache) -> None:
        self.model = model
        self.cache = cache
        self._originals: list[tuple[nn.Module, Any]] = []
        self._attached = False

    def attach(self) -> "FoldMemoryHandle":
        if self._attached:
            return self
        layers = get_transformer_layers(self.model)
        for li, layer in enumerate(layers):
            attn = get_attention_module(layer)
            orig_fwd = attn.forward
            self._originals.append((attn, orig_fwd))
            wrapped = _make_fold_attention_forward(orig_fwd, li, self.cache)
            attn.forward = types.MethodType(wrapped, attn)  # type: ignore[method-assign]
        self._attached = True
        return self

    def detach(self) -> None:
        if not self._attached:
            return
        for attn, orig_fwd in self._originals:
            attn.forward = orig_fwd  # type: ignore[method-assign]
        self._originals.clear()
        self._attached = False

    def __enter__(self) -> FoldKVCache:
        self.attach()
        return self.cache

    def __exit__(self, exc_type, exc_val, exc_tb) -> None:
        self.detach()


def attach_fold_memory(
    model: nn.Module,
    cache_or_config: FoldKVCache | FoldKVConfig | None = None,
    *,
    cache: FoldKVCache | None = None,
    config: FoldKVConfig | None = None,
    **kwargs: Any,
) -> FoldMemoryHandle:
    """Attach M7+M8 reversible virtual memory to any standard HuggingFace RoPE CausalLM.

    Accepts either an existing ``FoldKVCache`` (positional or ``cache=...``), a
    ``FoldKVConfig`` (positional or ``config=...``), or direct config keyword arguments::

        with attach_fold_memory(model, block_size=32, k_unfold=8, cold_bits=3) as cache:
            out = model.generate(**inputs, past_key_values=cache, max_new_tokens=64)
            print(cache.memory_stats())
    """
    if cache is not None:
        resolved_cache = cache
    elif isinstance(cache_or_config, FoldKVCache):
        resolved_cache = cache_or_config
    else:
        cfg = config if config is not None else cache_or_config
        resolved_cache = FoldKVCache.from_model(model, config=cfg, **kwargs)
    return FoldMemoryHandle(model, resolved_cache)
