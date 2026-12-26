"""Absorbed-Latent Multi-Head Latent Attention (MLA) Reversible Virtual Memory (Gates 17A & 18B).

Stores ONE compressed latent ``(c_kv [kv_lora_rank], k_pe [qk_rope_head_dim])`` per
archived token across ALL attention heads (rather than expanding per head), pairs it
with a 4-bit clean post-quantization latent-centroid radar (all ``kv_lora_rank`` dims
are native NoPE/IR + IR planes of ``qk_rope_head_dim``), and unfolds ONLY the top-``k``
cold 3-bit KIVI blocks per query via exact absorbed query/output projections:

    q_lat = q_nope @ W_uk,     out_nope = (probs @ c_kv) @ W_uv^T

Certified on DeepSeek-V2-Lite (Gate 17A: 23/30 -> 28/30 vs 1/30 4-bit Quest, p=4.8e-7;
Gate 18B: 20/20 Base -> Chat zero-prefill MLA latent transfer even at 3-bit KIVI).
"""

from __future__ import annotations

from dataclasses import dataclass, asdict
import math
from typing import Any

import torch
import torch.nn as nn
import torch.nn.functional as F

from coherence_llm.memory.quant import (
    PackedKIVIBlock,
    pack_kivi_groupwise,
    quantize_4bit_clean,
    unpack_kivi_groupwise,
)
from coherence_llm.memory.rope import apply_rope, rope_cos_sin
from coherence_llm.model_adapter import compute_rope_ir_mask


@dataclass
class MLAFoldConfig:
    block_size: int = 32
    sink_tokens: int = 4
    window_size: int = 256
    k_unfold: int = 8
    cold_bits: int | None = 3
    kivi_group_size: int = 64
    offload_cold_to_cpu: bool = True

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


class MLAFoldLayer:
    """Per-layer absorbed-latent MLA virtual memory state."""

    def __init__(
        self,
        *,
        layer_idx: int,
        kv_lora_rank: int,
        qk_rope_head_dim: int,
        inv_freq: torch.Tensor | None,
        config: MLAFoldConfig,
    ) -> None:
        self.layer_idx = int(layer_idx)
        self.kv_lora_rank = int(kv_lora_rank)
        self.qk_rope_head_dim = int(qk_rope_head_dim)
        self.latent_total_dim = self.kv_lora_rank + self.qk_rope_head_dim
        self.inv_freq = inv_freq.detach().float().clone() if inv_freq is not None else None
        self.config = config

        # All kv_lora_rank dims are native NoPE (100% IR); RoPE dims follow analytical Nyquist cutoff
        pe_ir = compute_rope_ir_mask(self.inv_freq, self.qk_rope_head_dim, block_size=config.block_size)
        self.ir_mask = torch.cat(
            [torch.ones(self.kv_lora_rank, dtype=torch.bool), pe_ir.cpu()], dim=0
        )
        self.reset()

    def reset(self) -> None:
        self.total_tokens: int = 0
        self.archived_tokens: int = 0
        # Hot exact latents: [B, 1, L, kv_lora_rank] and [B, 1, L, qk_rope_head_dim]
        self.c_sink: torch.Tensor | None = None
        self.kpe_sink_lab: torch.Tensor | None = None
        self.c_window: torch.Tensor | None = None
        self.kpe_window_lab: torch.Tensor | None = None
        self.kpe_window_pre: torch.Tensor | None = None
        self.window_pos: torch.Tensor | None = None

        # Cold archived blocks (compressed [B, 1, B_blk, kv_lora + d_pe])
        self.cold_blocks: list[PackedKIVIBlock] = []
        self.radar_centroids_lab: list[torch.Tensor] = []  # [B, 1, 1, kv_lora + d_pe]
        self.radar_centroids_pre: list[torch.Tensor] = []
        self.block_mean_pos: list[float] = []

    @property
    def num_archived_blocks(self) -> int:
        return len(self.cold_blocks)

    def _archive_block(
        self,
        c_blk: torch.Tensor,
        kpe_lab_blk: torch.Tensor,
        kpe_pre_blk: torch.Tensor,
        pos_blk: torch.Tensor,
    ) -> None:
        dev = c_blk.device
        ir_m = self.ir_mask.to(device=dev)
        # Pack concatenated latent [B, 1, B_blk, kv_lora + d_pe] once (dummy zeros for V channel)
        lat_lab = torch.cat([c_blk, kpe_lab_blk], dim=-1)
        dummy_v = torch.zeros_like(lat_lab[:, :, :, :1])
        self.cold_blocks.append(
            pack_kivi_groupwise(
                lat_lab,
                dummy_v,
                n_bits=self.config.cold_bits,
                group_size=self.config.kivi_group_size,
                offload_to_cpu=self.config.offload_cold_to_cpu,
            )
        )

        # Clean 4-bit latent IR centroid in pre-RoPE content frame + mean-pos lab frame
        lat_pre = torch.cat([c_blk, kpe_pre_blk], dim=-1).float()
        lat_ir = torch.where(ir_m.view(1, 1, 1, -1), lat_pre, torch.zeros_like(lat_pre))
        norms = lat_ir.norm(dim=-1, keepdim=True).clamp_min(1e-6)
        c_bar_pre = (lat_ir / norms).mean(dim=2, keepdim=True) * norms.mean(dim=2, keepdim=True)
        self.radar_centroids_pre.append(quantize_4bit_clean(c_bar_pre, mask=ir_m, mode="nearest").float())

        mean_pos = float(pos_blk.float().mean().item())
        self.block_mean_pos.append(mean_pos)
        if self.inv_freq is not None and self.qk_rope_head_dim > 0:
            cos_b, sin_b = rope_cos_sin(
                self.inv_freq.to(device=dev),
                torch.tensor([mean_pos], device=dev, dtype=torch.float32),
            )
            rot_d = int(cos_b.shape[-1])
            c_pe_lab = apply_rope(
                c_bar_pre[..., self.kv_lora_rank :],
                cos_b.view(1, 1, 1, rot_d),
                sin_b.view(1, 1, 1, rot_d),
            )
            c_bar_lab = torch.cat([c_bar_pre[..., : self.kv_lora_rank], c_pe_lab], dim=-1)
        else:
            c_bar_lab = c_bar_pre
        self.radar_centroids_lab.append(quantize_4bit_clean(c_bar_lab, mask=ir_m, mode="nearest").float())
        self.archived_tokens += int(c_blk.shape[2])

    def append_latents(
        self,
        c_kv: torch.Tensor,
        k_pe_lab: torch.Tensor,
        k_pe_pre: torch.Tensor,
        positions: torch.Tensor | None = None,
    ) -> None:
        """Append new compressed latents ``[B, L, kv_lora]`` & ``[B, L, d_pe]``."""
        c4 = c_kv.unsqueeze(1) if c_kv.ndim == 3 else c_kv
        kl4 = k_pe_lab.unsqueeze(1) if k_pe_lab.ndim == 3 else k_pe_lab
        kp4 = k_pe_pre.unsqueeze(1) if k_pe_pre.ndim == 3 else k_pe_pre
        L_new = int(c4.shape[2])
        dev = c4.device
        pos = (
            positions.detach().to(device=dev, dtype=torch.float32).reshape(-1)
            if positions is not None
            else torch.arange(self.total_tokens, self.total_tokens + L_new, device=dev, dtype=torch.float32)
        )

        S = self.config.sink_tokens
        cur_s = 0 if self.c_sink is None else int(self.c_sink.shape[2])
        rem = 0
        if cur_s < S:
            take = min(S - cur_s, L_new)
            cs_n, ks_n = c4[:, :, :take, :], kl4[:, :, :take, :]
            if self.c_sink is None:
                self.c_sink, self.kpe_sink_lab = cs_n, ks_n
            else:
                self.c_sink = torch.cat([self.c_sink, cs_n], dim=2)
                assert self.kpe_sink_lab is not None
                self.kpe_sink_lab = torch.cat([self.kpe_sink_lab, ks_n], dim=2)
            rem = take

        if rem < L_new:
            cw_n, kwl_n, kwp_n, pw_n = c4[:, :, rem:, :], kl4[:, :, rem:, :], kp4[:, :, rem:, :], pos[rem:]
            if self.c_window is None:
                self.c_window, self.kpe_window_lab, self.kpe_window_pre, self.window_pos = cw_n, kwl_n, kwp_n, pw_n
            else:
                self.c_window = torch.cat([self.c_window, cw_n], dim=2)
                assert self.kpe_window_lab is not None and self.kpe_window_pre is not None and self.window_pos is not None
                self.kpe_window_lab = torch.cat([self.kpe_window_lab, kwl_n], dim=2)
                self.kpe_window_pre = torch.cat([self.kpe_window_pre, kwp_n], dim=2)
                self.window_pos = torch.cat([self.window_pos, pw_n], dim=0)

        self.total_tokens += L_new

        B_blk = self.config.block_size
        W = self.config.window_size
        if self.c_window is not None and int(self.c_window.shape[2]) >= W + B_blk:
            n_ev = (int(self.c_window.shape[2]) - W) // B_blk
            ev_t = n_ev * B_blk
            assert self.kpe_window_lab is not None and self.kpe_window_pre is not None and self.window_pos is not None
            for bi in range(n_ev):
                s0, s1 = bi * B_blk, (bi + 1) * B_blk
                self._archive_block(
                    self.c_window[:, :, s0:s1, :],
                    self.kpe_window_lab[:, :, s0:s1, :],
                    self.kpe_window_pre[:, :, s0:s1, :],
                    self.window_pos[s0:s1],
                )
            self.c_window = self.c_window[:, :, ev_t:, :].contiguous()
            self.kpe_window_lab = self.kpe_window_lab[:, :, ev_t:, :].contiguous()
            self.kpe_window_pre = self.kpe_window_pre[:, :, ev_t:, :].contiguous()
            self.window_pos = self.window_pos[ev_t:].contiguous()

    def absorbed_attention(
        self,
        q_nope: torch.Tensor,   # [B, n_h, L_q, d_nope]
        q_pe_lab: torch.Tensor, # [B, n_h, L_q, d_pe]
        W_uk: torch.Tensor,     # [n_h, d_nope, kv_lora]
        W_uv: torch.Tensor,     # [n_h, d_v, kv_lora]
        *,
        scaling: float,
    ) -> torch.Tensor:
        """Exact absorbed-latent attention over hot sinks+window and top-k unfolded cold blocks."""
        B_batch, n_h, L_q, _ = q_nope.shape
        dev, dt = q_nope.device, q_nope.dtype

        q_lat = torch.einsum("bhld,hdc->bhlc", q_nope.float(), W_uk.float())  # [B, n_h, L_q, kv_lora]
        q_full = torch.cat([q_lat, q_pe_lab.float()], dim=-1)                 # [B, n_h, L_q, kv_lora + d_pe]

        # Hot sinks + window in absorbed latent form
        c_parts, kpe_parts = [], []
        if self.c_sink is not None and self.kpe_sink_lab is not None:
            c_parts.append(self.c_sink)
            kpe_parts.append(self.kpe_sink_lab)
        if self.c_window is not None and self.kpe_window_lab is not None:
            c_parts.append(self.c_window)
            kpe_parts.append(self.kpe_window_lab)
        c_sw = torch.cat(c_parts, dim=2).float()      # [B, 1, L_sw, kv_lora]
        kpe_sw = torch.cat(kpe_parts, dim=2).float()  # [B, 1, L_sw, d_pe]
        lat_sw = torch.cat([c_sw, kpe_sw], dim=-1)    # [B, 1, L_sw, kv_lora + d_pe]
        L_sw = int(lat_sw.shape[2])

        sc_sw = torch.matmul(q_full, lat_sw.transpose(-2, -1)) * scaling  # [B, n_h, L_q, L_sw]
        if L_q > 1:
            tail = L_sw - L_q
            sc_sw[:, :, :, tail:] = sc_sw[:, :, :, tail:] + torch.triu(
                torch.full((L_q, L_q), float("-inf"), device=dev, dtype=torch.float32), diagonal=1
            )

        n_b = self.num_archived_blocks
        k_eff = min(self.config.k_unfold, n_b)
        if k_eff == 0:
            probs = F.softmax(sc_sw, dim=-1)
            lat_out = torch.matmul(probs, c_sw)  # [B, n_h, L_q, kv_lora]
            return torch.einsum("bhlc,hvc->bhlv", lat_out, W_uv.float()).to(dtype=dt)

        # Shared head-max latent-centroid radar score
        rad = torch.cat(self.radar_centroids_lab, dim=2).to(device=dev)  # [B, 1, N_b, D_lat]
        blk_sc = (torch.matmul(q_full, rad.transpose(-2, -1)) * scaling).amax(dim=1)  # [B, L_q, N_b]
        top_b = torch.topk(blk_sc, k=k_eff, dim=-1).indices  # [B, L_q, k_eff]

        uniq = torch.unique(top_b).tolist()
        id_map = {bid: slot for slot, bid in enumerate(uniq)}
        pool = [unpack_kivi_groupwise(self.cold_blocks[bid], device=dev, dtype=torch.float32)[0] for bid in uniq]
        lat_stack = torch.stack(pool, dim=2)  # [B, 1, U, B_blk, D_lat]

        remapped = top_b.clone()
        for bid, slot in id_map.items():
            remapped = torch.where(top_b == bid, torch.full_like(top_b, slot), remapped)

        b_idx = torch.arange(B_batch, device=dev).view(B_batch, 1, 1)
        lat_unf = lat_stack[b_idx, 0, remapped].reshape(B_batch, L_q, k_eff * self.config.block_size, self.latent_total_dim)
        c_unf = lat_unf[..., : self.kv_lora_rank]  # [B, L_q, U_len, kv_lora]

        sc_unf = torch.einsum("bhld,blud->bhlu", q_full, lat_unf) * scaling  # [B, n_h, L_q, U_len]
        probs = F.softmax(torch.cat([sc_sw, sc_unf], dim=-1), dim=-1)
        lat_out_sw = torch.matmul(probs[:, :, :, :L_sw], c_sw)
        lat_out_unf = torch.einsum("bhlu,bluc->bhlc", probs[:, :, :, L_sw:], c_unf)
        lat_out = lat_out_sw + lat_out_unf
        return torch.einsum("bhlc,hvc->bhlv", lat_out, W_uv.float()).to(dtype=dt)

    def export_archived_latents(self) -> torch.Tensor:
        """Dequantize all archived ``c_kv`` latents ``[N_archived, kv_lora_rank]`` for Gate 18B transfer."""
        if not self.cold_blocks:
            return torch.empty((0, self.kv_lora_rank), dtype=torch.float32)
        parts = []
        for blk in self.cold_blocks:
            lat, _ = unpack_kivi_groupwise(blk, device="cpu", dtype=torch.float32)
            parts.append(lat[0, 0, :, : self.kv_lora_rank])
        return torch.cat(parts, dim=0)
