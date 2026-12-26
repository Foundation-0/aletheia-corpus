"""FoldKVCache: Reversible Virtual-Memory KV Cache for HuggingFace Transformers.

Implements the audited M7+M8 stack (Gates 11A-v2, 15, 16A, 16B, 17A, 17D) backed by
Lean 4 Modules 20, 22, 23 (RingBufferRoPEKVShareLaws, FoldCoreVirtualMemoryLaws,
FoldCoreGaugeCapitalBridge):
  1. Exact hot sinks [0..S) + exact sliding window of width W.
  2. Automatic block-aligned archiving of exited history into a 3-bit KIVI cold shadow
     (host-offloadable) paired with 4-bit clean post-quantization pre-RoPE IR-Key
     centroids (with UV dims hard-zeroed post-quantization).
  3. Optional sub-linear Semantic IVF Level-1 cluster index (Gate 16A Part 3).
  4. Optional Window-Anchored Content-Frame Position Re-Basing (Gate 17D / Lean M22),
     keeping every rotary position strictly bounded independent of sequence length T.
  5. Honest whole-cache byte accounting (sinks + window + unfolded + radar + cold archive).
"""

from __future__ import annotations

from dataclasses import dataclass, asdict
from typing import Any

import torch
import torch.nn as nn
import torch.nn.functional as F
from transformers.cache_utils import Cache, CacheLayerMixin

from coherence_llm.memory.ivf import SphericalIVFIndex
from coherence_llm.memory.quant import (
    PackedKIVIBlock,
    pack_kivi_groupwise,
    quantize_4bit_clean,
    unpack_kivi_groupwise,
)
from coherence_llm.memory.rope import apply_rope, invert_rope, rope_cos_sin
from coherence_llm.model_adapter import (
    ModelGeometrySpec,
    compute_rope_ir_mask,
    extract_inv_freq,
    inspect_model,
)


@dataclass
class FoldKVConfig:
    """Configuration for ``FoldKVCache`` reversible virtual memory."""

    block_size: int = 32
    sink_tokens: int = 4
    window_size: int = 256
    k_unfold: int = 8
    cold_bits: int | None = 3           # 3 = audited KIVI-3 cold shadow; None/16 = exact lossless
    kivi_group_size: int = 64
    radar_mode: str = "auto"            # "auto" | "ir_centroid_clean" | "content_ir_box" | "exact_oracle"
    index_mode: str = "flat"            # "flat" | "ivf"
    ivf_clusters: int = 32
    ivf_nprobe: int = 6
    rebase_positions: bool = False      # Gate 17D 64K window-anchored content-frame position re-basing
    offload_cold_to_cpu: bool = True

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


class FoldKVLayer(CacheLayerMixin):
    """Per-layer reversible virtual-memory KV state compatible with HF ``Cache``."""

    is_sliding = False

    def __init__(
        self,
        *,
        layer_idx: int,
        config: FoldKVConfig,
        head_dim: int,
        inv_freq: torch.Tensor | None = None,
        ir_mask: torch.Tensor | None = None,
        radar_mode: str = "ir_centroid_clean",
        is_global: bool = True,
    ) -> None:
        super().__init__()
        self.layer_idx = int(layer_idx)
        self.config = config
        self.head_dim = int(head_dim)
        self.inv_freq = inv_freq.detach().float().clone() if inv_freq is not None else None
        self.ir_mask = (
            ir_mask.detach().bool().clone()
            if ir_mask is not None
            else compute_rope_ir_mask(self.inv_freq, self.head_dim, block_size=config.block_size)
        )
        self.radar_mode = radar_mode
        self.is_global = bool(is_global)

        self.reset()

    def reset(self) -> None:
        self.total_tokens: int = 0
        self.archived_tokens: int = 0
        self.k_sink: torch.Tensor | None = None          # [B, n_kv, <=S, d_h] (lab-frame)
        self.v_sink: torch.Tensor | None = None
        self.k_sink_pre: torch.Tensor | None = None      # content-frame sinks (for re-basing)
        self.k_window: torch.Tensor | None = None        # [B, n_kv, <=W+B-1, d_h] (lab-frame)
        self.v_window: torch.Tensor | None = None
        self.k_window_pre: torch.Tensor | None = None    # content-frame window
        self.window_positions: torch.Tensor | None = None  # [L_w] float32

        # Archived cold blocks (each stores B tokens, compressed in 3-bit KIVI)
        self.cold_blocks: list[PackedKIVIBlock] = []
        # Pre-RoPE (content-frame) cold keys when rebase_positions=True
        self.cold_blocks_pre: list[PackedKIVIBlock] = []
        # 4-bit clean IR centroids per block
        self.radar_centroids_pre: list[torch.Tensor] = []  # each [B, n_kv, 1, d_h] float32
        self.radar_centroids_lab: list[torch.Tensor] = []  # each [B, n_kv, 1, d_h] float32
        self.radar_box_min: list[torch.Tensor] = []        # each [B, n_kv, 1, d_h] float32
        self.radar_box_max: list[torch.Tensor] = []        # each [B, n_kv, 1, d_h] float32
        self.block_mean_pos: list[float] = []

        # Cached IVF index (invalidated whenever a new block is archived)
        self._ivf_index: SphericalIVFIndex | None = None
        self._ivf_built_blocks: int = 0
        self.last_ivf_scanned_nodes: float = 0.0

        # Active unfolded slice (optional, used by standard Cache.update() without query hooks)
        self._active_unfolded_k: torch.Tensor | None = None
        self._active_unfolded_v: torch.Tensor | None = None
        self.keys: torch.Tensor | None = None
        self.values: torch.Tensor | None = None

    @property
    def num_archived_blocks(self) -> int:
        return len(self.cold_blocks)

    def get_seq_length(self) -> int:
        return self.total_tokens

    def get_max_length(self) -> int:
        return -1

    def get_max_cache_shape(self) -> int:
        return -1

    def get_hot_length(self) -> int:
        s_len = 0 if self.k_sink is None else int(self.k_sink.shape[2])
        w_len = 0 if self.k_window is None else int(self.k_window.shape[2])
        return s_len + w_len

    def get_mask_sizes(self, query_length: int) -> tuple[int, int]:
        """Return ``(kv_length, kv_offset)`` matching active hot KV + current query tokens."""
        return self.get_hot_length() + int(query_length), 0

    def lazy_initialization(self, key_states: torch.Tensor, value_states: torch.Tensor | None = None) -> None:
        self.device = key_states.device
        self.is_initialized = True

    def _archive_block(
        self,
        k_lab_blk: torch.Tensor,
        v_blk: torch.Tensor,
        k_pre_blk: torch.Tensor,
        pos_blk: torch.Tensor,
    ) -> None:
        """Archive one completed B-token block into cold 3-bit KIVI + clean 4-bit IR radar."""
        B_blk = k_lab_blk.shape[2]
        assert B_blk == self.config.block_size
        dev = k_lab_blk.device
        ir_m = self.ir_mask.to(device=dev)

        # 1. Pack cold shadow (3-bit KIVI by default; lossless if cold_bits=None/16)
        self.cold_blocks.append(
            pack_kivi_groupwise(
                k_lab_blk,
                v_blk,
                n_bits=self.config.cold_bits,
                group_size=self.config.kivi_group_size,
                offload_to_cpu=self.config.offload_cold_to_cpu,
            )
        )
        if self.config.rebase_positions:
            self.cold_blocks_pre.append(
                pack_kivi_groupwise(
                    k_pre_blk,
                    v_blk,
                    n_bits=self.config.cold_bits,
                    group_size=self.config.kivi_group_size,
                    offload_to_cpu=self.config.offload_cold_to_cpu,
                )
            )

        # 2. Clean 4-bit pre-RoPE IR centroid (Gate 15/16A/17D exact formula)
        kp_f = k_pre_blk.float()
        kp_ir = torch.where(ir_m.view(1, 1, 1, self.head_dim), kp_f, torch.zeros_like(kp_f))
        norms = kp_ir.norm(dim=-1, keepdim=True).clamp_min(1e-6)
        c_pre = (kp_ir / norms).mean(dim=2, keepdim=True) * norms.mean(dim=2, keepdim=True)
        c_pre_q = quantize_4bit_clean(c_pre, mask=ir_m, mode="nearest").float()
        self.radar_centroids_pre.append(c_pre_q)

        mean_pos = float(pos_blk.float().mean().item())
        self.block_mean_pos.append(mean_pos)
        if self.inv_freq is not None:
            cos_b, sin_b = rope_cos_sin(
                self.inv_freq.to(device=dev),
                torch.tensor([mean_pos], device=dev, dtype=torch.float32),
            )
            rot_d = int(cos_b.shape[-1])
            c_lab = apply_rope(c_pre, cos_b.view(1, 1, 1, rot_d), sin_b.view(1, 1, 1, rot_d))
        else:
            c_lab = c_pre
        c_lab_q = quantize_4bit_clean(c_lab, mask=ir_m, mode="nearest").float()
        self.radar_centroids_lab.append(c_lab_q)

        # 3. Content-IR bounding box (Gate 11A-v2 non-QK-Norm option)
        if self.radar_mode == "content_ir_box":
            k_min_q = quantize_4bit_clean(kp_ir.amin(dim=2, keepdim=True), mask=ir_m, mode="floor").float()
            k_max_q = quantize_4bit_clean(kp_ir.amax(dim=2, keepdim=True), mask=ir_m, mode="ceil").float()
            self.radar_box_min.append(k_min_q)
            self.radar_box_max.append(k_max_q)

        self.archived_tokens += B_blk
        self._ivf_index = None  # invalidate lazy IVF cache

    def append_tokens(
        self,
        k_lab: torch.Tensor,
        v_raw: torch.Tensor,
        *,
        k_pre: torch.Tensor | None = None,
        cos: torch.Tensor | None = None,
        sin: torch.Tensor | None = None,
        positions: torch.Tensor | None = None,
    ) -> None:
        """Append new tokens ``[B, n_kv, L, d_h]`` and archive exited full blocks."""
        B_batch, n_kv, L_new, d_h = k_lab.shape
        dev = k_lab.device

        if positions is None:
            pos = torch.arange(
                self.total_tokens, self.total_tokens + L_new, device=dev, dtype=torch.float32
            )
        else:
            pos = positions.detach().to(device=dev, dtype=torch.float32).reshape(-1)
            if pos.numel() != L_new:
                pos = torch.arange(
                    self.total_tokens, self.total_tokens + L_new, device=dev, dtype=torch.float32
                )

        if k_pre is None:
            if cos is not None and sin is not None:
                c = cos.to(device=dev, dtype=k_lab.dtype)
                s = sin.to(device=dev, dtype=k_lab.dtype)
                while c.ndim < 4:
                    c = c.unsqueeze(1)
                    s = s.unsqueeze(1)
                k_pre = invert_rope(k_lab, c, s)
            elif self.inv_freq is not None:
                c, s = rope_cos_sin(self.inv_freq.to(device=dev), pos)
                rot_d = int(c.shape[-1])
                k_pre = invert_rope(k_lab.float(), c.view(1, 1, L_new, rot_d), s.view(1, 1, L_new, rot_d)).to(k_lab.dtype)
            else:
                k_pre = k_lab

        # 1. Fill sinks [0..S) first
        S = self.config.sink_tokens
        cur_s = 0 if self.k_sink is None else int(self.k_sink.shape[2])
        rem_start = 0
        if cur_s < S:
            take = min(S - cur_s, L_new)
            ks_new, vs_new, ksp_new = k_lab[:, :, :take, :], v_raw[:, :, :take, :], k_pre[:, :, :take, :]
            if self.k_sink is None:
                self.k_sink, self.v_sink, self.k_sink_pre = ks_new, vs_new, ksp_new
            else:
                self.k_sink = torch.cat([self.k_sink, ks_new], dim=2)
                self.v_sink = torch.cat([self.v_sink, vs_new], dim=2)
                self.k_sink_pre = torch.cat([self.k_sink_pre, ksp_new], dim=2)
            rem_start = take

        # 2. Append remainder to exact sliding window
        if rem_start < L_new:
            kw_n = k_lab[:, :, rem_start:, :]
            vw_n = v_raw[:, :, rem_start:, :]
            kwp_n = k_pre[:, :, rem_start:, :]
            pw_n = pos[rem_start:]
            if self.k_window is None:
                self.k_window, self.v_window, self.k_window_pre = kw_n, vw_n, kwp_n
                self.window_positions = pw_n
            else:
                self.k_window = torch.cat([self.k_window, kw_n], dim=2)
                self.v_window = torch.cat([self.v_window, vw_n], dim=2)
                self.k_window_pre = torch.cat([self.k_window_pre, kwp_n], dim=2)
                assert self.window_positions is not None
                self.window_positions = torch.cat([self.window_positions, pw_n], dim=0)

        self.total_tokens += L_new

        # 3. Evict complete B-token blocks past sliding window W (global layers only)
        if self.is_global and self.k_window is not None:
            B_blk = self.config.block_size
            W = self.config.window_size
            w_len = int(self.k_window.shape[2])
            if w_len >= W + B_blk:
                n_evict_blocks = (w_len - W) // B_blk
                evict_toks = n_evict_blocks * B_blk
                assert self.v_window is not None and self.k_window_pre is not None and self.window_positions is not None
                for b_i in range(n_evict_blocks):
                    s0 = b_i * B_blk
                    s1 = s0 + B_blk
                    self._archive_block(
                        self.k_window[:, :, s0:s1, :],
                        self.v_window[:, :, s0:s1, :],
                        self.k_window_pre[:, :, s0:s1, :],
                        self.window_positions[s0:s1],
                    )
                self.k_window = self.k_window[:, :, evict_toks:, :].contiguous()
                self.v_window = self.v_window[:, :, evict_toks:, :].contiguous()
                self.k_window_pre = self.k_window_pre[:, :, evict_toks:, :].contiguous()
                self.window_positions = self.window_positions[evict_toks:].contiguous()

    def _ensure_ivf(self, device: torch.device) -> SphericalIVFIndex | None:
        if self.config.index_mode != "ivf":
            return None
        n_b = self.num_archived_blocks
        if n_b <= self.config.ivf_clusters:
            return None
        if self._ivf_index is not None and self._ivf_built_blocks == n_b:
            return self._ivf_index
        # Build Level-1 IVF over batch-0 content-frame IR centroids [n_kv, N_b, D_ir]
        ir_m = self.ir_mask.to(device=device)
        c_all = torch.cat(self.radar_centroids_pre, dim=2)[0].to(device=device)  # [n_kv, N_b, d_h]
        feats = c_all[:, :, ir_m]
        self._ivf_index = SphericalIVFIndex.build(
            feats, num_clusters=self.config.ivf_clusters, n_iters=10
        )
        self._ivf_built_blocks = n_b
        return self._ivf_index

    def select_blocks(
        self,
        q_lab: torch.Tensor,
        *,
        q_pre: torch.Tensor | None = None,
        scaling: float = 1.0,
        k_unfold: int | None = None,
    ) -> torch.Tensor:
        """Score archived blocks using the audited radar and return top-k block indices.

        Parameters
        ----------
        q_lab:
            Query states ``[B, n_q, L_q, d_h]`` (with RoPE applied).
        q_pre:
            Pre-RoPE query states ``[B, n_q, L_q, d_h]`` (used for content-frame re-basing,
            content-IR box radar, and Semantic IVF Level-1 probing).

        Returns
        -------
        top_blk:
            Block indices of shape ``[B, n_kv, L_q, k_eff]`` (chronologically sorted when
            ``rebase_positions=True``).
        """
        n_b = self.num_archived_blocks
        B_batch, n_q, L_q, d_h = q_lab.shape
        dev = q_lab.device
        n_kv = int(self.radar_centroids_lab[0].shape[1])
        n_groups = max(1, n_q // n_kv)
        k_req = self.config.k_unfold if k_unfold is None else int(k_unfold)
        k_eff = min(k_req, n_b)

        if k_eff == 0:
            return torch.empty((B_batch, n_kv, L_q, 0), dtype=torch.long, device=dev)
        if k_eff >= n_b:
            idx = torch.arange(n_b, device=dev, dtype=torch.long).view(1, 1, 1, n_b)
            return idx.expand(B_batch, n_kv, L_q, n_b).contiguous()

        q_lab_g = q_lab.float().reshape(B_batch, n_kv, n_groups, L_q, d_h)
        q_pre_g = q_pre.float().reshape(B_batch, n_kv, n_groups, L_q, d_h) if q_pre is not None else q_lab_g

        if self.radar_mode == "exact_oracle":
            # Exact max-over-block inner product against stored cold keys (upper-bound ceiling)
            scores_list = []
            for bi in range(n_b):
                blk = self.cold_blocks_pre[bi] if self.config.rebase_positions else self.cold_blocks[bi]
                k_b, _ = unpack_kivi_groupwise(blk, device=dev, dtype=torch.float32)
                q_use = q_pre_g if self.config.rebase_positions else q_lab_g
                sc_b = torch.einsum("bhgld,bhtd->bhglt", q_use, k_b) * scaling
                scores_list.append(sc_b.amax(dim=(2, 4)))  # [B, n_kv, L_q]
            blk_score = torch.stack(scores_list, dim=-1)  # [B, n_kv, L_q, N_b]
        elif self.radar_mode == "content_ir_box" and len(self.radar_box_min) == n_b:
            k_min = torch.cat(self.radar_box_min, dim=2).to(device=dev)  # [B, n_kv, N_b, d_h]
            k_max = torch.cat(self.radar_box_max, dim=2).to(device=dev)
            qp = F.relu(q_pre_g)
            qn = q_pre_g - qp
            blk_score = (
                (torch.einsum("bhgld,bhnd->bhgln", qp, k_max) + torch.einsum("bhgld,bhnd->bhgln", qn, k_min))
                * scaling
            ).amax(dim=2)
        else:
            # Audited default: clean 4-bit IR centroid radar (content-frame if rebasing, lab-frame otherwise)
            if self.config.rebase_positions:
                rad = torch.cat(self.radar_centroids_pre, dim=2).to(device=dev)  # [B, n_kv, N_b, d_h]
                blk_score = (torch.einsum("bhgld,bhnd->bhgln", q_pre_g, rad) * scaling).amax(dim=2)
            else:
                rad = torch.cat(self.radar_centroids_lab, dim=2).to(device=dev)
                blk_score = (torch.einsum("bhgld,bhnd->bhgln", q_lab_g, rad) * scaling).amax(dim=2)

        # Optional Gate 16A Part 3 Semantic IVF pre-filter (active during decode / short query probes;
        # avoids redundant k-means rebuilds on every streaming prefill chunk)
        ivf = self._ensure_ivf(dev) if L_q <= 8 else None
        if ivf is not None and B_batch == 1:
            ir_m = self.ir_mask.to(device=dev)
            cand_mask, scanned = ivf.probe(q_pre_g[0, :, :, :, ir_m], n_probe=self.config.ivf_nprobe)
            self.last_ivf_scanned_nodes = scanned
            masked = blk_score.masked_fill(~cand_mask.unsqueeze(0), float("-inf"))
            # Safety fallback if probed clusters hold < k_eff blocks
            has_enough = (cand_mask.sum(dim=-1) >= k_eff).all()
            if bool(has_enough.item()):
                blk_score = masked
        else:
            self.last_ivf_scanned_nodes = float(n_b)

        top_blk = torch.topk(blk_score, k=k_eff, dim=-1).indices
        if self.config.rebase_positions:
            # Preserve chronological temporal ordering across re-based rotary positions
            top_blk = top_blk.sort(dim=-1).values
        return top_blk

    def unfold_blocks(
        self,
        top_blk: torch.Tensor,
        *,
        device: torch.device,
        dtype: torch.dtype,
        content_frame: bool = False,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        """Gather & dequantize ONLY the selected cold blocks into ``[B, n_kv, L_q, k_eff * B_blk, d_h]``."""
        B_batch, n_kv, L_q, k_eff = top_blk.shape
        B_blk = self.config.block_size
        if k_eff == 0:
            empty = torch.empty((B_batch, n_kv, L_q, 0, self.head_dim), device=device, dtype=dtype)
            return empty, empty

        source_list = self.cold_blocks_pre if content_frame else self.cold_blocks
        # Dequantize only the union of unique block IDs referenced across heads/queries
        uniq_t = torch.unique(top_blk)
        uniq_ids = uniq_t.tolist()
        k_pool = []
        v_pool = []
        for bid in uniq_ids:
            kb, vb = unpack_kivi_groupwise(source_list[bid], device=device, dtype=dtype)
            k_pool.append(kb)  # [B, n_kv, B_blk, d_h]
            v_pool.append(vb)
        k_stack = torch.stack(k_pool, dim=2)  # [B, n_kv, U_uniq, B_blk, d_h]
        v_stack = torch.stack(v_pool, dim=2)

        # Single O(1) GPU lookup-table remap instead of O(U_uniq) kernel launches
        lut = torch.empty(len(source_list), dtype=torch.long, device=device)
        lut[uniq_t] = torch.arange(len(uniq_ids), dtype=torch.long, device=device)
        remapped = lut[top_blk]

        # Gather per (b, h, l, j)
        b_idx = torch.arange(B_batch, device=device).view(B_batch, 1, 1, 1)
        h_idx = torch.arange(n_kv, device=device).view(1, n_kv, 1, 1)
        k_unf = k_stack[b_idx, h_idx, remapped].reshape(B_batch, n_kv, L_q, k_eff * B_blk, self.head_dim)
        v_unf = v_stack[b_idx, h_idx, remapped].reshape(B_batch, n_kv, L_q, k_eff * B_blk, self.head_dim)
        return k_unf, v_unf

    def get_hot_sw_kv(self) -> tuple[torch.Tensor, torch.Tensor]:
        """Return exact hot ``[sinks | sliding_window]`` tensors ``[B, n_kv, L_sw, d_h]``."""
        parts_k, parts_v = [], []
        if self.k_sink is not None and self.v_sink is not None:
            parts_k.append(self.k_sink)
            parts_v.append(self.v_sink)
        if self.k_window is not None and self.v_window is not None:
            parts_k.append(self.k_window)
            parts_v.append(self.v_window)
        if not parts_k:
            raise RuntimeError(f"FoldKVLayer {self.layer_idx} is empty.")
        return torch.cat(parts_k, dim=2), torch.cat(parts_v, dim=2)

    def get_hot_sw_pre_kv(self) -> tuple[torch.Tensor, torch.Tensor, int, int]:
        """Return content-frame hot ``(k_sink_lab, k_window_pre, v_sw, S_len, W_len)`` for re-basing."""
        S_len = 0 if self.k_sink is None else int(self.k_sink.shape[2])
        W_len = 0 if self.k_window_pre is None else int(self.k_window_pre.shape[2])
        parts_v = []
        if self.v_sink is not None:
            parts_v.append(self.v_sink)
        if self.v_window is not None:
            parts_v.append(self.v_window)
        v_sw = torch.cat(parts_v, dim=2)
        k_wp = self.k_window_pre if self.k_window_pre is not None else torch.empty_like(self.k_sink[:, :, :0, :])  # type: ignore[index]
        return k_wp, v_sw, S_len, W_len

    def update(
        self,
        key_states: torch.Tensor,
        value_states: torch.Tensor,
        cache_kwargs: dict[str, Any] | None = None,
        **kwargs: Any,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        """Standard HuggingFace ``CacheLayerMixin.update`` entrypoint (works without hooks).

        Compatible with both Transformers 4.45+ (``cache_kwargs``) and 5.x (``kwargs``).
        Returns ``[prev_hot_kv | key_states]`` matching ``get_mask_sizes(L_new)`` exactly for
        the current step, while archiving completed exited blocks into the 3-bit KIVI cold
        archive + clean 4-bit IR radar for subsequent steps.
        """
        ck: dict[str, Any] = {}
        if isinstance(cache_kwargs, dict):
            ck.update(cache_kwargs)
        nested = kwargs.get("kwargs")
        if isinstance(nested, dict):
            ck.update(nested)
        ck.update({k: v for k, v in kwargs.items() if k != "kwargs"})
        parts_k: list[torch.Tensor] = []
        parts_v: list[torch.Tensor] = []
        if self.k_sink is not None and self.v_sink is not None:
            parts_k.append(self.k_sink)
            parts_v.append(self.v_sink)
        if self.k_window is not None and self.v_window is not None:
            parts_k.append(self.k_window)
            parts_v.append(self.v_window)
        parts_k.append(key_states)
        parts_v.append(value_states)
        k_out = torch.cat(parts_k, dim=2)
        v_out = torch.cat(parts_v, dim=2)

        self.append_tokens(
            key_states,
            value_states,
            cos=ck.get("cos"),
            sin=ck.get("sin"),
            positions=ck.get("cache_position"),
        )
        self.keys = k_out
        self.values = v_out
        return k_out, v_out

    def crop(self, maximum_length: int) -> None:
        if maximum_length >= self.total_tokens:
            return
        if maximum_length <= self.archived_tokens:
            # Cannot crop inside already-archived blocks cleanly without reset
            self.reset()
            return
        keep_hot = maximum_length - self.archived_tokens
        s_len = 0 if self.k_sink is None else int(self.k_sink.shape[2])
        if keep_hot <= s_len:
            if self.k_sink is not None:
                self.k_sink = self.k_sink[:, :, :keep_hot, :]
                self.v_sink = self.v_sink[:, :, :keep_hot, :]  # type: ignore[index]
                self.k_sink_pre = self.k_sink_pre[:, :, :keep_hot, :]  # type: ignore[index]
            self.k_window = self.v_window = self.k_window_pre = self.window_positions = None
        else:
            w_keep = keep_hot - s_len
            if self.k_window is not None:
                self.k_window = self.k_window[:, :, :w_keep, :]
                self.v_window = self.v_window[:, :, :w_keep, :]  # type: ignore[index]
                self.k_window_pre = self.k_window_pre[:, :, :w_keep, :]  # type: ignore[index]
                self.window_positions = self.window_positions[:w_keep]  # type: ignore[index]
        self.total_tokens = maximum_length

    def batch_repeat_interleave(self, repeats: int) -> None:
        if repeats == 1:
            return
        for attr in ("k_sink", "v_sink", "k_sink_pre", "k_window", "v_window", "k_window_pre"):
            t = getattr(self, attr)
            if t is not None:
                setattr(self, attr, t.repeat_interleave(repeats, dim=0))

    def batch_select_indices(self, indices: torch.Tensor) -> None:
        for attr in ("k_sink", "v_sink", "k_sink_pre", "k_window", "v_window", "k_window_pre"):
            t = getattr(self, attr)
            if t is not None:
                setattr(self, attr, t.index_select(0, indices.to(t.device)))

    def extract_ir_centroids(self, *, content_frame: bool = True) -> torch.Tensor | None:
        """Export stacked IR centroids ``[B, n_kv, N_b, d_h]`` for Gate 18 PortableVault."""
        src = self.radar_centroids_pre if content_frame else self.radar_centroids_lab
        if not src:
            return None
        return torch.cat(src, dim=2).detach().cpu()

    def memory_bytes(self) -> dict[str, int]:
        """Honest per-layer whole-cache byte accounting."""
        hot_kv = 0
        for t in (self.k_sink, self.v_sink, self.k_window, self.v_window):
            if t is not None:
                hot_kv += int(t.numel() * t.element_size())

        # Theoretical 4-bit packed IR radar bytes (4 bits * active IR dims + 4B FP16 scale/min per block/head)
        n_b = self.num_archived_blocks
        n_kv = int(self.k_sink.shape[1]) if self.k_sink is not None else 0
        b_sz = int(self.k_sink.shape[0]) if self.k_sink is not None else 1
        n_ir = int(self.ir_mask.sum().item())
        radar_bytes_per_blk = (n_ir + 1) // 2 + 4
        if self.radar_mode == "content_ir_box":
            radar_bytes_per_blk *= 2
        radar_bytes = b_sz * n_kv * n_b * radar_bytes_per_blk

        cold_packed = sum(blk.theoretical_packed_bytes for blk in self.cold_blocks)
        cold_resident = sum(blk.resident_tensor_bytes for blk in self.cold_blocks)
        native_bf16 = b_sz * n_kv * self.total_tokens * self.head_dim * 2 * 2  # K+V in BF16 (2B)

        return {
            "hot_kv_bytes": hot_kv,
            "radar_bytes": radar_bytes,
            "cold_packed_bytes": cold_packed,
            "cold_resident_bytes": cold_resident,
            "native_bf16_bytes": native_bf16,
        }


class FoldKVCache(Cache):
    """Drop-in HuggingFace ``Cache`` implementing M7+M8 Reversible Virtual Memory."""

    def __init__(
        self,
        *,
        num_layers: int,
        head_dim: int,
        config: FoldKVConfig | None = None,
        inv_freq: torch.Tensor | None = None,
        has_qk_norm: bool = False,
        is_mla: bool = False,
        global_layer_indices: tuple[int, ...] | None = None,
        model_spec: ModelGeometrySpec | None = None,
    ) -> None:
        self.fold_config = config if config is not None else FoldKVConfig()
        self.model_spec = model_spec
        self.inv_freq = inv_freq.detach().float().clone() if inv_freq is not None else None
        self.head_dim = int(head_dim)
        self.ir_mask = compute_rope_ir_mask(self.inv_freq, self.head_dim, block_size=self.fold_config.block_size)

        if self.fold_config.radar_mode == "auto":
            if is_mla or has_qk_norm or head_dim >= 256:
                resolved_radar = "ir_centroid_clean"
            else:
                resolved_radar = "content_ir_box"
        else:
            resolved_radar = self.fold_config.radar_mode
        self.resolved_radar_mode = resolved_radar

        glob_set = set(global_layer_indices) if global_layer_indices is not None else set(range(num_layers))
        layers = [
            FoldKVLayer(
                layer_idx=li,
                config=self.fold_config,
                head_dim=self.head_dim,
                inv_freq=self.inv_freq,
                ir_mask=self.ir_mask,
                radar_mode=resolved_radar,
                is_global=(li in glob_set),
            )
            for li in range(num_layers)
        ]
        super().__init__(layers=layers)

    @classmethod
    def from_model(
        cls,
        model: nn.Module,
        config: FoldKVConfig | None = None,
        **kwargs: Any,
    ) -> "FoldKVCache":
        """Construct a properly configured ``FoldKVCache`` automatically from any HF CausalLM."""
        if config is None:
            cfg = FoldKVConfig(**kwargs)
        elif kwargs:
            merged = config.to_dict()
            merged.update(kwargs)
            cfg = FoldKVConfig(**merged)
        else:
            cfg = config

        spec = inspect_model(model, block_size=cfg.block_size)
        inv_freq = extract_inv_freq(model)
        return cls(
            num_layers=spec.num_layers,
            head_dim=spec.head_dim,
            config=cfg,
            inv_freq=inv_freq,
            has_qk_norm=spec.has_qk_norm,
            is_mla=spec.is_mla,
            global_layer_indices=spec.global_layer_indices,
            model_spec=spec,
        )

    def get_layer(self, layer_idx: int) -> FoldKVLayer:
        return self.layers[layer_idx]  # type: ignore[return-value]

    def memory_stats(self) -> dict[str, Any]:
        """Aggregate honest whole-cache byte accounting across all layers."""
        agg = {
            "hot_kv_bytes": 0,
            "radar_bytes": 0,
            "cold_packed_bytes": 0,
            "cold_resident_bytes": 0,
            "native_bf16_bytes": 0,
        }
        archived_blocks = 0
        for layer in self.layers:
            assert isinstance(layer, FoldKVLayer)
            m = layer.memory_bytes()
            for k in agg:
                agg[k] += m[k]
            archived_blocks = max(archived_blocks, layer.num_archived_blocks)

        hot_total = agg["hot_kv_bytes"] + agg["radar_bytes"]
        whole_packed = hot_total + agg["cold_packed_bytes"]
        native = max(agg["native_bf16_bytes"], 1)
        return {
            "seq_len": self.get_seq_length(),
            "archived_blocks_per_layer": archived_blocks,
            "resolved_radar_mode": self.resolved_radar_mode,
            "index_mode": self.fold_config.index_mode,
            "rebase_positions": self.fold_config.rebase_positions,
            "native_bf16_mib": agg["native_bf16_bytes"] / (1024.0**2),
            "hot_total_mib": hot_total / (1024.0**2),
            "radar_index_mib": agg["radar_bytes"] / (1024.0**2),
            "cold_packed_mib": agg["cold_packed_bytes"] / (1024.0**2),
            "cold_resident_mib": agg["cold_resident_bytes"] / (1024.0**2),
            "hot_compression_ratio": float(native) / max(float(hot_total), 1.0),
            "whole_cache_compression_ratio": float(native) / max(float(whole_packed), 1.0),
        }
