"""Drop-in HuggingFace transformers Cache implementing PhaseAttn physical bit-packed KV compression.

Usage (3 lines, zero retraining, zero extra model weights):
    from phase_attn import PhaseAttnCache
    cache = PhaseAttnCache.from_model(model, preset="phase-2bit")
    out = model.generate(**inputs, past_key_values=cache)
    print(cache.memory_report())
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import torch

from phase_attn.gauge import (
    LayerGaugeFrame,
    PackedKeyBlock,
    PackedValueBlock,
    extract_wo_column_norms,
    fit_layer_gauge,
    pack_key_tokens,
    pack_value_tokens,
    unpack_key_tokens,
    unpack_value_tokens,
)
from phase_attn.lattices import LatticeSpec, get_codebook

try:
    from transformers.cache_utils import Cache as _HFCacheBase
except Exception:  # pragma: no cover - allows standalone PyTorch use without transformers installed
    class _HFCacheBase:  # type: ignore[no-redef]
        pass


@dataclass(frozen=True)
class PhaseAttnConfig:
    preset: str = "phase-2bit"
    key_codebook: str = "vq4d_256"
    value_codebook: str = "vq4d_256"
    sink_tokens: int = 4
    recent_window: int = 16
    rope_style: str = "split_half"
    waterfill_alpha: float = 0.25


PRESETS: dict[str, PhaseAttnConfig] = {
    "phase-2bit": PhaseAttnConfig(
        preset="phase-2bit",
        key_codebook="vq4d_256",
        value_codebook="vq4d_256",
    ),
    "phase-2bit-polar": PhaseAttnConfig(
        preset="phase-2bit-polar",
        key_codebook="polar2d_16",
        value_codebook="polar2d_16",
    ),
    "phase-1.5bit-asym": PhaseAttnConfig(
        preset="phase-1.5bit-asym",
        key_codebook="vq4d_256",
        value_codebook="e8_256",
    ),
    "phase-1.5bit": PhaseAttnConfig(
        preset="phase-1.5bit",
        key_codebook="vq4d_64",
        value_codebook="vq4d_64",
    ),
    "phase-1.25bit-asym": PhaseAttnConfig(
        preset="phase-1.25bit-asym",
        key_codebook="vq4d_64",
        value_codebook="e8_256",
    ),
    "phase-1bit-e8": PhaseAttnConfig(
        preset="phase-1bit-e8",
        key_codebook="e8_256",
        value_codebook="e8_256",
    ),
}


class _PhaseAttnLayerState:
    """Stores physically bit-packed compressed KV blocks + compact BF16 sink/recent ring."""

    is_sliding: bool = False
    is_linear: bool = False
    is_dummy: bool = False
    is_compileable: bool = False

    def __init__(
        self,
        inv_freq: torch.Tensor,
        wo_norm: torch.Tensor,
        cfg: PhaseAttnConfig,
        k_spec: LatticeSpec,
        v_spec: LatticeSpec,
    ) -> None:
        self.inv_freq = inv_freq.detach().float()
        self.wo_norm = wo_norm.detach().float()
        self.cfg = cfg
        self.k_spec = k_spec
        self.v_spec = v_spec

        self.seq_len: int = 0
        self.dtype: torch.dtype = torch.bfloat16
        self.sink_k: torch.Tensor | None = None
        self.sink_v: torch.Tensor | None = None
        self.recent_k: torch.Tensor | None = None
        self.recent_v: torch.Tensor | None = None
        self.gauge: LayerGaugeFrame | None = None
        self.packed_k: list[PackedKeyBlock] = []
        self.packed_v: list[PackedValueBlock] = []

    def get_seq_length(self) -> int:
        return self.seq_len

    def get_max_cache_shape(self) -> int | None:
        return None

    def get_mask_sizes(self, cache_position: torch.Tensor | int) -> tuple[int, int]:
        q_len = int(cache_position) if isinstance(cache_position, int) else int(cache_position.shape[0])
        kv_offset = 0
        kv_length = self.seq_len + q_len
        return kv_length, kv_offset

    @property
    def is_initialized(self) -> bool:
        return self.seq_len > 0

    def update(
        self,
        key_states: torch.Tensor,
        value_states: torch.Tensor,
        cache_kwargs: dict[str, Any] | None = None,
        **_extra: Any,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        """Update layer cache with new tokens, physically bit-packing interior tokens causally."""
        self.dtype = key_states.dtype
        new_t = key_states.shape[2]
        start_pos = self.seq_len
        self.seq_len += new_t

        # 1. Fill initial BOS sink tokens first (kept exact BF16).
        if self.sink_k is None:
            k_cur, v_cur = key_states, value_states
        else:
            k_cur, v_cur = key_states, value_states

        if self.sink_k is None or self.sink_k.shape[2] < self.cfg.sink_tokens:
            have = 0 if self.sink_k is None else self.sink_k.shape[2]
            need = min(self.cfg.sink_tokens - have, k_cur.shape[2])
            take_k, take_v = k_cur[:, :, :need, :], v_cur[:, :, :need, :]
            self.sink_k = take_k if self.sink_k is None else torch.cat([self.sink_k, take_k], dim=2)
            self.sink_v = take_v if self.sink_v is None else torch.cat([self.sink_v, take_v], dim=2)
            k_cur = k_cur[:, :, need:, :]
            v_cur = v_cur[:, :, need:, :]

        # 2. Append remaining tokens to the exact recent sliding buffer.
        if k_cur.shape[2] > 0:
            self.recent_k = k_cur if self.recent_k is None else torch.cat([self.recent_k, k_cur], dim=2)
            self.recent_v = v_cur if self.recent_v is None else torch.cat([self.recent_v, v_cur], dim=2)

        # 3. Flush excess tokens beyond recent_window into physically packed spherical-lattice blocks!
        if self.recent_k is not None and self.recent_k.shape[2] > self.cfg.recent_window:
            flush_n = self.recent_k.shape[2] - self.cfg.recent_window
            fk = self.recent_k[:, :, :flush_n, :]
            fv = self.recent_v[:, :, :flush_n, :]
            self.recent_k = self.recent_k[:, :, flush_n:, :].contiguous()
            self.recent_v = self.recent_v[:, :, flush_n:, :].contiguous()

            # Compute exact absolute token positions of flushed tokens!
            packed_so_far = sum(int(b.positions.numel()) for b in self.packed_k)
            sink_n = 0 if self.sink_k is None else int(self.sink_k.shape[2])
            flush_pos = torch.arange(sink_n + packed_so_far, sink_n + packed_so_far + flush_n, device=fk.device)

            # Fit and freeze the Co-Rotating Pre-RoPE Gauge Frame on the first prefill flush (100% causal!).
            if self.gauge is None:
                self.gauge = fit_layer_gauge(
                    fk,
                    fv,
                    self.inv_freq,
                    flush_pos,
                    rope_style=self.cfg.rope_style,
                    waterfill_alpha=self.cfg.waterfill_alpha,
                )

            pk = pack_key_tokens(fk, flush_pos, self.gauge, self.inv_freq, self.k_spec, self.cfg.rope_style)
            pv = pack_value_tokens(fv, self.gauge, self.wo_norm, self.v_spec)
            self.packed_k.append(pk)
            self.packed_v.append(pv)

        # Standard KV-cache prefill protocol (matches HF QuantizedCache & KIVI):
        # On fresh prefill (start_pos == 0), return the already-resident layer tensors for this layer's
        # prefill SDPA (avoiding 28-layer compounding prefill noise and redundant unpack), while ONLY
        # the compact uint8 packed blocks + anchors persist in cache memory for all future steps!
        if start_pos == 0:
            return key_states, value_states
        return self.materialize()

    def materialize(self) -> tuple[torch.Tensor, torch.Tensor]:
        """Reconstruct attention-ready K, V tensors on demand from physically packed uint8 blocks."""
        ks: list[torch.Tensor] = []
        vs: list[torch.Tensor] = []
        if self.sink_k is not None:
            ks.append(self.sink_k)
            vs.append(self.sink_v)
        if self.gauge is not None and self.packed_k:
            for pk, pv in zip(self.packed_k, self.packed_v):
                ks.append(unpack_key_tokens(pk, self.gauge, self.inv_freq, self.k_spec, self.cfg.rope_style, self.dtype))
                vs.append(unpack_value_tokens(pv, self.gauge, self.wo_norm, self.v_spec, self.dtype))
        if self.recent_k is not None:
            ks.append(self.recent_k)
            vs.append(self.recent_v)
        if not ks:
            raise RuntimeError("PhaseAttnLayerState is empty.")
        return torch.cat(ks, dim=2), torch.cat(vs, dim=2)

    def nbytes(self) -> int:
        total = 0
        for t in (self.sink_k, self.sink_v, self.recent_k, self.recent_v):
            if t is not None:
                total += int(t.numel() * t.element_size())
        if self.gauge is not None:
            total += self.gauge.nbytes()
        for pk, pv in zip(self.packed_k, self.packed_v):
            total += pk.nbytes() + pv.nbytes()
        return total

    def bf16_equivalent_nbytes(self) -> int:
        ref = self.sink_k if self.sink_k is not None else self.recent_k
        if ref is None:
            return 0
        b, n_kv, _, hd = ref.shape
        return int(2 * b * n_kv * self.seq_len * hd * 2)  # K + V, 2 bytes per BF16 element


class PhaseAttnCache(_HFCacheBase):
    """Drop-in HuggingFace transformers Cache backed by real packed PhaseAttn bit-buffers."""

    is_compileable = False

    def __init__(
        self,
        num_layers: int,
        inv_freq: torch.Tensor,
        wo_norms: list[torch.Tensor],
        config: PhaseAttnConfig | None = None,
    ) -> None:
        self.config = config or PRESETS["phase-2bit"]
        self.k_spec = get_codebook(self.config.key_codebook)
        self.v_spec = get_codebook(self.config.value_codebook)
        self.layers = [
            _PhaseAttnLayerState(inv_freq, wo_norms[li], self.config, self.k_spec, self.v_spec)
            for li in range(num_layers)
        ]
        self._layers = self.layers

    @classmethod
    def from_model(
        cls,
        model: Any,
        preset: str = "phase-2bit",
        sink_tokens: int = 4,
        recent_window: int = 16,
        rope_style: str = "split_half",
    ) -> "PhaseAttnCache":
        if preset not in PRESETS:
            raise ValueError(f"Unknown preset '{preset}'. Available: {sorted(PRESETS)}")
        base = PRESETS[preset]
        cfg = PhaseAttnConfig(
            preset=base.preset,
            key_codebook=base.key_codebook,
            value_codebook=base.value_codebook,
            sink_tokens=sink_tokens,
            recent_window=recent_window,
            rope_style=rope_style,
            waterfill_alpha=base.waterfill_alpha,
        )
        from phase_attn.lora import unwrap_backbone

        backbone = unwrap_backbone(model)
        inv_freq = backbone.rotary_emb.inv_freq.detach().float()
        wo_norms = extract_wo_column_norms(model)
        return cls(len(backbone.layers), inv_freq, wo_norms, cfg)

    def save_packet(self, path: str | Any, metadata: dict[str, Any] | None = None) -> dict[str, Any]:
        """Serialize this compressed KV cache into a SHA-256-verified `.phasepkt` file."""
        from phase_attn.packet import save_phase_packet

        return save_phase_packet(self, path, metadata=metadata)

    @classmethod
    def from_packet(
        cls,
        path: str | Any,
        device: str | torch.device = "cpu",
        verify_sha256: bool = True,
    ) -> tuple["PhaseAttnCache", dict[str, Any]]:
        """Load and verify a `.phasepkt` compressed KV cache onto target device."""
        from phase_attn.packet import load_phase_packet

        return load_phase_packet(path, device=device, verify_sha256=verify_sha256)

    def update(
        self,
        key_states: torch.Tensor,
        value_states: torch.Tensor,
        layer_idx: int,
        cache_kwargs: dict[str, Any] | None = None,
        **extra: Any,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        return self.layers[layer_idx].update(key_states, value_states, cache_kwargs=cache_kwargs, **extra)

    def get_seq_length(self, layer_idx: int = 0) -> int:
        if not self._layers or layer_idx >= len(self._layers):
            return 0
        return self._layers[layer_idx].seq_len

    def get_max_cache_shape(self) -> int | None:
        return None

    def get_mask_sizes(self, cache_position: torch.Tensor | int, layer_idx: int) -> tuple[int, int]:
        q_len = int(cache_position) if isinstance(cache_position, int) else int(cache_position.shape[0])
        kv_offset = 0
        kv_length = self.get_seq_length(layer_idx) + q_len
        return kv_length, kv_offset

    @property
    def is_initialized(self) -> bool:
        return bool(self._layers and self._layers[0].seq_len > 0)

    def __len__(self) -> int:
        return len(self._layers)

    def __getitem__(self, layer_idx: int) -> tuple[torch.Tensor, torch.Tensor]:
        return self._layers[layer_idx].materialize()

    def nbytes(self) -> int:
        return sum(layer.nbytes() for layer in self._layers)

    def bf16_equivalent_nbytes(self) -> int:
        return sum(layer.bf16_equivalent_nbytes() for layer in self._layers)

    def memory_report(self) -> dict[str, Any]:
        actual = self.nbytes()
        bf16 = self.bf16_equivalent_nbytes()
        ratio = (bf16 / actual) if actual > 0 else 1.0
        eff_bpe = (16.0 / ratio) if ratio > 0 else 16.0
        return {
            "preset": self.config.preset,
            "key_codebook": self.config.key_codebook,
            "value_codebook": self.config.value_codebook,
            "seq_len": self.get_seq_length(0),
            "num_layers": len(self._layers),
            "physical_bytes": actual,
            "bf16_bytes": bf16,
            "compression_ratio": round(ratio, 3),
            "effective_physical_bpe": round(eff_bpe, 4),
            "nominal_payload_bpe": round(0.5 * (self.k_spec.bits_per_elem + self.v_spec.bits_per_elem), 4),
        }
