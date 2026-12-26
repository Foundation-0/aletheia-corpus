"""Audited cold-shadow KIVI quantization and clean post-quantization IR radar packing.

Implements:
  * Group-wise KIVI (per-channel keys across ``group_size`` tokens, per-token values
    across head dims) with real uint8 storage (Gate 11A-v2 / Gate 15 / Gate 16A).
  * Clean 4-bit masked radar quantization (Gate 15 / Gate 16A): min/max computed
    strictly over active IR dims and UV dims hard-zeroed AFTER dequantization so
    ``max|UV_after_quant| == 0.0`` always holds.
"""

from __future__ import annotations

from dataclasses import dataclass
import math

import torch


@dataclass
class PackedKIVIBlock:
    """Compressed cold-shadow block stored in compact uint8 + float16 scales (or exact fallback)."""

    n_bits: int | None
    group_size: int
    n_tokens: int
    # Exact lossless path (when n_bits is None or >= 16)
    k_exact: torch.Tensor | None = None
    v_exact: torch.Tensor | None = None
    # Quantized path (uint8 codes + float16 min/scale)
    k_codes: torch.Tensor | None = None   # [B_batch, n_kv, n_g, g_eff, d_h] uint8
    k_min: torch.Tensor | None = None     # [B_batch, n_kv, n_g, 1, d_h] float16
    k_scale: torch.Tensor | None = None   # [B_batch, n_kv, n_g, 1, d_h] float16
    v_codes: torch.Tensor | None = None   # [B_batch, n_kv, n_tok, d_h] uint8
    v_min: torch.Tensor | None = None     # [B_batch, n_kv, n_tok, 1] float16
    v_scale: torch.Tensor | None = None   # [B_batch, n_kv, n_tok, 1] float16
    k_pad: int = 0

    @property
    def theoretical_packed_bytes(self) -> int:
        """Exact bit-packed cold archive size (n_bits payload + FP16 scale/min metadata)."""
        if self.n_bits is None or self.n_bits >= 16:
            assert self.k_exact is not None and self.v_exact is not None
            return int(
                self.k_exact.numel() * self.k_exact.element_size()
                + self.v_exact.numel() * self.v_exact.element_size()
            )
        assert self.k_codes is not None and self.v_codes is not None
        assert self.k_min is not None and self.k_scale is not None
        assert self.v_min is not None and self.v_scale is not None
        # Real non-padded elements
        b, n_kv, _, d_h = self.v_codes.shape
        n_elems = b * n_kv * self.n_tokens * d_h * 2
        payload = math.ceil(n_elems * self.n_bits / 8.0)
        meta = (
            self.k_min.numel() * self.k_min.element_size()
            + self.k_scale.numel() * self.k_scale.element_size()
            + self.v_min.numel() * self.v_min.element_size()
            + self.v_scale.numel() * self.v_scale.element_size()
        )
        return int(payload + meta)

    @property
    def resident_tensor_bytes(self) -> int:
        """Actual PyTorch tensor memory currently allocated in RAM/VRAM (uint8 codes)."""
        total = 0
        for t in (
            self.k_exact,
            self.v_exact,
            self.k_codes,
            self.k_min,
            self.k_scale,
            self.v_codes,
            self.v_min,
            self.v_scale,
        ):
            if t is not None:
                total += int(t.numel() * t.element_size())
        return total


def pack_kivi_groupwise(
    k: torch.Tensor,
    v: torch.Tensor,
    *,
    n_bits: int | None = 3,
    group_size: int = 64,
    offload_to_cpu: bool = True,
) -> PackedKIVIBlock:
    """Pack a cold KV chunk ``[B, n_kv, T, d_h]`` using group-wise KIVI quantization.

    Keys are quantized per-channel along token groups of size ``min(group_size, T)``;
    values are quantized per-token along ``d_h``. Matches Gate 15/16A/17D exactly.
    """
    if k.ndim != 4 or v.ndim != 4:
        raise ValueError(f"Expected 4D [B, n_kv, T, d_h] tensors, got {k.shape} and {v.shape}")
    B_batch, n_kv, T_len, d_h = k.shape
    target_dev = torch.device("cpu") if offload_to_cpu else k.device

    if n_bits is None or n_bits >= 16:
        return PackedKIVIBlock(
            n_bits=n_bits,
            group_size=group_size,
            n_tokens=T_len,
            k_exact=k.detach().to(device=target_dev),
            v_exact=v.detach().to(device=target_dev),
        )

    if not (1 <= n_bits <= 8):
        raise ValueError(f"n_bits must be in [1, 8] or None/16, got {n_bits}")

    qlevels = float((1 << n_bits) - 1)
    g_eff = min(group_size, T_len)
    pad = (g_eff - (T_len % g_eff)) % g_eff
    kf = k.detach().float()
    if pad > 0:
        kf = torch.cat([kf, kf[:, :, -1:, :].expand(B_batch, n_kv, pad, d_h)], dim=2)
    n_g = (T_len + pad) // g_eff
    kf_g = kf.reshape(B_batch, n_kv, n_g, g_eff, d_h)
    kmin = kf_g.amin(dim=3, keepdim=True)
    kmax = kf_g.amax(dim=3, keepdim=True)
    ksc = (kmax - kmin).clamp_min(1e-8) / qlevels
    k_codes = torch.round((kf_g - kmin) / ksc).clamp(0.0, qlevels).to(torch.uint8)

    vf = v.detach().float()
    vmin = vf.amin(dim=-1, keepdim=True)
    vmax = vf.amax(dim=-1, keepdim=True)
    vsc = (vmax - vmin).clamp_min(1e-8) / qlevels
    v_codes = torch.round((vf - vmin) / vsc).clamp(0.0, qlevels).to(torch.uint8)

    return PackedKIVIBlock(
        n_bits=n_bits,
        group_size=g_eff,
        n_tokens=T_len,
        k_codes=k_codes.to(device=target_dev),
        k_min=kmin.to(device=target_dev, dtype=torch.float16),
        k_scale=ksc.to(device=target_dev, dtype=torch.float16),
        v_codes=v_codes.to(device=target_dev),
        v_min=vmin.to(device=target_dev, dtype=torch.float16),
        v_scale=vsc.to(device=target_dev, dtype=torch.float16),
        k_pad=pad,
    )


def unpack_kivi_groupwise(
    packed: PackedKIVIBlock,
    *,
    device: torch.device | str | None = None,
    dtype: torch.dtype = torch.float32,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Dequantize a ``PackedKIVIBlock`` back to ``[B, n_kv, T, d_h]`` on target device/dtype."""
    if packed.n_bits is None or packed.n_bits >= 16:
        assert packed.k_exact is not None and packed.v_exact is not None
        dev = torch.device(device) if device is not None else packed.k_exact.device
        return packed.k_exact.to(device=dev, dtype=dtype), packed.v_exact.to(device=dev, dtype=dtype)

    assert packed.k_codes is not None and packed.v_codes is not None
    assert packed.k_min is not None and packed.k_scale is not None
    assert packed.v_min is not None and packed.v_scale is not None
    dev = torch.device(device) if device is not None else packed.k_codes.device

    kc = packed.k_codes.to(device=dev, dtype=torch.float32)
    kmin = packed.k_min.to(device=dev, dtype=torch.float32)
    ksc = packed.k_scale.to(device=dev, dtype=torch.float32)
    k_rec = (kc * ksc + kmin).reshape(kc.shape[0], kc.shape[1], -1, kc.shape[-1])
    if packed.k_pad > 0:
        k_rec = k_rec[:, :, : packed.n_tokens, :]

    vc = packed.v_codes.to(device=dev, dtype=torch.float32)
    vmin = packed.v_min.to(device=dev, dtype=torch.float32)
    vsc = packed.v_scale.to(device=dev, dtype=torch.float32)
    v_rec = vc * vsc + vmin
    return k_rec.to(dtype=dtype), v_rec.to(dtype=dtype)


def quantize_4bit_clean(
    x: torch.Tensor,
    mask: torch.Tensor | None = None,
    *,
    mode: str = "nearest",
) -> torch.Tensor:
    """Gate 15/16A clean post-quantization masked 4-bit radar quantization.

    Computes min/max strictly over active ``mask`` dimensions and hard-zeros
    inactive (UV) dimensions AFTER dequantization so ``max|UV_after_quant| == 0.0``.
    """
    xf = x.float()
    if mask is not None:
        m = mask.to(device=xf.device, dtype=torch.bool).view(*([1] * (xf.ndim - 1)), -1).expand_as(xf)
        xmin = xf.masked_fill(~m, float("inf")).amin(dim=-1, keepdim=True)
        xmax = xf.masked_fill(~m, float("-inf")).amax(dim=-1, keepdim=True)
    else:
        m = None
        xmin = xf.amin(dim=-1, keepdim=True)
        xmax = xf.amax(dim=-1, keepdim=True)

    sc = (xmax - xmin).clamp_min(1e-8) / 15.0
    q = (xf - xmin) / sc
    if mode == "floor":
        q = torch.floor(q)
    elif mode == "ceil":
        q = torch.ceil(q)
    elif mode == "nearest":
        q = torch.round(q)
    else:
        raise ValueError(f"Unknown rounding mode {mode!r}; expected 'nearest', 'floor', or 'ceil'.")

    out = q.clamp(0.0, 15.0) * sc + xmin
    if m is not None:
        out = torch.where(m, out, torch.zeros_like(out))
    return out.to(dtype=x.dtype)
