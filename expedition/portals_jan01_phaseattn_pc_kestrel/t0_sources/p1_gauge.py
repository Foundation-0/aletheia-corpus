"""Co-Rotating Pre-RoPE Gauge Frame, Static W_O Preconditioning, and Packed Codec."""

from __future__ import annotations

from dataclasses import dataclass
import torch

from phase_attn.lattices import (
    LatticeSpec,
    dequantize_from_indices,
    make_randomized_hadamard,
    pack_indices,
    quantize_to_indices,
    unpack_indices,
)


def rope_unwind(
    k_post: torch.Tensor,
    inv_freq: torch.Tensor,
    positions: torch.Tensor,
    style: str = "split_half",
) -> torch.Tensor:
    """Exact inverse RoPE operator supporting both full RoPE and Partial RoPE (rotary_dim <= head_dim).

    For Partial-RoPE models such as Qwen4-35B-A3B (head_dim=256, rotary_dim=64), unwinds
    exp(-i * theta_m * t) strictly on dims [0 : rotary_dim] while preserving stationary NoPE
    dims [rotary_dim : head_dim] identically.
    """
    hd = k_post.shape[-1]
    rotary_dim = int(inv_freq.shape[0]) * 2
    if rotary_dim > hd:
        raise ValueError(f"rotary_dim ({rotary_dim}) exceeds head_dim ({hd})")
    k_rot = k_post[..., :rotary_dim]
    ang = torch.outer(positions.to(device=k_post.device, dtype=torch.float32), inv_freq.to(device=k_post.device, dtype=torch.float32))
    c = torch.cos(ang)[None, None, :, :]
    s = torch.sin(ang)[None, None, :, :]
    if style == "split_half":
        half = rotary_dim // 2
        re, im = k_rot[..., :half], k_rot[..., half:]
        rot_out = torch.cat([re * c + im * s, im * c - re * s], dim=-1)
    elif style == "interleaved":
        re, im = k_rot[..., 0::2], k_rot[..., 1::2]
        rot_out = torch.empty_like(k_rot)
        rot_out[..., 0::2] = re * c + im * s
        rot_out[..., 1::2] = im * c - re * s
    else:
        raise ValueError(f"Unknown RoPE pairing style: {style}")
    if rotary_dim == hd:
        return rot_out
    return torch.cat([rot_out, k_post[..., rotary_dim:]], dim=-1)


def rope_rewind(
    k_pre: torch.Tensor,
    inv_freq: torch.Tensor,
    positions: torch.Tensor,
    style: str = "split_half",
) -> torch.Tensor:
    """Exact forward RoPE operator supporting full and Partial RoPE (rotary_dim <= head_dim)."""
    hd = k_pre.shape[-1]
    rotary_dim = int(inv_freq.shape[0]) * 2
    if rotary_dim > hd:
        raise ValueError(f"rotary_dim ({rotary_dim}) exceeds head_dim ({hd})")
    k_rot = k_pre[..., :rotary_dim]
    ang = torch.outer(positions.to(device=k_pre.device, dtype=torch.float32), inv_freq.to(device=k_pre.device, dtype=torch.float32))
    c = torch.cos(ang)[None, None, :, :]
    s = torch.sin(ang)[None, None, :, :]
    if style == "split_half":
        half = rotary_dim // 2
        re, im = k_rot[..., :half], k_rot[..., half:]
        rot_out = torch.cat([re * c - im * s, im * c + re * s], dim=-1)
    elif style == "interleaved":
        re, im = k_rot[..., 0::2], k_rot[..., 1::2]
        rot_out = torch.empty_like(k_rot)
        rot_out[..., 0::2] = re * c - im * s
        rot_out[..., 1::2] = im * c + re * s
    else:
        raise ValueError(f"Unknown RoPE pairing style: {style}")
    if rotary_dim == hd:
        return rot_out
    return torch.cat([rot_out, k_pre[..., rotary_dim:]], dim=-1)


def extract_wo_column_norms(model) -> list[torch.Tensor]:
    """Compute exact static ||W_O^(h)[:, d]||_2 output-space sensitivity per layer (0 runtime cost).

    Natively supports both plain HuggingFace CausalLM models AND unmerged PEFT PeftModel LoRA
    adapters using the exact O(r * d) effective column-norm identity without materializing W_0 + B A.
    """
    from phase_attn.lora import effective_linear_column_norms, unwrap_backbone

    backbone = unwrap_backbone(model)
    layers = backbone.layers
    cfg = model.config
    n_q = cfg.num_attention_heads
    hd = getattr(cfg, "head_dim", cfg.hidden_size // n_q)
    norms: list[torch.Tensor] = []
    for layer in layers:
        col_norms = effective_linear_column_norms(layer.self_attn.o_proj)  # [n_q * hd]
        cn = col_norms.view(n_q, hd).mean(dim=0).clamp(min=1e-4)
        norms.append(cn)
    return norms


@dataclass
class PackedKeyBlock:
    packed: torch.Tensor    # [B, n_kv, T, packed_bytes] uint8
    rms: torch.Tensor       # [B, n_kv, T, 1] float16
    positions: torch.Tensor # [T] int32
    n_blocks: int

    def nbytes(self) -> int:
        return int(self.packed.numel() * self.packed.element_size() + self.rms.numel() * self.rms.element_size())


@dataclass
class PackedValueBlock:
    packed: torch.Tensor  # [B, n_kv, T, packed_bytes] uint8
    rms: torch.Tensor     # [B, n_kv, T, 1] float16
    n_blocks: int

    def nbytes(self) -> int:
        return int(self.packed.numel() * self.packed.element_size() + self.rms.numel() * self.rms.element_size())


@dataclass
class LayerGaugeFrame:
    mu_k: torch.Tensor   # [B, n_kv, 1, hd] float16
    w_k: torch.Tensor    # [B, n_kv, 1, hd] float16 (water-filling weight sigma_k^-0.25)
    mu_v: torch.Tensor   # [B, n_kv, 1, hd] float16

    def nbytes(self) -> int:
        return int(
            self.mu_k.numel() * self.mu_k.element_size()
            + self.w_k.numel() * self.w_k.element_size()
            + self.mu_v.numel() * self.mu_v.element_size()
        )


def fit_layer_gauge(
    k_post: torch.Tensor,
    v_body: torch.Tensor,
    inv_freq: torch.Tensor,
    positions: torch.Tensor,
    rope_style: str = "split_half",
    waterfill_alpha: float = 0.25,
) -> LayerGaugeFrame:
    """Fit the stationary Co-Rotating Pre-RoPE Gauge carrier & modulation scales on non-sink prefill tokens."""
    k_pre = rope_unwind(k_post.float(), inv_freq, positions, style=rope_style)
    mu_k = k_pre.mean(dim=2, keepdim=True)
    dk = k_pre - mu_k
    sig_k = dk.pow(2).mean(dim=2, keepdim=True).sqrt().clamp(min=1e-4)
    w_k = sig_k.pow(-waterfill_alpha)
    mu_v = v_body.float().mean(dim=2, keepdim=True)
    return LayerGaugeFrame(mu_k=mu_k.to(torch.float16), w_k=w_k.to(torch.float16), mu_v=mu_v.to(torch.float16))


def pack_key_tokens(
    k_post: torch.Tensor,
    positions: torch.Tensor,
    gauge: LayerGaugeFrame,
    inv_freq: torch.Tensor,
    spec: LatticeSpec,
    rope_style: str = "split_half",
) -> PackedKeyBlock:
    hd = k_post.shape[-1]
    rh = make_randomized_hadamard(hd).to(device=k_post.device, dtype=torch.float32)
    k_pre = rope_unwind(k_post.float(), inv_freq, positions, style=rope_style)
    dk_w = (k_pre - gauge.mu_k.float()) * gauge.w_k.float()
    dk_h = dk_w @ rh
    idx, rms = quantize_to_indices(dk_h, spec)
    packed = pack_indices(idx, spec.bits_per_block)
    return PackedKeyBlock(
        packed=packed,
        rms=rms,
        positions=positions.to(device=k_post.device, dtype=torch.int32),
        n_blocks=hd // spec.block_dim,
    )


def unpack_key_tokens(
    block: PackedKeyBlock,
    gauge: LayerGaugeFrame,
    inv_freq: torch.Tensor,
    spec: LatticeSpec,
    rope_style: str = "split_half",
    out_dtype: torch.dtype = torch.bfloat16,
) -> torch.Tensor:
    hd = block.n_blocks * spec.block_dim
    rh = make_randomized_hadamard(hd).to(device=block.packed.device, dtype=torch.float32)
    idx = unpack_indices(block.packed, block.n_blocks, spec.bits_per_block)
    dk_h = dequantize_from_indices(idx, block.rms, spec)
    dk = (dk_h @ rh.T) / gauge.w_k.float().clamp(min=1e-4)
    k_pre = gauge.mu_k.float() + dk
    k_post = rope_rewind(k_pre, inv_freq, block.positions, style=rope_style)
    return k_post.to(out_dtype)


def pack_value_tokens(
    v_tokens: torch.Tensor,
    gauge: LayerGaugeFrame,
    wo_w: torch.Tensor,
    spec: LatticeSpec,
) -> PackedValueBlock:
    hd = v_tokens.shape[-1]
    rh = make_randomized_hadamard(hd).to(device=v_tokens.device, dtype=torch.float32)
    w = wo_w.to(device=v_tokens.device, dtype=torch.float32).view(1, 1, 1, -1).clamp(min=1e-4)
    vw = ((v_tokens.float() - gauge.mu_v.float()) * w) @ rh
    idx, rms = quantize_to_indices(vw, spec)
    packed = pack_indices(idx, spec.bits_per_block)
    return PackedValueBlock(packed=packed, rms=rms, n_blocks=hd // spec.block_dim)


def unpack_value_tokens(
    block: PackedValueBlock,
    gauge: LayerGaugeFrame,
    wo_w: torch.Tensor,
    spec: LatticeSpec,
    out_dtype: torch.dtype = torch.bfloat16,
) -> torch.Tensor:
    hd = block.n_blocks * spec.block_dim
    rh = make_randomized_hadamard(hd).to(device=block.packed.device, dtype=torch.float32)
    w = wo_w.to(device=block.packed.device, dtype=torch.float32).view(1, 1, 1, -1).clamp(min=1e-4)
    idx = unpack_indices(block.packed, block.n_blocks, spec.bits_per_block)
    vw = dequantize_from_indices(idx, block.rms, spec)
    vc = (vw @ rh.T) / w
    return (gauge.mu_v.float() + vc).to(out_dtype)
