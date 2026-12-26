"""Exact U(1)^{d_h/2} Rotary Position Embedding (RoPE) transport utilities.

Implements forward RoPE ``R(pos)``, exact inverse content-frame transport ``R(-pos)``,
and analytical UV/IR frequency splitting (Gates 11A-v2, 15, 16A, 17D; Lean Module 20 & 22).
"""

from __future__ import annotations

import torch


def rotate_half(x: torch.Tensor) -> torch.Tensor:
    """Standard HuggingFace half-split RoPE 90-degree rotation."""
    half = x.shape[-1] // 2
    return torch.cat((-x[..., half:], x[..., :half]), dim=-1)


def apply_rope(x: torch.Tensor, cos: torch.Tensor, sin: torch.Tensor) -> torch.Tensor:
    """Apply RoPE rotation ``R(pos) x`` (supports full or partial rotary dim)."""
    rot_dim = cos.shape[-1]
    if rot_dim == x.shape[-1]:
        return (x * cos) + (rotate_half(x) * sin)
    x_rot, x_pass = x[..., :rot_dim], x[..., rot_dim:]
    y_rot = (x_rot * cos) + (rotate_half(x_rot) * sin)
    return torch.cat((y_rot, x_pass), dim=-1)


def invert_rope(x: torch.Tensor, cos: torch.Tensor, sin: torch.Tensor) -> torch.Tensor:
    """Exact inverse RoPE ``R(-pos) x`` recovering content-frame keys without hooks."""
    return apply_rope(x, cos, -sin)


def rope_cos_sin(
    inv_freq: torch.Tensor,
    positions: torch.Tensor,
    *,
    head_dim: int | None = None,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Compute ``(cos, sin)`` tables for arbitrary (possibly fractional) positions.

    Always returns tables of last dimension ``rotary_dim = 2 * inv_freq.numel()`` so
    that ``apply_rope`` / ``invert_rope`` rotate only the rotary coordinates and leave
    any trailing NoPE dimensions untouched on partial-RoPE models (e.g., Gemma 4, Phi, MLA).
    """
    _ = head_dim  # retained for signature compatibility; apply_rope handles partial rotary dims
    pos = positions.to(device=inv_freq.device, dtype=torch.float32)
    freqs = pos.unsqueeze(-1) * inv_freq.float()
    emb = torch.cat((freqs, freqs), dim=-1)
    return emb.cos(), emb.sin()
