"""Universal zero-data-leakage Spherical Lattice & Complex Polar-Ring VQ codebooks + exact bit-packing.

Every codebook is derived purely from standard isotropic Gaussian N(0, I_d) geometry or exact
root-lattice symmetries (E8 Gosset lattice in R^8, D4 24-cell in R^4, concentric polar rings in C).
Zero model calibration data is used.
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass
from functools import lru_cache

import torch


@dataclass(frozen=True)
class LatticeSpec:
    name: str
    block_dim: int
    bits_per_block: int
    num_centroids: int
    bits_per_elem: float
    codebook: torch.Tensor  # [num_centroids, block_dim], float32
    norm2: torch.Tensor     # [num_centroids], float32


@lru_cache(maxsize=8)
def make_randomized_hadamard(dim: int, seed: int = 20260401) -> torch.Tensor:
    """Exact orthogonal Randomized Sylvester Hadamard matrix RH_dim (RH^T @ RH = I).

    Works for any power-of-two head dimension (64, 128, 256).
    """
    if dim <= 0 or (dim & (dim - 1)) != 0:
        raise ValueError(f"Head dimension must be a power of 2, got {dim}")
    H = torch.tensor([[1.0]], dtype=torch.float32)
    while H.shape[0] < dim:
        H = torch.cat([torch.cat([H, H], dim=1), torch.cat([H, -H], dim=1)], dim=0)
    H = H / math.sqrt(float(dim))
    gen = torch.Generator().manual_seed(seed)
    signs = torch.where(torch.rand(dim, generator=gen) > 0.5, 1.0, -1.0)
    return signs[:, None] * H


def _fit_gaussian_vq(dim: int, num_centroids: int, seed: int, iters: int = 25) -> torch.Tensor:
    gen = torch.Generator().manual_seed(seed)
    X = torch.randn(65536, dim, generator=gen)
    cb = X[:num_centroids].clone()
    ones = torch.ones(X.shape[0], 1, dtype=torch.float32)
    for _ in range(iters):
        cn2 = cb.pow(2).sum(dim=-1)
        idx = (2.0 * (X @ cb.T) - cn2[None, :]).argmax(dim=-1)
        sums = torch.zeros_like(cb)
        cnts = torch.zeros(num_centroids, 1, dtype=torch.float32)
        sums.index_add_(0, idx, X)
        cnts.index_add_(0, idx, ones)
        cb = torch.where(cnts > 0, sums / cnts.clamp(min=1.0), cb)
    return cb


def _build_e8_256() -> torch.Tensor:
    """Exact E8 Gosset first kissing shell (240 vectors on S^7) + 16 inner cross-polytope = 256 vectors."""
    vecs = []
    inv_sqrt2 = 1.0 / math.sqrt(2.0)
    inv_sqrt8 = 1.0 / math.sqrt(8.0)
    for i in range(8):
        for j in range(i + 1, 8):
            for s1 in (-1.0, 1.0):
                for s2 in (-1.0, 1.0):
                    v = [0.0] * 8
                    v[i] = s1 * inv_sqrt2
                    v[j] = s2 * inv_sqrt2
                    vecs.append(v)
    for signs in itertools.product((-1.0, 1.0), repeat=8):
        if sum(1 for s in signs if s < 0) % 2 == 0:
            vecs.append([s * inv_sqrt8 for s in signs])
    outer_u = torch.tensor(vecs, dtype=torch.float32)
    inner_u = torch.tensor(
        [[s if k == i else 0.0 for k in range(8)] for i in range(8) for s in (-1.0, 1.0)],
        dtype=torch.float32,
    )
    gen = torch.Generator().manual_seed(42)
    X = torch.randn(32768, 8, generator=gen)
    r_in, r_out = 1.45, 2.75
    for _ in range(12):
        cb = torch.cat([inner_u * r_in, outer_u * r_out], dim=0)
        cn2 = cb.pow(2).sum(dim=-1)
        idx = (2.0 * (X @ cb.T) - cn2[None, :]).argmax(dim=-1)
        m_in = idx < 16
        m_out = ~m_in
        if m_in.any():
            r_in = float((X[m_in] * inner_u[idx[m_in]]).sum(dim=-1).mean().item())
        if m_out.any():
            r_out = float((X[m_out] * outer_u[idx[m_out] - 16]).sum(dim=-1).mean().item())
    return torch.cat([inner_u * r_in, outer_u * r_out], dim=0)


def _build_d4_32() -> torch.Tensor:
    """Exact D4 24-cell kissing shell (24 vectors on S^3) + 8 inner cross-polytope = 32 vectors (1.25 bpe)."""
    inv_sqrt2 = 1.0 / math.sqrt(2.0)
    outer = []
    for i in range(4):
        for j in range(i + 1, 4):
            for s1 in (-1.0, 1.0):
                for s2 in (-1.0, 1.0):
                    v = [0.0] * 4
                    v[i] = s1 * inv_sqrt2
                    v[j] = s2 * inv_sqrt2
                    outer.append(v)
    outer_u = torch.tensor(outer, dtype=torch.float32)
    inner_u = torch.tensor(
        [[s if k == i else 0.0 for k in range(4)] for i in range(4) for s in (-1.0, 1.0)],
        dtype=torch.float32,
    )
    gen = torch.Generator().manual_seed(43)
    X = torch.randn(32768, 4, generator=gen)
    r_in, r_out = 1.0, 2.0
    for _ in range(12):
        cb = torch.cat([inner_u * r_in, outer_u * r_out], dim=0)
        cn2 = cb.pow(2).sum(dim=-1)
        idx = (2.0 * (X @ cb.T) - cn2[None, :]).argmax(dim=-1)
        m_in = idx < 8
        m_out = ~m_in
        if m_in.any():
            r_in = float((X[m_in] * inner_u[idx[m_in]]).sum(dim=-1).mean().item())
        if m_out.any():
            r_out = float((X[m_out] * outer_u[idx[m_out] - 8]).sum(dim=-1).mean().item())
    return torch.cat([inner_u * r_in, outer_u * r_out], dim=0)


def _build_polar2d_16() -> torch.Tensor:
    """Optimal 2-ring complex polar codebook (5 inner + 11 outer = 16 points, 2.00 bpe)."""
    a1 = torch.arange(5, dtype=torch.float32) * (2.0 * math.pi / 5.0)
    a2 = torch.arange(11, dtype=torch.float32) * (2.0 * math.pi / 11.0) + math.pi / 11.0
    u1 = torch.stack([torch.cos(a1), torch.sin(a1)], dim=-1)
    u2 = torch.stack([torch.cos(a2), torch.sin(a2)], dim=-1)
    gen = torch.Generator().manual_seed(44)
    X = torch.randn(32768, 2, generator=gen)
    r1, r2 = 0.80, 2.00
    for _ in range(12):
        cb = torch.cat([u1 * r1, u2 * r2], dim=0)
        cn2 = cb.pow(2).sum(dim=-1)
        idx = (2.0 * (X @ cb.T) - cn2[None, :]).argmax(dim=-1)
        m1 = idx < 5
        m2 = ~m1
        r1 = float((X[m1] * u1[idx[m1]]).sum(dim=-1).mean().item())
        r2 = float((X[m2] * u2[idx[m2] - 5]).sum(dim=-1).mean().item())
    return torch.cat([u1 * r1, u2 * r2], dim=0)


def _build_polar2d_8() -> torch.Tensor:
    """Optimal 1+7 complex polar-ring codebook (8 points, 1.50 bpe)."""
    a7 = torch.arange(7, dtype=torch.float32) * (2.0 * math.pi / 7.0)
    u = torch.stack([torch.cos(a7), torch.sin(a7)], dim=-1)
    gen = torch.Generator().manual_seed(44)
    X = torch.randn(32768, 2, generator=gen)
    r = 1.55
    for _ in range(12):
        cb = torch.cat([torch.zeros(1, 2), u * r], dim=0)
        cn2 = cb.pow(2).sum(dim=-1)
        idx = (2.0 * (X @ cb.T) - cn2[None, :]).argmax(dim=-1)
        m = idx > 0
        r = float((X[m] * u[idx[m] - 1]).sum(dim=-1).mean().item())
    return torch.cat([torch.zeros(1, 2), u * r], dim=0)


@lru_cache(maxsize=16)
def get_codebook(name: str) -> LatticeSpec:
    """Return a cached LatticeSpec by canonical name."""
    key = name.lower().strip()
    if key == "vq4d_256":
        cb = _fit_gaussian_vq(4, 256, seed=45)
        return LatticeSpec("vq4d_256", 4, 8, 256, 2.0, cb, cb.pow(2).sum(dim=-1))
    if key == "vq4d_64":
        cb = _fit_gaussian_vq(4, 64, seed=46)
        return LatticeSpec("vq4d_64", 4, 6, 64, 1.5, cb, cb.pow(2).sum(dim=-1))
    if key == "e8_256":
        cb = _build_e8_256()
        return LatticeSpec("e8_256", 8, 8, 256, 1.0, cb, cb.pow(2).sum(dim=-1))
    if key == "d4_32":
        cb = _build_d4_32()
        return LatticeSpec("d4_32", 4, 5, 32, 1.25, cb, cb.pow(2).sum(dim=-1))
    if key == "polar2d_16":
        cb = _build_polar2d_16()
        return LatticeSpec("polar2d_16", 2, 4, 16, 2.0, cb, cb.pow(2).sum(dim=-1))
    if key == "polar2d_8":
        cb = _build_polar2d_8()
        return LatticeSpec("polar2d_8", 2, 3, 8, 1.5, cb, cb.pow(2).sum(dim=-1))
    raise ValueError(f"Unknown lattice codebook: {name}")


def quantize_to_indices(x: torch.Tensor, spec: LatticeSpec) -> tuple[torch.Tensor, torch.Tensor]:
    """Normalize per-token RMS and find exact nearest lattice centroid index.

    Args:
        x: [..., D] float32 tensor where D is divisible by spec.block_dim.
        spec: LatticeSpec.

    Returns:
        (indices [..., D // block_dim] int64, rms [..., 1] float16)
    """
    rms = x.pow(2).mean(dim=-1, keepdim=True).sqrt().clamp(min=1e-8)
    xn = x / rms
    orig_prefix = xn.shape[:-1]
    n_blocks = xn.shape[-1] // spec.block_dim
    blocks = xn.reshape(-1, spec.block_dim)
    cb = spec.codebook.to(device=x.device, dtype=torch.float32)
    cn2 = spec.norm2.to(device=x.device, dtype=torch.float32)
    idx = (2.0 * (blocks @ cb.T) - cn2[None, :]).argmax(dim=-1)
    return idx.reshape(*orig_prefix, n_blocks), rms.to(torch.float16)


def dequantize_from_indices(indices: torch.Tensor, rms_fp16: torch.Tensor, spec: LatticeSpec) -> torch.Tensor:
    """Reconstruct float32 vectors from centroid indices and FP16 per-token RMS scales."""
    cb = spec.codebook.to(device=indices.device, dtype=torch.float32)
    vals = cb[indices.long()].reshape(*indices.shape[:-1], indices.shape[-1] * spec.block_dim)
    return vals * rms_fp16.float()


def pack_indices(indices: torch.Tensor, bits: int) -> torch.Tensor:
    """Physically bit-pack integer centroid indices [..., N] into compact uint8 tensor!

    Supports exact zero-waste byte packing for bits in {3, 4, 5, 6, 8}.
    """
    if bits == 8:
        return indices.to(torch.uint8).contiguous()
    if bits == 4:
        x = indices.to(torch.uint8).reshape(*indices.shape[:-1], -1, 2)
        return ((x[..., 0] & 0x0F) | ((x[..., 1] & 0x0F) << 4)).contiguous()
    if bits == 6:
        # 4 x 6-bit indices = 24 bits = 3 exact bytes!
        x = indices.to(torch.int32).reshape(*indices.shape[:-1], -1, 4)
        a, b, c, d = x[..., 0], x[..., 1], x[..., 2], x[..., 3]
        b0 = (a | ((b & 0x03) << 6)) & 0xFF
        b1 = ((b >> 2) | ((c & 0x0F) << 4)) & 0xFF
        b2 = ((c >> 4) | (d << 2)) & 0xFF
        return torch.stack([b0, b1, b2], dim=-1).reshape(*indices.shape[:-1], -1).to(torch.uint8).contiguous()
    if bits == 5:
        # 8 x 5-bit indices = 40 bits = 5 exact bytes!
        x = indices.to(torch.int64).reshape(*indices.shape[:-1], -1, 8)
        v = torch.zeros_like(x[..., 0])
        for k in range(8):
            v = v | ((x[..., k] & 0x1F) << (5 * k))
        out = [((v >> (8 * j)) & 0xFF).to(torch.uint8) for j in range(5)]
        return torch.stack(out, dim=-1).reshape(*indices.shape[:-1], -1).contiguous()
    if bits == 3:
        # 8 x 3-bit indices = 24 bits = 3 exact bytes!
        x = indices.to(torch.int32).reshape(*indices.shape[:-1], -1, 8)
        v = torch.zeros_like(x[..., 0])
        for k in range(8):
            v = v | ((x[..., k] & 0x07) << (3 * k))
        out = [((v >> (8 * j)) & 0xFF).to(torch.uint8) for j in range(3)]
        return torch.stack(out, dim=-1).reshape(*indices.shape[:-1], -1).contiguous()
    raise ValueError(f"Unsupported bit width for packing: {bits}")


def unpack_indices(packed: torch.Tensor, count: int, bits: int) -> torch.Tensor:
    """Unpack compact uint8 tensor back to integer centroid indices [..., count]."""
    if bits == 8:
        return packed.to(torch.int64)
    if bits == 4:
        lo = (packed & 0x0F).to(torch.int64)
        hi = ((packed >> 4) & 0x0F).to(torch.int64)
        return torch.stack([lo, hi], dim=-1).reshape(*packed.shape[:-1], count)
    if bits == 6:
        p = packed.to(torch.int32).reshape(*packed.shape[:-1], -1, 3)
        b0, b1, b2 = p[..., 0], p[..., 1], p[..., 2]
        a = b0 & 0x3F
        b = ((b0 >> 6) & 0x03) | ((b1 & 0x0F) << 2)
        c = ((b1 >> 4) & 0x0F) | ((b2 & 0x03) << 4)
        d = (b2 >> 2) & 0x3F
        return torch.stack([a, b, c, d], dim=-1).reshape(*packed.shape[:-1], count).to(torch.int64)
    if bits == 5:
        p = packed.to(torch.int64).reshape(*packed.shape[:-1], -1, 5)
        v = torch.zeros_like(p[..., 0])
        for j in range(5):
            v = v | (p[..., j] << (8 * j))
        cols = [(v >> (5 * k)) & 0x1F for k in range(8)]
        return torch.stack(cols, dim=-1).reshape(*packed.shape[:-1], count)
    if bits == 3:
        p = packed.to(torch.int32).reshape(*packed.shape[:-1], -1, 3)
        v = torch.zeros_like(p[..., 0])
        for j in range(3):
            v = v | (p[..., j] << (8 * j))
        cols = [((v >> (3 * k)) & 0x07).to(torch.int64) for k in range(8)]
        return torch.stack(cols, dim=-1).reshape(*packed.shape[:-1], count)
    raise ValueError(f"Unsupported bit width for unpacking: {bits}")
