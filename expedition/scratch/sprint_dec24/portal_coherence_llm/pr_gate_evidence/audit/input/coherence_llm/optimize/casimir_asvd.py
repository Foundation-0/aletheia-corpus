"""Uncentered Casimir Activation-Aware SVD (M4) and Random-Rotation KV helpers (M5).

M4 — Casimir ASVD:
  Materializes physical low-rank ``FactoredLinear`` layers on individual attention
  projections (``o_proj``, ``q_proj``) weighted by the uncentered input second-moment
  matrix ``S = E[x x^T]`` (zero training). Per-weight SVD compresses attention weights
  cleanly where full-layer residual-stream bottlenecks hit a high-rank superposition wall.

M5 — Random-Rotation Mixed-Bit KV:
  Applies a deterministic Haar-orthogonal rotation ``R in O(d_h)`` before uniform
  quantization to spread outlier channel energy isotropically across coordinates.
"""

from __future__ import annotations

from dataclasses import dataclass, asdict
from typing import Any, Sequence

import torch
import torch.nn as nn
import torch.nn.functional as F

from coherence_llm.model_adapter import (
    get_attention_module,
    get_transformer_layers,
)


class FactoredLinear(nn.Module):
    """Physical low-rank linear layer ``W ~= up @ down`` with zero dense copy-back."""

    def __init__(
        self,
        down: torch.Tensor,
        up: torch.Tensor,
        bias: torch.Tensor | None = None,
    ) -> None:
        super().__init__()
        self.in_features = int(down.shape[1])
        self.rank = int(down.shape[0])
        self.out_features = int(up.shape[0])
        self.down = nn.Parameter(down.detach().clone(), requires_grad=False)
        self.up = nn.Parameter(up.detach().clone(), requires_grad=False)
        if bias is not None:
            self.bias = nn.Parameter(bias.detach().clone(), requires_grad=False)
        else:
            self.register_parameter("bias", None)

    @property
    def num_parameters(self) -> int:
        n = int(self.down.numel() + self.up.numel())
        if self.bias is not None:
            n += int(self.bias.numel())
        return n

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return F.linear(F.linear(x, self.down), self.up, self.bias)


def factor_linear_casimir(
    linear: nn.Linear,
    gram_xx: torch.Tensor,
    rank: int,
    *,
    ridge_rel: float = 1e-5,
) -> FactoredLinear:
    """Factor ``W`` minimizing activation-weighted error ``||(W - W_r) X||_F`` exactly.

    Given uncentered input second moment ``S = (1/N) X^T X``, computes ``S^{1/2}``,
    takes the top-``rank`` SVD of ``W S^{1/2} = U Sigma V^T``, and returns exact physical
    factors ``up = U Sigma^{1/2}``, ``down = Sigma^{1/2} V^T S^{-1/2}``.
    """
    dev, dt = linear.weight.device, linear.weight.dtype
    W = linear.weight.detach().float().cpu()  # [out, in]
    S = gram_xx.detach().float().cpu()        # [in, in]
    S = 0.5 * (S + S.T)
    eigvals, eigvecs = torch.linalg.eigh(S)
    floor = max(float(eigvals.max().item()) * ridge_rel, 1e-8)
    eigvals = eigvals.clamp_min(floor)
    s_half = (eigvecs * eigvals.sqrt().unsqueeze(0)) @ eigvecs.T
    s_inv_half = (eigvecs * eigvals.rsqrt().unsqueeze(0)) @ eigvecs.T

    WS = W @ s_half
    U, sig, Vh = torch.linalg.svd(WS, full_matrices=False)
    r = max(1, min(int(rank), int(sig.numel())))
    sq = sig[:r].sqrt()
    up = (U[:, :r] * sq.unsqueeze(0)).to(device=dev, dtype=dt)
    down = ((sq.unsqueeze(1) * Vh[:r, :]) @ s_inv_half).to(device=dev, dtype=dt)
    return FactoredLinear(down=down, up=up, bias=linear.bias)


@dataclass
class CasimirASVDReport:
    modules_replaced: int
    original_params: int
    factored_params: int
    actual_reduction_frac: float

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def apply_casimir_asvd(
    model: nn.Module,
    input_ids: torch.Tensor,
    *,
    rank_o: int | None = None,
    rank_q: int | None = None,
    layers: Sequence[int] | None = None,
    batch_size: int = 4,
    device: torch.device | str | None = None,
) -> CasimirASVDReport:
    """Measure uncentered input second moments and replace ``o_proj`` / ``q_proj`` with ``FactoredLinear``."""
    if rank_o is None and rank_q is None:
        raise ValueError("Specify at least one of rank_o or rank_q.")

    layer_list = get_transformer_layers(model)
    selected = sorted(set(layers) if layers is not None else range(len(layer_list)))
    dev = torch.device(device) if device is not None else next(model.parameters()).device
    ids = input_ids.unsqueeze(0) if input_ids.ndim == 1 else input_ids

    target_ranks: dict[str, int] = {}
    if rank_o is not None:
        target_ranks["o_proj"] = int(rank_o)
    if rank_q is not None:
        target_ranks["q_proj"] = int(rank_q)

    grams: dict[tuple[int, str], torch.Tensor] = {}
    counts: dict[tuple[int, str], int] = {}
    hooks: list[Any] = []

    for li in selected:
        attn = get_attention_module(layer_list[li])
        for tname in target_ranks:
            proj = getattr(attn, tname, None)
            if not isinstance(proj, nn.Linear):
                continue
            key = (li, tname)
            grams[key] = torch.zeros(proj.in_features, proj.in_features, dtype=torch.float64)
            counts[key] = 0

            def _make_hk(k: tuple[int, str]):
                def _hk(_m: nn.Module, inp: tuple[Any, ...]) -> None:
                    x = inp[0].detach().float().reshape(-1, inp[0].shape[-1]).cpu().to(dtype=torch.float64)
                    grams[k] += x.T @ x
                    counts[k] += int(x.shape[0])

                return _hk

            hooks.append(proj.register_forward_pre_hook(_make_hk(key)))

    was_training = model.training
    model.eval()
    try:
        with torch.inference_mode():
            for i in range(0, ids.shape[0], batch_size):
                model(input_ids=ids[i : i + batch_size].to(dev), use_cache=False)
    finally:
        for hk in hooks:
            hk.remove()
        if was_training:
            model.train()

    orig_p = 0
    new_p = 0
    replaced = 0
    for (li, tname), G in grams.items():
        if counts[(li, tname)] == 0:
            continue
        attn = get_attention_module(layer_list[li])
        proj = getattr(attn, tname)
        S = (G / float(counts[(li, tname)])).float()
        fact = factor_linear_casimir(proj, S, rank=target_ranks[tname])
        mod_orig = int(proj.weight.numel() + (proj.bias.numel() if proj.bias is not None else 0))
        if fact.num_parameters < mod_orig:
            setattr(attn, tname, fact)
            orig_p += mod_orig
            new_p += fact.num_parameters
            replaced += 1

    red = 1.0 - (new_p / max(orig_p, 1)) if orig_p > 0 else 0.0
    return CasimirASVDReport(
        modules_replaced=replaced,
        original_params=orig_p,
        factored_params=new_p,
        actual_reduction_frac=red,
    )


def random_orthogonal_matrix(dim: int, *, seed: int = 42, device: torch.device | str = "cpu") -> torch.Tensor:
    """Deterministic Haar-distributed orthogonal matrix R in O(dim) via QR with sign fix."""
    gen = torch.Generator(device="cpu").manual_seed(int(seed))
    A = torch.randn(dim, dim, generator=gen, dtype=torch.float32)
    Q, R = torch.linalg.qr(A)
    signs = torch.sign(torch.diag(R))
    signs = torch.where(signs == 0, torch.ones_like(signs), signs)
    Q = Q * signs.unsqueeze(0)
    return Q.to(device=device)


def rotate_quantize_kv(
    k: torch.Tensor,
    v: torch.Tensor,
    *,
    k_bits: int = 3,
    v_bits: int = 3,
    rotation: torch.Tensor | None = None,
    seed: int = 42,
) -> tuple[torch.Tensor, torch.Tensor]:
    """M5 Random-Rotation uniform quantization (round-trip dequantized tensors)."""
    d_h = k.shape[-1]
    R = rotation if rotation is not None else random_orthogonal_matrix(d_h, seed=seed, device=k.device)
    Rf = R.to(device=k.device, dtype=torch.float32)

    def _q_rot(x: torch.Tensor, bits: int) -> torch.Tensor:
        if bits >= 16:
            return x
        levels = float((1 << bits) - 1)
        xr = torch.matmul(x.float(), Rf)
        xmin = xr.amin(dim=-1, keepdim=True)
        xmax = xr.amax(dim=-1, keepdim=True)
        sc = (xmax - xmin).clamp_min(1e-8) / levels
        xq = torch.round((xr - xmin) / sc).clamp(0.0, levels) * sc + xmin
        return torch.matmul(xq, Rf.T).to(dtype=x.dtype)

    return _q_rot(k, k_bits), _q_rot(v, v_bits)
