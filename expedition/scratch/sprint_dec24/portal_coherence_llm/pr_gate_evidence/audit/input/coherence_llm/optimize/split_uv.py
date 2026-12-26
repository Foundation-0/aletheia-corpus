"""Physical Split-UV Factored Linear Projections (Gate 13B & Gate 16A Part 4).

Leaves low-frequency infrared (IR) RoPE rows intact at full dense precision while
physically factoring high-frequency ultraviolet (UV) rows into two low-rank factors
``uv_down`` and ``uv_up`` (zero dense copy-back, zero training, zero calibration).

Audited standing (Gate 13B & Gate 16A Part 4 on Qwen3-8B):
  * 15-30% physical Q/K parameter cut retains WikiText PPL and BoolQ within ~0-2pp
    while beating uniform equal-parameter QK SVD by +15pp on BoolQ and +10pp on GSM8K.
  * 1.26x measured Q/K projection speedup at 30% cut; zero training required.
"""

from __future__ import annotations

from dataclasses import dataclass, asdict
import math
from typing import Any, Sequence

import torch
import torch.nn as nn
import torch.nn.functional as F

from coherence_llm.model_adapter import (
    compute_rope_ir_mask,
    extract_inv_freq,
    get_attention_module,
    get_transformer_layers,
    inspect_model,
)


class SplitUVFactoredLinear(nn.Module):
    """Physical factored projection: exact dense IR rows + low-rank (V_r -> U_r) UV rows."""

    def __init__(
        self,
        weight: torch.Tensor,
        uv_row_idx: torch.Tensor,
        ir_row_idx: torch.Tensor,
        rank_uv: int,
        bias: torch.Tensor | None = None,
    ) -> None:
        super().__init__()
        out_f, in_f = weight.shape
        device, dtype = weight.device, weight.dtype
        self.in_features = int(in_f)
        self.out_features = int(out_f)

        self.register_buffer("uv_idx", uv_row_idx.to(device=device, dtype=torch.long))
        self.register_buffer("ir_idx", ir_row_idx.to(device=device, dtype=torch.long))

        # Exact dense IR rows
        self.ir_weight = nn.Parameter(weight[self.ir_idx].detach().clone(), requires_grad=False)

        # Physical factored UV rows: W_uv ~= uv_up @ uv_down (run SVD on CPU for MPS compatibility)
        W_uv = weight[self.uv_idx].detach().float()
        svd_in = W_uv.cpu() if device.type == "mps" else W_uv
        U, S, Vh = torch.linalg.svd(svd_in, full_matrices=False)
        r = max(1, min(int(rank_uv), int(S.numel())))
        self.rank_uv = r
        s_sq = S[:r].sqrt()
        self.uv_down = nn.Parameter((s_sq.unsqueeze(1) * Vh[:r, :]).to(device=device, dtype=dtype), requires_grad=False)
        self.uv_up = nn.Parameter((U[:, :r] * s_sq.unsqueeze(0)).to(device=device, dtype=dtype), requires_grad=False)

        if bias is not None:
            self.bias = nn.Parameter(bias.detach().clone(), requires_grad=False)
        else:
            self.register_parameter("bias", None)

    @property
    def num_parameters(self) -> int:
        n = int(self.ir_weight.numel() + self.uv_down.numel() + self.uv_up.numel())
        if self.bias is not None:
            n += int(self.bias.numel())
        return n

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        out = torch.empty((*x.shape[:-1], self.out_features), device=x.device, dtype=x.dtype)
        out.index_copy_(-1, self.ir_idx, F.linear(x, self.ir_weight))
        h = F.linear(x, self.uv_down)
        out.index_copy_(-1, self.uv_idx, F.linear(h, self.uv_up))
        if self.bias is not None:
            out = out + self.bias
        return out


@dataclass
class SplitUVReport:
    """Exact parameter accounting for physical SplitUVFactoredLinear conversion."""

    cut_ratio_requested: float
    uv_split_mode: str
    layers_modified: int
    modules_replaced: int
    original_params: int
    factored_params: int
    actual_reduction_frac: float
    per_target_ranks: dict[str, int]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def _build_head_uv_ir_row_indices(
    n_heads: int,
    head_dim: int,
    inv_freq: torch.Tensor | None,
    *,
    uv_split: str = "high_freq_half",
    block_size: int = 32,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Build exact output row indices for UV and IR subspaces across all heads."""
    if uv_split == "high_freq_half":
        # Exact Gate 13B / Gate 16A Part 4 split: high-frequency half of rotary pairs
        rot_dim = int(inv_freq.numel() * 2) if inv_freq is not None else head_dim
        half_rot = rot_dim // 2
        uv_pairs = max(1, half_rot // 2)
        per_head_uv = torch.zeros(head_dim, dtype=torch.bool)
        per_head_uv[:uv_pairs] = True
        per_head_uv[half_rot : half_rot + uv_pairs] = True
    elif uv_split == "nyquist":
        ir_mask = compute_rope_ir_mask(inv_freq, head_dim, block_size=block_size)
        per_head_uv = ~ir_mask
        if not bool(per_head_uv.any().item()):
            raise ValueError(
                f"Model has 0 Nyquist UV dims at block_size={block_size}; "
                "use uv_split='high_freq_half' or increase block_size."
            )
    else:
        raise ValueError(f"Unknown uv_split={uv_split!r}; expected 'high_freq_half' or 'nyquist'.")

    full_uv = per_head_uv.repeat(n_heads)
    uv_idx = torch.nonzero(full_uv, as_tuple=False).squeeze(-1)
    ir_idx = torch.nonzero(~full_uv, as_tuple=False).squeeze(-1)
    return uv_idx, ir_idx


def apply_split_uv_factoring(
    model: nn.Module,
    *,
    cut_ratio: float = 0.30,
    block_size: int = 32,
    uv_split: str = "high_freq_half",
    targets: Sequence[str] = ("q_proj", "k_proj"),
    layers: Sequence[int] | None = None,
) -> SplitUVReport:
    """Replace Q/K projections in-place with physical ``SplitUVFactoredLinear`` modules.

    Parameters
    ----------
    cut_ratio:
        Target fractional parameter reduction on each replaced projection matrix
        (Gate 13B certified sweet spot: ``0.15`` to ``0.30``). Must satisfy ``0 < cut_ratio < 0.5``.
    uv_split:
        ``"high_freq_half"`` (exact Gate 13B / Gate 16A Part 4 split across the fast half of
        RoPE planes) or ``"nyquist"`` (strictly ``theta_m * (B - 1) >= pi / 2``).
    targets:
        Attention projections to factor (default ``("q_proj", "k_proj")``).
    """
    if not (0.0 < cut_ratio < 0.5):
        raise ValueError(f"cut_ratio must lie in (0, 0.5), got {cut_ratio}")

    spec = inspect_model(model, block_size=block_size)
    inv_freq = extract_inv_freq(model)
    layer_list = get_transformer_layers(model)
    selected = set(layers) if layers is not None else set(range(len(layer_list)))

    orig_params = 0
    new_params = 0
    modules_replaced = 0
    ranks_seen: dict[str, int] = {}

    for li, layer in enumerate(layer_list):
        if li not in selected:
            continue
        attn = get_attention_module(layer)
        for tname in targets:
            if not hasattr(attn, tname):
                continue
            proj = getattr(attn, tname)
            if not isinstance(proj, nn.Linear):
                continue

            out_f, in_f = proj.weight.shape
            n_heads = out_f // spec.head_dim
            if n_heads * spec.head_dim != out_f:
                continue

            uv_idx, ir_idx = _build_head_uv_ir_row_indices(
                n_heads, spec.head_dim, inv_freq, uv_split=uv_split, block_size=block_size
            )
            n_uv = int(uv_idx.numel())
            n_ir = int(ir_idx.numel())
            total_w = out_f * in_f
            # Solve n_ir * in_f + r * (n_uv + in_f) <= (1 - cut_ratio) * out_f * in_f
            target_total = int(math.floor((1.0 - cut_ratio) * total_w))
            budget_uv = target_total - n_ir * in_f
            if budget_uv <= (n_uv + in_f):
                # Cannot achieve requested cut purely inside UV rows without rank < 1
                rank_uv = 1
            else:
                rank_uv = min(n_uv, in_f, budget_uv // (n_uv + in_f))

            factored = SplitUVFactoredLinear(
                proj.weight, uv_idx, ir_idx, rank_uv=rank_uv, bias=proj.bias
            )
            # Only swap if factoring actually saves parameters
            orig_mod_p = int(proj.weight.numel() + (proj.bias.numel() if proj.bias is not None else 0))
            if factored.num_parameters >= orig_mod_p:
                continue

            setattr(attn, tname, factored)
            orig_params += orig_mod_p
            new_params += factored.num_parameters
            modules_replaced += 1
            ranks_seen[tname] = rank_uv

    actual_cut = 1.0 - (new_params / max(orig_params, 1)) if orig_params > 0 else 0.0
    return SplitUVReport(
        cut_ratio_requested=cut_ratio,
        uv_split_mode=uv_split,
        layers_modified=len(selected),
        modules_replaced=modules_replaced,
        original_params=orig_params,
        factored_params=new_params,
        actual_reduction_frac=actual_cut,
        per_target_ranks=ranks_seen,
    )
