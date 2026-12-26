"""Physical GQA-Group / Head Compaction & Opt-In Domain-Specialized MLP Pruning (M1, M2, M3).

Why group-aligned compaction matters (Opus Pass 2 / Gate 7):
  * Zeroing an individual query head's columns in ``o_proj`` does NOT reduce KV
    cache memory on GQA models unless the entire KV group is removed, nor does it
    reclaim weight VRAM unless matrices are physically compacted.
  * Removing an entire GQA KV group (all ``num_kv_groups`` query heads sharing one
    KV head) and folding their exact calibration mean writes into ``o_proj.bias``
    lets us physically shrink ``q_proj``, ``k_proj``, ``v_proj``, and ``o_proj``
    while keeping ``num_key_value_groups`` invariant and matching the zeroed-column
    forward pass to machine precision!

Guardrail on static MLP pruning (Gates 16B / 17B):
  * ``specialize_mlp_channels_opt_in`` requires ``acknowledge_ood_tradeoff=True``
    because calibration-ranked static MLP/MoE pruning trades OOD Code/ARC accuracy
    for in-domain compactness.
"""

from __future__ import annotations

from dataclasses import dataclass, asdict
from typing import Any, Sequence

import torch
import torch.nn as nn

from coherence_llm.anatomy.scanner import LoheAnatomyReport
from coherence_llm.model_adapter import (
    get_attention_module,
    get_output_projection,
    get_transformer_layers,
)


@dataclass
class CompactionReport:
    """Exact physical parameter & KV-group savings from tensor compaction."""

    layers_compacted: list[int]
    kv_groups_removed: list[tuple[int, int]]
    heads_removed: int
    original_attn_params: int
    compacted_attn_params: int
    param_reduction_frac: float
    kv_head_reduction_frac: float

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d["kv_groups_removed"] = [[l, g] for l, g in self.kv_groups_removed]
        return d


def _slice_linear_rows(linear: nn.Linear, keep_rows: torch.Tensor) -> nn.Linear:
    idx = keep_rows.to(device=linear.weight.device, dtype=torch.long)
    new_lin = nn.Linear(
        linear.in_features,
        int(idx.numel()),
        bias=(linear.bias is not None),
        device=linear.weight.device,
        dtype=linear.weight.dtype,
    )
    with torch.no_grad():
        new_lin.weight.copy_(linear.weight.index_select(0, idx))
        if linear.bias is not None and new_lin.bias is not None:
            new_lin.bias.copy_(linear.bias.index_select(0, idx))
    return new_lin


def _slice_linear_cols(linear: nn.Linear, keep_cols: torch.Tensor) -> nn.Linear:
    idx = keep_cols.to(device=linear.weight.device, dtype=torch.long)
    new_lin = nn.Linear(
        int(idx.numel()),
        linear.out_features,
        bias=(linear.bias is not None),
        device=linear.weight.device,
        dtype=linear.weight.dtype,
    )
    with torch.no_grad():
        new_lin.weight.copy_(linear.weight.index_select(1, idx))
        if linear.bias is not None and new_lin.bias is not None:
            new_lin.bias.copy_(linear.bias)
    return new_lin


def compact_folded_kv_groups(
    model: nn.Module,
    *,
    layers: Sequence[int] | None = None,
    atol: float = 1e-12,
) -> CompactionReport:
    """Physically shrink ``q_proj``, ``k_proj``, ``v_proj``, and ``o_proj`` for fully zeroed GQA KV groups.

    For every selected layer, checks each KV group ``g in [0 .. n_kv - 1]``. If ALL
    query heads belonging to group ``g`` have zeroed columns in ``o_proj.weight``
    (e.g., from ``fold_kv_groups_mean_bias``), physically deletes that group from
    ``q_proj``, ``k_proj``, ``v_proj``, and ``o_proj`` while preserving ``o_proj.bias``.
    """
    layer_list = get_transformer_layers(model)
    selected = sorted(set(layers) if layers is not None else range(len(layer_list)))

    orig_params = 0
    new_params = 0
    total_kv_orig = 0
    total_kv_new = 0
    removed_groups: list[tuple[int, int]] = []
    layers_compacted: list[int] = []
    heads_removed_total = 0

    for li in selected:
        attn = get_attention_module(layer_list[li])
        o_proj = get_output_projection(attn)
        q_proj = getattr(attn, "q_proj", None)
        k_proj = getattr(attn, "k_proj", None)
        v_proj = getattr(attn, "v_proj", None)
        if not all(isinstance(m, nn.Linear) for m in (q_proj, k_proj, v_proj, o_proj)):
            continue
        assert isinstance(q_proj, nn.Linear) and isinstance(k_proj, nn.Linear)
        assert isinstance(v_proj, nn.Linear) and isinstance(o_proj, nn.Linear)

        d_h = int(getattr(attn, "head_dim", getattr(model.config, "head_dim", model.config.hidden_size // model.config.num_attention_heads)))
        n_q = q_proj.out_features // d_h
        n_kv = k_proj.out_features // d_h
        if n_q * d_h != q_proj.out_features or n_kv * d_h != k_proj.out_features or n_q % n_kv != 0:
            continue
        n_groups = n_q // n_kv
        total_kv_orig += n_kv

        mod_orig = sum(
            m.weight.numel() + (m.bias.numel() if m.bias is not None else 0)
            for m in (q_proj, k_proj, v_proj, o_proj)
        )
        orig_params += mod_orig

        # Check which KV groups are completely dead in o_proj
        w_view = o_proj.weight.detach().abs().view(o_proj.out_features, n_kv, n_groups, d_h)
        group_max = w_view.amax(dim=(0, 2, 3))  # [n_kv]
        alive_kv = [g for g in range(n_kv) if float(group_max[g].item()) > atol]
        dead_kv = [g for g in range(n_kv) if float(group_max[g].item()) <= atol]

        if not dead_kv or not alive_kv:
            new_params += mod_orig
            total_kv_new += n_kv
            continue

        keep_kv_rows = torch.cat([torch.arange(g * d_h, (g + 1) * d_h) for g in alive_kv])
        keep_q_heads = [g * n_groups + j for g in alive_kv for j in range(n_groups)]
        keep_q_rows = torch.cat([torch.arange(h * d_h, (h + 1) * d_h) for h in keep_q_heads])

        attn.q_proj = _slice_linear_rows(q_proj, keep_q_rows)
        attn.k_proj = _slice_linear_rows(k_proj, keep_kv_rows)
        attn.v_proj = _slice_linear_rows(v_proj, keep_kv_rows)
        attn.o_proj = _slice_linear_cols(o_proj, keep_q_rows)

        # Keep HF per-layer head attributes synchronized if present
        if hasattr(attn, "num_heads"):
            attn.num_heads = len(keep_q_heads)
        if hasattr(attn, "num_key_value_heads"):
            attn.num_key_value_heads = len(alive_kv)

        mod_new = sum(
            m.weight.numel() + (m.bias.numel() if m.bias is not None else 0)
            for m in (attn.q_proj, attn.k_proj, attn.v_proj, attn.o_proj)
        )
        new_params += mod_new
        total_kv_new += len(alive_kv)
        layers_compacted.append(li)
        heads_removed_total += len(dead_kv) * n_groups
        for g in dead_kv:
            removed_groups.append((li, g))

    param_red = 1.0 - (new_params / max(orig_params, 1)) if orig_params > 0 else 0.0
    kv_red = 1.0 - (total_kv_new / max(total_kv_orig, 1)) if total_kv_orig > 0 else 0.0
    return CompactionReport(
        layers_compacted=layers_compacted,
        kv_groups_removed=removed_groups,
        heads_removed=heads_removed_total,
        original_attn_params=orig_params,
        compacted_attn_params=new_params,
        param_reduction_frac=param_red,
        kv_head_reduction_frac=kv_red,
    )


def fold_kv_groups_mean_bias(
    model: nn.Module,
    report: LoheAnatomyReport,
    *,
    groups_per_layer: int = 1,
    strategy: str = "rel_write_norm",
    layers: Sequence[int] | None = None,
    compact: bool = True,
) -> CompactionReport:
    """Fold lowest-kick full GQA KV groups into static ``o_proj.bias`` and physically compact.

    Scores each GQA KV group by the maximum relative kick ``||w_h|| / ||x||`` across
    its constituent query heads (conservative bottleneck criterion), folds their exact
    calibration mean writes into ``o_proj.bias``, zeroes their ``o_proj`` columns, and
    (when ``compact=True``) physically removes them from ``q_proj``, ``k_proj``,
    ``v_proj``, and ``o_proj`` — saving weight VRAM, decode FLOPs, AND KV cache bytes.
    """
    if report.mean_head_writes is None:
        raise ValueError("Live report with mean_head_writes is required (call anatomy.scan first).")

    layer_list = get_transformer_layers(model)
    selected = sorted(set(layers) if layers is not None else range(len(layer_list)))
    n_q = report.spec.num_attention_heads
    n_kv = report.spec.num_key_value_heads
    n_g = report.spec.num_kv_groups
    d_h = report.spec.head_dim

    if groups_per_layer >= n_kv:
        raise ValueError(f"groups_per_layer ({groups_per_layer}) must be < num_key_value_heads ({n_kv})")

    head_scores = report.head_matrix(metric=strategy)  # [L, n_q]
    with torch.no_grad():
        for li in selected:
            # Group score = max kick among constituent query heads (never drop a group carrying a strong head)
            g_scores = head_scores[li].view(n_kv, n_g).amax(dim=-1)  # [n_kv]
            drop_groups = torch.topk(g_scores, k=int(groups_per_layer), largest=False).indices.tolist()

            attn = get_attention_module(layer_list[li])
            o_proj = get_output_projection(attn)
            if not isinstance(o_proj, nn.Linear):
                continue

            w_view = o_proj.weight.view(o_proj.out_features, n_q, d_h)
            bias_delta = torch.zeros(report.spec.hidden_size, dtype=torch.float32)
            for g in drop_groups:
                for j in range(n_g):
                    hi = g * n_g + j
                    w_view[:, hi, :].zero_()
                    bias_delta += report.mean_head_writes[li][hi]

            delta_t = bias_delta.to(device=o_proj.weight.device, dtype=o_proj.weight.dtype)
            if o_proj.bias is None:
                o_proj.bias = nn.Parameter(delta_t, requires_grad=False)
            else:
                o_proj.bias.add_(delta_t)

    if compact:
        return compact_folded_kv_groups(model, layers=selected)

    return CompactionReport(
        layers_compacted=[],
        kv_groups_removed=[],
        heads_removed=len(selected) * groups_per_layer * n_g,
        original_attn_params=0,
        compacted_attn_params=0,
        param_reduction_frac=0.0,
        kv_head_reduction_frac=0.0,
    )


@dataclass
class MLPSpecializeReport:
    layers_modified: list[int]
    original_mlp_params: int
    compacted_mlp_params: int
    actual_reduction_frac: float
    ood_tradeoff_acknowledged: bool

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def specialize_mlp_channels_opt_in(
    model: nn.Module,
    input_ids: torch.Tensor,
    *,
    prune_frac: float = 0.20,
    layers: Sequence[int] | None = None,
    compact: bool = True,
    batch_size: int = 4,
    device: torch.device | str | None = None,
    acknowledge_ood_tradeoff: bool = False,
) -> tuple[MLPSpecializeReport, dict[tuple[int, str], torch.Tensor]]:
    """Opt-in calibration-ranked SwiGLU MLP channel pruning (M2, with mandatory OOD guardrail).

    Requires ``acknowledge_ood_tradeoff=True`` per Gates 16B / 17B: static MLP pruning
    optimizes for calibration-domain efficiency at the expense of OOD Code / ARC tasks.
    Returns ``(report, active_masks)`` so callers can optionally pass ``active_masks``
    directly into ``coherence_llm.heal.heal_closed_form_tuning_fork``.
    """
    if not acknowledge_ood_tradeoff:
        raise ValueError(
            "Static calibration-ranked MLP pruning degrades OOD reasoning/code (Gates 16B/17B). "
            "Pass acknowledge_ood_tradeoff=True to opt in explicitly for domain specialization."
        )
    if not (0.0 < prune_frac < 0.9):
        raise ValueError(f"prune_frac must be in (0, 0.9), got {prune_frac}")

    layer_list = get_transformer_layers(model)
    selected = sorted(set(layers) if layers is not None else range(len(layer_list)))
    dev = torch.device(device) if device is not None else next(model.parameters()).device
    ids = input_ids.unsqueeze(0) if input_ids.ndim == 1 else input_ids

    sum_p2: dict[int, torch.Tensor] = {}
    hooks: list[Any] = []
    for li in selected:
        mlp = getattr(layer_list[li], "mlp", None)
        d_proj = getattr(mlp, "down_proj", None)
        if not isinstance(d_proj, nn.Linear):
            continue
        def _mk(l_i: int):
            def _hk(_m: nn.Module, inp: tuple[Any, ...]) -> None:
                a = inp[0].detach().float().reshape(-1, inp[0].shape[-1])
                p2 = a.pow(2).sum(dim=0).cpu()
                sum_p2[l_i] = p2 if l_i not in sum_p2 else sum_p2[l_i] + p2
            return _hk
        hooks.append(d_proj.register_forward_pre_hook(_mk(li)))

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
    masks: dict[tuple[int, str], torch.Tensor] = {}
    modified: list[int] = []

    with torch.no_grad():
        for li in selected:
            if li not in sum_p2:
                continue
            mlp = layer_list[li].mlp
            gate_p = getattr(mlp, "gate_proj", None)
            up_p = getattr(mlp, "up_proj", None)
            down_p = getattr(mlp, "down_proj", None)
            if not all(isinstance(m, nn.Linear) for m in (gate_p, up_p, down_p)):
                continue

            col_n2 = down_p.weight.detach().float().pow(2).sum(dim=0).cpu()
            energy = sum_p2[li] * col_n2
            d_ff = int(energy.numel())
            k_drop = max(1, min(d_ff - 1, int(round(prune_frac * d_ff))))
            keep_idx = torch.topk(energy, k=d_ff - k_drop, largest=True).indices.sort().values

            mask = torch.zeros(d_ff, dtype=torch.bool)
            mask[keep_idx] = True
            masks[(li, "down_proj")] = mask

            mod_orig = sum(
                m.weight.numel() + (m.bias.numel() if m.bias is not None else 0)
                for m in (gate_p, up_p, down_p)
            )
            orig_p += mod_orig

            if compact:
                mlp.gate_proj = _slice_linear_rows(gate_p, keep_idx)
                mlp.up_proj = _slice_linear_rows(up_p, keep_idx)
                mlp.down_proj = _slice_linear_cols(down_p, keep_idx)
                mod_new = sum(
                    m.weight.numel() + (m.bias.numel() if m.bias is not None else 0)
                    for m in (mlp.gate_proj, mlp.up_proj, mlp.down_proj)
                )
            else:
                down_p.weight[:, ~mask.to(down_p.weight.device)] = 0.0
                mod_new = mod_orig

            new_p += mod_new
            modified.append(li)

    red = 1.0 - (new_p / max(orig_p, 1)) if orig_p > 0 else 0.0
    return (
        MLPSpecializeReport(
            layers_modified=modified,
            original_mlp_params=orig_p,
            compacted_mlp_params=new_p,
            actual_reduction_frac=red,
            ood_tradeoff_acknowledged=True,
        ),
        masks,
    )
