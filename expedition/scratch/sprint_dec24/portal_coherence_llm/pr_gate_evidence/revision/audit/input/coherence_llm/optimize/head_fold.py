"""Static Mean-Bias Head Folding guided by Lohe Relative Residual Kick (Gates 2 & 7).

Replaces low-impact attention heads (ranked by depth-invariant relative residual kick
``||w_h|| / ||x||`` or geodesic angle ``dtheta_h``) by zeroing their ``o_proj`` columns
and folding their exact calibration mean write vector ``E[w_h]`` into a static bias on
``o_proj``. Reduces ablation damage 2.3-18.5x vs. zero-ablation with zero training.

Honest accounting note (Opus Pass 2 / Gate 7):
  * Zeroing head columns saves query/output FLOPs & weights when physically compacted,
    NOT KV cache memory unless an entire GQA KV group is removed.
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
class HeadFoldReport:
    """Summary of static mean-bias head folding."""

    strategy: str
    heads_folded: list[tuple[int, int]]
    layers_modified: list[int]
    bias_norms_by_layer: dict[int, float]

    def to_dict(self) -> dict[str, Any]:
        return {
            "strategy": self.strategy,
            "num_heads_folded": len(self.heads_folded),
            "heads_folded": [[l, h] for l, h in self.heads_folded],
            "layers_modified": list(self.layers_modified),
            "bias_norms_by_layer": dict(self.bias_norms_by_layer),
        }


def fold_heads_mean_bias(
    model: nn.Module,
    report: LoheAnatomyReport,
    *,
    k_total: int | None = None,
    k_per_layer: int | None = None,
    strategy: str = "rel_write_norm",
    layers: Sequence[int] | None = None,
    fold_bias: bool = True,
) -> HeadFoldReport:
    """Fold the lowest-impact attention heads into static ``o_proj.bias`` in-place.

    Specify either ``k_total`` (global budget across selected layers) or
    ``k_per_layer`` (uniform budget per selected layer).
    """
    if (k_total is None) == (k_per_layer is None):
        raise ValueError("Specify exactly one of k_total or k_per_layer.")
    if fold_bias and report.mean_head_writes is None:
        raise ValueError(
            "report.mean_head_writes is missing (JSON-loaded reports do not store full mean vectors). "
            "Pass a live report from coherence_llm.anatomy.scan()."
        )

    layer_list = get_transformer_layers(model)
    selected_layers = sorted(set(layers) if layers is not None else range(len(layer_list)))

    chosen_by_layer: dict[int, list[int]] = {li: [] for li in selected_layers}
    if k_total is not None:
        ranked = report.rank_heads(metric=strategy, ascending=True, layers=selected_layers)
        for h in ranked[: int(k_total)]:
            chosen_by_layer[h.layer].append(h.head)
    else:
        assert k_per_layer is not None
        for li in selected_layers:
            ranked_l = report.rank_heads(metric=strategy, ascending=True, layers=[li])
            chosen_by_layer[li] = [h.head for h in ranked_l[: int(k_per_layer)]]

    n_q = report.spec.num_attention_heads
    d_h = report.spec.head_dim
    folded_pairs: list[tuple[int, int]] = []
    layers_touched: list[int] = []
    bias_norms: dict[int, float] = {}

    with torch.no_grad():
        for li in selected_layers:
            head_ids = sorted(set(chosen_by_layer[li]))
            if not head_ids:
                continue
            attn = get_attention_module(layer_list[li])
            o_proj = get_output_projection(attn)

            if isinstance(o_proj, nn.Linear):
                w = o_proj.weight  # [d_model, n_q * d_h]
                eff_dh = w.shape[1] // n_q
                w_view = w.view(w.shape[0], n_q, eff_dh)
                for hi in head_ids:
                    w_view[:, hi, :].zero_()
            elif type(o_proj).__name__ == "Conv1D":
                w = o_proj.weight  # [n_q * d_h, d_model]
                eff_dh = w.shape[0] // n_q
                w_view = w.view(n_q, eff_dh, w.shape[1])
                for hi in head_ids:
                    w_view[hi, :, :].zero_()
            else:
                raise ValueError(f"Unsupported output projection type: {type(o_proj).__name__}")

            if fold_bias:
                assert report.mean_head_writes is not None
                bias_delta = torch.zeros(report.spec.hidden_size, dtype=torch.float32)
                for hi in head_ids:
                    bias_delta += report.mean_head_writes[li][hi]
                bias_norms[li] = float(bias_delta.norm().item())
                dev, dt = o_proj.weight.device, o_proj.weight.dtype
                delta_t = bias_delta.to(device=dev, dtype=dt)
                if getattr(o_proj, "bias", None) is None:
                    o_proj.bias = nn.Parameter(delta_t, requires_grad=False)
                else:
                    o_proj.bias.add_(delta_t)
            else:
                bias_norms[li] = 0.0

            layers_touched.append(li)
            for hi in head_ids:
                folded_pairs.append((li, hi))

    return HeadFoldReport(
        strategy=strategy,
        heads_folded=folded_pairs,
        layers_modified=layers_touched,
        bias_norms_by_layer=bias_norms,
    )
