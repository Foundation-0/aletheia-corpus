"""Lohe Dynamical Anatomy scanner for pretrained transformers (Gates 2 & 7).

Measures depth-invariant relative residual perturbation ``||w_h|| / ||x||`` and
geodesic rotation angle ``dtheta_h = arctan(||w_perp|| / (||x|| + w_par))`` across
all attention heads, residual-stream radius growth ``||x_l||``, layer activation
Participation Ratio (PR), exact calibration mean write vectors for static
mean-bias folding, and analytical U(1) RoPE UV/IR band geometry.

Audit note (Gates 2 & 7, Opus Pass 1-2):
  * ``||w_h|| / ||x||`` and ``dtheta_h`` predict top-10% high-impact heads with
    AUC 0.75-0.90 across WikiText, ARC, and GSM8K under both zero- and mean-ablation.
  * The retired April 2026 BKT radial-cosine threshold scored near chance
    (AUC 0.44-0.64) on pre-LN transformers and is NOT used here.
"""

from __future__ import annotations

from dataclasses import dataclass, asdict
import json
import math
from pathlib import Path
import time
from typing import Any, Sequence

import torch
import torch.nn as nn

from coherence_llm.model_adapter import (
    ModelGeometrySpec,
    extract_linear_weight_out_in,
    get_attention_module,
    get_output_projection,
    get_transformer_layers,
    inspect_model,
)


@dataclass
class HeadAnatomy:
    """Per-head Lohe dynamical geometry measured over calibration tokens."""

    layer: int
    head: int
    rel_write_norm: float      # E[||w_h|| / ||x||] — primary audited importance observable
    dtheta: float              # E[arctan(||w_perp|| / (||x|| + w_par))]
    rel_tangent_norm: float    # E[||w_perp|| / ||x||]
    rel_radial_norm: float     # E[|w_par| / ||x||]
    write_norm: float          # E[||w_h||] (raw unnormalized norm, for reference only)
    radial_energy_frac: float  # E[(w_par)^2 / ||w_h||^2]
    signed_cos_rad: float      # E[(w_h . x_hat) / ||w_h||]
    radial_alpha: float        # Optimal scalar radial fold gain E[(w.x)/(x.x)]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass
class LayerAnatomy:
    """Per-layer residual-stream radius, tangent/radial split, and spectral PR."""

    layer: int
    mean_residual_norm: float
    tangent_energy_share: float
    radial_energy_share: float
    residual_pr: float  # Participation Ratio (tr G)^2 / tr(G^2) of centered residual states

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass
class LoheAnatomyReport:
    """Complete deterministic Lohe Anatomy scan output."""

    spec: ModelGeometrySpec
    heads: list[HeadAnatomy]
    layers: list[LayerAnatomy]
    num_tokens: int
    scan_seconds: float
    # Per-layer calibration mean writes [n_q, d_model] in float32 CPU (for mean-bias folding)
    mean_head_writes: dict[int, torch.Tensor] | None = None

    def rank_heads(
        self,
        metric: str = "rel_write_norm",
        *,
        ascending: bool = True,
        layers: Sequence[int] | None = None,
    ) -> list[HeadAnatomy]:
        """Return heads sorted by an audited anatomy metric.

        With ``ascending=True`` (default), lowest-impact heads come first
        (safest candidates for static mean-bias folding).
        """
        valid = {"rel_write_norm", "dtheta", "rel_tangent_norm", "rel_radial_norm", "write_norm"}
        if metric not in valid:
            raise ValueError(f"Unknown metric {metric!r}; expected one of {sorted(valid)}")
        layer_set = set(layers) if layers is not None else None
        pool = [h for h in self.heads if layer_set is None or h.layer in layer_set]
        return sorted(pool, key=lambda h: getattr(h, metric), reverse=not ascending)

    def head_matrix(self, metric: str = "rel_write_norm") -> torch.Tensor:
        """Return a [num_layers, num_attention_heads] float32 tensor of a head metric."""
        mat = torch.zeros(self.spec.num_layers, self.spec.num_attention_heads, dtype=torch.float32)
        for h in self.heads:
            mat[h.layer, h.head] = float(getattr(h, metric))
        return mat

    def summary(self) -> dict[str, Any]:
        """Compact executive summary of model geometry, radius growth, and radar recommendation."""
        if not self.layers:
            return {"spec": self.spec.to_dict(), "num_tokens": self.num_tokens}
        r0 = self.layers[0].mean_residual_norm
        r_last = self.layers[-1].mean_residual_norm
        kicks = [h.rel_write_norm for h in self.heads]
        kicks_sorted = sorted(kicks)
        n = len(kicks_sorted)
        return {
            "model_type": self.spec.model_type,
            "num_layers": self.spec.num_layers,
            "num_heads": self.spec.num_attention_heads,
            "num_kv_heads": self.spec.num_key_value_heads,
            "head_dim": self.spec.head_dim,
            "has_qk_norm": self.spec.has_qk_norm,
            "is_mla": self.spec.is_mla,
            "rope_ir_dims": self.spec.ir_dim_count,
            "rope_uv_dims": self.spec.uv_dim_count,
            "recommended_radar": self.spec.recommended_radar,
            "residual_norm_growth": round(r_last / max(r0, 1e-8), 3),
            "layer0_residual_norm": round(r0, 4),
            "last_layer_residual_norm": round(r_last, 4),
            "mean_residual_pr": round(sum(l.residual_pr for l in self.layers) / len(self.layers), 3),
            "head_rel_kick_min": round(kicks_sorted[0], 5) if n else 0.0,
            "head_rel_kick_median": round(kicks_sorted[n // 2], 5) if n else 0.0,
            "head_rel_kick_max": round(kicks_sorted[-1], 5) if n else 0.0,
            "num_tokens": self.num_tokens,
            "scan_seconds": round(self.scan_seconds, 3),
        }

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema": "coherence-llm-anatomy-v1",
            "spec": self.spec.to_dict(),
            "summary": self.summary(),
            "layers": [l.to_dict() for l in self.layers],
            "heads": [h.to_dict() for h in self.heads],
            "num_tokens": self.num_tokens,
            "scan_seconds": self.scan_seconds,
        }

    def to_json(self, path: str | Path) -> Path:
        p = Path(path)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps(self.to_dict(), indent=2))
        return p

    @classmethod
    def from_json(cls, path: str | Path) -> "LoheAnatomyReport":
        data = json.loads(Path(path).read_text())
        s = data["spec"]
        spec = ModelGeometrySpec(
            model_type=s["model_type"],
            num_layers=int(s["num_layers"]),
            hidden_size=int(s["hidden_size"]),
            num_attention_heads=int(s["num_attention_heads"]),
            num_key_value_heads=int(s["num_key_value_heads"]),
            head_dim=int(s["head_dim"]),
            num_kv_groups=int(s["num_kv_groups"]),
            has_qk_norm=bool(s["has_qk_norm"]),
            has_rope=bool(s["has_rope"]),
            is_mla=bool(s["is_mla"]),
            rope_theta=float(s["rope_theta"]),
            rotary_dim=int(s["rotary_dim"]),
            block_size=int(s["block_size"]),
            ir_dim_count=int(s["ir_dim_count"]),
            uv_dim_count=int(s["uv_dim_count"]),
            recommended_radar=str(s["recommended_radar"]),
            global_layer_indices=tuple(int(i) for i in s["global_layer_indices"]),
            sliding_layer_indices=tuple(int(i) for i in s["sliding_layer_indices"]),
        )
        return cls(
            spec=spec,
            heads=[HeadAnatomy(**h) for h in data["heads"]],
            layers=[LayerAnatomy(**l) for l in data["layers"]],
            num_tokens=int(data["num_tokens"]),
            scan_seconds=float(data["scan_seconds"]),
            mean_head_writes=None,
        )


def _compute_participation_ratio(samples: list[torch.Tensor]) -> float:
    """Exact spectral Participation Ratio PR(C) = (tr C)^2 / tr(C^2) of centered states."""
    if not samples:
        return 0.0
    X = torch.cat(samples, dim=0).float()  # [N, D]
    if X.shape[0] < 2:
        return 1.0
    Xc = X - X.mean(dim=0, keepdim=True)
    # Use Gram matrix if N < D, covariance if D <= N (both have identical nonzero eigenvalues)
    if Xc.shape[0] <= Xc.shape[1]:
        G = Xc @ Xc.T
    else:
        G = Xc.T @ Xc
    tr = float(torch.trace(G).item())
    tr2 = float((G * G).sum().item())
    if tr2 <= 1e-18:
        return 1.0
    return float((tr * tr) / tr2)


def _prepare_input_ids(
    inputs: torch.Tensor | Sequence[str],
    *,
    tokenizer: Any | None = None,
    max_length: int = 128,
) -> torch.Tensor:
    if isinstance(inputs, torch.Tensor):
        if inputs.ndim == 1:
            return inputs.unsqueeze(0).long()
        if inputs.ndim == 2:
            return inputs.long()
        raise ValueError(f"Expected 1D or 2D token tensor, got shape {tuple(inputs.shape)}")
    if tokenizer is None:
        raise ValueError("A tokenizer must be provided when scanning raw text strings.")
    texts = [t for t in inputs if isinstance(t, str) and t.strip()]
    if not texts:
        raise ValueError("Calibration text list is empty.")
    if getattr(tokenizer, "pad_token_id", None) is None and getattr(tokenizer, "eos_token", None) is not None:
        tokenizer.pad_token = tokenizer.eos_token
    enc = tokenizer(
        texts,
        return_tensors="pt",
        padding=True,
        truncation=True,
        max_length=max_length,
    )
    return enc["input_ids"].long()


def scan(
    model: nn.Module,
    inputs: torch.Tensor | Sequence[str],
    *,
    tokenizer: Any | None = None,
    block_size: int = 32,
    max_length: int = 128,
    batch_size: int = 4,
    device: torch.device | str | None = None,
    pr_max_tokens: int = 512,
) -> LoheAnatomyReport:
    """Run a single-pass deterministic Lohe Dynamical Anatomy scan on any HuggingFace CausalLM.

    Measures:
      1. Depth-invariant relative residual kick ``||w_h|| / ||x||`` and geodesic angle ``dtheta_h``
         for every attention head (Gates 2 & 7).
      2. Exact per-head calibration mean write vectors ``E[w_h]`` (for static mean-bias folding).
      3. Per-layer residual stream radius ``E[||x_l||]``, tangent/radial write split, and
         spectral Participation Ratio ``PR(C_l)``.
      4. Analytical RoPE UV/IR dimension split and recommended virtual-memory radar mode.
    """
    t0 = time.perf_counter()
    spec = inspect_model(model, block_size=block_size)
    layers = get_transformer_layers(model)
    cal_ids = _prepare_input_ids(inputs, tokenizer=tokenizer, max_length=max_length)

    if device is None:
        try:
            dev = next(model.parameters()).device
        except StopIteration:
            dev = torch.device("cpu")
    else:
        dev = torch.device(device)

    n_layers = spec.num_layers
    n_q = spec.num_attention_heads
    d_h = spec.head_dim
    d_model = spec.hidden_size

    cur_x: dict[int, torch.Tensor] = {}
    pr_samples: dict[int, list[torch.Tensor]] = {li: [] for li in range(n_layers)}
    pr_counts: dict[int, int] = {li: 0 for li in range(n_layers)}

    # Per-head accumulators
    h_acc: dict[tuple[int, int], dict[str, float]] = {}
    mean_write_sum: dict[int, torch.Tensor] = {
        li: torch.zeros(n_q, d_model, dtype=torch.float64) for li in range(n_layers)
    }
    layer_acc: dict[int, dict[str, float]] = {
        li: {"tan_sq": 0.0, "rad_sq": 0.0, "x_norm": 0.0, "n": 0.0} for li in range(n_layers)
    }

    hooks: list[Any] = []
    for li, layer in enumerate(layers):
        attn = get_attention_module(layer)
        o_proj = get_output_projection(attn)

        def _make_pre(l_idx: int):
            def _hook(_mod: nn.Module, inp: tuple[Any, ...]) -> None:
                x = inp[0].detach()
                cur_x[l_idx] = x
                if pr_counts[l_idx] < pr_max_tokens:
                    flat = x.reshape(-1, x.shape[-1]).float().cpu()
                    take = min(flat.shape[0], pr_max_tokens - pr_counts[l_idx])
                    pr_samples[l_idx].append(flat[:take])
                    pr_counts[l_idx] += take

            return _hook

        def _make_o_pre(l_idx: int, o_mod: nn.Module):
            def _hook(_mod: nn.Module, inp: tuple[Any, ...]) -> None:
                h_in = inp[0].detach().float()  # [B, T, n_q * d_h]
                B_sz, T_sz, flat_dim = h_in.shape
                if flat_dim != n_q * d_h:
                    # Handle architectures where o_proj input dim differs (e.g. partial head dim)
                    eff_dh = flat_dim // n_q
                else:
                    eff_dh = d_h

                W = extract_linear_weight_out_in(o_mod).to(device=h_in.device)  # [d_model, n_q * eff_dh]
                W_h = W.view(W.shape[0], n_q, eff_dh)
                xv = h_in.view(B_sz, T_sz, n_q, eff_dh)
                w_heads = torch.einsum("btnh,dnh->btnd", xv, W_h)  # [B, T, n_q, d_model]

                xf = cur_x[l_idx].float()
                xn = xf.norm(dim=-1, keepdim=True).clamp_min(1e-8)  # [B, T, 1]
                xh = xf / xn
                wn = w_heads.norm(dim=-1).clamp_min(1e-8)  # [B, T, n_q]
                wdx = torch.einsum("btnd,btd->btn", w_heads, xh)  # signed radial component
                wperp = (w_heads.pow(2).sum(dim=-1) - wdx.pow(2)).clamp_min(0.0).sqrt()

                cos_r = wdx / wn
                dth = torch.atan2(wperp, (xn + wdx).clamp_min(1e-6))
                rel_w = wn / xn
                rel_t = wperp / xn
                rel_r = wdx.abs() / xn

                alpha_num = torch.einsum("btnd,btd->n", w_heads, xf)
                alpha_den = float(xf.pow(2).sum().item()) + 1e-12

                # Accumulate exact calibration mean writes on CPU float64 (move to CPU before float64 for Apple Silicon MPS)
                mean_write_sum[l_idx] += w_heads.sum(dim=(0, 1)).detach().cpu().to(dtype=torch.float64)

                # Layer total attention write tangent vs radial energy
                w_tot = w_heads.sum(dim=2)
                wt_rad = (w_tot * xh).sum(dim=-1)
                wt_tan_sq = (w_tot.pow(2).sum(dim=-1) - wt_rad.pow(2)).clamp_min(0.0)
                la = layer_acc[l_idx]
                la["tan_sq"] += float(wt_tan_sq.sum().item())
                la["rad_sq"] += float(wt_rad.pow(2).sum().item())
                la["x_norm"] += float(xn.sum().item())
                la["n"] += float(B_sz * T_sz)

                nt = float(B_sz * T_sz)
                rel_w_s = rel_w.sum(dim=(0, 1)).cpu()
                dth_s = dth.sum(dim=(0, 1)).cpu()
                rel_t_s = rel_t.sum(dim=(0, 1)).cpu()
                rel_r_s = rel_r.sum(dim=(0, 1)).cpu()
                wn_s = wn.sum(dim=(0, 1)).cpu()
                rad_ef_s = (wdx.pow(2) / wn.pow(2)).sum(dim=(0, 1)).cpu()
                cos_s = cos_r.sum(dim=(0, 1)).cpu()
                alpha_n_cpu = alpha_num.cpu()

                for hi in range(n_q):
                    key = (l_idx, hi)
                    if key not in h_acc:
                        h_acc[key] = {
                            "rel_write_norm": 0.0,
                            "dtheta": 0.0,
                            "rel_tangent_norm": 0.0,
                            "rel_radial_norm": 0.0,
                            "write_norm": 0.0,
                            "radial_energy_frac": 0.0,
                            "signed_cos_rad": 0.0,
                            "alpha_num": 0.0,
                            "alpha_den": 0.0,
                            "n": 0.0,
                        }
                    d = h_acc[key]
                    d["rel_write_norm"] += float(rel_w_s[hi].item())
                    d["dtheta"] += float(dth_s[hi].item())
                    d["rel_tangent_norm"] += float(rel_t_s[hi].item())
                    d["rel_radial_norm"] += float(rel_r_s[hi].item())
                    d["write_norm"] += float(wn_s[hi].item())
                    d["radial_energy_frac"] += float(rad_ef_s[hi].item())
                    d["signed_cos_rad"] += float(cos_s[hi].item())
                    d["alpha_num"] += float(alpha_n_cpu[hi].item())
                    d["alpha_den"] += alpha_den
                    d["n"] += nt

            return _hook

        hooks.append(layer.register_forward_pre_hook(_make_pre(li)))
        hooks.append(o_proj.register_forward_pre_hook(_make_o_pre(li, o_proj)))

    was_training = model.training
    model.eval()
    try:
        with torch.inference_mode():
            for i in range(0, cal_ids.shape[0], batch_size):
                batch = cal_ids[i : i + batch_size].to(dev)
                model(input_ids=batch, use_cache=False)
    finally:
        for hk in hooks:
            hk.remove()
        if was_training:
            model.train()

    head_rows: list[HeadAnatomy] = []
    for li in range(n_layers):
        for hi in range(n_q):
            d = h_acc[(li, hi)]
            n = max(d["n"], 1.0)
            head_rows.append(
                HeadAnatomy(
                    layer=li,
                    head=hi,
                    rel_write_norm=d["rel_write_norm"] / n,
                    dtheta=d["dtheta"] / n,
                    rel_tangent_norm=d["rel_tangent_norm"] / n,
                    rel_radial_norm=d["rel_radial_norm"] / n,
                    write_norm=d["write_norm"] / n,
                    radial_energy_frac=d["radial_energy_frac"] / n,
                    signed_cos_rad=d["signed_cos_rad"] / n,
                    radial_alpha=d["alpha_num"] / max(d["alpha_den"], 1e-12),
                )
            )

    layer_rows: list[LayerAnatomy] = []
    mean_writes_out: dict[int, torch.Tensor] = {}
    total_tokens = int(round(layer_acc[0]["n"])) if n_layers > 0 else 0
    for li in range(n_layers):
        la = layer_acc[li]
        n = max(la["n"], 1.0)
        tot_e = la["tan_sq"] + la["rad_sq"] + 1e-12
        layer_rows.append(
            LayerAnatomy(
                layer=li,
                mean_residual_norm=la["x_norm"] / n,
                tangent_energy_share=la["tan_sq"] / tot_e,
                radial_energy_share=la["rad_sq"] / tot_e,
                residual_pr=_compute_participation_ratio(pr_samples[li]),
            )
        )
        mean_writes_out[li] = (mean_write_sum[li] / n).float()

    return LoheAnatomyReport(
        spec=spec,
        heads=head_rows,
        layers=layer_rows,
        num_tokens=total_tokens,
        scan_seconds=time.perf_counter() - t0,
        mean_head_writes=mean_writes_out,
    )
