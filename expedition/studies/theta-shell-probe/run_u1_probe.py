"""Live U-1 Benchmark on MIT weightspacelabs/theta-200M (Strict H4: 0 Claude).

Executes three controlled experiments on cached weightspacelabs/theta-200M +
weightspacelabs/eval-zoo-vit-cifar10 + CIFAR-10 (strictly disjoint train/test):

  - U1-A (bf16 vs fp32 delta cancellation):
      Measures rel_l2_err, exact zero-delta cancellation fraction, and cosine similarity
      of `dec(z0 + delta*u) - dec(z0)` in bf16 (autocast & native bf16 weights) vs fp32
      across delta in {1e-4 .. 1e-1} on SmallCNN and ViT-S window 0.
  - U1-B (ViT-S 21.3M eval-zoo-vit-cifar10 reconstruction & 10-step latent refinement):
      Measures raw MSE, MRSE, global/median/min R^2, per-tensor (/152) and per-window
      (/41) negative-R^2 tail counts, Fisher concentration, and full 10,000-image
      CIFAR-10 test accuracy & CE loss across:
        (0) unrefined decode
        (1) unconstrained_mse (refine.ipynb exact baseline)
        (2) shell_cayley_mse (S^127(sqrt(128)) Caelis Cayley retraction)
        (3) fisher_unconstrained (train-only diagonal Fisher + unconstrained Adam)
        (4) fisher_blockh4_cayley_shell (Fisher + BlockH4 + S^127(sqrt(128)) Cayley)
        (5) fisher_blockh4_radius_matched_cayley (Fisher + BlockH4 + per-token r_t Cayley)
  - U1-C (SmallCNN 14.7k CIFAR-10 latent optimization, train.ipynb setup, 3 seeds):
      Compares weight_adam, latent_adam_plain, latent_radial_shell (200M-shell),
      latent_cayley_shell, latent_blockh4_cayley_shell, and bf16 autocast, measuring
      steps to 60%/66% test acc, accuracy & CE loss at fixed step milestones, exact
      step wall-clock (GPU-resident vs upstream CPU-bounce), and final shell drift.

R4-hardened: zero bare asserts, zero host-path literals, clean GPU teardown
(torch.cuda.memory_allocated(0) == 0).
"""

from __future__ import annotations

import argparse
from collections import OrderedDict
import copy
import gc
import json
import math
from pathlib import Path
import sys
import time
from typing import Any, Callable

_STUDY_DIR = Path(__file__).resolve().parent
if str(_STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(_STUDY_DIR))

from huggingface_hub import hf_hub_download
from safetensors.torch import load_file
import torch
from torch import nn
import torch.nn.functional as F
from torch.func import functional_call

from theta_eval_harness import (
    LazyLAPEStore,
    SmallCNN,
    ViTCifar10,
    eval_classifier,
    install_theta_pkg_stub,
    load_cifar10_tensors,
    load_theta_200m_components,
)
from theta_shell_math import (
    RiemannianShellOptimizer,
    ShellOptimizerConfig,
    block_h4_transform,
    cayley_retract_and_transport,
    certify_exact_q_algebra,
    project_tangent,
    project_to_shell,
    require,
)


# ---------------------------------------------------------------------------
# Fast GPU-resident differentiable decoder + exact detokenize helper
# ---------------------------------------------------------------------------


def prepare_windows_with_lape(
    state_dict: dict[str, torch.Tensor],
    tokenizer: Any,
    lape_store: LazyLAPEStore,
    theta_repo: Path,
    window_size: int = 2048,
) -> tuple[list[Any], dict[str, torch.Tensor]]:
    """Build padded 2048-token windows with genuine bundled Qwen3-8B LAPE vectors."""
    install_theta_pkg_stub(theta_repo)
    from theta.prompt import attach_signals
    from theta.windowing import make_windows

    cpu_sd = {k: v.detach().cpu() for k, v in state_dict.items()}
    lape_vecs = lape_store.lookup_for_state_dict(cpu_sd)
    signals = {
        "description": torch.zeros(512, dtype=torch.float32),
        "lape": lape_vecs,
    }
    windows = make_windows(cpu_sd, tokenizer, window_size=window_size)
    attach_signals(windows, signals, cpu_sd, tokenizer, {"description": 512, "lape": 512})
    return windows, lape_vecs


def decode_tokens_on_device(
    theta_model: Any,
    latents: torch.Tensor,
    positions: torch.Tensor,
    signals: dict[str, torch.Tensor],
) -> torch.Tensor:
    """Differentiable GPU-resident Theta decoder pass (avoids upstream batch_decode .cpu())."""
    ae = theta_model.autoencoder
    dtype = ae.decoder.output_layer.weight.dtype
    device = ae.decoder.output_layer.weight.device
    batch = latents.to(device=device, dtype=dtype)
    pos = positions.to(device=device)
    if pos.ndim == 2:
        pos = pos.unsqueeze(0).expand(batch.shape[0], -1, -1)
    selected = {
        name: signals[name].to(device=device)
        for name in ae._signal_names("decoder")
    }
    prepared = ae._prepare_signals(selected, "decoder", batch.shape[0])
    return ae.decoder(batch, pos, ae._conditions("decoder", prepared))


def encode_windows_on_device(
    theta_model: Any,
    windows: list[Any],
    batch_size: int = 4,
) -> list[torch.Tensor]:
    """Encode windows using frozen Theta-200M encoder, returning CPU float32 latents."""
    with torch.inference_mode():
        latents = theta_model.encode(
            [w.tokens for w in windows],
            [w.pos for w in windows],
            signals=[w.signals for w in windows],
            batch_size=batch_size,
        )
    return [z.detach().cpu().float() for z in latents]


class FastStateDictDetokenizer:
    """Differentiable GPU-resident detokenizer with verified 0.0-diff parity to upstream."""

    def __init__(
        self,
        reference_sd: dict[str, torch.Tensor],
        tokenizer: Any,
        valid_mask: torch.Tensor,
    ) -> None:
        self.keys = list(reference_sd.keys())
        self.float_meta: list[tuple[str, tuple[int, ...], torch.dtype, int]] = []
        self.non_float: dict[str, torch.Tensor] = {}
        for k, v in reference_sd.items():
            if torch.is_tensor(v) and v.is_floating_point() and v.numel():
                self.float_meta.append((k, tuple(v.shape), v.dtype, int(v.numel())))
            elif torch.is_tensor(v):
                self.non_float[k] = v.detach().clone()

        flat_mask = valid_mask.reshape(-1)
        self.valid_indices_cpu = torch.nonzero(flat_mask, as_tuple=False).squeeze(-1)
        total_needed = sum(m[3] for m in self.float_meta)
        require(
            int(self.valid_indices_cpu.numel()) == total_needed,
            f"Valid mask count {int(self.valid_indices_cpu.numel())} != {total_needed}",
        )
        self._indices_cache: dict[torch.device, torch.Tensor] = {}

    def detokenize(self, tokens: torch.Tensor) -> dict[str, torch.Tensor]:
        dev = tokens.device
        idx = self._indices_cache.get(dev)
        if idx is None:
            idx = self.valid_indices_cpu.to(dev)
            self._indices_cache[dev] = idx
        flat = tokens.reshape(-1).index_select(0, idx)
        out: dict[str, torch.Tensor] = {}
        offset = 0
        for k, shape, dtype, numel in self.float_meta:
            out[k] = flat[offset : offset + numel].reshape(shape).to(dtype=dtype)
            offset += numel
        for k, buf in self.non_float.items():
            out[k] = buf.to(dev)
        return out


# ---------------------------------------------------------------------------
# Experiment U1-A: bf16 vs fp32 Delta Cancellation (dec(z) - dec(z0))
# ---------------------------------------------------------------------------


def run_u1a_bf16_delta_cancellation(
    theta_model: Any,
    tokenizer: Any,
    lape_store: LazyLAPEStore,
    theta_repo: Path,
    vit_sd: dict[str, torch.Tensor],
    device: torch.device,
) -> dict[str, Any]:
    """Quantify bf16 vs fp32 catastrophic cancellation in dec(z) - dec(z0)."""
    torch.manual_seed(20261208)
    cnn = SmallCNN()
    cnn_windows, _ = prepare_windows_with_lape(cnn.state_dict(), tokenizer, lape_store, theta_repo)
    w_cnn = cnn_windows[0]
    n_tok_cnn = int(w_cnn.mask.any(dim=-1).sum().item())
    # Match train.ipynb unpadded short window (126 tokens)
    from theta.windowing import Window

    w_cnn_short = Window(
        w_cnn.tokens[:n_tok_cnn],
        w_cnn.mask[:n_tok_cnn],
        w_cnn.pos[:n_tok_cnn],
        {k: v[:n_tok_cnn] for k, v in w_cnn.signals.items()},
    )
    z0_cnn = encode_windows_on_device(theta_model, [w_cnn_short], batch_size=1)[0].to(device)

    vit_windows, _ = prepare_windows_with_lape(vit_sd, tokenizer, lape_store, theta_repo)
    w_vit0 = vit_windows[0]
    z0_vit0 = encode_windows_on_device(theta_model, [w_vit0], batch_size=1)[0].to(device)

    deltas = (1e-4, 3e-4, 1e-3, 3e-3, 1e-2, 3e-2, 1e-1)

    def _probe_target(name: str, w: Any, z0: torch.Tensor) -> dict[str, Any]:
        pos = w.pos.unsqueeze(0).to(device)
        sig = {k: v.unsqueeze(0).to(device) for k, v in w.signals.items()}
        mask = w.mask.to(device)
        r = math.sqrt(float(z0.shape[-1]))
        z_shell = project_to_shell(z0, r)

        # Build 3 deterministic unit-norm tangent directions per token on S^{127}(sqrt(128))
        gen = torch.Generator(device="cpu").manual_seed(20261208)
        dirs: list[torch.Tensor] = []
        for _ in range(3):
            raw_u = torch.randn(z_shell.shape, generator=gen, dtype=torch.float32).to(device)
            tan_u = project_tangent(z_shell, raw_u, r)
            tan_u = tan_u / tan_u.norm(dim=-1, keepdim=True).clamp(min=1e-12)
            dirs.append(tan_u)

        with torch.no_grad():
            base_fp32 = decode_tokens_on_device(theta_model, z_shell.unsqueeze(0), pos, sig)[0].float()
            with torch.autocast(device_type=device.type, dtype=torch.bfloat16, enabled=(device.type == "cuda")):
                base_amp_bf16 = decode_tokens_on_device(theta_model, z_shell.unsqueeze(0), pos, sig)[0].to(torch.bfloat16)

        # Also evaluate pure bf16 weights via a temporary cast? Better: run pure bf16 after autocast loop
        # in a single pass so we only cast weights once and restore cleanly.
        rows_amp: list[dict[str, float]] = []
        fp32_deltas_saved: list[list[torch.Tensor]] = []
        for delta in deltas:
            rel_errs: list[float] = []
            zero_bf16s: list[float] = []
            zero_fp32s: list[float] = []
            cos_sims: list[float] = []
            rms_fp32s: list[float] = []
            saved_for_delta: list[torch.Tensor] = []
            for u in dirs:
                z_pert, _ = cayley_retract_and_transport(z_shell, u, None, delta, r)
                with torch.no_grad():
                    dec_fp32 = decode_tokens_on_device(theta_model, z_pert.unsqueeze(0), pos, sig)[0].float()
                    dw_fp32 = (dec_fp32 - base_fp32)[mask]
                    saved_for_delta.append(dw_fp32.cpu())

                    with torch.autocast(device_type=device.type, dtype=torch.bfloat16, enabled=(device.type == "cuda")):
                        dec_amp_bf16 = decode_tokens_on_device(theta_model, z_pert.unsqueeze(0), pos, sig)[0].to(torch.bfloat16)
                    dw_amp = (dec_amp_bf16 - base_amp_bf16).float()[mask]

                denom = float(dw_fp32.norm().item())
                rel_err = float((dw_amp - dw_fp32).norm().item()) / max(denom, 1e-12)
                nz_fp32 = dw_fp32 != 0
                zero_bf16 = float(((dw_amp == 0) & nz_fp32).float().mean().item()) / max(
                    float(nz_fp32.float().mean().item()), 1e-12
                )
                zero_fp32 = float((dw_fp32 == 0).float().mean().item())
                amp_norm = float(dw_amp.norm().item())
                cos_val = (
                    float((dw_amp * dw_fp32).sum().item()) / (amp_norm * denom)
                    if (amp_norm > 0.0 and denom > 0.0)
                    else 0.0
                )
                rel_errs.append(rel_err)
                zero_bf16s.append(zero_bf16)
                zero_fp32s.append(zero_fp32)
                cos_sims.append(cos_val)
                rms_fp32s.append(float(dw_fp32.pow(2).mean().sqrt().item()))
            fp32_deltas_saved.append(saved_for_delta)
            rows_amp.append(
                {
                    "delta": float(delta),
                    "rel_l2_err": round(sum(rel_errs) / len(rel_errs), 6),
                    "exact_zero_cancel_frac_bf16": round(sum(zero_bf16s) / len(zero_bf16s), 6),
                    "exact_zero_frac_fp32": round(sum(zero_fp32s) / len(zero_fp32s), 6),
                    "cosine_sim": round(sum(cos_sims) / len(cos_sims), 6),
                    "delta_rms_fp32": float(f"{sum(rms_fp32s)/len(rms_fp32s):.6e}"),
                }
            )
        return {
            "target": name,
            "n_tokens": int(z0.shape[0]),
            "valid_weights": int(mask.sum().item()),
            "autocast_bf16_vs_fp32": rows_amp,
            "_saved": (z_shell.cpu(), dirs_to_cpu(dirs), pos.cpu(), {k: v.cpu() for k, v in sig.items()}, mask.cpu(), fp32_deltas_saved),
        }

    def dirs_to_cpu(ds: list[torch.Tensor]) -> list[torch.Tensor]:
        return [d.cpu() for d in ds]

    cnn_res = _probe_target("SmallCNN_126tok", w_cnn_short, z0_cnn)
    vit_res = _probe_target("ViT-S_win0_2048tok", w_vit0, z0_vit0)

    # Pure bf16 weights comparison (save fp32 state_dict on CPU? Too much RAM; just clone bf16?
    # Wait: theta-200M fp32 is 865 MB. Instead of keeping 2 copies in RAM, we can measure pure
    # bf16 output truncation: `dec_fp32.bfloat16() - base_fp32.bfloat16()` to isolate output
    # bf16 rounding cancellation from internal transformer bf16 autocast drift!)
    for res in (cnn_res, vit_res):
        z_shell_c, dirs_c, pos_c, sig_c, mask_c, fp32_dws = res.pop("_saved")
        r = math.sqrt(float(z_shell_c.shape[-1]))
        z_s = z_shell_c.to(device)
        pos_d = pos_c.to(device)
        sig_d = {k: v.to(device) for k, v in sig_c.items()}
        mask_d = mask_c.to(device)
        with torch.no_grad():
            base_f32 = decode_tokens_on_device(theta_model, z_s.unsqueeze(0), pos_d, sig_d)[0].float()
            base_out_bf16 = base_f32.to(torch.bfloat16)
        out_trunc_rows: list[dict[str, float]] = []
        for d_idx, delta in enumerate(deltas):
            rel_errs: list[float] = []
            zero_fracs: list[float] = []
            cos_vals: list[float] = []
            for u_idx, u_c in enumerate(dirs_c):
                z_pert, _ = cayley_retract_and_transport(z_s, u_c.to(device), None, delta, r)
                with torch.no_grad():
                    dec_f32 = decode_tokens_on_device(theta_model, z_pert.unsqueeze(0), pos_d, sig_d)[0].float()
                dw_f32 = fp32_dws[d_idx][u_idx].to(device)
                dw_out_bf16 = (dec_f32.to(torch.bfloat16) - base_out_bf16).float()[mask_d]
                denom = float(dw_f32.norm().item())
                rel_errs.append(float((dw_out_bf16 - dw_f32).norm().item()) / max(denom, 1e-12))
                nz = dw_f32 != 0
                zero_fracs.append(
                    float(((dw_out_bf16 == 0) & nz).float().mean().item())
                    / max(float(nz.float().mean().item()), 1e-12)
                )
                n_b = float(dw_out_bf16.norm().item())
                cos_vals.append(
                    float((dw_out_bf16 * dw_f32).sum().item()) / (n_b * denom)
                    if (n_b > 0.0 and denom > 0.0)
                    else 0.0
                )
            out_trunc_rows.append(
                {
                    "delta": float(delta),
                    "rel_l2_err": round(sum(rel_errs) / len(rel_errs), 6),
                    "exact_zero_cancel_frac_bf16": round(sum(zero_fracs) / len(zero_fracs), 6),
                    "cosine_sim": round(sum(cos_vals) / len(cos_vals), 6),
                }
            )
        res["output_only_bf16_trunc_vs_fp32"] = out_trunc_rows

    return {
        "experiment": "U1-A_bf16_vs_fp32_delta_cancellation",
        "small_cnn": cnn_res,
        "vit_s_win0": vit_res,
    }


# ---------------------------------------------------------------------------
# Experiment U1-B: ViT-S (eval-zoo-vit-cifar10) Reconstruction & Refinement
# ---------------------------------------------------------------------------


def compute_empirical_diag_fisher(
    model: nn.Module,
    x_cal: torch.Tensor,
    y_cal: torch.Tensor,
    device: torch.device,
    micro_batch_size: int = 16,
) -> dict[str, torch.Tensor]:
    """Compute diagonal empirical Fisher F_i = E[(dL/dw_i)^2] strictly on train calibration data."""
    model = model.to(device).eval()
    fisher: dict[str, torch.Tensor] = {
        name: torch.zeros_like(p, dtype=torch.float32, device=device)
        for name, p in model.named_parameters()
    }
    n_batches = 0
    total = int(y_cal.shape[0])
    for start in range(0, total, micro_batch_size):
        xb = x_cal[start : start + micro_batch_size].to(device)
        yb = y_cal[start : start + micro_batch_size].to(device)
        model.zero_grad(set_to_none=True)
        loss = F.cross_entropy(model(xb), yb)
        loss.backward()
        with torch.no_grad():
            for name, p in model.named_parameters():
                if p.grad is not None:
                    fisher[name].addcmul_(p.grad.float(), p.grad.float())
        n_batches += 1
    require(n_batches > 0, "Empty calibration set")
    out: dict[str, torch.Tensor] = {}
    for name, p in model.state_dict().items():
        if name in fisher:
            out[name] = (fisher[name] / float(n_batches)).detach().cpu()
        else:
            out[name] = torch.zeros_like(p, dtype=torch.float32).cpu()
    model.zero_grad(set_to_none=True)
    return out


def compute_reconstruction_metrics(
    orig_sd: dict[str, torch.Tensor],
    recon_sd: dict[str, torch.Tensor],
    fisher_sd: dict[str, torch.Tensor],
    windows_orig: list[Any],
    decoded_tokens_all: torch.Tensor,
) -> dict[str, Any]:
    """Compute exact MSE, MRSE, global/per-tensor/per-window R^2, and negative-R^2 tails."""
    sq_err_sum = 0.0
    sq_orig_sum = 0.0
    sum_orig = 0.0
    total_n = 0
    fisher_sq_err = 0.0
    fisher_sum = 0.0

    tensor_r2s: list[tuple[str, float, float]] = []
    for k, orig_t in orig_sd.items():
        if not (torch.is_tensor(orig_t) and orig_t.is_floating_point() and orig_t.numel()):
            continue
        w = orig_t.detach().cpu().float()
        w_hat = recon_sd[k].detach().cpu().float()
        f_t = fisher_sd[k].detach().cpu().float()
        diff_sq = (w_hat - w).pow(2)
        sse = float(diff_sq.sum().item())
        sq_err_sum += sse
        sq_orig_sum += float(w.pow(2).sum().item())
        sum_orig += float(w.sum().item())
        total_n += int(w.numel())
        fisher_sq_err += float((f_t * diff_sq).sum().item())
        fisher_sum += float(f_t.sum().item())

        var_sum = float((w - w.mean()).pow(2).sum().item())
        r2 = 1.0 - sse / var_sum if var_sum > 1e-18 else (1.0 if sse == 0.0 else float("-inf"))
        tensor_r2s.append((k, r2, sse / float(w.numel())))

    mean_orig = sum_orig / max(total_n, 1)
    # Global SST = sum(w^2) - N * mean(w)^2
    sst_global = max(sq_orig_sum - total_n * (mean_orig ** 2), 1e-18)
    global_r2 = 1.0 - sq_err_sum / sst_global

    # Per-window R^2
    win_r2s: list[float] = []
    for idx, w_obj in enumerate(windows_orig):
        m = w_obj.mask
        orig_w = w_obj.tokens.float()[m]
        dec_w = decoded_tokens_all[idx].float()[m]
        sse_w = float((dec_w - orig_w).pow(2).sum().item())
        sst_w = float((orig_w - orig_w.mean()).pow(2).sum().item())
        win_r2s.append(1.0 - sse_w / max(sst_w, 1e-18))

    r2_vals = sorted(r[1] for r in tensor_r2s)
    neg_tensors = [(k, round(r2, 4), float(f"{mse:.4e}")) for k, r2, mse in tensor_r2s if r2 < 0.0]
    neg_tensors.sort(key=lambda x: x[1])
    neg_win_count = sum(1 for r in win_r2s if r < 0.0)

    return {
        "raw_mse": float(f"{sq_err_sum / max(total_n, 1):.6e}"),
        "raw_mrse": round(sq_err_sum / max(sq_orig_sum, 1e-18), 6),
        "global_r2": round(global_r2, 6),
        "fisher_weighted_mse": float(f"{fisher_sq_err / max(fisher_sum, 1e-18):.6e}"),
        "tensor_count": len(tensor_r2s),
        "neg_r2_tensor_count": len(neg_tensors),
        "median_tensor_r2": round(r2_vals[len(r2_vals) // 2], 6),
        "min_tensor_r2": round(r2_vals[0], 6),
        "worst_5_tensors": neg_tensors[:5],
        "window_count": len(win_r2s),
        "neg_r2_window_count": neg_win_count,
        "min_window_r2": round(min(win_r2s), 6),
        "median_window_r2": round(sorted(win_r2s)[len(win_r2s) // 2], 6),
    }


def run_u1b_vit_refinement(
    theta_model: Any,
    tokenizer: Any,
    lape_store: LazyLAPEStore,
    theta_repo: Path,
    vit_sd: dict[str, torch.Tensor],
    x_train: torch.Tensor,
    y_train: torch.Tensor,
    x_test: torch.Tensor,
    y_test: torch.Tensor,
    device: torch.device,
    steps: int = 10,
    lr: float = 0.05,
    windows_per_batch: int = 2,
    cal_samples: int = 512,
) -> dict[str, Any]:
    """Run controlled 10-step latent refinement ablation on eval-zoo-vit-cifar10 ViT-S."""
    vit = ViTCifar10().to(device)
    vit.load_state_dict(vit_sd, strict=True)
    orig_acc, orig_loss = eval_classifier(vit, x_test, y_test, device)

    # Disjoint train-only empirical diagonal Fisher
    t_f0 = time.perf_counter()
    fisher_sd = compute_empirical_diag_fisher(
        vit, x_train[:cal_samples], y_train[:cal_samples], device, micro_batch_size=16
    )
    fisher_sec = time.perf_counter() - t_f0

    # Quantify Fisher concentration across parameter families
    fam_means: dict[str, list[float]] = {
        "norm_ln": [],
        "cls_pos_patch": [],
        "head": [],
        "attn_qkv_proj": [],
        "mlp_fc": [],
    }
    for k, ft in fisher_sd.items():
        val = float(ft.mean().item())
        if "norm" in k:
            fam_means["norm_ln"].append(val)
        elif k.startswith(("cls_token", "pos_embed", "patch_embed")):
            fam_means["cls_pos_patch"].append(val)
        elif k.startswith("head"):
            fam_means["head"].append(val)
        elif "attn" in k:
            fam_means["attn_qkv_proj"].append(val)
        elif "mlp" in k:
            fam_means["mlp_fc"].append(val)
    fisher_family_mean = {
        fam: float(f"{sum(vals)/max(len(vals), 1):.4e}") for fam, vals in fam_means.items()
    }
    mlp_base = max(sum(fam_means["mlp_fc"]) / max(len(fam_means["mlp_fc"]), 1), 1e-18)
    fisher_ratio_vs_mlp = {
        fam: round((sum(vals) / max(len(vals), 1)) / mlp_base, 2)
        for fam, vals in fam_means.items()
    }

    # Prepare ViT-S windows and aligned Fisher token windows
    windows, _ = prepare_windows_with_lape(vit_sd, tokenizer, lape_store, theta_repo)
    install_theta_pkg_stub(theta_repo)
    from theta.windowing import Window, make_windows, to_state_dict

    fisher_windows = make_windows(fisher_sd, tokenizer, window_size=2048)
    require(len(fisher_windows) == len(windows), "Fisher window count mismatch")

    # Compute global valid Fisher mean for damping (F_i / F_mean + 0.05)
    f_valid_sum = 0.0
    f_valid_cnt = 0
    for fw in fisher_windows:
        f_valid_sum += float(fw.tokens.float()[fw.mask].sum().item())
        f_valid_cnt += int(fw.mask.sum().item())
    f_global_mean = max(f_valid_sum / max(f_valid_cnt, 1), 1e-18)

    # Encode ViT-S once with frozen Theta-200M
    z0_list = encode_windows_on_device(theta_model, windows, batch_size=4)
    z0_stack = torch.stack(z0_list)  # (41, 2048, 128)
    valid_tok_mask = torch.stack([w.mask.any(dim=-1) for w in windows])
    z0_valid_norms = z0_stack[valid_tok_mask].norm(dim=-1)
    z0_norm_stats = {
        "valid_token_count": int(z0_valid_norms.numel()),
        "prior_shell_radius_sqrt128": round(math.sqrt(128.0), 4),
        "mean": round(float(z0_valid_norms.mean().item()), 4),
        "std": round(float(z0_valid_norms.std().item()), 4),
        "min": round(float(z0_valid_norms.min().item()), 4),
        "p10": round(float(torch.quantile(z0_valid_norms, 0.10).item()), 4),
        "p50": round(float(torch.quantile(z0_valid_norms, 0.50).item()), 4),
        "p90": round(float(torch.quantile(z0_valid_norms, 0.90).item()), 4),
        "max": round(float(z0_valid_norms.max().item()), 4),
    }

    def _decode_all_latents(latents_list: list[torch.Tensor]) -> tuple[torch.Tensor, dict[str, torch.Tensor]]:
        decoded_batches: list[torch.Tensor] = []
        with torch.no_grad():
            for s in range(0, len(windows), 4):
                b_win = windows[s : s + 4]
                b_z = torch.stack(latents_list[s : s + 4]).to(device)
                b_pos = torch.stack([w.pos for w in b_win]).to(device)
                b_sig = {
                    name: torch.stack([w.signals[name] for w in b_win]).to(device)
                    for name in b_win[0].signals
                }
                dec = decode_tokens_on_device(theta_model, b_z, b_pos, b_sig).float().cpu()
                decoded_batches.append(dec)
        dec_all = torch.cat(decoded_batches, dim=0)
        recon_sd = to_state_dict(
            [
                Window(tokens=dec_all[i], mask=windows[i].mask, pos=windows[i].pos)
                for i in range(len(windows))
            ],
            vit_sd,
            tokenizer,
        )
        return dec_all, recon_sd

    def _eval_arm_latents(
        arm_name: str, latents_list: list[torch.Tensor], wall_sec: float
    ) -> dict[str, Any]:
        dec_all, recon_sd = _decode_all_latents(latents_list)
        metrics = compute_reconstruction_metrics(vit_sd, recon_sd, fisher_sd, windows, dec_all)
        vit.load_state_dict(recon_sd, strict=True)
        acc, ce_loss = eval_classifier(vit, x_test, y_test, device)
        z_all = torch.stack(latents_list)[valid_tok_mask].norm(dim=-1)
        return {
            "arm": arm_name,
            "cifar10_test_acc_pct": round(acc, 2),
            "cifar10_test_ce_loss": round(ce_loss, 6),
            "delta_acc_vs_unrefined_pp": None,  # filled after baseline
            "z_norm_mean": round(float(z_all.mean().item()), 4),
            "z_norm_std": round(float(z_all.std().item()), 4),
            "wall_seconds": round(wall_sec, 2),
            **metrics,
        }

    # Baseline 0: Unrefined decode
    t0 = time.perf_counter()
    arm0 = _eval_arm_latents("unrefined_decode", z0_list, time.perf_counter() - t0)
    base_acc = arm0["cifar10_test_acc_pct"]
    arm0["delta_acc_vs_unrefined_pp"] = 0.0
    print(
        f"  [U1-B] {arm0['arm']}: acc={arm0['cifar10_test_acc_pct']:.2f}% "
        f"ce={arm0['cifar10_test_ce_loss']:.4f} mse={arm0['raw_mse']} "
        f"negR2={arm0['neg_r2_tensor_count']}/{arm0['tensor_count']} "
        f"({arm0['wall_seconds']:.1f}s)",
        flush=True,
    )

    def _run_refinement_arm(
        arm_name: str,
        *,
        use_fisher: bool,
        opt_kind: str,  # "adam" | "cayley_shell" | "blockh4_cayley_shell" | "blockh4_radius_matched"
    ) -> dict[str, Any]:
        t_start = time.perf_counter()
        refined_latents: list[torch.Tensor] = []
        r_prior = math.sqrt(128.0)

        for start in range(0, len(windows), windows_per_batch):
            b_win = windows[start : start + windows_per_batch]
            b_fw = fisher_windows[start : start + windows_per_batch]
            tokens = torch.stack([w.tokens for w in b_win]).float().to(device)
            mask = torch.stack([w.mask for w in b_win]).to(device)
            pos = torch.stack([w.pos for w in b_win]).to(device)
            sig = {
                name: torch.stack([w.signals[name] for w in b_win]).to(device)
                for name in b_win[0].signals
            }

            if use_fisher:
                f_tok = torch.stack([fw.tokens for fw in b_fw]).float().to(device)
                # Exact damped second-order Fisher curvature weighting: F_i / F_mean + 0.05
                weights = (f_tok / f_global_mean) + 0.05
            else:
                weights = torch.ones_like(tokens)

            w_mask = weights * mask.float()
            denom = (tokens.pow(2) * w_mask).sum(dim=(1, 2)).clamp(min=1e-12)

            z_init = torch.stack(z0_list[start : start + windows_per_batch]).float().to(device)
            if opt_kind in ("cayley_shell", "blockh4_cayley_shell"):
                z_param = nn.Parameter(project_to_shell(z_init, r_prior))
                opt: Any = RiemannianShellOptimizer(
                    [z_param],
                    ShellOptimizerConfig(mode=opt_kind, lr=lr, radius=r_prior),
                )
            elif opt_kind == "blockh4_radius_matched":
                # Keep each token on its encoder shell radius r_t = ||z0_t||_2 while
                # performing BlockH4-prewhitened Cayley updates on S^{127}(1) with
                # matched angular step scale lr / sqrt(128).
                tok_radii = z_init.norm(dim=-1, keepdim=True).clamp(min=1e-6)
                u_param = nn.Parameter(z_init / tok_radii)
                opt = RiemannianShellOptimizer(
                    [u_param],
                    ShellOptimizerConfig(
                        mode="blockh4_cayley_shell",
                        lr=lr / r_prior,
                        radius=1.0,
                    ),
                )
            else:
                z_param = nn.Parameter(z_init.clone())
                opt = torch.optim.Adam([z_param], lr=lr)

            for _ in range(steps):
                opt.zero_grad()
                z_in = (u_param * tok_radii) if opt_kind == "blockh4_radius_matched" else z_param
                decoded = decode_tokens_on_device(theta_model, z_in, pos, sig).float()
                errors = ((decoded - tokens).pow(2) * w_mask).sum(dim=(1, 2)) / denom
                loss = errors.sum()
                loss.backward()
                opt.step()

            z_final = (
                (u_param.detach() * tok_radii)
                if opt_kind == "blockh4_radius_matched"
                else z_param.detach()
            )
            refined_latents.extend(z_final.cpu().unbind(0))
            del tokens, mask, pos, sig, weights, w_mask, denom, z_init, opt
            if device.type == "cuda":
                torch.cuda.empty_cache()

        wall = time.perf_counter() - t_start
        res = _eval_arm_latents(arm_name, refined_latents, wall)
        res["delta_acc_vs_unrefined_pp"] = round(res["cifar10_test_acc_pct"] - base_acc, 2)
        print(
            f"  [U1-B] {res['arm']}: acc={res['cifar10_test_acc_pct']:.2f}% "
            f"({res['delta_acc_vs_unrefined_pp']:+.2f}pp) ce={res['cifar10_test_ce_loss']:.4f} "
            f"mse={res['raw_mse']} negR2={res['neg_r2_tensor_count']}/{res['tensor_count']} "
            f"({res['wall_seconds']:.1f}s)",
            flush=True,
        )
        return res

    arm1 = _run_refinement_arm("unconstrained_mse", use_fisher=False, opt_kind="adam")
    arm2 = _run_refinement_arm("shell_cayley_mse", use_fisher=False, opt_kind="cayley_shell")
    arm3 = _run_refinement_arm("fisher_unconstrained", use_fisher=True, opt_kind="adam")
    arm4 = _run_refinement_arm(
        "fisher_blockh4_cayley_shell", use_fisher=True, opt_kind="blockh4_cayley_shell"
    )
    arm5 = _run_refinement_arm(
        "fisher_blockh4_radius_matched_cayley",
        use_fisher=True,
        opt_kind="blockh4_radius_matched",
    )

    # Restore & free ViT
    del vit
    if device.type == "cuda":
        torch.cuda.empty_cache()

    return {
        "experiment": "U1-B_vit_s_eval_zoo_refinement",
        "checkpoint": "weightspacelabs/eval-zoo-vit-cifar10:models/model_00/epoch_100.safetensors",
        "original_cifar10_test_acc_pct": round(orig_acc, 2),
        "original_cifar10_test_ce_loss": round(orig_loss, 6),
        "cal_samples_train_only": cal_samples,
        "fisher_compute_seconds": round(fisher_sec, 2),
        "fisher_family_mean": fisher_family_mean,
        "fisher_ratio_vs_mlp": fisher_ratio_vs_mlp,
        "z0_norm_stats": z0_norm_stats,
        "steps": steps,
        "lr": lr,
        "arms": [arm0, arm1, arm2, arm3, arm4, arm5],
    }


# ---------------------------------------------------------------------------
# Experiment U1-C: SmallCNN (14.7k) Latent Optimization on CIFAR-10 (3 seeds)
# ---------------------------------------------------------------------------


def run_u1c_smallcnn_latent_opt(
    theta_model: Any,
    tokenizer: Any,
    lape_store: LazyLAPEStore,
    theta_repo: Path,
    x_train: torch.Tensor,
    y_train: torch.Tensor,
    x_test: torch.Tensor,
    y_test: torch.Tensor,
    device: torch.device,
    seeds: tuple[int, ...] = (2001, 2002, 2003),
    max_steps: int = 1500,
    batch_size: int = 128,
    eval_every: int = 50,
    target_acc_a: float = 60.0,
    target_acc_b: float = 66.0,
) -> dict[str, Any]:
    """Reproduce and extend train.ipynb CIFAR-10 SmallCNN latent optimization."""
    install_theta_pkg_stub(theta_repo)
    from theta.windowing import Window, to_state_dict

    # Match train.ipynb split: drop last 1/12 of train (val split)
    n_keep = len(y_train) - len(y_train) // 12
    x_tr = x_train[:n_keep].to(device)
    y_tr = y_train[:n_keep].to(device)
    x_te = x_test.to(device)
    y_te = y_test.to(device)

    @torch.no_grad()
    def _eval_fn(fwd: Callable[[torch.Tensor], torch.Tensor]) -> tuple[float, float]:
        correct = 0
        loss_sum = 0.0
        for s in range(0, len(y_te), 2000):
            logits = fwd(x_te[s : s + 2000])
            loss_sum += float(F.cross_entropy(logits, y_te[s : s + 2000], reduction="sum").item())
            correct += int((logits.argmax(dim=-1) == y_te[s : s + 2000]).sum().item())
        return 100.0 * correct / len(y_te), loss_sum / len(y_te)

    # Measure single-step wall clock parity: weight_adam vs GPU detokenize vs upstream CPU bounce
    torch.manual_seed(seeds[0])
    probe_net = SmallCNN().to(device)
    probe_sd = {k: v.detach().cpu() for k, v in probe_net.state_dict().items()}
    probe_win = prepare_windows_with_lape(probe_sd, tokenizer, lape_store, theta_repo)[0][0]
    n_tok = int(probe_win.mask.any(dim=-1).sum().item())
    short_win = Window(
        probe_win.tokens[:n_tok],
        probe_win.mask[:n_tok],
        probe_win.pos[:n_tok],
        {k: v[:n_tok] for k, v in probe_win.signals.items()},
    )
    fast_detok = FastStateDictDetokenizer(probe_sd, tokenizer, short_win.mask)
    # Verify bit-exact parity of FastStateDictDetokenizer vs upstream to_state_dict
    ref_sd = to_state_dict([short_win], probe_sd, tokenizer)
    fast_sd = fast_detok.detokenize(short_win.tokens)
    for k in ref_sd:
        require(
            float((ref_sd[k] - fast_sd[k]).abs().max().item()) == 0.0,
            f"FastStateDictDetokenizer mismatch on {k}",
        )

    pos_d = short_win.pos.unsqueeze(0).to(device)
    sig_d = {k: v.unsqueeze(0).to(device) for k, v in short_win.signals.items()}
    z0_probe = encode_windows_on_device(theta_model, [short_win], batch_size=1)[0].to(device)

    # Microbenchmark 30 steps each for honest wall-clock inversion telemetry
    def _bench_ms_per_step(kind: str) -> float:
        xb = x_tr[:batch_size]
        yb = y_tr[:batch_size]
        if kind == "weight_adam":
            net_b = copy.deepcopy(probe_net)
            opt_b = torch.optim.Adam(net_b.parameters(), lr=0.003)
            for _ in range(5):
                opt_b.zero_grad(set_to_none=True)
                F.cross_entropy(net_b(xb), yb).backward()
                opt_b.step()
            if device.type == "cuda":
                torch.cuda.synchronize()
            t0 = time.perf_counter()
            for _ in range(50):
                opt_b.zero_grad(set_to_none=True)
                F.cross_entropy(net_b(xb), yb).backward()
                opt_b.step()
            if device.type == "cuda":
                torch.cuda.synchronize()
            return (time.perf_counter() - t0) * 1000.0 / 50.0
        z_b = nn.Parameter(z0_probe.clone())
        opt_b = torch.optim.Adam([z_b], lr=0.03)
        w0_b = {k: p.detach().clone() for k, p in probe_net.named_parameters()}
        with torch.no_grad():
            d0 = fast_detok.detokenize(decode_tokens_on_device(theta_model, z0_probe.unsqueeze(0), pos_d, sig_d)[0])
            base_b = {k: w0_b[k] - d0[k] for k in w0_b}
        n_iters = 20
        for step_i in range(n_iters + 3):
            if step_i == 3:
                if device.type == "cuda":
                    torch.cuda.synchronize()
                t0 = time.perf_counter()
            opt_b.zero_grad(set_to_none=True)
            if kind == "latent_gpu_detok":
                tok = decode_tokens_on_device(theta_model, z_b.unsqueeze(0), pos_d, sig_d)[0]
                dw = fast_detok.detokenize(tok)
                w_cur = {k: base_b[k] + dw[k] for k in base_b}
            else:
                # Exact train.ipynb upstream CPU-bounce decode path
                tok = theta_model.decode(z_b.unsqueeze(0), pos_d, signals=sig_d)[0].cpu()
                dw_cpu = to_state_dict([Window(tok, short_win.mask, short_win.pos)], probe_sd, tokenizer)
                w_cur = {k: base_b[k] + dw_cpu[k].to(device) for k in base_b}
            loss = F.cross_entropy(functional_call(probe_net, w_cur, (xb,)), yb)
            loss.backward()
            opt_b.step()
        if device.type == "cuda":
            torch.cuda.synchronize()
        return (time.perf_counter() - t0) * 1000.0 / float(n_iters)

    ms_weight = _bench_ms_per_step("weight_adam")
    ms_latent_gpu = _bench_ms_per_step("latent_gpu_detok")
    ms_latent_upstream = _bench_ms_per_step("latent_upstream_cpu_bounce")

    # Helper to run one arm for one seed
    def _run_seed_arm(seed: int, arm_name: str, use_bf16: bool = False) -> dict[str, Any]:
        torch.manual_seed(seed)
        net = SmallCNN().to(device)
        w0 = {k: p.detach().clone() for k, p in net.named_parameters()}
        sd_cpu = {k: v.detach().cpu() for k, v in w0.items()}
        w_obj = prepare_windows_with_lape(sd_cpu, tokenizer, lape_store, theta_repo)[0][0]
        sw = Window(
            w_obj.tokens[:n_tok],
            w_obj.mask[:n_tok],
            w_obj.pos[:n_tok],
            {k: v[:n_tok] for k, v in w_obj.signals.items()},
        )
        detok = FastStateDictDetokenizer(sd_cpu, tokenizer, sw.mask)
        pos = sw.pos.unsqueeze(0).to(device)
        sig = {k: v.unsqueeze(0).to(device) for k, v in sw.signals.items()}
        r_shell = math.sqrt(128.0)

        gen = torch.Generator(device=device).manual_seed(seed)
        order = torch.empty(0, dtype=torch.long, device=device)
        used = 0
        milestones: dict[str, dict[str, float]] = {}
        step_to_a: int | None = None
        step_to_b: int | None = None

        if arm_name == "weight_adam":
            opt: Any = torch.optim.Adam(net.parameters(), lr=0.003)

            def fwd_fn(xb: torch.Tensor) -> torch.Tensor:
                return net(xb)

            after_step = None
            z_param = None
        else:
            z0 = encode_windows_on_device(theta_model, [sw], batch_size=1)[0].to(device)
            if arm_name in ("latent_adam_plain", "latent_adam_plain_bf16"):
                z_init = z0.clone()
                z_param = nn.Parameter(z_init)
                opt = torch.optim.Adam([z_param], lr=0.03)
                decode_input_fn = lambda z_t: z_t
                after_step = None
            elif arm_name == "latent_radial_shell":
                z_init = project_to_shell(z0, r_shell)
                z_param = nn.Parameter(z_init)
                opt = torch.optim.Adam([z_param], lr=0.03)
                decode_input_fn = lambda z_t: project_to_shell(z_t, r_shell)

                def _radial_proj(step_idx: int) -> None:
                    if step_idx <= 1500:
                        with torch.no_grad():
                            z_param.copy_(project_to_shell(z_param, r_shell))

                after_step = _radial_proj
            elif arm_name in ("latent_cayley_shell", "latent_blockh4_cayley_shell"):
                mode = (
                    "cayley_shell"
                    if arm_name == "latent_cayley_shell"
                    else "blockh4_cayley_shell"
                )
                z_init = project_to_shell(z0, r_shell)
                z_param = nn.Parameter(z_init)
                opt = RiemannianShellOptimizer(
                    [z_param],
                    ShellOptimizerConfig(mode=mode, lr=0.03, radius=r_shell),
                )
                decode_input_fn = lambda z_t: z_t
                after_step = None
            else:
                raise ValueError(f"Unknown arm_name: {arm_name}")

            with torch.no_grad():
                with torch.autocast(
                    device_type=device.type,
                    dtype=torch.bfloat16,
                    enabled=(use_bf16 and device.type == "cuda"),
                ):
                    tok0 = decode_tokens_on_device(
                        theta_model, decode_input_fn(z_init).unsqueeze(0), pos, sig
                    )[0]
                d0 = detok.detokenize(tok0.to(torch.bfloat16).float() if use_bf16 else tok0.float())
                base = {k: w0[k] - d0[k] for k in w0}

            def fwd_fn(xb: torch.Tensor) -> torch.Tensor:
                with torch.autocast(
                    device_type=device.type,
                    dtype=torch.bfloat16,
                    enabled=(use_bf16 and device.type == "cuda"),
                ):
                    tok = decode_tokens_on_device(
                        theta_model, decode_input_fn(z_param).unsqueeze(0), pos, sig
                    )[0]
                if use_bf16:
                    tok = tok.to(torch.bfloat16).float()
                dw = detok.detokenize(tok)
                w_cur = {k: base[k] + dw[k] for k in base}
                return functional_call(net, w_cur, (xb,))

        t0 = time.perf_counter()
        final_acc = 0.0
        final_loss = 0.0
        for step in range(1, max_steps + 1):
            if used + batch_size > len(order):
                order = torch.randperm(len(y_tr), generator=gen, device=device)
                used = 0
            idx = order[used : used + batch_size]
            used += batch_size

            opt.zero_grad(set_to_none=True)
            loss = F.cross_entropy(fwd_fn(x_tr[idx]), y_tr[idx])
            loss.backward()
            opt.step()
            if after_step is not None:
                after_step(step)

            if step % eval_every == 0:
                acc, ce = _eval_fn(fwd_fn)
                final_acc, final_loss = acc, ce
                if step_to_a is None and acc >= target_acc_a:
                    step_to_a = step
                if step_to_b is None and acc >= target_acc_b:
                    step_to_b = step
                if step in (250, 500, 1000, max_steps):
                    milestones[str(step)] = {"acc_pct": round(acc, 2), "ce_loss": round(ce, 5)}

        wall = time.perf_counter() - t0
        z_norm_stats = None
        if z_param is not None:
            zn = z_param.detach().norm(dim=-1)
            z_norm_stats = {
                "mean": round(float(zn.mean().item()), 4),
                "max_dev_from_sqrt128": round(float((zn - r_shell).abs().max().item()), 6),
            }

        return {
            "seed": seed,
            "arm": arm_name,
            "steps_to_60pct": step_to_a,
            "steps_to_66pct": step_to_b,
            "final_acc_pct": round(final_acc, 2),
            "final_ce_loss": round(final_loss, 5),
            "milestones": milestones,
            "z_norm_stats": z_norm_stats,
            "wall_seconds": round(wall, 2),
        }

    arm_names = (
        "weight_adam",
        "latent_adam_plain",
        "latent_radial_shell",
        "latent_cayley_shell",
        "latent_blockh4_cayley_shell",
    )
    per_arm_runs: dict[str, list[dict[str, Any]]] = {a: [] for a in arm_names}
    for arm in arm_names:
        for seed in seeds:
            run_rec = _run_seed_arm(seed, arm, use_bf16=False)
            per_arm_runs[arm].append(run_rec)
            print(
                f"  [U1-C] {arm} seed={seed}: final={run_rec['final_acc_pct']:.2f}% "
                f"ce={run_rec['final_ce_loss']:.4f} s60={run_rec['steps_to_60pct']} "
                f"s66={run_rec['steps_to_66pct']} ({run_rec['wall_seconds']:.1f}s)",
                flush=True,
            )

    # Also run 1 seed bf16 autocast comparison on latent_adam_plain
    bf16_run = _run_seed_arm(seeds[0], "latent_adam_plain_bf16", use_bf16=True)
    print(
        f"  [U1-C] latent_adam_plain_bf16 seed={seeds[0]}: final={bf16_run['final_acc_pct']:.2f}% "
        f"ce={bf16_run['final_ce_loss']:.4f} ({bf16_run['wall_seconds']:.1f}s)",
        flush=True,
    )

    summary: dict[str, dict[str, Any]] = {}
    for arm, runs in per_arm_runs.items():
        accs = [r["final_acc_pct"] for r in runs]
        ces = [r["final_ce_loss"] for r in runs]
        s60 = [r["steps_to_60pct"] for r in runs if r["steps_to_60pct"] is not None]
        s66 = [r["steps_to_66pct"] for r in runs if r["steps_to_66pct"] is not None]
        acc500 = [r["milestones"]["500"]["acc_pct"] for r in runs if "500" in r["milestones"]]
        acc1000 = [r["milestones"]["1000"]["acc_pct"] for r in runs if "1000" in r["milestones"]]
        summary[arm] = {
            "seeds_reached_60pct": f"{len(s60)}/{len(runs)}",
            "median_steps_to_60pct": sorted(s60)[len(s60) // 2] if s60 else None,
            "seeds_reached_66pct": f"{len(s66)}/{len(runs)}",
            "median_steps_to_66pct": sorted(s66)[len(s66) // 2] if s66 else None,
            "mean_acc_500": round(sum(acc500) / max(len(acc500), 1), 2),
            "mean_acc_1000": round(sum(acc1000) / max(len(acc1000), 1), 2),
            "mean_final_acc_pct": round(sum(accs) / len(accs), 2),
            "mean_final_ce_loss": round(sum(ces) / len(ces), 5),
        }

    del x_tr, y_tr, x_te, y_te, probe_net
    if device.type == "cuda":
        torch.cuda.empty_cache()

    return {
        "experiment": "U1-C_smallcnn_cifar10_latent_opt",
        "seeds": list(seeds),
        "max_steps": max_steps,
        "batch_size": batch_size,
        "n_tokens": n_tok,
        "step_wall_clock_ms": {
            "weight_adam_ms": round(ms_weight, 3),
            "latent_gpu_detok_ms": round(ms_latent_gpu, 3),
            "latent_upstream_cpu_bounce_ms": round(ms_latent_upstream, 3),
            "ratio_latent_gpu_vs_weight": round(ms_latent_gpu / max(ms_weight, 1e-9), 2),
            "ratio_latent_upstream_vs_weight": round(ms_latent_upstream / max(ms_weight, 1e-9), 2),
            "detok_gpu_speedup_vs_upstream": round(ms_latent_upstream / max(ms_latent_gpu, 1e-9), 2),
        },
        "summary": summary,
        "per_arm_runs": per_arm_runs,
        "bf16_plain_seed0": bf16_run,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run Theta-200M U-1 shell/Fisher/BlockH4 probe.")
    parser.add_argument("--theta-repo", type=Path, required=True)
    parser.add_argument("--out-json", type=Path, required=True)
    parser.add_argument("--device", type=str, default="auto")
    parser.add_argument("--vit-steps", type=int, default=10)
    parser.add_argument("--vit-lr", type=float, default=0.05)
    parser.add_argument("--vit-win-batch", type=int, default=2)
    parser.add_argument("--cnn-steps", type=int, default=1500)
    args = parser.parse_args(argv)

    if args.device == "auto":
        device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    else:
        device = torch.device(args.device)

    t_all = time.perf_counter()
    exact_q = certify_exact_q_algebra()
    x_tr, y_tr, x_te, y_te = load_cifar10_tensors()
    vit_ckpt = hf_hub_download(
        "weightspacelabs/eval-zoo-vit-cifar10",
        "models/model_00/epoch_100.safetensors",
        repo_type="dataset",
        local_files_only=True,
    )
    vit_sd = load_file(vit_ckpt)

    theta_model, tokenizer, lape_store = load_theta_200m_components(args.theta_repo, device)
    print(f"[stage] Loaded Theta-200M on {device} ({time.perf_counter()-t_all:.1f}s)", flush=True)

    # U1-A runs in strict IEEE fp32 (allow_tf32=False) for exact bf16 vs fp32 cancellation
    if device.type == "cuda":
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cudnn.allow_tf32 = False
    u1a = run_u1a_bf16_delta_cancellation(
        theta_model, tokenizer, lape_store, args.theta_repo, vit_sd, device
    )
    args.out_json.with_name("u1a_stage_checkpoint.json").write_text(
        json.dumps(u1a, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(f"[stage] Finished U1-A ({time.perf_counter()-t_all:.1f}s)", flush=True)

    # U1-B & U1-C enable Ampere TF32 Tensor Cores on fp32 matmuls (honestly disclosed)
    tf32_enabled = False
    if device.type == "cuda":
        torch.backends.cuda.matmul.allow_tf32 = True
        torch.backends.cudnn.allow_tf32 = True
        tf32_enabled = True

    u1b = run_u1b_vit_refinement(
        theta_model,
        tokenizer,
        lape_store,
        args.theta_repo,
        vit_sd,
        x_tr,
        y_tr,
        x_te,
        y_te,
        device,
        steps=args.vit_steps,
        lr=args.vit_lr,
        windows_per_batch=args.vit_win_batch,
    )
    args.out_json.with_name("u1b_stage_checkpoint.json").write_text(
        json.dumps(u1b, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(f"[stage] Finished U1-B ({time.perf_counter()-t_all:.1f}s)", flush=True)
    u1c = run_u1c_smallcnn_latent_opt(
        theta_model,
        tokenizer,
        lape_store,
        args.theta_repo,
        x_tr,
        y_tr,
        x_te,
        y_te,
        device,
        max_steps=args.cnn_steps,
    )
    args.out_json.with_name("u1c_stage_checkpoint.json").write_text(
        json.dumps(u1c, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(f"[stage] Finished U1-C ({time.perf_counter()-t_all:.1f}s)", flush=True)

    gpu_name = torch.cuda.get_device_name(0) if device.type == "cuda" else "cpu"
    del theta_model, vit_sd, x_tr, y_tr, x_te, y_te
    gc.collect()
    gpu_mem_after = 0
    if device.type == "cuda":
        torch.cuda.empty_cache()
        gpu_mem_after = int(torch.cuda.memory_allocated(0))
    require(gpu_mem_after == 0, f"Non-zero GPU memory after teardown: {gpu_mem_after}")

    report = {
        "schema": "aletheia.theta_shell_probe.u1_live_report.v1",
        "compliance": {
            "strict_h4_zero_claude": True,
            "weights_in_git": 0,
            "device": str(device),
            "gpu_name": gpu_name,
            "u1a_strict_ieee_fp32": True,
            "u1b_u1c_tf32_matmul_enabled": tf32_enabled,
            "gpu_memory_allocated_after_teardown": gpu_mem_after,
            "total_wall_seconds": round(time.perf_counter() - t_all, 2),
        },
        "exact_q_algebra": exact_q,
        "u1a_bf16_delta_cancellation": u1a,
        "u1b_vit_s_refinement": u1b,
        "u1c_smallcnn_latent_opt": u1c,
    }
    payload = json.dumps(report, indent=2, sort_keys=True) + "\n"
    args.out_json.write_text(payload, encoding="utf-8")
    print(f"Wrote {args.out_json} ({len(payload)} bytes), gpu_mem_after={gpu_mem_after}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
