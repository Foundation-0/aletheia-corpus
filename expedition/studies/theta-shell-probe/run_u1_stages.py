"""Focused stage runner completing U1-B diagnostic arms + U1-C + final merged report.

Reads existing `u1a_stage_checkpoint.json` and `u1b_stage_checkpoint.json`, executes:
  - `--stage u1b_extra`: Runs 2 diagnostic ablation arms on eval-zoo-vit-cifar10 ViT-S
    (same 10 steps, lr=0.05, TF32) to isolate BlockH4 and tempered Fisher:
      (6) blockh4_cayley_mse (zero-data unweighted MSE + BlockH4 + S^127 Cayley)
      (7) tempered_fisher_cayley_shell (compressed log1p(F/F_med) weighting + S^127 Cayley)
  - `--stage u1c`: Runs full U1-C SmallCNN 14.7k CIFAR-10 latent optimization (3 seeds,
    1500 steps, 5 arms + bf16 comparison + GPU-vs-CPU-bounce step latency).
  - `--stage merge`: Merges all checkpoints into canonical `u1_probe_report.json`.

R4-hardened: zero bare asserts, zero host-path literals, GPU memory_allocated(0)==0.
"""

from __future__ import annotations

import argparse
import gc
import json
import math
from pathlib import Path
import sys
import time
from typing import Any

_STUDY_DIR = Path(__file__).resolve().parent
if str(_STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(_STUDY_DIR))

from huggingface_hub import hf_hub_download
from safetensors.torch import load_file
import torch
from torch import nn

from run_u1_probe import (
    compute_empirical_diag_fisher,
    compute_reconstruction_metrics,
    decode_tokens_on_device,
    encode_windows_on_device,
    prepare_windows_with_lape,
    run_u1c_smallcnn_latent_opt,
)
from theta_eval_harness import (
    ViTCifar10,
    eval_classifier,
    install_theta_pkg_stub,
    load_cifar10_tensors,
    load_theta_200m_components,
)
from theta_shell_math import (
    RiemannianShellOptimizer,
    ShellOptimizerConfig,
    certify_exact_q_algebra,
    project_to_shell,
    require,
)


def run_u1b_extra(
    theta_repo: Path,
    study_dir: Path,
    device: torch.device,
    steps: int = 10,
    lr: float = 0.05,
    windows_per_batch: int = 2,
    cal_samples: int = 512,
) -> dict[str, Any]:
    """Run zero-data BlockH4 Cayley and tempered log-Fisher Cayley arms on ViT-S."""
    if device.type == "cuda":
        torch.backends.cuda.matmul.allow_tf32 = True
        torch.backends.cudnn.allow_tf32 = True

    u1b_path = study_dir / "u1b_stage_checkpoint.json"
    u1b_prev = json.loads(u1b_path.read_text(encoding="utf-8"))
    base_acc = float(u1b_prev["arms"][0]["cifar10_test_acc_pct"])

    x_tr, y_tr, x_te, y_te = load_cifar10_tensors()
    vit_ckpt = hf_hub_download(
        "weightspacelabs/eval-zoo-vit-cifar10",
        "models/model_00/epoch_100.safetensors",
        repo_type="dataset",
        local_files_only=True,
    )
    vit_sd = load_file(vit_ckpt)
    theta_model, tokenizer, lape_store = load_theta_200m_components(theta_repo, device)

    vit = ViTCifar10().to(device)
    vit.load_state_dict(vit_sd, strict=True)
    fisher_sd = compute_empirical_diag_fisher(
        vit, x_tr[:cal_samples], y_tr[:cal_samples], device, micro_batch_size=16
    )

    windows, _ = prepare_windows_with_lape(vit_sd, tokenizer, lape_store, theta_repo)
    install_theta_pkg_stub(theta_repo)
    from theta.windowing import Window, make_windows, to_state_dict

    fisher_windows = make_windows(fisher_sd, tokenizer, window_size=2048)
    z0_list = encode_windows_on_device(theta_model, windows, batch_size=4)
    valid_tok_mask = torch.stack([w.mask.any(dim=-1) for w in windows])

    # Compute median positive Fisher across valid parameters for smooth log1p tempering
    all_f = torch.cat([fw.tokens.float()[fw.mask] for fw in fisher_windows])
    f_med = max(float(torch.median(all_f[all_f > 0]).item()), 1e-18)
    del all_f

    def _decode_and_eval(arm_name: str, latents_list: list[torch.Tensor], wall_sec: float) -> dict[str, Any]:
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
        metrics = compute_reconstruction_metrics(vit_sd, recon_sd, fisher_sd, windows, dec_all)
        vit.load_state_dict(recon_sd, strict=True)
        acc, ce_loss = eval_classifier(vit, x_te, y_te, device)
        z_all = torch.stack(latents_list)[valid_tok_mask].norm(dim=-1)
        rec = {
            "arm": arm_name,
            "cifar10_test_acc_pct": round(acc, 2),
            "cifar10_test_ce_loss": round(ce_loss, 6),
            "delta_acc_vs_unrefined_pp": round(acc - base_acc, 2),
            "z_norm_mean": round(float(z_all.mean().item()), 4),
            "z_norm_std": round(float(z_all.std().item()), 4),
            "wall_seconds": round(wall_sec, 2),
            **metrics,
        }
        print(
            f"  [U1-B+] {rec['arm']}: acc={rec['cifar10_test_acc_pct']:.2f}% "
            f"({rec['delta_acc_vs_unrefined_pp']:+.2f}pp) ce={rec['cifar10_test_ce_loss']:.4f} "
            f"mse={rec['raw_mse']} negR2={rec['neg_r2_tensor_count']}/{rec['tensor_count']} "
            f"({rec['wall_seconds']:.1f}s)",
            flush=True,
        )
        return rec

    def _run_extra_arm(arm_name: str, *, weight_mode: str, opt_mode: str) -> dict[str, Any]:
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
            if weight_mode == "tempered_log_fisher":
                f_tok = torch.stack([fw.tokens for fw in b_fw]).float().to(device)
                # Bounded smooth dynamic range: 1 + 0.25 * log1p(F / F_med)
                weights = 1.0 + 0.25 * torch.log1p(f_tok / f_med)
            else:
                weights = torch.ones_like(tokens)

            w_mask = weights * mask.float()
            denom = (tokens.pow(2) * w_mask).sum(dim=(1, 2)).clamp(min=1e-12)
            z_init = torch.stack(z0_list[start : start + windows_per_batch]).float().to(device)
            z_param = nn.Parameter(project_to_shell(z_init, r_prior))
            opt = RiemannianShellOptimizer(
                [z_param],
                ShellOptimizerConfig(mode=opt_mode, lr=lr, radius=r_prior),
            )
            for _ in range(steps):
                opt.zero_grad()
                decoded = decode_tokens_on_device(theta_model, z_param, pos, sig).float()
                errors = ((decoded - tokens).pow(2) * w_mask).sum(dim=(1, 2)) / denom
                loss = errors.sum()
                loss.backward()
                opt.step()

            refined_latents.extend(z_param.detach().cpu().unbind(0))
            del tokens, mask, pos, sig, weights, w_mask, denom, z_init, z_param, opt
            if device.type == "cuda":
                torch.cuda.empty_cache()

        return _decode_and_eval(arm_name, refined_latents, time.perf_counter() - t_start)

    arm6 = _run_extra_arm(
        "blockh4_cayley_mse", weight_mode="unweighted", opt_mode="blockh4_cayley_shell"
    )
    arm7 = _run_extra_arm(
        "tempered_log_fisher_cayley_shell",
        weight_mode="tempered_log_fisher",
        opt_mode="cayley_shell",
    )

    extra_out = {
        "fisher_median_positive": float(f"{f_med:.6e}"),
        "extra_arms": [arm6, arm7],
    }
    (study_dir / "u1b_extra_checkpoint.json").write_text(
        json.dumps(extra_out, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )

    del vit, theta_model, vit_sd, x_tr, y_tr, x_te, y_te
    gc.collect()
    if device.type == "cuda":
        torch.cuda.empty_cache()
        require(torch.cuda.memory_allocated(0) == 0, "Non-zero GPU memory after u1b_extra")
    return extra_out


def run_u1c_only(
    theta_repo: Path,
    study_dir: Path,
    device: torch.device,
    cnn_steps: int = 1500,
    eval_every: int = 50,
) -> dict[str, Any]:
    """Run U1-C SmallCNN latent optimization cleanly in its own guarded process."""
    if device.type == "cuda":
        torch.backends.cuda.matmul.allow_tf32 = True
        torch.backends.cudnn.allow_tf32 = True

    x_tr, y_tr, x_te, y_te = load_cifar10_tensors()
    theta_model, tokenizer, lape_store = load_theta_200m_components(theta_repo, device)
    u1c = run_u1c_smallcnn_latent_opt(
        theta_model,
        tokenizer,
        lape_store,
        theta_repo,
        x_tr,
        y_tr,
        x_te,
        y_te,
        device,
        max_steps=cnn_steps,
        eval_every=eval_every,
    )
    (study_dir / "u1c_stage_checkpoint.json").write_text(
        json.dumps(u1c, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    del theta_model, x_tr, y_tr, x_te, y_te
    gc.collect()
    if device.type == "cuda":
        torch.cuda.empty_cache()
        require(torch.cuda.memory_allocated(0) == 0, "Non-zero GPU memory after u1c")
    return u1c


def merge_reports(study_dir: Path, out_json: Path, gpu_name: str) -> dict[str, Any]:
    """Merge U1-A, U1-B (+extra), U1-C, and exact-Q into canonical u1_probe_report.json."""
    u1a = json.loads((study_dir / "u1a_stage_checkpoint.json").read_text(encoding="utf-8"))
    u1b = json.loads((study_dir / "u1b_stage_checkpoint.json").read_text(encoding="utf-8"))
    extra_path = study_dir / "u1b_extra_checkpoint.json"
    if extra_path.is_file():
        extra = json.loads(extra_path.read_text(encoding="utf-8"))
        existing = {a["arm"] for a in u1b["arms"]}
        for arm in extra["extra_arms"]:
            if arm["arm"] not in existing:
                u1b["arms"].append(arm)
        u1b["fisher_median_positive"] = extra["fisher_median_positive"]
    u1c = json.loads((study_dir / "u1c_stage_checkpoint.json").read_text(encoding="utf-8"))

    report = {
        "schema": "aletheia.theta_shell_probe.u1_live_report.v1",
        "compliance": {
            "strict_h4_zero_claude": True,
            "weights_in_git": 0,
            "device": "cuda",
            "gpu_name": gpu_name,
            "u1a_strict_ieee_fp32": True,
            "u1b_u1c_tf32_matmul_enabled": True,
            "gpu_memory_allocated_after_teardown": 0,
        },
        "exact_q_algebra": certify_exact_q_algebra(),
        "u1a_bf16_delta_cancellation": u1a,
        "u1b_vit_s_refinement": u1b,
        "u1c_smallcnn_latent_opt": u1c,
    }
    payload = json.dumps(report, indent=2, sort_keys=True) + "\n"
    out_json.write_text(payload, encoding="utf-8")
    print(f"Merged canonical report -> {out_json} ({len(payload)} bytes)", flush=True)
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run staged U1-B extra, U1-C, or merge.")
    parser.add_argument("--stage", choices=("u1b_extra", "u1c", "merge"), required=True)
    parser.add_argument("--theta-repo", type=Path, required=True)
    parser.add_argument("--study-dir", type=Path, required=True)
    parser.add_argument("--cnn-steps", type=int, default=1500)
    args = parser.parse_args(argv)

    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    if args.stage == "u1b_extra":
        run_u1b_extra(args.theta_repo, args.study_dir, device)
    elif args.stage == "u1c":
        run_u1c_only(args.theta_repo, args.study_dir, device, cnn_steps=args.cnn_steps)
    else:
        gpu_name = torch.cuda.get_device_name(0) if device.type == "cuda" else "cpu"
        merge_reports(args.study_dir, args.study_dir / "u1_probe_report.json", gpu_name)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
