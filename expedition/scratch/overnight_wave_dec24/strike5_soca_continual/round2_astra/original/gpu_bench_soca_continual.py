#!/usr/bin/env python3
"""Strike 5: Schur-Orthogonal Continual World-Model Adapters (SOCA) + Viterbi Capacity Allocation.

RTX 3080 (8 GiB VRAM) guarded continual-learning benchmark suite (Task-ID-Free Merged Weights!).

Tracks:
  Track A (Controlled Synthetic Multi-Skill World-Model Transformer, 5 seeds, 4 sequential tasks):
    4 genuinely distinct algorithmic world models on a shared 128-token vocabulary (ZERO task ID!):
      T1: mod_affine   - modular linear state transition x_{k+1} = (a*x_k + b) mod 32
      T2: xor_shift    - bitwise XOR + shift + popcount parity automaton
      T3: dyck_state   - deterministic push/pop stack symbolic world model
      T4: cayley_walk  - non-abelian dihedral group D_16 generator state transitions
    Compares 4 strictly matched-parameter, matched-FLOP merged-weight methods:
      1. seq_lora           (naive sequential LoRA, uniform rank r_bar)
      2. ewc_diag_lora      (Kronecker-diagonal Fisher EWC LoRA, uniform rank r_bar)
      3. rand_subspace_lora (matched-DOF null: Haar-random basis with exact same shrinkage spectrum)
      4. soca_viterbi       (OUR METHOD: forward-reparameterized Schur projector + Viterbi DP ranks)
    Plus optional ablations (enabled by default on Track A):
      5. soca_uniform       (SOCA projector with uniform rank r_bar, isolates Viterbi gain)
      6. soca_routed        (unmerged MemoryMosaics subspace-key router + SOCA adapters, task-ID-free)

  Track B (Real Cached Offline LLM: Qwen/Qwen2.5-0.5B, BF16, <=6.5 GiB VRAM, 3 seeds, 3 domains):
    3 genuinely distinct locally cached real-world domains (HF_HUB_OFFLINE=1, verified paths):
      T1: lean4_formal - NuminaMath-LEAN formal Lean 4 theorems + proofs
      T2: gsm8k_math   - openai/gsm8k arithmetic reasoning chains
      T3: python_code  - CPython 3.12 stdlib source code (strictly disjoint train/test file split)
    Compares the 4 strictly matched-parameter, matched-FLOP merged-weight methods at uniform r_bar=8
    (3,096,576 trainable adapter parameters across all 24 layers, exact integer parity!).

Usage:
  Round 1 CPU smoke test (ZERO GPU usage):
    CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B \
      gpu_bench_soca_continual.py --smoke-cpu

  Round 2 RTX 3080 execution (via run_guarded.sh):
    ./run_guarded.sh --track A
    ./run_guarded.sh --track B
"""
from __future__ import annotations

import argparse
import copy
import ctypes as ct
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import statistics
import sys
import sysconfig
import threading
import time
from typing import Any

import numpy as np
import torch
from torch import nn
import torch.nn.functional as F

ROOT = Path(__file__).resolve().parent
VERDICT_PATH = ROOT / "STAGE1_VERDICT.json"
RECEIPTS_DIR = ROOT / "receipts"

DEFAULT_QWEN_SNAPSHOT = (
    Path.home()
    / ".cache/huggingface/hub/models--Qwen--Qwen2.5-0.5B/snapshots/060db6499f32faf8b98477b0a26969ef7d8b9987"
)
NUMINA_PARQUET = (
    Path.home()
    / ".cache/huggingface/hub/datasets--project-numina--NuminaMath-LEAN/snapshots/51fa67f1f647ae1ecd81eef9f19306aa8a7b3a94/data/train-00000-of-00001.parquet"
)
GSM8K_TRAIN_PARQUET = (
    Path.home()
    / ".cache/huggingface/hub/datasets--openai--gsm8k/snapshots/740312add88f781978c0658806c59bc2815b9866/main/train-00000-of-00001.parquet"
)
GSM8K_TEST_PARQUET = (
    Path.home()
    / ".cache/huggingface/hub/datasets--openai--gsm8k/snapshots/740312add88f781978c0658806c59bc2815b9866/main/test-00000-of-00001.parquet"
)

TRACK_A_CORE_ARMS = ("seq_lora", "ewc_diag_lora", "rand_subspace_lora", "soca_viterbi")
TRACK_A_ABLATION_ARMS = ("soca_uniform", "soca_routed")
TRACK_B_CORE_ARMS = ("seq_lora", "ewc_diag_lora", "rand_subspace_lora", "soca_viterbi")


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError("CHECK FAILED: " + msg)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def atomic_write_json(path: Path, data: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    with tmp.open("w", encoding="utf-8") as f:
        json.dump(data, f, indent=2, allow_nan=False)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
    tmp.replace(path)
    fd = os.open(path.parent, os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def seed_everything(seed: int) -> None:
    np.random.seed(seed)
    torch.manual_seed(seed)
    if torch.cuda.is_available():
        torch.cuda.manual_seed_all(seed)


def summary_stats(values: list[float]) -> dict[str, Any]:
    n = len(values)
    mu = float(statistics.mean(values))
    if n < 2:
        return {"n": n, "mean": mu, "sd": 0.0, "ci95": [mu, mu]}
    sd = float(statistics.stdev(values))
    t_crit = {2: 12.7062, 3: 4.30265, 4: 3.18245, 5: 2.77645, 6: 2.57058, 8: 2.36462}.get(n, 1.96)
    delta = t_crit * sd / math.sqrt(n)
    return {"n": n, "mean": mu, "sd": sd, "ci95": [mu - delta, mu + delta]}


# ---------------------------------------------------------------- NVML Telemetry Meter
class NVMLMeter:
    """Direct NVML C API telemetry (50 ms polling, trapezoidal Joules & peak device MiB)."""

    def __init__(self, enabled: bool = True) -> None:
        self.enabled = enabled
        self.samples: list[tuple[int, int, int]] = []
        self.done = threading.Event()
        self.worker: threading.Thread | None = None
        self.lib = None
        self.dev = ct.c_void_p()
        self.t0_ns = 0
        if self.enabled:
            self.lib = ct.CDLL("libnvidia-ml.so.1")
            check(self.lib.nvmlInit_v2() == 0, "NVML init failed")
            uuid = str(torch.cuda.get_device_properties(0).uuid)
            if not uuid.startswith("GPU-"):
                uuid = "GPU-" + uuid
            check(self.lib.nvmlDeviceGetHandleByUUID(uuid.encode(), ct.byref(self.dev)) == 0, "NVML UUID lookup")
            self.worker = threading.Thread(target=self._poll, daemon=True)

    def _sample(self) -> None:
        if not self.enabled or self.lib is None:
            return
        mw = ct.c_uint()
        mem = (ct.c_ulonglong * 3)()
        check(self.lib.nvmlDeviceGetPowerUsage(self.dev, ct.byref(mw)) == 0, "NVML power read")
        check(self.lib.nvmlDeviceGetMemoryInfo(self.dev, ct.byref(mem)) == 0, "NVML mem read")
        self.samples.append((time.perf_counter_ns(), int(mw.value), int(mem[2])))

    def _poll(self) -> None:
        while not self.done.wait(0.05):
            self._sample()

    def start(self) -> None:
        self.t0_ns = time.perf_counter_ns()
        if self.enabled:
            torch.cuda.synchronize()
            self._sample()
            if self.worker is not None:
                self.worker.start()

    def finish(self, key: str, tokens: int, steps: int) -> dict[str, Any]:
        if not self.enabled:
            sec = max((time.perf_counter_ns() - self.t0_ns) * 1e-9, 1e-6)
            return {
                "mode": "cpu_smoke",
                "wall_seconds": sec,
                "wall_ms_per_step": sec * 1000.0 / max(steps, 1),
                "tokens": tokens,
                "steps": steps,
                "sampled_device_peak_mib": 0.0,
            }
        torch.cuda.synchronize()
        self.done.set()
        if self.worker is not None:
            self.worker.join()
        self._sample()
        if self.lib is not None:
            self.lib.nvmlShutdown()
        s = self.samples
        check(len(s) >= 2 and min(w for _, w, _ in s) > 0, "NVML missing power samples")
        RECEIPTS_DIR.mkdir(parents=True, exist_ok=True)
        trace_path = RECEIPTS_DIR / f"{key}_nvml.csv"
        trace_path.write_text(
            "ns,mW,device_used_bytes\n" + "".join(f"{ns},{mw},{used}\n" for ns, mw, used in s),
            encoding="utf-8",
        )
        sec = max((s[-1][0] - s[0][0]) * 1e-9, 1e-9)
        joules = sum((b[0] - a[0]) * (a[1] + b[1]) for a, b in zip(s, s[1:])) * 5e-13
        peak_mib = max(x[2] for x in s) / (2**20)
        return {
            "mode": "nvml_gpu",
            "wall_seconds": sec,
            "wall_ms_per_step": sec * 1000.0 / max(steps, 1),
            "nvml_avg_power_w": joules / sec,
            "energy_j": joules,
            "energy_wh_run": joules / 3600.0,
            "energy_j_per_tok": joules / max(tokens, 1),
            "energy_tok_per_j": tokens / max(joules, 1e-9),
            "tokens": tokens,
            "steps": steps,
            "samples": len(s),
            "sampled_device_peak_mib": peak_mib,
            "trace": str(trace_path.relative_to(ROOT)),
            "sha256": sha256_file(trace_path),
        }


# ---------------------------------------------------------------- SOCA Core Math Operators
class CurvatureSketch:
    """Zero-replay rank-k eigen-sketch of accumulated input activation Gram C^(<t).

    Maintains:
      U     : (d, k_cur) orthonormal basis of top eigenvectors of accumulated C^(<t)
      lam   : (k_cur,)   top eigenvalues
      rho   : float      exact mean eigenvalue of discarded tail (d - k_cur) dims
      hbar  : float      exact mean eigenvalue tr(C^(<t)) / d (for scale-invariant alpha)
      count : int        number of merged tasks
    """

    def __init__(self, d_in: int, max_rank: int) -> None:
        self.d_in = d_in
        self.max_rank = min(max_rank, d_in)
        self.U: torch.Tensor | None = None
        self.lam: torch.Tensor | None = None
        self.rho: float = 0.0
        self.hbar: float = 0.0
        self.count: int = 0

    @torch.no_grad()
    def update_from_gram(self, C_new: torch.Tensor) -> None:
        """Exact rank-k merge of new task covariance C_new (d x d, FP32) with prior sketch."""
        C_new = 0.5 * (C_new.float() + C_new.float().T)
        if self.count == 0 or self.U is None or self.lam is None:
            C_tot = C_new
        else:
            # Reconstruct exact sketched prior metric: U diag(lam - rho) U^T + rho I
            diff = torch.clamp(self.lam - self.rho, min=0.0)
            C_prior = (self.U * diff.unsqueeze(0)) @ self.U.T
            C_prior.diagonal().add_(self.rho)
            C_tot = C_prior + C_new
            C_tot = 0.5 * (C_tot + C_tot.T)

        evals, evecs = torch.linalg.eigh(C_tot)
        evals = torch.clamp(evals, min=0.0)
        # Sort descending
        order = torch.argsort(evals, descending=True)
        evals = evals[order]
        evecs = evecs[:, order]

        k = self.max_rank
        self.U = evecs[:, :k].contiguous()
        self.lam = evals[:k].contiguous()
        tail_sum = float(evals[k:].sum().item()) if k < self.d_in else 0.0
        self.rho = tail_sum / max(self.d_in - k, 1) if k < self.d_in else 0.0
        self.hbar = float(evals.mean().item())
        self.count += 1

    @torch.no_grad()
    def projector_factors(
        self,
        a_ridge: float,
        random_null: bool = False,
        rng_gen: torch.Generator | None = None,
    ) -> tuple[torch.Tensor | None, torch.Tensor | None]:
        """Return (U_proj, s_weights) for P_perp(alpha) = I - U diag(s) U^T.

        s_i = sigma_i / (sigma_i + alpha), with scale-invariant alpha = a_ridge * hbar.
        If random_null=True, replaces U with a Haar-random orthonormal matrix Q_rand of
        IDENTICAL shape and IDENTICAL spectral shrinkage s_weights (matched-DOF null!).
        """
        if self.count == 0 or self.U is None or self.lam is None or self.hbar <= 0.0:
            return None, None
        alpha = max(a_ridge * self.hbar, 1e-12)
        s_weights = self.lam / (self.lam + alpha)
        if not random_null:
            return self.U, s_weights
        # Haar-random orthonormal basis Q_rand of exact same shape (d, k)
        d, k = self.U.shape
        g = torch.randn((d, k), generator=rng_gen, dtype=torch.float32, device=self.U.device)
        Q, R = torch.linalg.qr(g, mode="reduced")
        signs = torch.sign(torch.diagonal(R))
        signs = torch.where(signs == 0, torch.ones_like(signs), signs)
        Q = Q * signs.unsqueeze(0)
        return Q.contiguous(), s_weights

    @torch.no_grad()
    def schur_free_capacity(self, C_new: torch.Tensor, a_ridge: float) -> tuple[float, float]:
        """Exact pre-training Schur free-capacity score kappa in [0, 1] and Theorem 2.3 leak mu_leak.

        kappa = tr(S_{B|A}(alpha)) / tr(C_new)
              = 1 - sum_i s_i (u_i^T C_new u_i) / tr(C_new).
        mu_leak = max(alpha / 4, rho) / hbar  (exact AM-GM + tail residual drift ceiling!).
        """
        tr_new = float(torch.trace(C_new.float()).item())
        if self.count == 0 or self.U is None or self.lam is None or tr_new <= 1e-12:
            return 1.0, 0.0
        U, s_weights = self.projector_factors(a_ridge=a_ridge, random_null=False)
        check(U is not None and s_weights is not None, "projector missing for schur score")
        CU = C_new.float() @ U
        quad = (U * CU).sum(dim=0)  # u_i^T C_new u_i
        blocked = float((s_weights * quad).sum().item())
        kappa = max(0.0, min(1.0, 1.0 - blocked / tr_new))
        alpha = max(a_ridge * self.hbar, 1e-12)
        mu_leak = max(0.25 * alpha, self.rho) / max(self.hbar, 1e-12)
        return kappa, mu_leak

    @torch.no_grad()
    def metric_inner_and_norm_sq(self, dW1: torch.Tensor, dW2: torch.Tensor) -> tuple[float, float, float]:
        """Compute <dW1, dW2>_C, ||dW1||_C^2, ||dW2||_C^2 under sketched C^(<t)."""
        if self.count == 0 or self.U is None or self.lam is None:
            return 0.0, 0.0, 0.0
        diff = torch.clamp(self.lam - self.rho, min=0.0)
        a1 = dW1.float() @ self.U
        a2 = dW2.float() @ self.U
        inner = float(((a1 * diff.unsqueeze(0)) * a2).sum().item() + self.rho * (dW1.float() * dW2.float()).sum().item())
        n1 = float(((a1 * diff.unsqueeze(0)) * a1).sum().item() + self.rho * (dW1.float() * dW1.float()).sum().item())
        n2 = float(((a2 * diff.unsqueeze(0)) * a2).sum().item() + self.rho * (dW2.float() * dW2.float()).sum().item())
        return inner, max(n1, 0.0), max(n2, 0.0)


def viterbi_allocate_ranks(
    kappas: list[float],
    leak_ratios: list[float],
    ranks: tuple[int, ...],
    total_budget: int,
    r_bar: int,
    gamma_depth: float = 1.8,
    w_risk: float = 0.35,
    w_cpl: float = 0.15,
) -> tuple[list[int], float]:
    """Exact budget-constrained Viterbi DP for SOCA layer rank allocation.

    Uses scale-normalized Schur free capacity kappa_rel = kappa_l / mean(kappa) for
    concave plasticity yield, and Theorem 2.3 residual leakage mu_leak = max(alpha/4, rho)/hbar
    amplified by depth multiplier M_l for direct + adjacent bilinear cascade risk.
    Minimizes sum_l stage_cost(l, r_l) + sum_{l>=1} trans_cost(l, r_{l-1}, r_l)
    subject to sum_l r_l == total_budget, r_l in ranks.
    """
    L = len(kappas)
    check(L >= 1, "empty layer list in Viterbi")
    denom = max(L - 1, 1)
    M_depth = [gamma_depth ** ((L - 1 - ell) / denom) for ell in range(L)]
    mean_kap = max(sum(kappas) / L, 1e-6)
    mean_leak = max(sum(leak_ratios) / L, 1e-6)
    kap_rel = [k / mean_kap for k in kappas]
    leak_rel = [m / mean_leak for m in leak_ratios]

    def stage_cost(ell: int, r: int) -> float:
        # Cascade risk scales with depth multiplier M_l * normalized Theorem 2.3 leak floor
        risk = w_risk * M_depth[ell] * leak_rel[ell] * (r / r_bar)
        # Concave plasticity utility scales with normalized Schur free capacity kappa_rel
        util = kap_rel[ell] * math.sqrt(r / r_bar)
        return risk - util

    def trans_cost(ell: int, r_prev: int, r_cur: int) -> float:
        if r_prev == 0 or r_cur == 0:
            return 0.0
        # Term III bilinear cross-layer cascade from upstream leak into current adapter
        return w_cpl * M_depth[ell] * leak_rel[ell - 1] * (math.sqrt(r_prev * r_cur) / r_bar)

    dp: list[dict[tuple[int, int], float]] = [{} for _ in range(L)]
    parent: list[dict[tuple[int, int], int]] = [{} for _ in range(L)]

    for r in ranks:
        if r <= total_budget:
            dp[0][(r, r)] = stage_cost(0, r)

    for ell in range(1, L):
        rem_layers = L - 1 - ell
        max_rem = rem_layers * max(ranks)
        min_rem = rem_layers * min(ranks)
        for (b_prev, r_prev), prev_val in dp[ell - 1].items():
            for r in ranks:
                b_new = b_prev + r
                if b_new > total_budget:
                    continue
                if b_new + max_rem < total_budget or b_new + min_rem > total_budget:
                    continue
                cand = prev_val + trans_cost(ell, r_prev, r) + stage_cost(ell, r)
                key = (b_new, r)
                if key not in dp[ell] or cand < dp[ell][key]:
                    dp[ell][key] = cand
                    parent[ell][key] = r_prev

    best_val = float("inf")
    best_r = -1
    for r in ranks:
        key = (total_budget, r)
        if key in dp[L - 1] and dp[L - 1][key] < best_val:
            best_val = dp[L - 1][key]
            best_r = r
    check(best_r >= 0, f"Viterbi budget {total_budget} infeasible for L={L}, ranks={ranks}")

    schedule = [0] * L
    cur_b, cur_r = total_budget, best_r
    for ell in range(L - 1, -1, -1):
        schedule[ell] = cur_r
        if ell > 0:
            prev_r = parent[ell][(cur_b, cur_r)]
            cur_b -= cur_r
            cur_r = prev_r
    check(sum(schedule) == total_budget, "Viterbi schedule violates exact budget parity")
    return schedule, best_val


class SOCALinearAdapter(nn.Module):
    """Forward-reparameterized LoRA / SOCA wrapper around a frozen nn.Linear.

    When rank == 0, executes base(x) directly (0 adapter params, 0 adapter FLOPs).
    When rank > 0, applies P_perp INSIDE forward pass: A_eff = A - (A U diag(s)) U^T,
    eliminating AdamW coordinate-wise momentum leakage into forbidden subspaces!
    """

    def __init__(
        self,
        base: nn.Linear,
        rank: int,
        lora_alpha: float,
        proj_U: torch.Tensor | None = None,
        proj_s: torch.Tensor | None = None,
    ) -> None:
        super().__init__()
        self.base = base
        self.base.weight.requires_grad_(False)
        if self.base.bias is not None:
            self.base.bias.requires_grad_(False)
        self.rank = int(rank)
        self.lora_alpha = float(lora_alpha)
        self.in_features = base.in_features
        self.out_features = base.out_features
        if self.rank > 0:
            self.scale = self.lora_alpha / math.sqrt(float(self.rank))
            self.lora_A = nn.Parameter(torch.empty((self.rank, self.in_features), dtype=torch.float32, device=base.weight.device))
            self.lora_B = nn.Parameter(torch.zeros((self.out_features, self.rank), dtype=torch.float32, device=base.weight.device))
            nn.init.kaiming_uniform_(self.lora_A, a=math.sqrt(5.0))
        else:
            self.scale = 0.0
            self.register_parameter("lora_A", None)
            self.register_parameter("lora_B", None)

        if proj_U is not None and proj_s is not None:
            self.register_buffer("proj_U", proj_U.to(device=base.weight.device, dtype=torch.float32))
            self.register_buffer("proj_s", proj_s.to(device=base.weight.device, dtype=torch.float32))
        else:
            self.register_buffer("proj_U", None)
            self.register_buffer("proj_s", None)

    def effective_A(self) -> torch.Tensor:
        check(self.lora_A is not None, "effective_A called on rank-0 adapter")
        A_eff = self.lora_A
        if self.proj_U is not None and self.proj_s is not None:
            AU = A_eff @ self.proj_U
            A_eff = A_eff - (AU * self.proj_s.unsqueeze(0)) @ self.proj_U.T
        return A_eff

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        out = self.base(x)
        if self.rank == 0:
            return out
        A_eff = self.effective_A()
        hidden = F.linear(x, A_eff.to(x.dtype))
        delta = F.linear(hidden, self.lora_B.to(x.dtype)) * self.scale
        return out + delta

    @torch.no_grad()
    def delta_weight(self) -> torch.Tensor:
        if self.rank == 0:
            return torch.zeros((self.out_features, self.in_features), dtype=torch.float32, device=self.base.weight.device)
        return (self.lora_B @ self.effective_A()) * self.scale

    @torch.no_grad()
    def merge_into_base(self) -> torch.Tensor:
        dW = self.delta_weight()
        if self.rank > 0:
            self.base.weight.data.add_(dW.to(self.base.weight.dtype))
        return dW


class EWCKroneckerDiag:
    """Exact Kronecker-factored diagonal Fisher EWC state (O(d_in + d_out) memory!).

    sum_{i,j} f_out[i] * c_in[j] * (B @ A)_{ij}^2 == tr((B^T diag(f_out) B) (A diag(c_in) A^T)).
    """

    def __init__(self) -> None:
        self.f_out: dict[str, torch.Tensor] = {}
        self.c_in: dict[str, torch.Tensor] = {}
        self.count: int = 0

    @torch.no_grad()
    def accumulate(self, f_out_new: dict[str, torch.Tensor], c_in_new: dict[str, torch.Tensor]) -> None:
        for k in f_out_new:
            fo = f_out_new[k].float()
            ci = c_in_new[k].float()
            # Unit-mean per-module normalization so lambda_ewc is scale-invariant across layers
            fo_u = fo / max(float(fo.mean().item()), 1e-12)
            ci_u = ci / max(float(ci.mean().item()), 1e-12)
            if k not in self.f_out:
                self.f_out[k] = fo_u.clone()
                self.c_in[k] = ci_u.clone()
            else:
                self.f_out[k] = self.f_out[k] + fo_u
                self.c_in[k] = self.c_in[k] + ci_u
        self.count += 1

    def penalty(self, adapters: dict[str, SOCALinearAdapter]) -> torch.Tensor:
        if self.count == 0:
            dev = next(iter(adapters.values())).base.weight.device
            return torch.zeros((), dtype=torch.float32, device=dev)
        total = None
        total_entries = 0
        for name, ad in adapters.items():
            if ad.rank == 0 or name not in self.f_out:
                continue
            fo = self.f_out[name].to(ad.lora_B.device)
            ci = self.c_in[name].to(ad.lora_A.device)
            A_eff = ad.effective_A()
            BtFB = (ad.lora_B * fo.unsqueeze(1)).T @ ad.lora_B   # (r, r)
            ACAt = (A_eff * ci.unsqueeze(0)) @ A_eff.T           # (r, r)
            term = (BtFB * ACAt).sum() * (ad.scale * ad.scale)
            total = term if total is None else total + term
            total_entries += ad.in_features * ad.out_features
        if total is None or total_entries == 0:
            dev = next(iter(adapters.values())).base.weight.device
            return torch.zeros((), dtype=torch.float32, device=dev)
        # Scale-invariant mean-square Fisher penalty normalized per weight entry (avoids freezing!)
        return 0.5 * total / float(total_entries) * 1000.0


# ---------------------------------------------------------------- Track A: Synthetic World-Model Transformer
class RMSNorm(nn.Module):
    def __init__(self, d: int, eps: float = 1e-6) -> None:
        super().__init__()
        self.weight = nn.Parameter(torch.ones(d))
        self.eps = eps

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        var = x.float().pow(2).mean(dim=-1, keepdim=True)
        return (x.float() * torch.rsqrt(var + self.eps)).to(x.dtype) * self.weight


class MiniCausalBlock(nn.Module):
    def __init__(self, d_model: int, n_heads: int, d_ff: int) -> None:
        super().__init__()
        self.n_heads = n_heads
        self.head_dim = d_model // n_heads
        self.norm1 = RMSNorm(d_model)
        self.q_proj = nn.Linear(d_model, d_model, bias=False)
        self.k_proj = nn.Linear(d_model, d_model, bias=False)
        self.v_proj = nn.Linear(d_model, d_model, bias=False)
        self.o_proj = nn.Linear(d_model, d_model, bias=False)
        self.norm2 = RMSNorm(d_model)
        self.fc1 = nn.Linear(d_model, d_ff, bias=False)
        self.fc2 = nn.Linear(d_ff, d_model, bias=False)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        B, T, D = x.shape
        h = self.norm1(x)
        q = self.q_proj(h).view(B, T, self.n_heads, self.head_dim).transpose(1, 2)
        k = self.k_proj(h).view(B, T, self.n_heads, self.head_dim).transpose(1, 2)
        v = self.v_proj(h).view(B, T, self.n_heads, self.head_dim).transpose(1, 2)
        attn = F.scaled_dot_product_attention(q, k, v, is_causal=True)
        attn = attn.transpose(1, 2).contiguous().view(B, T, D)
        x = x + self.o_proj(attn)
        h2 = self.norm2(x)
        x = x + self.fc2(F.silu(self.fc1(h2)))
        return x


class MiniWorldTransformer(nn.Module):
    def __init__(self, vocab_size: int = 128, seq_len: int = 48, n_layers: int = 6, d_model: int = 128, n_heads: int = 4, d_ff: int = 256) -> None:
        super().__init__()
        self.vocab_size = vocab_size
        self.seq_len = seq_len
        self.n_layers = n_layers
        self.d_model = d_model
        self.tok_emb = nn.Embedding(vocab_size, d_model)
        self.pos_emb = nn.Embedding(seq_len, d_model)
        self.layers = nn.ModuleList([MiniCausalBlock(d_model, n_heads, d_ff) for _ in range(n_layers)])
        self.norm_f = RMSNorm(d_model)
        self.lm_head = nn.Linear(d_model, vocab_size, bias=False)

    def forward(self, input_ids: torch.Tensor, return_layer0_hidden: bool = False) -> Any:
        B, T = input_ids.shape
        pos = torch.arange(T, device=input_ids.device).unsqueeze(0)
        x = self.tok_emb(input_ids) + self.pos_emb(pos)
        h0 = None
        for idx, blk in enumerate(self.layers):
            x = blk(x)
            if idx == 0 and return_layer0_hidden:
                h0 = x
        logits = self.lm_head(self.norm_f(x))
        if return_layer0_hidden:
            return logits, h0
        return logits


def generate_track_a_dataset(task_name: str, n_seqs: int, seq_len: int, seed: int) -> torch.Tensor:
    """Generate deterministic world-model trajectories on shared vocab 0..127 (ZERO task ID input!).

    All 4 tasks predict next states in the SAME core token range 0..31 so naive sequential LoRA
    suffers strong catastrophic forgetting across tasks!
    """
    rng = np.random.default_rng(seed)
    data = np.zeros((n_seqs, seq_len), dtype=np.int64)

    if task_name == "base_background":
        # Mild background pretraining: alternating local step / echo grammar over shared vocab
        for i in range(n_seqs):
            x = int(rng.integers(0, 32))
            step = int(rng.choice([1, 2, 3, 31]))
            data[i, 0] = 95
            data[i, 1] = 32 + step
            data[i, 2] = x
            for t in range(3, seq_len):
                x = (x + step) % 32
                data[i, t] = x
        return torch.from_numpy(data)

    if task_name == "task0_mod_affine":
        # T1: Modular linear dynamical system x_{k+1} = (a * x_k + b) mod 32, a in {3, 5, 7, 9}
        a_choices = [3, 5, 7, 9]
        for i in range(n_seqs):
            a_idx = int(rng.integers(0, 4))
            a = a_choices[a_idx]
            b = int(rng.integers(1, 16))
            x = int(rng.integers(0, 32))
            data[i, 0] = 96
            data[i, 1] = 32 + a_idx
            data[i, 2] = 40 + b
            data[i, 3] = x
            for t in range(4, seq_len):
                x = (a * x + b) % 32
                data[i, t] = x
        return torch.from_numpy(data)

    if task_name == "task1_xor_shift":
        # T2: Bitwise XOR-shift + parity automaton: emits [state, parity_tag, state, parity_tag, ...]
        for i in range(n_seqs):
            mask = int(rng.integers(1, 32))
            shift = int(rng.integers(1, 8))
            x = int(rng.integers(0, 32))
            data[i, 0] = 97
            data[i, 1] = 64 + mask
            data[i, 2] = 56 + shift
            data[i, 3] = x
            t = 4
            while t < seq_len:
                x = ((x ^ mask) + shift) % 32
                data[i, t] = x
                t += 1
                if t < seq_len:
                    data[i, t] = 100 + (bin(x).count("1") % 4)
                    t += 1
        return torch.from_numpy(data)

    if task_name == "task2_dyck_state":
        # T3: Deterministic stack push/pop world model:
        # Action tokens: 104..119 push value v=0..15; 120 pops and next token is popped value (0..15) or 31 if empty
        for i in range(n_seqs):
            stack: list[int] = []
            data[i, 0] = 98
            t = 1
            while t < seq_len:
                if len(stack) == 0 or (len(stack) < 5 and rng.random() < 0.6):
                    v = int(rng.integers(0, 16))
                    stack.append(v)
                    data[i, t] = 104 + v
                    t += 1
                else:
                    data[i, t] = 120
                    t += 1
                    if t < seq_len:
                        data[i, t] = stack.pop()
                        t += 1
        return torch.from_numpy(data)

    if task_name == "task3_cayley_walk":
        # T4: Non-abelian Dihedral group D_16 (32 elements: state = 16*f + r, r in 0..15, f in {0,1})
        # Generators: 121=rot+1, 122=rot+3, 123=flip (r -> -r mod 16, f -> 1-f), 124=rot-2
        for i in range(n_seqs):
            r = int(rng.integers(0, 16))
            f = int(rng.integers(0, 2))
            data[i, 0] = 99
            data[i, 1] = 16 * f + r
            t = 2
            while t < seq_len:
                g = int(rng.integers(0, 4))
                data[i, t] = 121 + g
                t += 1
                if g == 0:
                    r = (r + (1 if f == 0 else 15)) % 16
                elif g == 1:
                    r = (r + (3 if f == 0 else 13)) % 16
                elif g == 2:
                    r = (-r) % 16
                    f = 1 - f
                else:
                    r = (r + (14 if f == 0 else 2)) % 16
                if t < seq_len:
                    data[i, t] = 16 * f + r
                    t += 1
        return torch.from_numpy(data)

    raise ValueError("unknown Track A task: " + task_name)


# ---------------------------------------------------------------- Module Wrapping & Tap Helpers
def get_layer_module_specs(model: nn.Module, track: str) -> list[list[tuple[str, str, str]]]:
    """Return per-layer list of (full_name, attr_name, tap_key).

    Modules sharing identical input activations share the same tap_key (saving memory & compute!).
    """
    specs: list[list[tuple[str, str, str]]] = []
    if track == "A":
        for ell in range(len(model.layers)):
            specs.append([
                (f"layers.{ell}.q_proj", "q_proj", f"L{ell}.attn_in"),
                (f"layers.{ell}.k_proj", "k_proj", f"L{ell}.attn_in"),
                (f"layers.{ell}.v_proj", "v_proj", f"L{ell}.attn_in"),
                (f"layers.{ell}.o_proj", "o_proj", f"L{ell}.o_in"),
                (f"layers.{ell}.fc1", "fc1", f"L{ell}.mlp_in"),
                (f"layers.{ell}.fc2", "fc2", f"L{ell}.fc2_in"),
            ])
        return specs
    if track == "B":
        # Qwen2ForCausalLM: all 5 modules per layer have d_in = hidden_size (896) and exact per-layer param symmetry!
        layers = model.model.layers
        for ell in range(len(layers)):
            specs.append([
                (f"model.layers.{ell}.self_attn.q_proj", "self_attn.q_proj", f"L{ell}.attn_in"),
                (f"model.layers.{ell}.self_attn.v_proj", "self_attn.v_proj", f"L{ell}.attn_in"),
                (f"model.layers.{ell}.self_attn.o_proj", "self_attn.o_proj", f"L{ell}.o_in"),
                (f"model.layers.{ell}.mlp.gate_proj", "mlp.gate_proj", f"L{ell}.mlp_in"),
                (f"model.layers.{ell}.mlp.up_proj", "mlp.up_proj", f"L{ell}.mlp_in"),
            ])
        return specs
    raise ValueError("unknown track: " + track)


def get_parent_and_leaf(root: nn.Module, dotted: str) -> tuple[nn.Module, str]:
    parts = dotted.split(".")
    parent = root
    for p in parts[:-1]:
        parent = getattr(parent, p)
    return parent, parts[-1]


def unwrap_base_linear(mod: nn.Module) -> nn.Linear:
    if isinstance(mod, SOCALinearAdapter):
        return mod.base
    check(isinstance(mod, nn.Linear), f"expected nn.Linear, got {type(mod)}")
    return mod


def attach_adapters(
    model: nn.Module,
    layer_specs: list[list[tuple[str, str, str]]],
    rank_schedule: list[int],
    lora_alpha: float,
    projectors: dict[str, tuple[torch.Tensor | None, torch.Tensor | None]],
) -> tuple[dict[str, SOCALinearAdapter], int]:
    """Wrap target linears with SOCALinearAdapter according to rank_schedule; return (adapters, total_params)."""
    adapters: dict[str, SOCALinearAdapter] = {}
    total_params = 0
    for ell, mods in enumerate(layer_specs):
        r = rank_schedule[ell]
        for full_name, _, tap_key in mods:
            parent, leaf = get_parent_and_leaf(model, full_name)
            base = unwrap_base_linear(getattr(parent, leaf))
            proj_U, proj_s = projectors.get(tap_key, (None, None))
            ad = SOCALinearAdapter(base, rank=r, lora_alpha=lora_alpha, proj_U=proj_U, proj_s=proj_s)
            setattr(parent, leaf, ad)
            adapters[full_name] = ad
            if r > 0:
                total_params += r * (base.in_features + base.out_features)
    return adapters, total_params


@torch.no_grad()
def merge_and_detach_adapters(
    model: nn.Module,
    layer_specs: list[list[tuple[str, str, str]]],
    adapters: dict[str, SOCALinearAdapter],
    do_merge: bool = True,
) -> dict[str, torch.Tensor]:
    """Merge adapter deltas into base weights (if do_merge) and restore plain nn.Linear modules."""
    deltas: dict[str, torch.Tensor] = {}
    for mods in layer_specs:
        for full_name, _, _ in mods:
            ad = adapters[full_name]
            dW = ad.merge_into_base() if do_merge else ad.delta_weight()
            deltas[full_name] = dW.detach().cpu()
            parent, leaf = get_parent_and_leaf(model, full_name)
            setattr(parent, leaf, ad.base)
    return deltas


def _enable_act_ckpt(model: nn.Module) -> None:
    if hasattr(model, "activation_checkpointing_enable"):
        model.activation_checkpointing_enable(activation_checkpointing_kwargs={"use_reentrant": False})
    elif hasattr(model, "gradient_checkpointing_enable"):
        model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
    if hasattr(model, "enable_input_require_grads"):
        model.enable_input_require_grads()


def _disable_act_ckpt(model: nn.Module) -> None:
    if hasattr(model, "activation_checkpointing_disable"):
        model.activation_checkpointing_disable()
    elif hasattr(model, "gradient_checkpointing_disable"):
        model.gradient_checkpointing_disable()


def _has_act_ckpt(model: nn.Module) -> bool:
    if hasattr(model, "is_activation_checkpointing"):
        return bool(model.is_activation_checkpointing)
    return bool(getattr(model, "is_gradient_checkpointing", False))


@torch.no_grad()
def collect_tap_grams(
    model: nn.Module,
    layer_specs: list[list[tuple[str, str, str]]],
    batches: list[torch.Tensor],
    device: torch.device,
    is_hf_model: bool = False,
) -> dict[str, torch.Tensor]:
    """One forward calibration pass computing exact empirical input Gram C = (1/N) X^T X per unique tap."""
    model.eval()
    tap_to_mod: dict[str, nn.Module] = {}
    for mods in layer_specs:
        for full_name, _, tap_key in mods:
            if tap_key not in tap_to_mod:
                parent, leaf = get_parent_and_leaf(model, full_name)
                tap_to_mod[tap_key] = getattr(parent, leaf)

    accum: dict[str, torch.Tensor] = {}
    counts: dict[str, int] = {}
    handles = []

    def make_hook(tk: str):
        def hook(_mod, inp, _out):
            x = inp[0].detach().float().reshape(-1, inp[0].shape[-1])
            gram = x.T @ x
            if tk not in accum:
                accum[tk] = gram
                counts[tk] = int(x.shape[0])
            else:
                accum[tk].add_(gram)
                counts[tk] += int(x.shape[0])
        return hook

    for tk, mod in tap_to_mod.items():
        handles.append(mod.register_forward_hook(make_hook(tk)))

    try:
        for batch in batches:
            inp = batch.to(device)
            if is_hf_model:
                _ = model(input_ids=inp, use_cache=False)
            else:
                _ = model(inp)
    finally:
        for h in handles:
            h.remove()

    return {tk: (accum[tk] / max(counts[tk], 1)).contiguous() for tk in accum}


def collect_ewc_kronecker_fisher(
    model: nn.Module,
    layer_specs: list[list[tuple[str, str, str]]],
    batches: list[torch.Tensor],
    device: torch.device,
    is_hf_model: bool,
) -> tuple[dict[str, torch.Tensor], dict[str, torch.Tensor]]:
    """Collect exact Kronecker-diagonal Fisher (f_out, c_in) on Task t calibration batches."""
    model.eval()
    c_in_acc: dict[str, torch.Tensor] = {}
    f_out_acc: dict[str, torch.Tensor] = {}
    counts: dict[str, int] = {}
    handles = []

    # Enable temporary grad on base weights only to trigger backward hooks cleanly
    mod_map: dict[str, nn.Linear] = {}
    for mods in layer_specs:
        for full_name, _, _ in mods:
            parent, leaf = get_parent_and_leaf(model, full_name)
            lin = unwrap_base_linear(getattr(parent, leaf))
            mod_map[full_name] = lin

    def make_fwd(name: str):
        def hook(_mod, inp, out):
            x = inp[0].detach().float().reshape(-1, inp[0].shape[-1])
            sq = x.pow(2).sum(dim=0)
            if name not in c_in_acc:
                c_in_acc[name] = sq
                counts[name] = int(x.shape[0])
            else:
                c_in_acc[name].add_(sq)
                counts[name] += int(x.shape[0])

            def bwd_tensor_hook(grad: torch.Tensor) -> None:
                g = grad.detach().float().reshape(-1, grad.shape[-1])
                gsq = g.pow(2).sum(dim=0)
                if name not in f_out_acc:
                    f_out_acc[name] = gsq
                else:
                    f_out_acc[name].add_(gsq)

            if out.requires_grad:
                out.register_hook(bwd_tensor_hook)

        return hook

    # Track requires_grad restoration & disable act checkpointing during 4-batch EWC calibration
    had_gc = bool(is_hf_model and _has_act_ckpt(model))
    if had_gc:
        _disable_act_ckpt(model)

    saved_req = {}
    for name, lin in mod_map.items():
        saved_req[name] = lin.weight.requires_grad
        lin.weight.requires_grad_(True)
        handles.append(lin.register_forward_hook(make_fwd(name)))

    try:
        for batch in batches:
            inp = batch.to(device)
            model.zero_grad(set_to_none=True)
            if is_hf_model:
                out = model(input_ids=inp, labels=inp, use_cache=False)
                loss = out.loss
            else:
                logits = model(inp[:, :-1])
                loss = F.cross_entropy(logits.reshape(-1, logits.shape[-1]), inp[:, 1:].reshape(-1))
            loss.backward()
    finally:
        for h in handles:
            h.remove()
        model.zero_grad(set_to_none=True)
        for name, lin in mod_map.items():
            lin.weight.requires_grad_(saved_req[name])
        if had_gc:
            _enable_act_ckpt(model)

    c_in_out = {n: (c_in_acc[n] / max(counts[n], 1)).detach() for n in c_in_acc}
    f_out_out = {n: (f_out_acc[n] / max(counts[n], 1)).detach() for n in f_out_acc}
    return f_out_out, c_in_out


# ---------------------------------------------------------------- Track A Runner
@torch.no_grad()
def eval_track_a(
    model: MiniWorldTransformer,
    eval_data: torch.Tensor,
    device: torch.device,
    batch_size: int = 64,
    routed_bank: list[tuple[torch.Tensor, dict[str, torch.Tensor]]] | None = None,
    layer_specs: list[list[tuple[str, str, str]]] | None = None,
) -> tuple[float, float]:
    """Evaluate causal next-token CE loss and next-token accuracy (excluding prefix tokens 0..2)."""
    model.eval()
    total_loss = 0.0
    total_correct = 0
    total_toks = 0

    for start in range(0, len(eval_data), batch_size):
        batch = eval_data[start : start + batch_size].to(device)
        inp = batch[:, :-1]
        tgt = batch[:, 1:]
        if routed_bank is None:
            logits = model(inp)
        else:
            # MemoryMosaics task-ID-free subspace-key routing using layer-0 prefix representation
            _, h0 = model(inp, return_layer0_hidden=True)
            # Mean-pool prefix representation (first 6 tokens) per sequence
            h_pool = h0[:, :6, :].float().mean(dim=1)  # (B, D)
            h_norm2 = h_pool.pow(2).sum(dim=-1, keepdim=True).clamp_min(1e-8)
            scores = []
            for key_U, _ in routed_bank:
                proj = h_pool @ key_U.to(device)
                scores.append(proj.pow(2).sum(dim=-1, keepdim=True) / h_norm2)
            score_mat = torch.cat(scores, dim=-1)  # (B, T_tasks)
            chosen = torch.argmax(score_mat, dim=-1)  # (B,)
            logits = torch.empty((batch.shape[0], inp.shape[1], model.vocab_size), dtype=torch.float32, device=device)
            check(layer_specs is not None, "layer_specs required for routed eval")
            for t_idx in range(len(routed_bank)):
                mask = chosen == t_idx
                if not bool(mask.any().item()):
                    continue
                _, deltas = routed_bank[t_idx]
                # Temporarily add routed task adapter delta, run sub-batch, then subtract cleanly
                for mods in layer_specs:
                    for full_name, _, _ in mods:
                        parent, leaf = get_parent_and_leaf(model, full_name)
                        lin = unwrap_base_linear(getattr(parent, leaf))
                        lin.weight.data.add_(deltas[full_name].to(device=device, dtype=lin.weight.dtype))
                logits[mask] = model(inp[mask]).float()
                for mods in layer_specs:
                    for full_name, _, _ in mods:
                        parent, leaf = get_parent_and_leaf(model, full_name)
                        lin = unwrap_base_linear(getattr(parent, leaf))
                        lin.weight.data.sub_(deltas[full_name].to(device=device, dtype=lin.weight.dtype))

        # Score positions >= 3 (after domain prompt header tokens 0..2)
        sl_logits = logits[:, 3:, :].float()
        sl_tgt = tgt[:, 3:]
        loss = F.cross_entropy(sl_logits.reshape(-1, sl_logits.shape[-1]), sl_tgt.reshape(-1), reduction="sum")
        preds = sl_logits.argmax(dim=-1)
        total_loss += float(loss.item())
        total_correct += int((preds == sl_tgt).sum().item())
        total_toks += int(sl_tgt.numel())

    return total_loss / max(total_toks, 1), total_correct / max(total_toks, 1)


@torch.no_grad()
def fit_task_key_basis(model: MiniWorldTransformer, batches: list[torch.Tensor], device: torch.device, k_key: int = 12) -> torch.Tensor:
    """Compute top-k orthonormal key basis U_key of layer-0 prefix activations for MemoryMosaics routing."""
    model.eval()
    reps = []
    for batch in batches:
        inp = batch[:, :-1].to(device)
        _, h0 = model(inp, return_layer0_hidden=True)
        reps.append(h0[:, :6, :].float().mean(dim=1))
    H = torch.cat(reps, dim=0)  # (N, D)
    gram = (H.T @ H) / max(H.shape[0], 1)
    evals, evecs = torch.linalg.eigh(0.5 * (gram + gram.T))
    order = torch.argsort(evals, descending=True)
    k = min(k_key, H.shape[1])
    return evecs[:, order[:k]].detach().cpu().contiguous()


def run_track_a(
    device: torch.device,
    seeds: list[int],
    smoke_cpu: bool,
    include_ablations: bool,
    meter: NVMLMeter,
) -> dict[str, Any]:
    task_names = ("task0_mod_affine", "task1_xor_shift", "task2_dyck_state", "task3_cayley_walk")
    n_layers = 3 if smoke_cpu else 6
    d_model = 64 if smoke_cpu else 128
    n_heads = 4
    d_ff = 128 if smoke_cpu else 256
    seq_len = 32 if smoke_cpu else 48
    n_train = 256 if smoke_cpu else 2048
    n_eval = 128 if smoke_cpu else 512
    batch_size = 32 if smoke_cpu else 64
    base_steps = 30 if smoke_cpu else 180
    task_steps = 35 if smoke_cpu else 220
    r_bar = 4 if smoke_cpu else 8
    rank_alphabet = (0, 2, 4, 6, 8) if smoke_cpu else (0, 4, 8, 12, 16)
    lora_alpha = 8.0 if smoke_cpu else 16.0
    sketch_rank_ratio = 0.5  # k = d_in // 2 (leaves 50% exact free tail + soft Schur on top 50%)
    a_ridge = 0.02
    lr_task = 4e-3
    lambda_ewc = 5.0

    arms = list(TRACK_A_CORE_ARMS) + (list(TRACK_A_ABLATION_ARMS) if include_ablations else [])
    results_by_arm: dict[str, list[dict[str, Any]]] = {arm: [] for arm in arms}
    total_tokens = 0
    total_steps = 0

    for seed in seeds:
        seed_everything(seed)
        # Generate strictly disjoint train & eval sets per task
        base_data = generate_track_a_dataset("base_background", n_train, seq_len, seed * 100 + 1)
        train_sets = [generate_track_a_dataset(tn, n_train, seq_len, seed * 100 + 10 + i) for i, tn in enumerate(task_names)]
        eval_sets = [generate_track_a_dataset(tn, n_eval, seq_len, seed * 100 + 50 + i) for i, tn in enumerate(task_names)]

        # Phase 0: Shared base pretraining (identical starting weights for ALL arms on this seed!)
        base_model = MiniWorldTransformer(128, seq_len, n_layers, d_model, n_heads, d_ff).to(device)
        opt_base = torch.optim.AdamW(base_model.parameters(), lr=3e-3, weight_decay=0.01)
        rng_np = np.random.default_rng(seed * 1000 + 7)
        base_model.train()
        for step in range(base_steps):
            idx = rng_np.integers(0, len(base_data), size=batch_size)
            batch = base_data[idx].to(device)
            logits = base_model(batch[:, :-1])
            loss = F.cross_entropy(logits.reshape(-1, logits.shape[-1]), batch[:, 1:].reshape(-1))
            opt_base.zero_grad(set_to_none=True)
            loss.backward()
            torch.nn.utils.clip_grad_norm_(base_model.parameters(), 1.0)
            opt_base.step()
            total_tokens += int(batch[:, 1:].numel())
            total_steps += 1
        base_state = {k: v.detach().cpu().clone() for k, v in base_model.state_dict().items()}
        del opt_base, base_model

        # Compute pre-adaptation baseline loss on each task
        tmp_model = MiniWorldTransformer(128, seq_len, n_layers, d_model, n_heads, d_ff).to(device)
        tmp_model.load_state_dict(base_state)
        base_task_losses = [eval_track_a(tmp_model, es, device, batch_size)[0] for es in eval_sets]
        del tmp_model

        # Expected exact per-task adapter parameter count (strict integer parity across ALL arms!)
        per_layer_io = 4 * (d_model + d_model) + (d_model + d_ff) + (d_ff + d_model)
        expected_params = n_layers * r_bar * per_layer_io

        for arm in arms:
            seed_everything(seed * 31 + 17)
            model = MiniWorldTransformer(128, seq_len, n_layers, d_model, n_heads, d_ff).to(device)
            model.load_state_dict(base_state)
            for p in model.parameters():
                p.requires_grad_(False)
            layer_specs = get_layer_module_specs(model, "A")

            # Curvature sketches per unique tap
            sketches: dict[str, CurvatureSketch] = {}
            for mods in layer_specs:
                for full_name, _, tap_key in mods:
                    if tap_key not in sketches:
                        parent, leaf = get_parent_and_leaf(model, full_name)
                        lin = unwrap_base_linear(getattr(parent, leaf))
                        sketches[tap_key] = CurvatureSketch(lin.in_features, max(8, int(lin.in_features * sketch_rank_ratio)))

            ewc_state = EWCKroneckerDiag()
            routed_bank: list[tuple[torch.Tensor, dict[str, torch.Tensor]]] = []
            prev_deltas: list[dict[str, torch.Tensor]] = []
            loss_matrix: list[list[float]] = []
            acc_matrix: list[list[float]] = []
            viterbi_schedules: list[list[int]] = []
            schur_kappas_log: list[list[float]] = []
            adapter_cos_log: list[float] = []

            null_rng = torch.Generator(device=device)
            null_rng.manual_seed(seed * 997 + 13)

            for t_idx, tn in enumerate(task_names):
                tr_data = train_sets[t_idx]
                cal_batches = [tr_data[i : i + batch_size, :-1] for i in range(0, min(len(tr_data), batch_size * 4), batch_size)]

                # Pre-training Schur free-capacity preview (used by soca_viterbi; logged for inspection)
                kappas_l: list[float] = [1.0] * n_layers
                tails_l: list[float] = [0.0] * n_layers
                if t_idx > 0 and arm in ("soca_viterbi", "soca_uniform", "rand_subspace_lora", "soca_routed"):
                    preview_grams = collect_tap_grams(model, layer_specs, cal_batches, device)
                    for ell, mods in enumerate(layer_specs):
                        seen_taps = sorted({tk for _, _, tk in mods})
                        ks, ms = [], []
                        for tk in seen_taps:
                            k_val, m_val = sketches[tk].schur_free_capacity(preview_grams[tk], a_ridge=a_ridge)
                            ks.append(k_val)
                            ms.append(m_val)
                        kappas_l[ell] = float(sum(ks) / len(ks))
                        tails_l[ell] = float(sum(ms) / len(ms))

                schur_kappas_log.append(kappas_l)

                # Rank schedule selection
                if arm == "soca_viterbi" and t_idx > 0:
                    rank_sched, _ = viterbi_allocate_ranks(
                        kappas_l,
                        tails_l,
                        ranks=rank_alphabet,
                        total_budget=n_layers * r_bar,
                        r_bar=r_bar,
                        gamma_depth=1.8,
                        w_risk=0.35,
                        w_cpl=0.15,
                    )
                else:
                    rank_sched = [r_bar] * n_layers
                viterbi_schedules.append(rank_sched)

                # Build projectors per tap
                projectors: dict[str, tuple[torch.Tensor | None, torch.Tensor | None]] = {}
                if t_idx > 0 and arm in ("soca_viterbi", "soca_uniform", "soca_routed"):
                    for tk, sk in sketches.items():
                        projectors[tk] = sk.projector_factors(a_ridge=a_ridge, random_null=False)
                elif t_idx > 0 and arm == "rand_subspace_lora":
                    for tk, sk in sketches.items():
                        projectors[tk] = sk.projector_factors(a_ridge=a_ridge, random_null=True, rng_gen=null_rng)

                # Attach adapters and enforce exact parameter parity!
                adapters, n_ad_params = attach_adapters(model, layer_specs, rank_sched, lora_alpha, projectors)
                check(n_ad_params == expected_params, f"param mismatch {arm} T{t_idx}: {n_ad_params} != {expected_params}")

                trainable = [p for p in model.parameters() if p.requires_grad]
                opt = torch.optim.AdamW(trainable, lr=lr_task, weight_decay=0.0)
                sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=task_steps, eta_min=lr_task * 0.1)
                step_rng = np.random.default_rng(seed * 10000 + t_idx * 100 + 3)

                model.train()
                for _ in range(task_steps):
                    idx = step_rng.integers(0, len(tr_data), size=batch_size)
                    batch = tr_data[idx].to(device)
                    logits = model(batch[:, :-1])
                    ce_loss = F.cross_entropy(logits[:, 3:, :].reshape(-1, logits.shape[-1]), batch[:, 4:].reshape(-1))
                    loss = ce_loss
                    if arm == "ewc_diag_lora" and t_idx > 0:
                        loss = loss + lambda_ewc * ewc_state.penalty(adapters)
                    opt.zero_grad(set_to_none=True)
                    loss.backward()
                    torch.nn.utils.clip_grad_norm_(trainable, 1.0)
                    opt.step()
                    sched.step()
                    total_tokens += int(batch[:, 4:].numel())
                    total_steps += 1

                # Merge (for all strictly merged arms) OR store in routed bank (for soca_routed comparison)
                do_merge = arm != "soca_routed"
                task_deltas = merge_and_detach_adapters(model, layer_specs, adapters, do_merge=do_merge)

                # Measure curvature-metric cosine between new delta and previous task delta
                if t_idx > 0 and prev_deltas and arm in ("seq_lora", "ewc_diag_lora", "rand_subspace_lora", "soca_viterbi", "soca_uniform"):
                    num_c, n1_c, n2_c = 0.0, 0.0, 0.0
                    for mods in layer_specs:
                        for full_name, _, tap_key in mods:
                            if sketches[tap_key].count > 0:
                                inn, d1n, d2n = sketches[tap_key].metric_inner_and_norm_sq(
                                    prev_deltas[-1][full_name].to(device),
                                    task_deltas[full_name].to(device),
                                )
                                num_c += inn
                                n1_c += d1n
                                n2_c += d2n
                    cos_c = num_c / max(math.sqrt(n1_c * n2_c), 1e-12)
                    adapter_cos_log.append(cos_c)
                prev_deltas.append(task_deltas)

                if arm == "soca_routed":
                    key_U = fit_task_key_basis(model, [tr_data[i : i + batch_size] for i in range(0, min(len(tr_data), batch_size * 4), batch_size)], device)
                    routed_bank.append((key_U, task_deltas))

                # Update zero-replay continual state for NEXT task
                if t_idx < len(task_names) - 1:
                    if arm == "ewc_diag_lora":
                        cal_full = [tr_data[i : i + batch_size] for i in range(0, min(len(tr_data), batch_size * 4), batch_size)]
                        fo, ci = collect_ewc_kronecker_fisher(model, layer_specs, cal_full, device, is_hf_model=False)
                        ewc_state.accumulate(fo, ci)
                    # Update curvature sketches (needed for SOCA, rand_subspace_lora matched spectrum, and cosine audit)
                    post_grams = collect_tap_grams(model, layer_specs, cal_batches, device, is_hf_model=False)
                    for tk, C_t in post_grams.items():
                        sketches[tk].update_from_gram(C_t)

                # Evaluate on ALL tasks seen so far (TASK-ID-FREE!)
                row_l, row_a = [], []
                for j in range(len(task_names)):
                    l_j, a_j = eval_track_a(
                        model,
                        eval_sets[j],
                        device,
                        batch_size,
                        routed_bank=routed_bank if arm == "soca_routed" else None,
                        layer_specs=layer_specs if arm == "soca_routed" else None,
                    )
                    row_l.append(l_j)
                    row_a.append(a_j)
                loss_matrix.append(row_l)
                acc_matrix.append(row_a)

            T_n = len(task_names)
            forgetting_pos = [max(0.0, loss_matrix[T_n - 1][j] - loss_matrix[j][j]) for j in range(T_n - 1)]
            forgetting_raw = [loss_matrix[T_n - 1][j] - loss_matrix[j][j] for j in range(T_n - 1)]
            final_avg_loss = float(statistics.mean(loss_matrix[T_n - 1]))
            final_avg_acc = float(statistics.mean(acc_matrix[T_n - 1]))
            final_task_gain = base_task_losses[T_n - 1] - loss_matrix[T_n - 1][T_n - 1]

            results_by_arm[arm].append({
                "seed": seed,
                "expected_adapter_params": expected_params,
                "base_task_losses": base_task_losses,
                "loss_matrix": loss_matrix,
                "acc_matrix": acc_matrix,
                "mean_forgetting_pos": float(statistics.mean(forgetting_pos)),
                "mean_forgetting_raw": float(statistics.mean(forgetting_raw)),
                "final_avg_loss": final_avg_loss,
                "final_avg_acc": final_avg_acc,
                "final_task_loss": loss_matrix[T_n - 1][T_n - 1],
                "final_task_gain": final_task_gain,
                "viterbi_schedules": viterbi_schedules,
                "schur_kappas": schur_kappas_log,
                "mean_abs_curvature_cos": float(statistics.mean(abs(c) for c in adapter_cos_log)) if adapter_cos_log else 0.0,
            })
            del model, adapters, sketches, ewc_state, routed_bank
            if device.type == "cuda":
                torch.cuda.empty_cache()

    agg = aggregate_and_grade(results_by_arm, core_arms=TRACK_A_CORE_ARMS, min_paired_wins=max(1, len(seeds) - (1 if len(seeds) >= 5 else 0)))
    return {
        "track": "A_synthetic_world_model",
        "config": {
            "seeds": seeds,
            "tasks": list(task_names),
            "n_layers": n_layers,
            "d_model": d_model,
            "d_ff": d_ff,
            "seq_len": seq_len,
            "r_bar": r_bar,
            "rank_alphabet": list(rank_alphabet),
            "a_ridge": a_ridge,
            "task_steps": task_steps,
            "smoke_cpu": smoke_cpu,
        },
        "total_tokens": total_tokens,
        "total_steps": total_steps,
        "summary": agg["summary"],
        "kill_gates": agg["kill_gates"],
        "verdict": agg["verdict"],
        "runs_by_arm": results_by_arm,
    }


# ---------------------------------------------------------------- Track B: Real Cached Qwen2.5-0.5B
def load_track_b_domain_texts(n_train: int = 320, n_eval: int = 96) -> dict[str, tuple[list[str], list[str], dict[str, Any]]]:
    """Load 3 strictly offline, locally verified real-world domains with zero train/test leakage."""
    import pyarrow.parquet as pq

    check(NUMINA_PARQUET.exists(), f"missing cached NuminaMath-LEAN: {NUMINA_PARQUET}")
    check(GSM8K_TRAIN_PARQUET.exists() and GSM8K_TEST_PARQUET.exists(), "missing cached GSM8K parquets")

    # Domain 1: Lean 4 formal theorems + proofs (NuminaMath-LEAN)
    t_lean = pq.read_table(NUMINA_PARQUET, columns=["formal_statement", "formal_proof"])
    lean_texts: list[str] = []
    for i in range(len(t_lean)):
        fp = t_lean["formal_proof"][i].as_py()
        if fp and len(fp) >= 120:
            lean_texts.append(fp.strip())
            if len(lean_texts) >= n_train + n_eval:
                break
    check(len(lean_texts) >= n_train + n_eval, "insufficient NuminaMath-LEAN proofs")
    lean_train = lean_texts[:n_train]
    lean_eval = lean_texts[n_train : n_train + n_eval]

    # Domain 2: GSM8K grade-school arithmetic reasoning (official disjoint train vs test splits)
    t_gsm_tr = pq.read_table(GSM8K_TRAIN_PARQUET, columns=["question", "answer"])
    t_gsm_ev = pq.read_table(GSM8K_TEST_PARQUET, columns=["question", "answer"])
    gsm_train = [
        f"Question: {t_gsm_tr['question'][i].as_py().strip()}\nSolution: {t_gsm_tr['answer'][i].as_py().strip()}"
        for i in range(min(n_train, len(t_gsm_tr)))
    ]
    gsm_eval = [
        f"Question: {t_gsm_ev['question'][i].as_py().strip()}\nSolution: {t_gsm_ev['answer'][i].as_py().strip()}"
        for i in range(min(n_eval, len(t_gsm_ev)))
    ]

    # Domain 3: CPython stdlib source code (strictly disjoint file split: top-level vs subpackages)
    stdlib_dir = Path(sysconfig.get_path("stdlib"))
    train_files = sorted(p for p in stdlib_dir.glob("*.py") if "test" not in p.name.lower())
    eval_files: list[Path] = []
    for sub in ("email", "urllib", "http", "json", "logging"):
        subdir = stdlib_dir / sub
        if subdir.is_dir():
            eval_files.extend(sorted(p for p in subdir.glob("*.py") if "test" not in p.name.lower()))
    check(len(train_files) >= 40 and len(eval_files) >= 15, "insufficient CPython stdlib source files")
    check(set(train_files).isdisjoint(set(eval_files)), "Python train/eval file leakage")

    def chunk_py_files(files: list[Path], target_n: int, chunk_chars: int = 1200) -> list[str]:
        chunks: list[str] = []
        for p in files:
            txt = p.read_text(encoding="utf-8", errors="ignore")
            for off in range(0, max(len(txt) - 200, 1), chunk_chars):
                seg = txt[off : off + chunk_chars].strip()
                if len(seg) >= 200:
                    chunks.append(f"# File: {p.name}\n{seg}")
                    if len(chunks) >= target_n:
                        return chunks
        return chunks

    py_train = chunk_py_files(train_files, n_train)
    py_eval = chunk_py_files(eval_files, n_eval)
    check(len(py_train) >= n_train and len(py_eval) >= n_eval, "insufficient Python code chunks")

    return {
        "lean4_formal": (lean_train, lean_eval, {"source": str(NUMINA_PARQUET), "train_n": len(lean_train), "eval_n": len(lean_eval)}),
        "gsm8k_math": (gsm_train, gsm_eval, {"source": str(GSM8K_TRAIN_PARQUET), "train_n": len(gsm_train), "eval_n": len(gsm_eval)}),
        "python_code": (py_train, py_eval, {"source": str(stdlib_dir), "train_files": len(train_files), "eval_files": len(eval_files)}),
    }


def tokenize_packed_blocks(tokenizer: Any, texts: list[str], seq_len: int, max_blocks: int) -> torch.Tensor:
    """Pack domain texts into fixed-length non-overlapping token blocks (causal LM)."""
    eos = tokenizer.eos_token_id
    buf: list[int] = []
    blocks: list[list[int]] = []
    for txt in texts:
        ids = tokenizer(txt, add_special_tokens=False)["input_ids"]
        buf.extend(ids)
        buf.append(eos)
        while len(buf) >= seq_len:
            blocks.append(buf[:seq_len])
            buf = buf[seq_len:]
            if len(blocks) >= max_blocks:
                return torch.tensor(blocks, dtype=torch.long)
    check(len(blocks) >= 16, f"too few packed blocks ({len(blocks)})")
    return torch.tensor(blocks, dtype=torch.long)


@torch.no_grad()
def eval_track_b(model: nn.Module, eval_blocks: torch.Tensor, device: torch.device, batch_size: int = 4) -> float:
    model.eval()
    total_loss = 0.0
    total_toks = 0
    for start in range(0, len(eval_blocks), batch_size):
        batch = eval_blocks[start : start + batch_size].to(device)
        out = model(input_ids=batch, labels=batch, use_cache=False)
        n_tok = int(batch.shape[0] * (batch.shape[1] - 1))
        total_loss += float(out.loss.float().item()) * n_tok
        total_toks += n_tok
    return total_loss / max(total_toks, 1)


def run_track_b(
    device: torch.device,
    model_path: Path,
    seeds: list[int],
    include_ablations: bool,
    smoke_cpu: bool,
) -> dict[str, Any]:
    from transformers import AutoConfig, AutoModelForCausalLM, AutoTokenizer

    check(model_path.exists(), f"cached model snapshot missing: {model_path}")
    cfg = AutoConfig.from_pretrained(str(model_path), local_files_only=True)
    tok = AutoTokenizer.from_pretrained(str(model_path), local_files_only=True)
    raw_domains = load_track_b_domain_texts(n_train=320, n_eval=96)
    domain_order = ("lean4_formal", "gsm8k_math", "python_code")
    seq_len = 256
    train_blocks = [tokenize_packed_blocks(tok, raw_domains[d][0], seq_len, max_blocks=256) for d in domain_order]
    eval_blocks = [tokenize_packed_blocks(tok, raw_domains[d][1], seq_len, max_blocks=48) for d in domain_order]

    if smoke_cpu:
        # CPU dry verification of Track B offline checkpoint, tokenizer, dataset packing & param parity math
        n_layers = int(cfg.num_hidden_layers)
        h = int(cfg.hidden_size)
        inter = int(cfg.intermediate_size)
        kv_dim = int(cfg.num_key_value_heads) * (h // int(cfg.num_attention_heads))
        r_bar = 8
        per_layer_io = (h + h) + (h + kv_dim) + (h + h) + (h + inter) + (h + inter)
        expected_params = n_layers * r_bar * per_layer_io
        return {
            "track": "B_qwen25_05b_cpu_preflight_only",
            "status": "preflight_verified_zero_gpu",
            "model_snapshot": str(model_path),
            "model_config": {
                "architectures": cfg.architectures,
                "num_hidden_layers": n_layers,
                "hidden_size": h,
                "intermediate_size": inter,
                "kv_dim": kv_dim,
                "expected_adapter_params_r8": expected_params,
            },
            "domains": {
                d: {
                    "meta": raw_domains[d][2],
                    "train_blocks_shape": list(train_blocks[i].shape),
                    "eval_blocks_shape": list(eval_blocks[i].shape),
                }
                for i, d in enumerate(domain_order)
            },
        }

    # Full GPU Track B execution (RTX 3080, BF16, gradient checkpointing, <= 6.5 GiB VRAM)
    r_bar = 8
    rank_alphabet = (0, 4, 8, 12, 16)
    lora_alpha = 16.0
    sketch_rank = 192  # out of d_in = 896 (~21% subspace sketch, captures >95% variance, tiny memory!)
    a_ridge = 0.02
    micro_bs = 4
    grad_accum = 2
    task_steps = 75
    lr_task = 3e-4
    lambda_ewc = 5.0

    arms = list(TRACK_B_CORE_ARMS) + (["soca_uniform"] if include_ablations else [])
    results_by_arm: dict[str, list[dict[str, Any]]] = {arm: [] for arm in arms}
    total_tokens = 0
    total_steps = 0

    # Load clean BF16 base weights ONCE into CPU pinned snapshot to reset quickly between arms/seeds
    base_model_cpu = AutoModelForCausalLM.from_pretrained(
        str(model_path),
        dtype=torch.bfloat16,
        local_files_only=True,
    )
    base_state_cpu = {k: v.detach().cpu().clone() for k, v in base_model_cpu.state_dict().items()}
    del base_model_cpu
    gc.collect()

    model = AutoModelForCausalLM.from_pretrained(
        str(model_path),
        dtype=torch.bfloat16,
        local_files_only=True,
    ).to(device)
    _enable_act_ckpt(model)
    layer_specs = get_layer_module_specs(model, "B")
    n_layers = len(layer_specs)

    # Exact integer parameter parity across all arms
    expected_params = 0
    for mods in layer_specs:
        for full_name, _, _ in mods:
            parent, leaf = get_parent_and_leaf(model, full_name)
            lin = unwrap_base_linear(getattr(parent, leaf))
            expected_params += r_bar * (lin.in_features + lin.out_features)

    # Compute zero-shot base loss on the 3 domains once
    base_task_losses = [eval_track_b(model, eb, device, batch_size=micro_bs) for eb in eval_blocks]

    for seed in seeds:
        for arm in arms:
            seed_everything(seed * 37 + 11)
            model.load_state_dict(base_state_cpu)
            for p in model.parameters():
                p.requires_grad_(False)

            sketches: dict[str, CurvatureSketch] = {}
            for mods in layer_specs:
                for full_name, _, tap_key in mods:
                    if tap_key not in sketches:
                        parent, leaf = get_parent_and_leaf(model, full_name)
                        lin = unwrap_base_linear(getattr(parent, leaf))
                        sketches[tap_key] = CurvatureSketch(lin.in_features, sketch_rank)

            ewc_state = EWCKroneckerDiag()
            prev_deltas: list[dict[str, torch.Tensor]] = []
            loss_matrix: list[list[float]] = []
            viterbi_schedules: list[list[int]] = []
            schur_kappas_log: list[list[float]] = []
            adapter_cos_log: list[float] = []

            null_rng = torch.Generator(device=device)
            null_rng.manual_seed(seed * 997 + 29)

            for t_idx, dname in enumerate(domain_order):
                tr_blk = train_blocks[t_idx]
                cal_batches = [tr_blk[i : i + micro_bs] for i in range(0, min(len(tr_blk), micro_bs * 6), micro_bs)]

                kappas_l = [1.0] * n_layers
                tails_l = [0.0] * n_layers
                if t_idx > 0 and arm in ("soca_viterbi", "soca_uniform", "rand_subspace_lora"):
                    preview_grams = collect_tap_grams(model, layer_specs, cal_batches, device, is_hf_model=True)
                    for ell, mods in enumerate(layer_specs):
                        seen_taps = sorted({tk for _, _, tk in mods})
                        ks, ms = [], []
                        for tk in seen_taps:
                            k_val, m_val = sketches[tk].schur_free_capacity(preview_grams[tk], a_ridge=a_ridge)
                            ks.append(k_val)
                            ms.append(m_val)
                        kappas_l[ell] = float(sum(ks) / len(ks))
                        tails_l[ell] = float(sum(ms) / len(ms))
                    del preview_grams

                schur_kappas_log.append(kappas_l)

                if arm == "soca_viterbi" and t_idx > 0:
                    rank_sched, _ = viterbi_allocate_ranks(
                        kappas_l,
                        tails_l,
                        ranks=rank_alphabet,
                        total_budget=n_layers * r_bar,
                        r_bar=r_bar,
                        gamma_depth=1.8,
                        w_risk=0.35,
                        w_cpl=0.15,
                    )
                else:
                    rank_sched = [r_bar] * n_layers
                viterbi_schedules.append(rank_sched)

                projectors: dict[str, tuple[torch.Tensor | None, torch.Tensor | None]] = {}
                if t_idx > 0 and arm in ("soca_viterbi", "soca_uniform"):
                    for tk, sk in sketches.items():
                        projectors[tk] = sk.projector_factors(a_ridge=a_ridge, random_null=False)
                elif t_idx > 0 and arm == "rand_subspace_lora":
                    for tk, sk in sketches.items():
                        projectors[tk] = sk.projector_factors(a_ridge=a_ridge, random_null=True, rng_gen=null_rng)

                adapters, n_ad_params = attach_adapters(model, layer_specs, rank_sched, lora_alpha, projectors)
                check(n_ad_params == expected_params, f"Track B param mismatch {arm}: {n_ad_params} != {expected_params}")

                trainable = [p for p in model.parameters() if p.requires_grad]
                opt = torch.optim.AdamW(trainable, lr=lr_task, weight_decay=0.0)
                sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=task_steps, eta_min=lr_task * 0.1)
                step_rng = np.random.default_rng(seed * 20000 + t_idx * 100 + 5)

                model.train()
                for _ in range(task_steps):
                    opt.zero_grad(set_to_none=True)
                    for _ga in range(grad_accum):
                        idx = step_rng.integers(0, len(tr_blk), size=micro_bs)
                        batch = tr_blk[idx].to(device)
                        out = model(input_ids=batch, labels=batch, use_cache=False)
                        loss = out.loss / float(grad_accum)
                        loss.backward()
                        total_tokens += int(batch.shape[0] * (batch.shape[1] - 1))
                    if arm == "ewc_diag_lora" and t_idx > 0:
                        ewc_loss = lambda_ewc * ewc_state.penalty(adapters)
                        ewc_loss.backward()
                    torch.nn.utils.clip_grad_norm_(trainable, 1.0)
                    opt.step()
                    sched.step()
                    total_steps += 1

                del opt, sched
                task_deltas = merge_and_detach_adapters(model, layer_specs, adapters, do_merge=True)
                del adapters

                if t_idx > 0 and prev_deltas:
                    num_c, n1_c, n2_c = 0.0, 0.0, 0.0
                    for mods in layer_specs:
                        for full_name, _, tap_key in mods:
                            if sketches[tap_key].count > 0:
                                inn, d1n, d2n = sketches[tap_key].metric_inner_and_norm_sq(
                                    prev_deltas[-1][full_name].to(device),
                                    task_deltas[full_name].to(device),
                                )
                                num_c += inn
                                n1_c += d1n
                                n2_c += d2n
                    adapter_cos_log.append(num_c / max(math.sqrt(n1_c * n2_c), 1e-12))
                prev_deltas = [task_deltas]  # Keep only latest delta in CPU RAM

                if t_idx < len(domain_order) - 1:
                    if arm == "ewc_diag_lora":
                        fo, ci = collect_ewc_kronecker_fisher(model, layer_specs, cal_batches[:4], device, is_hf_model=True)
                        ewc_state.accumulate(fo, ci)
                    post_grams = collect_tap_grams(model, layer_specs, cal_batches, device, is_hf_model=True)
                    for tk, C_t in post_grams.items():
                        sketches[tk].update_from_gram(C_t)
                    del post_grams

                row_l = [eval_track_b(model, eb, device, batch_size=micro_bs) for eb in eval_blocks]
                loss_matrix.append(row_l)

            T_n = len(domain_order)
            forgetting_pos = [max(0.0, loss_matrix[T_n - 1][j] - loss_matrix[j][j]) for j in range(T_n - 1)]
            forgetting_raw = [loss_matrix[T_n - 1][j] - loss_matrix[j][j] for j in range(T_n - 1)]
            results_by_arm[arm].append({
                "seed": seed,
                "expected_adapter_params": expected_params,
                "base_task_losses": base_task_losses,
                "loss_matrix": loss_matrix,
                "mean_forgetting_pos": float(statistics.mean(forgetting_pos)),
                "mean_forgetting_raw": float(statistics.mean(forgetting_raw)),
                "final_avg_loss": float(statistics.mean(loss_matrix[T_n - 1])),
                "final_task_loss": loss_matrix[T_n - 1][T_n - 1],
                "final_task_gain": base_task_losses[T_n - 1] - loss_matrix[T_n - 1][T_n - 1],
                "viterbi_schedules": viterbi_schedules,
                "schur_kappas": schur_kappas_log,
                "mean_abs_curvature_cos": float(statistics.mean(abs(c) for c in adapter_cos_log)) if adapter_cos_log else 0.0,
            })
            del sketches, ewc_state, prev_deltas
            gc.collect()
            torch.cuda.empty_cache()

    del model, base_state_cpu
    gc.collect()
    torch.cuda.empty_cache()

    agg = aggregate_and_grade(results_by_arm, core_arms=TRACK_B_CORE_ARMS, min_paired_wins=len(seeds))
    return {
        "track": "B_qwen25_05b_continual_domains",
        "config": {
            "model_snapshot": str(model_path),
            "seeds": seeds,
            "domains": list(domain_order),
            "seq_len": seq_len,
            "r_bar": r_bar,
            "rank_alphabet": list(rank_alphabet),
            "expected_adapter_params": expected_params,
            "sketch_rank": sketch_rank,
            "a_ridge": a_ridge,
            "task_steps": task_steps,
            "effective_batch_size": micro_bs * grad_accum,
        },
        "total_tokens": total_tokens,
        "total_steps": total_steps,
        "summary": agg["summary"],
        "kill_gates": agg["kill_gates"],
        "verdict": agg["verdict"],
        "runs_by_arm": results_by_arm,
    }


# ---------------------------------------------------------------- Preregistered Kill Gates
def aggregate_and_grade(
    results_by_arm: dict[str, list[dict[str, Any]]],
    core_arms: tuple[str, ...],
    min_paired_wins: int,
) -> dict[str, Any]:
    summary: dict[str, Any] = {}
    for arm, runs in results_by_arm.items():
        summary[arm] = {
            "mean_forgetting_pos": summary_stats([r["mean_forgetting_pos"] for r in runs]),
            "mean_forgetting_raw": summary_stats([r["mean_forgetting_raw"] for r in runs]),
            "final_avg_loss": summary_stats([r["final_avg_loss"] for r in runs]),
            "final_task_loss": summary_stats([r["final_task_loss"] for r in runs]),
            "final_task_gain": summary_stats([r["final_task_gain"] for r in runs]),
            "mean_abs_curvature_cos": summary_stats([r["mean_abs_curvature_cos"] for r in runs]),
        }
        if "final_avg_acc" in runs[0]:
            summary[arm]["final_avg_acc"] = summary_stats([r["final_avg_acc"] for r in runs])

    seq_runs = results_by_arm["seq_lora"]
    ewc_runs = results_by_arm["ewc_diag_lora"]
    rnd_runs = results_by_arm["rand_subspace_lora"]
    soca_runs = results_by_arm["soca_viterbi"]
    n_seeds = len(soca_runs)

    seq_f = summary["seq_lora"]["mean_forgetting_pos"]["mean"]
    soca_f = summary["soca_viterbi"]["mean_forgetting_pos"]["mean"]
    forget_reduction = seq_f / max(soca_f, 1e-6)

    wins_vs_seq = sum(s["final_avg_loss"] < b["final_avg_loss"] for s, b in zip(soca_runs, seq_runs))
    wins_vs_ewc = sum(s["final_avg_loss"] < b["final_avg_loss"] for s, b in zip(soca_runs, ewc_runs))
    wins_vs_rnd = sum(s["final_avg_loss"] < b["final_avg_loss"] for s, b in zip(soca_runs, rnd_runs))

    seq_gain = summary["seq_lora"]["final_task_gain"]["mean"]
    soca_gain = summary["soca_viterbi"]["final_task_gain"]["mean"]
    plasticity_ratio = soca_gain / max(seq_gain, 1e-6) if seq_gain > 0 else 1.0

    gates = {
        "gate1_forgetting_reduction_ge_3x": {
            "ratio": forget_reduction,
            "seq_lora_forget": seq_f,
            "soca_viterbi_forget": soca_f,
            "pass": bool(forget_reduction >= 3.0),
        },
        "gate2_beats_ewc_diag_paired": {
            "wins": wins_vs_ewc,
            "total": n_seeds,
            "required": min_paired_wins,
            "pass": bool(wins_vs_ewc >= min_paired_wins),
        },
        "gate3_beats_rand_subspace_null_paired": {
            "wins": wins_vs_rnd,
            "total": n_seeds,
            "required": min_paired_wins,
            "pass": bool(wins_vs_rnd >= min_paired_wins),
        },
        "gate4_plasticity_retention_ge_60pct": {
            "ratio": plasticity_ratio,
            "seq_lora_gain": seq_gain,
            "soca_viterbi_gain": soca_gain,
            "pass": bool(plasticity_ratio >= 0.60),
        },
        "diagnostic_wins_vs_seq_lora": {"wins": wins_vs_seq, "total": n_seeds},
    }
    all_pass = all(
        gates[k]["pass"]
        for k in (
            "gate1_forgetting_reduction_ge_3x",
            "gate2_beats_ewc_diag_paired",
            "gate3_beats_rand_subspace_null_paired",
            "gate4_plasticity_retention_ge_60pct",
        )
    )
    return {"summary": summary, "kill_gates": gates, "verdict": "PASS" if all_pass else "FAIL"}


# ---------------------------------------------------------------- Main Guarded Entrypoint
def parse_seeds(raw: str) -> list[int]:
    return [int(x.strip()) for x in raw.split(",") if x.strip()]


def main() -> None:
    parser = argparse.ArgumentParser(description="SOCA + Viterbi Continual World-Model Benchmark")
    parser.add_argument("--track", choices=("A", "B", "all"), default="all")
    parser.add_argument("--seeds-a", default="17,29,43,71,101")
    parser.add_argument("--seeds-b", default="17,29,43")
    parser.add_argument("--model-path", default=str(DEFAULT_QWEN_SNAPSHOT))
    parser.add_argument("--include-ablations", action="store_true", default=False)
    parser.add_argument("--smoke-cpu", action="store_true", default=False, help="Fast CPU-only dry smoke test (ZERO GPU usage)")
    args = parser.parse_args()

    os.environ["HF_HUB_OFFLINE"] = "1"
    torch.set_num_threads(2)

    if args.smoke_cpu:
        device = torch.device("cpu")
        verdict_file = RECEIPTS_DIR / "CPU_SMOKE_VERDICT.json"
        seeds_a = [17]
        seeds_b = [17]
        nvml_enabled = False
    else:
        check(torch.cuda.is_available(), "CUDA required for GPU benchmark (pass --smoke-cpu for CPU dry test)")
        check(os.getenv("PYTORCH_CUDA_ALLOC_CONF") == "expandable_segments:True", "set PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True")
        device = torch.device("cuda:0")
        torch.cuda.set_per_process_memory_fraction(0.78)
        torch.cuda.reset_peak_memory_stats()
        verdict_file = VERDICT_PATH
        seeds_a = parse_seeds(args.seeds_a)
        seeds_b = parse_seeds(args.seeds_b)
        nvml_enabled = True

    doc: dict[str, Any] = json.loads(verdict_file.read_text(encoding="utf-8")) if verdict_file.exists() else {}
    run_key = f"soca_{args.track}" + ("_cpu_smoke" if args.smoke_cpu else "_gpu")
    entry: dict[str, Any] = {
        "status": "running",
        "script_sha256": sha256_file(Path(__file__)),
        "torch": torch.__version__,
        "cuda": torch.version.cuda if not args.smoke_cpu else "disabled_cpu_smoke",
        "device": torch.cuda.get_device_name(0) if not args.smoke_cpu else "cpu",
        "started_utc": time.strftime("%FT%TZ", time.gmtime()),
        "hf_hub_offline": os.environ.get("HF_HUB_OFFLINE"),
        "tracks": {},
    }
    doc[run_key] = entry
    atomic_write_json(verdict_file, doc)

    meter = NVMLMeter(enabled=nvml_enabled)
    meter.start()
    tot_tokens = 0
    tot_steps = 0

    if args.track in ("A", "all"):
        res_a = run_track_a(
            device=device,
            seeds=seeds_a,
            smoke_cpu=args.smoke_cpu,
            include_ablations=True,
            meter=meter,
        )
        entry["tracks"]["A"] = res_a
        tot_tokens += res_a["total_tokens"]
        tot_steps += res_a["total_steps"]
        atomic_write_json(verdict_file, doc)

    if args.track in ("B", "all"):
        res_b = run_track_b(
            device=device,
            model_path=Path(args.model_path),
            seeds=seeds_b,
            include_ablations=args.include_ablations,
            smoke_cpu=args.smoke_cpu,
        )
        entry["tracks"]["B"] = res_b
        tot_tokens += res_b.get("total_tokens", 0)
        tot_steps += res_b.get("total_steps", 0)
        atomic_write_json(verdict_file, doc)

    entry["telemetry"] = meter.finish(run_key, tot_tokens, tot_steps)
    if not args.smoke_cpu:
        entry["peak_allocated_mib"] = torch.cuda.max_memory_allocated() / (2**20)
        entry["peak_reserved_mib"] = torch.cuda.max_memory_reserved() / (2**20)
    else:
        entry["peak_allocated_mib"] = 0.0
        entry["peak_reserved_mib"] = 0.0

    # Fsync BEFORE teardown!
    entry["status"] = "flushed_before_teardown"
    atomic_write_json(verdict_file, doc)

    gc.collect()
    if not args.smoke_cpu:
        torch.cuda.empty_cache()
        torch.cuda.synchronize()
        entry["exit_allocated_bytes"] = int(torch.cuda.memory_allocated())
        mem_ok = (
            entry["exit_allocated_bytes"] == 0
            and max(entry["peak_reserved_mib"], entry["telemetry"]["sampled_device_peak_mib"]) < 6656.0
        )
    else:
        entry["exit_allocated_bytes"] = 0
        mem_ok = True

    entry["finished_utc"] = time.strftime("%FT%TZ", time.gmtime())
    entry["status"] = "complete" if mem_ok else "resource_failure"
    atomic_write_json(verdict_file, doc)

    print(
        json.dumps(
            {
                "run_key": run_key,
                "status": entry["status"],
                "exit_allocated_bytes": entry["exit_allocated_bytes"],
                "peak_allocated_mib": round(entry["peak_allocated_mib"], 2),
                "peak_reserved_mib": round(entry["peak_reserved_mib"], 2),
                "track_A_verdict": entry["tracks"].get("A", {}).get("verdict"),
                "track_B_verdict": entry["tracks"].get("B", {}).get("verdict", entry["tracks"].get("B", {}).get("status")),
                "verdict_file": str(verdict_file),
            },
            indent=2,
        ),
        flush=True,
    )
    check(mem_ok, "GPU memory postcondition failed (exit_allocated_bytes != 0 or peak VRAM >= 6.5 GiB)")


if __name__ == "__main__":
    main()
