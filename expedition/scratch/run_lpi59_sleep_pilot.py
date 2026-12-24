#!/usr/bin/env python3
"""Live-GPU Benchmark: Protected-Subspace NREM-SHY Downscaling & REM Anti-Hebbian
Spurious-Loop Unlearning on Looped Transformer Nanbeige/Nanbeige4.3-3B.

Self-contained PyTorch GPU experiment executing four sequential stages with atomic
per-stage JSON receipts (100% neutral metadata, zero host/mount paths or internal IDs):
  - Stage S0: BF16 baseline & parity verification (WT2 val PPL=31.7334, 9/16 prompts,
    BF16 holonomy=5.341537, bit-exact initial weights SHA-256), Stage D1 joint dual-loop
    Hessians H_joint = 0.5 * (H^(1) + H^(2)) on disjoint WT2 train calibration (32 x 512),
    exact 88-site eigendecomposition H_joint = U Lambda U^T (90% / 95% / 98% trace splits),
    and Stage S2 off-manifold REM subspace extraction V_REM strictly orthogonal to P_T.
  - Stage S1: Molecular NREM-SHY Protected-Subspace Downscaling before quantization:
      * S1a: BF16 pre-quantization sanity sweep across tau in {0.95, 0.90, 0.98},
        gamma in {0.75, 0.50, 0.25, 0.0} vs matched uniform shrinkage (S1_null_uniform)
        and matched-dimension Haar-random subspace shrinkage (S1_null_rand), tracking weight
        l_inf outlier range, per-group-128 max, and Frobenius norm.
      * S1b: Post-quantization RTN showdown at 4-bit (4.125 bpw) and 3-bit (3.125 bpw).
      * S1c: Post-quantization PC-WSC + DRQ showdown at 4-bit (4.125 bpw) and 3-bit
        (3.125 bpw) comparing baseline vs NREM-SHY pre-conditioned quantization on WT2 PPL,
        exact full-vocab WT2 KLD, 16-prompt accuracy, and Stage D3 cross-loop amplification.
  - Stage S2: REM Hopfield-Crick-Mitchison Anti-Hebbian Spurious-Loop Unlearning:
      * Synthetic off-manifold dream activations (random high-entropy tokens + RMS-matched
        Gaussian embeddings) fed through Loop 1 -> Loop 2; Loop-2 covariance projected
        strictly orthogonal to P_T: H_tilde_REM = P_perp H_REM P_perp.
      * Anti-Hebbian contraction W_REM(eps) = W (I - eps V_REM V_REM^T) across k in {16, 64}
        and eps in {0.05, 0.15, 0.35, 0.70, 1.0} (beneficial + overdose regimes) vs matched
        random orthogonal basis S2_null_rand inside P_perp.
      * Evaluated on strict 3-bit RTN, strict 3-bit PC-WSC+DRQ, and post-quant Q4 diagnostic
        on WT2 PPL/KLD, 16 prompts, Stage D3 cross-loop error amplification across all 22
        physical layers, and out-of-sample dream + adversarial perturbation sensitivity.
  - Stage S3: Full Sleep Cycle Braid (NREM-SHY x REM) vs standalone NREM-SHY and standalone
    REM (exact commutativity check + constructive gain vs destructive interference gates),
    exact BF16 weight restoration (weights_sha256_after == weights_sha256_before), and final
    sealed summary with 10 Hz NVML GPU power/energy telemetry.

Constraints:
  - Zero bare assert statements (explicit RuntimeError guards throughout)
  - Passes python3 -I -B, python3 -I -O -B, and python3 -I -B -W error
  - Real 10 Hz NVML telemetry with methodology disclaimer
"""

from __future__ import annotations

import os

os.environ["USE_HUB_KERNELS"] = "0"
os.environ["TRANSFORMERS_NO_KERNELS"] = "1"
os.environ["HF_HUB_DISABLE_KERNEL_DOWNLOAD"] = "1"

import argparse
import gc
import hashlib
import json
import math
import random
import re
import shutil
import tempfile
import threading
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

MODEL_ID = "Nanbeige/Nanbeige4.3-3B"
DATASET_ID = "Salesforce/wikitext"
WT2_TRAIN_PARQUET = "wikitext-2-raw-v1/train-00000-of-00001.parquet"
WT2_VAL_PARQUET = "wikitext-2-raw-v1/validation-00000-of-00001.parquet"

# Verified reference parity constants from baseline runs on identical model/splits/seed
REF_ORIG_WEIGHTS_SHA = "f013136a0fda9f48c63d45ecdc6e61347b1858802b11134c03b19ed9d1fdc415"
REF_CALIB_TOKENS_SHA = "c7e619174d02a923c890afbf0eb970ac5afb29bc0350fa31f32a61d99d8407e4"
REF_EVAL_TOKENS_SHA = "d05ef39ba38c6c9d1aa8e27177b48784ffb6875999902661035ceac3e4e7dd29"
REF_BF16_WT2_PPL = 31.7334
REF_BF16_PROMPTS_CORRECT = 9
REF_BF16_HOLONOMY_RATIO = 5.341537
REF_D1_L0_QKV_COSINE = 0.014497
REF_D1_L0_QKV_GEN_COND = 3987.686279
REF_RTN_4B_KLD = 0.474534
REF_PCWSC_DRQ_4B_KLD = 0.193114
REF_RTN_3B_KLD = 3.59069
REF_PCWSC_JOINT_3B_KLD = 1.17436
REF_PCWSC_DRQ_3B_KLD = 1.156018

NVML_DISCLAIMER = (
    "Board-level GPU power sampled via NVML nvmlDeviceGetPowerUsage at 10 Hz "
    "(trapezoidal integration over wall time); excludes host CPU, DRAM, NIC, "
    "storage, and datacenter PUE overhead."
)

FORBIDDEN_EXACT_BYTES: tuple[bytes, ...] = (
    b"EXP-",
    b"SOP-",
    b"LPI-",
    b"AUDIT-",
    b"Track S",
    b"S129",
    b"CS-",
    b"KG-",
)
FORBIDDEN_LOWER_BYTES: tuple[bytes, ...] = (
    b"/mnt/",
    b"/home/",
    b"/users/",
    b"lpi59",
)

START_MONO = time.monotonic()

EXACT_CHECK_PROMPTS: list[dict[str, Any]] = [
    {
        "id": "arith_01",
        "category": "arithmetic_algebra",
        "prompt": "Compute 37 * 29. Reply with only the integer.",
        "expected": "1073",
        "kind": "number",
    },
    {
        "id": "arith_02",
        "category": "arithmetic_algebra",
        "prompt": "Solve for x: 7x - 19 = 58. Reply with only the integer.",
        "expected": "11",
        "kind": "number",
    },
    {
        "id": "arith_03",
        "category": "arithmetic_algebra",
        "prompt": "What is 2^12 - 1000? Reply with only the integer.",
        "expected": "3096",
        "kind": "number",
    },
    {
        "id": "arith_04",
        "category": "arithmetic_algebra",
        "prompt": "Compute the sum of the first 20 positive integers (1 + 2 + ... + 20). Reply with only the integer.",
        "expected": "210",
        "kind": "number",
    },
    {
        "id": "logic_01",
        "category": "logic_number",
        "prompt": "Which number is bigger, 9.11 or 9.8? Reply with only the bigger number.",
        "expected": "9.8",
        "kind": "decimal",
    },
    {
        "id": "logic_02",
        "category": "logic_number",
        "prompt": "How many prime numbers are strictly between 20 and 40? Reply with only the integer.",
        "expected": "4",
        "kind": "number",
    },
    {
        "id": "logic_03",
        "category": "logic_number",
        "prompt": "What is the 10th Fibonacci number if F(1)=1, F(2)=1, F(3)=2, ...? Reply with only the integer.",
        "expected": "55",
        "kind": "number",
    },
    {
        "id": "logic_04",
        "category": "logic_number",
        "prompt": "If a fair six-sided die is rolled once, how many outcomes are prime numbers? Reply with only the integer.",
        "expected": "3",
        "kind": "number",
    },
    {
        "id": "fact_01",
        "category": "factual_science",
        "prompt": "What is the chemical symbol for Tungsten? Reply with only the symbol.",
        "expected": "w",
        "kind": "word",
    },
    {
        "id": "fact_02",
        "category": "factual_science",
        "prompt": "What is the capital city of Australia? Reply with only the city name.",
        "expected": "canberra",
        "kind": "word",
    },
    {
        "id": "fact_03",
        "category": "factual_science",
        "prompt": "What planet in our solar system has the largest moon, Ganymede? Reply with only the planet name.",
        "expected": "jupiter",
        "kind": "word",
    },
    {
        "id": "fact_04",
        "category": "factual_science",
        "prompt": "What is the SI unit of electrical resistance? Reply with only the unit name.",
        "expected": "ohm",
        "kind": "word",
    },
    {
        "id": "code_01",
        "category": "code_algorithm",
        "prompt": "What does Python evaluate for sum(x * x for x in range(1, 6))? Reply with only the integer.",
        "expected": "55",
        "kind": "number",
    },
    {
        "id": "code_02",
        "category": "code_algorithm",
        "prompt": "What does Python evaluate for len(set('mississippi'))? Reply with only the integer.",
        "expected": "4",
        "kind": "number",
    },
    {
        "id": "code_03",
        "category": "code_algorithm",
        "prompt": "In binary, what is the decimal integer 45? Reply with only the binary digits.",
        "expected": "101101",
        "kind": "binary",
    },
    {
        "id": "code_04",
        "category": "code_algorithm",
        "prompt": "What is the greatest common divisor of 84 and 126? Reply with only the integer.",
        "expected": "42",
        "kind": "number",
    },
]

ATTN_LINEARS = ("self_attn.q_proj", "self_attn.k_proj", "self_attn.v_proj", "self_attn.o_proj")
MLP_LINEARS = ("mlp.gate_proj", "mlp.up_proj", "mlp.down_proj")
ALL_LAYER_LINEARS = ATTN_LINEARS + MLP_LINEARS

LINEAR_TO_SITE = {
    "self_attn.q_proj": "qkv",
    "self_attn.k_proj": "qkv",
    "self_attn.v_proj": "qkv",
    "self_attn.o_proj": "o",
    "mlp.gate_proj": "gateup",
    "mlp.up_proj": "gateup",
    "mlp.down_proj": "down",
}
SITE_TO_LINEARS = {
    "qkv": ("self_attn.q_proj", "self_attn.k_proj", "self_attn.v_proj"),
    "o": ("self_attn.o_proj",),
    "gateup": ("mlp.gate_proj", "mlp.up_proj"),
    "down": ("mlp.down_proj",),
}
SITE_HOOK_LINEAR = {
    "qkv": "self_attn.q_proj",
    "o": "self_attn.o_proj",
    "gateup": "mlp.gate_proj",
    "down": "mlp.down_proj",
}
SITES_ORDER = ("qkv", "o", "gateup", "down")


def utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def elapsed_secs() -> float:
    return round(time.monotonic() - START_MONO, 2)


def log(msg: str) -> None:
    print(f"[{utc_now_iso()} | +{elapsed_secs():7.1f}s] {msg}", flush=True)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def set_all_seeds(seed: int) -> None:
    random.seed(seed)
    np.random.seed(seed)
    torch.manual_seed(seed)
    if torch.cuda.is_available():
        torch.cuda.manual_seed_all(seed)


def canonical_json_bytes(payload: dict[str, Any]) -> bytes:
    return (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")


def verify_neutral_receipt_bytes(raw: bytes) -> None:
    for pat in FORBIDDEN_EXACT_BYTES:
        if pat in raw:
            raise RuntimeError(f"Receipt hygiene violation: forbidden token {pat!r} detected")
    raw_low = raw.lower()
    for pat in FORBIDDEN_LOWER_BYTES:
        if pat in raw_low:
            raise RuntimeError(f"Receipt hygiene violation: forbidden pattern {pat!r} detected")


def write_sealed_json(path: Path, payload: dict[str, Any]) -> str:
    """Verify neutral metadata, attach canonical self-hash, and write atomically."""
    clean = dict(payload)
    clean.pop("receipt_sha256", None)
    body_bytes = canonical_json_bytes(clean)
    verify_neutral_receipt_bytes(body_bytes)
    body_sha = hashlib.sha256(body_bytes).hexdigest()
    clean["receipt_sha256"] = body_sha
    raw = canonical_json_bytes(clean)
    verify_neutral_receipt_bytes(raw)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    with tmp.open("wb") as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)
    return body_sha


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def get_host_mem_available_gib() -> float:
    try:
        with open("/proc/meminfo", "r", encoding="utf-8") as f:
            for line in f:
                if line.startswith("MemAvailable:"):
                    return round(float(line.split()[1]) / (1024.0 * 1024.0), 3)
    except OSError:
        pass
    return 0.0


def get_disk_free_gib(path: Path) -> float:
    try:
        usage = shutil.disk_usage(path)
        return round(float(usage.free) / (1024.0 ** 3), 3)
    except OSError:
        return 0.0


class NVMLPowerMonitor:
    """10 Hz background GPU power & memory sampler via pynvml."""

    def __init__(self, device_index: int = 0, sample_hz: float = 10.0) -> None:
        self.device_index = device_index
        self.interval = 1.0 / sample_hz
        self._stop = threading.Event()
        self._lock = threading.Lock()
        self._samples: list[tuple[float, float, float]] = []
        self._thread: threading.Thread | None = None
        self.available = False
        self.error: str | None = None
        self.gpu_name = "unknown"
        self.driver_version = "unknown"
        self.vram_total_gib = 0.0
        self.total_tokens_processed = 0
        self._nvml = None
        self._handle = None

    def start(self) -> None:
        try:
            import pynvml  # type: ignore

            pynvml.nvmlInit()
            handle = pynvml.nvmlDeviceGetHandleByIndex(self.device_index)
            name = pynvml.nvmlDeviceGetName(handle)
            if isinstance(name, bytes):
                name = name.decode("utf-8", errors="replace")
            drv = pynvml.nvmlSystemGetDriverVersion()
            if isinstance(drv, bytes):
                drv = drv.decode("utf-8", errors="replace")
            mem = pynvml.nvmlDeviceGetMemoryInfo(handle)
            self._nvml = pynvml
            self._handle = handle
            self.gpu_name = str(name)
            self.driver_version = str(drv)
            self.vram_total_gib = round(mem.total / (1024.0 ** 3), 3)
            self.available = True
            self._thread = threading.Thread(target=self._loop, daemon=True)
            self._thread.start()
        except Exception as exc:
            self.error = f"{type(exc).__name__}: {exc}"
            self.available = False

    def _loop(self) -> None:
        while not self._stop.is_set():
            try:
                t = time.monotonic()
                p_mw = self._nvml.nvmlDeviceGetPowerUsage(self._handle)
                mem = self._nvml.nvmlDeviceGetMemoryInfo(self._handle)
                p_w = float(p_mw) / 1000.0
                used_gib = float(mem.used) / (1024.0 ** 3)
                with self._lock:
                    self._samples.append((t, p_w, used_gib))
            except Exception:
                pass
            self._stop.wait(self.interval)

    def add_tokens(self, n_tokens: int) -> None:
        with self._lock:
            self.total_tokens_processed += int(n_tokens)

    def snapshot(self) -> dict[str, Any]:
        with self._lock:
            samples = list(self._samples)
            toks = int(self.total_tokens_processed)
        peak_torch_gib = (
            round(torch.cuda.max_memory_allocated() / (1024.0 ** 3), 3)
            if torch.cuda.is_available()
            else 0.0
        )
        if not self.available or len(samples) < 2:
            return {
                "nvml_available": self.available,
                "nvml_error": self.error,
                "gpu_name": self.gpu_name,
                "driver_version": self.driver_version,
                "vram_total_gib": self.vram_total_gib,
                "peak_vram_torch_gib": peak_torch_gib,
                "nvml_samples": len(samples),
                "total_tokens_processed": toks,
                "nvml_methodology_disclaimer": NVML_DISCLAIMER,
            }
        ts = np.array([s[0] for s in samples], dtype=np.float64)
        pw = np.array([s[1] for s in samples], dtype=np.float64)
        mem = np.array([s[2] for s in samples], dtype=np.float64)
        dt = np.diff(ts)
        energy_j = float(np.sum(0.5 * (pw[:-1] + pw[1:]) * dt))
        wall_s = float(ts[-1] - ts[0])
        energy_wh = energy_j / 3600.0
        avg_w = energy_j / max(wall_s, 1e-6)
        j_per_tok = energy_j / max(toks, 1) if toks > 0 else None
        tok_per_j = toks / max(energy_j, 1e-9) if toks > 0 else None
        return {
            "nvml_available": True,
            "gpu_name": self.gpu_name,
            "driver_version": self.driver_version,
            "vram_total_gib": self.vram_total_gib,
            "nvml_samples": len(samples),
            "nvml_wall_secs": round(wall_s, 2),
            "nvml_avg_power_w": round(avg_w, 3),
            "nvml_peak_power_w": round(float(np.max(pw)), 3),
            "energy_j_run": round(energy_j, 3),
            "energy_wh_run": round(energy_wh, 5),
            "total_tokens_processed": toks,
            "energy_j_per_tok": round(j_per_tok, 6) if j_per_tok is not None else None,
            "energy_tok_per_j": round(tok_per_j, 6) if tok_per_j is not None else None,
            "peak_vram_nvml_gib": round(float(np.max(mem)), 3),
            "peak_vram_torch_gib": peak_torch_gib,
            "nvml_methodology_disclaimer": NVML_DISCLAIMER,
        }

    def stop(self) -> dict[str, Any]:
        self._stop.set()
        if self._thread is not None:
            self._thread.join(timeout=2.0)
        snap = self.snapshot()
        if self.available and self._nvml is not None:
            try:
                self._nvml.nvmlShutdown()
            except Exception:
                pass
        return snap


# ---------------------------------------------------------------------------
# Exact Quantization Operators (Bit-Identical to Verified Reference, Optimized)
# ---------------------------------------------------------------------------


def rtn_symmetric_2d(w: torch.Tensor, bits: int = 4, group_size: int = 128) -> torch.Tensor:
    """Per-group symmetric RTN with fp16-cast scale on grid [-qmax, +qmax]."""
    orig_dtype = w.dtype
    wf = w.detach().float()
    rows, cols = wf.shape
    require(cols % group_size == 0, f"cols={cols} must be divisible by group_size={group_size}")
    qmax = float((1 << (bits - 1)) - 1)
    wg = wf.reshape(rows, cols // group_size, group_size)
    sc = (
        (wg.abs().amax(dim=-1, keepdim=True) / qmax)
        .clamp_min(1e-8)
        .to(torch.float16)
        .float()
        .clamp_min(1e-7)
    )
    q = torch.round(wg / sc).clamp(-qmax, qmax)
    return (q * sc).reshape(rows, cols).to(orig_dtype)


def build_pcwsc_chol(hessian: torch.Tensor, a_rel: float = 0.15) -> tuple[torch.Tensor | None, float]:
    """Compute upper-triangular Cholesky factor of (H + a*I)^{-1} with progressive damping fallback."""
    cols = hessian.shape[0]
    device = hessian.device
    h = 0.5 * (hessian.float() + hessian.float().t())
    mean_diag = float(torch.diag(h).mean().item())
    if not math.isfinite(mean_diag) or mean_diag <= 1e-12:
        return None, 0.0
    ridge = a_rel * mean_diag
    idx = torch.arange(cols, device=device)
    for mult in (1.0, 2.0, 10.0, 50.0):
        try:
            h_d = h.clone()
            h_d[idx, idx] += mult * ridge
            l_mat = torch.linalg.cholesky(h_d)
            h_inv = torch.cholesky_inverse(l_mat)
            chol = torch.linalg.cholesky(h_inv, upper=True)
            return chol, mult * a_rel
        except RuntimeError:
            continue
    return None, 0.0


def pcwsc_symmetric_from_chol(
    w: torch.Tensor,
    chol: torch.Tensor,
    bits: int = 4,
    group_size: int = 128,
    block_size: int = 128,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Exact symmetric PC-WSC (ridge-stabilized Cholesky-inverse GPTQ) using fused addr_/addmm_."""
    orig_dtype = w.dtype
    wf = w.detach().float().clone()
    rows, cols = wf.shape
    require(cols % group_size == 0, f"cols={cols} must be divisible by group_size={group_size}")
    require(block_size == group_size, "block_size must equal group_size for aligned symmetric scales")
    qmax = float((1 << (bits - 1)) - 1)
    q_out = torch.empty_like(wf)
    scales = torch.empty((rows, cols // group_size), dtype=torch.float32, device=w.device)

    for i1 in range(0, cols, block_size):
        i2 = min(i1 + block_size, cols)
        cnt = i2 - i1
        w_blk = wf[:, i1:i2].clone()
        q_blk = torch.empty_like(w_blk)
        err_blk = torch.empty_like(w_blk)
        hinv_blk = chol[i1:i2, i1:i2]
        hinv_diag_list = torch.diagonal(hinv_blk).detach().cpu().tolist()

        sc = (
            (w_blk.abs().amax(dim=-1) / qmax)
            .clamp_min(1e-8)
            .to(torch.float16)
            .float()
            .clamp_min(1e-7)
        )
        scales[:, i1 // group_size] = sc
        inv_sc = 1.0 / sc

        for j in range(cnt):
            wj = w_blk[:, j]
            qj = torch.round(wj * inv_sc).clamp_(-qmax, qmax).mul_(sc)
            q_blk[:, j] = qj
            d = float(hinv_diag_list[j])
            if abs(d) < 1e-8:
                d = 1e-8 if d >= 0.0 else -1e-8
            err = (wj - qj).mul_(1.0 / d)
            err_blk[:, j] = err
            if j + 1 < cnt:
                w_blk[:, j + 1 :].addr_(err, hinv_blk[j, j + 1 :], alpha=-1.0)

        q_out[:, i1:i2] = q_blk
        if i2 < cols:
            wf[:, i2:].addmm_(err_blk, chol[i1:i2, i2:], beta=1.0, alpha=-1.0)

    return q_out.to(orig_dtype), scales


def worst_direction_rayleigh(
    delta: torch.Tensor,
    l_c: torch.Tensor,
    n_iter: int = 15,
) -> tuple[float, torch.Tensor]:
    """Power iteration for lambda_max(C^{-1/2} Delta^T Delta C^{-1/2}) and u with u^T C u = 1."""
    cols = l_c.shape[0]
    z = torch.ones((cols, 1), dtype=delta.dtype, device=delta.device)
    z = z / z.norm().clamp_min(1e-12)
    l_ct = l_c.t()
    for _ in range(n_iter):
        u = torch.linalg.solve_triangular(l_ct, z, upper=True)
        p = torch.matmul(delta, u)
        pn = p.norm().clamp_min(1e-12)
        p = p / pn
        rhs = torch.matmul(delta.t(), p)
        z = torch.linalg.solve_triangular(l_c, rhs, upper=False)
        zn = z.norm().clamp_min(1e-12)
        z = z / zn
    u = torch.linalg.solve_triangular(l_ct, z, upper=True).squeeze(1)
    du = torch.matmul(delta, u)
    lam = float(torch.dot(du, du).item())
    return lam, u


def worst_direction_rayleigh_batched_sparse(
    d_cur: torch.Tensor,
    l_c: torch.Tensor,
    cands: list[tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]],
    n_iter: int = 14,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Batched exact power iteration for K sparse rank-1/2 perturbations of d_cur without cloning d_cur."""
    k = len(cands)
    cols = l_c.shape[0]
    z = torch.ones((cols, k), dtype=d_cur.dtype, device=d_cur.device)
    z = z / z.norm(dim=0, keepdim=True).clamp_min(1e-12)
    l_ct = l_c.t()
    for _ in range(n_iter):
        u = torch.linalg.solve_triangular(l_ct, z, upper=True)
        p = torch.matmul(d_cur, u)
        for idx, (sel, c1, s1, psel, c2, s2) in enumerate(cands):
            p[:, idx].index_add_(0, sel, s1 * u[c1, idx])
            if psel.numel() > 0:
                p[:, idx].index_add_(0, psel, s2 * u[c2, idx])
        p = p / p.norm(dim=0, keepdim=True).clamp_min(1e-12)
        rhs = torch.matmul(d_cur.t(), p)
        for idx, (sel, c1, s1, psel, c2, s2) in enumerate(cands):
            rhs[:, idx].scatter_add_(0, c1, s1 * p[sel, idx])
            if psel.numel() > 0:
                rhs[:, idx].scatter_add_(0, c2, s2 * p[psel, idx])
        z = torch.linalg.solve_triangular(l_c, rhs, upper=False)
        z = z / z.norm(dim=0, keepdim=True).clamp_min(1e-12)
    u = torch.linalg.solve_triangular(l_ct, z, upper=True)
    p = torch.matmul(d_cur, u)
    for idx, (sel, c1, s1, psel, c2, s2) in enumerate(cands):
        p[:, idx].index_add_(0, sel, s1 * u[c1, idx])
        if psel.numel() > 0:
            p[:, idx].index_add_(0, psel, s2 * u[c2, idx])
    lams = torch.sum(p * p, dim=0)
    return lams, u


def build_tikhonov_factor(hessian: torch.Tensor, beta: float = 0.10) -> tuple[torch.Tensor, torch.Tensor]:
    """Return trace-normalized H_norm (mean diag = 1) and Cholesky factor L_c of C = (1-beta)H_norm + beta*I."""
    cols = hessian.shape[0]
    device = hessian.device
    h = 0.5 * (hessian.float() + hessian.float().t())
    mean_diag = float(torch.diag(h).mean().item())
    require(math.isfinite(mean_diag) and mean_diag > 1e-12, f"Invalid Hessian mean_diag={mean_diag}")
    h_norm = h / mean_diag
    c_mat = (1.0 - beta) * h_norm
    idx = torch.arange(cols, device=device)
    c_mat[idx, idx] += beta
    l_c = torch.linalg.cholesky(c_mat)
    return h_norm, l_c


def drq_refine_symmetric(
    w: torch.Tensor,
    q_init: torch.Tensor,
    scales: torch.Tensor,
    h_norm: torch.Tensor,
    l_c: torch.Tensor,
    bits: int = 4,
    group_size: int = 128,
    alpha: float = 0.30,
    max_rounds: int = 3,
    max_cal_inc: float = 0.03,
    top_k_per_row: int = 8,
    power_iters: int = 14,
) -> tuple[torch.Tensor, dict[str, Any]]:
    """Exact DRQ Algorithm 1 / Appendix C (arXiv:2610.11226) with vectorized pairs & batched Rayleigh."""
    orig_dtype = w.dtype
    wf = w.detach().float()
    q_cur = q_init.detach().float().clone()
    rows, cols = wf.shape
    qmax = float((1 << (bits - 1)) - 1)
    sc_full = scales.repeat_interleave(group_size, dim=1)[:, :cols]
    h_diag = torch.diag(h_norm)

    d0 = q_cur - wf
    dh_cur = torch.matmul(d0, h_norm)
    l0 = float(torch.sum(dh_cur * d0).item())
    lam0, u_cur = worst_direction_rayleigh(d0, l_c, n_iter=power_iters)
    obj0 = l0 + alpha * lam0

    l_cur = l0
    lam_cur = lam0
    obj_cur = obj0
    accepted_rounds = 0
    total_rows_updated = 0
    total_pairs_used = 0
    tri_a, tri_b = torch.triu_indices(top_k_per_row, top_k_per_row, offset=1, device=wf.device)
    r_arange = torch.arange(rows, device=wf.device)

    for _round in range(max_rounds):
        d_cur = q_cur - wf
        if _round > 0:
            dh_cur = torch.matmul(d_cur, h_norm)
        du = torch.matmul(d_cur, u_cur)
        grad = dh_cur + alpha * torch.outer(du, u_cur)
        a_col = h_diag + alpha * (u_cur * u_cur)

        q_int = torch.round(q_cur / sc_full)
        valid_p = (q_int + 1.0) <= (qmax + 1e-4)
        valid_m = (q_int - 1.0) >= (-qmax - 1e-4)
        sc_sq = sc_full * sc_full
        a_sc_sq = a_col.unsqueeze(0) * sc_sq
        two_g_sc = 2.0 * grad * sc_full

        dj_p = torch.where(valid_p, two_g_sc + a_sc_sq, torch.full_like(two_g_sc, 1e30))
        dj_m = torch.where(valid_m, -two_g_sc + a_sc_sq, torch.full_like(two_g_sc, 1e30))

        take_p = dj_p <= dj_m
        dj_best = torch.where(take_p, dj_p, dj_m)
        step_best = torch.where(take_p, sc_full, -sc_full)

        top_vals, top_cols = torch.topk(-dj_best, k=top_k_per_row, dim=1)
        top_dj = -top_vals
        top_step = torch.gather(step_best, 1, top_cols)

        ca = top_cols[:, tri_a]
        cb = top_cols[:, tri_b]
        sa = top_step[:, tri_a]
        sb = top_step[:, tri_b]
        dja = top_dj[:, tri_a]
        djb = top_dj[:, tri_b]
        u_top = u_cur[top_cols]
        cross = h_norm[ca, cb] + alpha * u_top[:, tri_a] * u_top[:, tri_b]
        pair_decs = -(dja + djb + 2.0 * cross * sa * sb)

        max_pair_dec, max_pair_idx = pair_decs.max(dim=1)
        single_dec = -top_dj[:, 0]
        use_pair = max_pair_dec > single_dec

        best_dec = torch.where(use_pair, max_pair_dec, single_dec)
        best_c1 = torch.where(use_pair, ca[r_arange, max_pair_idx], top_cols[:, 0])
        best_s1 = torch.where(use_pair, sa[r_arange, max_pair_idx], top_step[:, 0])
        best_c2 = torch.where(
            use_pair, cb[r_arange, max_pair_idx], torch.zeros(rows, dtype=torch.long, device=wf.device)
        )
        best_s2 = torch.where(
            use_pair, sb[r_arange, max_pair_idx], torch.zeros(rows, dtype=wf.dtype, device=wf.device)
        )
        best_is_pair = use_pair

        pos_rows = torch.nonzero(best_dec > 0.0, as_tuple=False).squeeze(1)
        if pos_rows.numel() == 0:
            break
        order = torch.argsort(best_dec[pos_rows], descending=True)
        ranked_rows = pos_rows[order]

        c1_r = best_c1[ranked_rows]
        s1_r = best_s1[ranked_rows]
        isp_r = best_is_pair[ranked_rows]
        c2_r = best_c2[ranked_rows]
        s2_r = best_s2[ranked_rows]

        dl_cal = 2.0 * dh_cur[ranked_rows, c1_r] * s1_r + h_diag[c1_r] * (s1_r * s1_r)
        if bool(isp_r.any().item()):
            dl_pair_extra = (
                2.0 * dh_cur[ranked_rows, c2_r] * s2_r
                + h_diag[c2_r] * (s2_r * s2_r)
                + 2.0 * h_norm[c1_r, c2_r] * s1_r * s2_r
            )
            dl_cal = torch.where(isp_r, dl_cal + dl_pair_extra, dl_cal)
        cum_dl_cal = torch.cumsum(dl_cal.double(), dim=0)

        n_pos = int(ranked_rows.numel())
        cands: list[tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]] = []
        cand_meta: list[tuple[int, float, int]] = []
        tested_counts: set[int] = set()
        for frac in (1.0 / 32.0, 1.0 / 16.0, 1.0 / 8.0, 1.0 / 4.0, 1.0 / 2.0, 1.0):
            cnt = max(1, int(round(frac * n_pos)))
            if cnt in tested_counts:
                continue
            tested_counts.add(cnt)
            l_cand = l_cur + float(cum_dl_cal[cnt - 1].item())
            if l_cand > l0 * (1.0 + max_cal_inc):
                continue
            sel = ranked_rows[:cnt]
            psel = sel[best_is_pair[sel]]
            cands.append((sel, best_c1[sel], best_s1[sel], psel, best_c2[psel], best_s2[psel]))
            cand_meta.append((cnt, l_cand, int(psel.numel())))

        if not cands:
            break

        lams, us = worst_direction_rayleigh_batched_sparse(d_cur, l_c, cands, n_iter=power_iters)
        best_idx = -1
        best_cand_obj = obj_cur
        for idx, (_cnt, l_cand, _pcnt) in enumerate(cand_meta):
            lam_t = float(lams[idx].item())
            obj_t = l_cand + alpha * lam_t
            if obj_t < best_cand_obj:
                best_cand_obj = obj_t
                best_idx = idx

        if best_idx < 0:
            break

        sel, c1s, s1s, psel, c2s, s2s = cands[best_idx]
        cnt, l_cand, pcnt = cand_meta[best_idx]
        q_cur[sel, c1s] += s1s
        if psel.numel() > 0:
            q_cur[psel, c2s] += s2s
        l_cur = l_cand
        lam_cur = float(lams[best_idx].item())
        obj_cur = best_cand_obj
        u_cur = us[:, best_idx].contiguous()
        accepted_rounds += 1
        total_rows_updated += cnt
        total_pairs_used += pcnt

    stats = {
        "cal_mse_init": round(l0, 6),
        "cal_mse_final": round(l_cur, 6),
        "cal_mse_rel_delta": round((l_cur - l0) / max(l0, 1e-12), 6),
        "rayleigh_lmax_init": round(lam0, 6),
        "rayleigh_lmax_final": round(lam_cur, 6),
        "rayleigh_lmax_rel_delta": round((lam_cur - lam0) / max(lam0, 1e-12), 6),
        "drq_obj_init": round(obj0, 6),
        "drq_obj_final": round(obj_cur, 6),
        "drq_obj_rel_delta": round((obj_cur - obj0) / max(obj0, 1e-12), 6),
        "accepted_rounds": accepted_rounds,
        "rows_updated": total_rows_updated,
        "pair_updates": total_pairs_used,
    }
    return q_cur.to(orig_dtype), stats


# ---------------------------------------------------------------------------
# Stage S1 (NREM-SHY) & Stage S2 (REM Anti-Hebbian) Exact Linear Operators
# ---------------------------------------------------------------------------


def compute_hessian_eigh_splits(
    hessian: torch.Tensor,
    taus: tuple[float, ...] = (0.90, 0.95, 0.98),
) -> dict[str, Any]:
    """Eigendecompose symmetric PSD Hessian H = U Lambda U^T and find trace-capture ranks."""
    h_sym = 0.5 * (hessian.float() + hessian.float().t())
    d = int(h_sym.shape[0])
    evals_asc, evecs_asc = torch.linalg.eigh(h_sym)
    evals = torch.flip(evals_asc, dims=[0]).clamp_min(0.0)
    evecs = torch.flip(evecs_asc, dims=[1])
    tot = float(evals.double().sum().item())
    require(math.isfinite(tot) and tot > 1e-12, f"Invalid Hessian trace {tot}")
    cum = torch.cumsum(evals.double(), dim=0) / tot

    ranks: dict[str, int] = {}
    actual_tr: dict[str, float] = {}
    for tau in taus:
        key = f"r{int(round(tau * 100))}"
        hits = torch.nonzero(cum >= tau, as_tuple=False)
        r = int(hits[0].item()) + 1 if hits.numel() > 0 else d
        r = max(1, min(d, r))
        ranks[key] = r
        actual_tr[key] = round(float(cum[r - 1].item()), 6)

    max_r = max(ranks.values())
    return {
        "d": d,
        "trace": round(tot, 6),
        "evals": evals,
        "u_max": evecs[:, :max_r].contiguous(),
        "ranks": ranks,
        "actual_trace_captured": actual_tr,
    }


def apply_nrem_shy_matrix(w: torch.Tensor, u_tagged: torch.Tensor, gamma: float) -> torch.Tensor:
    """Apply W_SHY(gamma) = W P_T + gamma W P_perp = gamma W + (1 - gamma) (W U_T) U_T^T."""
    if abs(gamma - 1.0) < 1e-12:
        return w.clone()
    orig_dtype = w.dtype
    wf = w.detach().float()
    ut = u_tagged.to(device=wf.device, dtype=torch.float32)
    w_proj = torch.matmul(torch.matmul(wf, ut), ut.t())
    out = gamma * wf + (1.0 - gamma) * w_proj
    return out.to(orig_dtype)


def apply_null_uniform_matrix(w: torch.Tensor, gamma: float) -> torch.Tensor:
    """Matched Null S1_null_uniform: W_unif(gamma) = gamma * W."""
    return (w.detach().float() * float(gamma)).to(w.dtype)


def build_haar_random_basis(d: int, r: int, seed_int: int, device: torch.device) -> torch.Tensor:
    """Generate Haar-uniform orthonormal frame Q in R^{d x r} via thin QR of Gaussian matrix."""
    gen = torch.Generator(device="cpu")
    gen.manual_seed(int(seed_int))
    g_mat = torch.randn((d, r), generator=gen, dtype=torch.float32).to(device)
    q_mat, _ = torch.linalg.qr(g_mat, mode="reduced")
    return q_mat


def apply_null_rand_matrix(
    w: torch.Tensor,
    r_tagged: int,
    gamma: float,
    seed_int: int,
) -> torch.Tensor:
    """Matched Null S1_null_rand: shrink a Haar-random subspace of exact dimension (d - r_tagged)."""
    d = int(w.shape[1])
    r_perp = d - int(r_tagged)
    if r_perp <= 0 or abs(gamma - 1.0) < 1e-12:
        return w.clone()
    orig_dtype = w.dtype
    wf = w.detach().float()
    if r_tagged <= r_perp:
        q_t = build_haar_random_basis(d, r_tagged, seed_int, wf.device)
        w_t = torch.matmul(torch.matmul(wf, q_t), q_t.t())
        out = gamma * wf + (1.0 - gamma) * w_t
    else:
        q_p = build_haar_random_basis(d, r_perp, seed_int, wf.device)
        w_p = torch.matmul(torch.matmul(wf, q_p), q_p.t())
        out = wf - (1.0 - gamma) * w_p
    return out.to(orig_dtype)


def apply_rem_contraction_matrix(
    w: torch.Tensor,
    v_rem: torch.Tensor | None,
    eps: float,
    k: int,
) -> torch.Tensor:
    """Apply bounded anti-Hebbian contraction W_REM(eps) = W (I - eps V_k V_k^T)."""
    if v_rem is None or v_rem.shape[1] == 0 or k <= 0 or abs(eps) < 1e-12:
        return w.clone()
    orig_dtype = w.dtype
    wf = w.detach().float()
    k_use = min(int(k), int(v_rem.shape[1]))
    vk = v_rem[:, :k_use].to(device=wf.device, dtype=torch.float32)
    out = wf - float(eps) * torch.matmul(torch.matmul(wf, vk), vk.t())
    return out.to(orig_dtype)


def compute_rem_subspace_from_activations(
    x2_dream: torch.Tensor,
    u_tagged: torch.Tensor,
    max_k: int = 64,
    null_seed: int = 12345,
) -> dict[str, Any]:
    """Compute exact top-k eigenvectors V_REM of H_tilde_REM = P_perp H_REM P_perp and matched V_rand in P_perp."""
    n_tok, d = int(x2_dream.shape[0]), int(x2_dream.shape[1])
    device = x2_dream.device
    ut = u_tagged.to(device=device, dtype=torch.float32)
    r_tagged = int(ut.shape[1])
    r_perp = d - r_tagged

    x2_c = x2_dream.float() - x2_dream.float().mean(dim=0, keepdim=True)
    tr_raw = float((x2_c * x2_c).sum().double().item() / max(n_tok, 1))

    # Two-pass projection strictly orthogonal to P_T = U_T U_T^T
    x2_perp = x2_c - torch.matmul(torch.matmul(x2_c, ut), ut.t())
    x2_perp = x2_perp - torch.matmul(torch.matmul(x2_perp, ut), ut.t())
    tr_perp = float((x2_perp * x2_perp).sum().double().item() / max(n_tok, 1))
    perp_trace_frac = tr_perp / max(tr_raw, 1e-12)

    if r_perp <= 0 or tr_perp <= 1e-12:
        return {
            "v_rem": torch.empty((d, 0), dtype=torch.float32),
            "v_rand": torch.empty((d, 0), dtype=torch.float32),
            "k_eff": 0,
            "r_perp": r_perp,
            "tr_raw": round(tr_raw, 6),
            "tr_perp": round(tr_perp, 6),
            "perp_trace_frac": round(perp_trace_frac, 6),
            "rem_tr_frac_16": 0.0,
            "rem_tr_frac_64": 0.0,
            "v_rem_orth_leak": 0.0,
            "v_rem_gram_err": 0.0,
            "v_rand_orth_leak": 0.0,
        }

    # Exact dual Gram matrix G = (1/N) X2_perp X2_perp^T has identical non-zero spectrum to H_tilde_REM
    gram = torch.matmul(x2_perp, x2_perp.t()) / float(n_tok)
    gram = 0.5 * (gram + gram.t())
    evals_g_asc, evecs_g_asc = torch.linalg.eigh(gram)
    evals_g = torch.flip(evals_g_asc, dims=[0]).clamp_min(0.0)
    evecs_g = torch.flip(evecs_g_asc, dims=[1])

    lam_thresh = max(1e-10, float(evals_g[0].item()) * 1e-7) if evals_g.numel() > 0 else 1e-10
    n_pos = int((evals_g > lam_thresh).sum().item())
    k_eff = min(int(max_k), r_perp, n_pos)

    if k_eff <= 0:
        return {
            "v_rem": torch.empty((d, 0), dtype=torch.float32),
            "v_rand": torch.empty((d, 0), dtype=torch.float32),
            "k_eff": 0,
            "r_perp": r_perp,
            "tr_raw": round(tr_raw, 6),
            "tr_perp": round(tr_perp, 6),
            "perp_trace_frac": round(perp_trace_frac, 6),
            "rem_tr_frac_16": 0.0,
            "rem_tr_frac_64": 0.0,
            "v_rem_orth_leak": 0.0,
            "v_rem_gram_err": 0.0,
            "v_rand_orth_leak": 0.0,
        }

    top_lam = evals_g[:k_eff]
    top_u = evecs_g[:, :k_eff]
    v_raw = torch.matmul(x2_perp.t(), top_u) / torch.sqrt(top_lam.unsqueeze(0) * float(n_tok)).clamp_min(1e-12)
    # Two-pass orthogonalization strictly inside P_perp + QR orthonormalization
    v_raw = v_raw - torch.matmul(ut, torch.matmul(ut.t(), v_raw))
    v_rem, _ = torch.linalg.qr(v_raw, mode="reduced")
    v_rem = v_rem - torch.matmul(ut, torch.matmul(ut.t(), v_rem))
    v_rem, _ = torch.linalg.qr(v_rem, mode="reduced")

    orth_leak = float(torch.matmul(ut.t(), v_rem).abs().max().item())
    eye_k = torch.eye(k_eff, dtype=torch.float32, device=device)
    gram_err = float((torch.matmul(v_rem.t(), v_rem) - eye_k).abs().max().item())

    # Matched Haar-random k_eff-frame strictly inside P_perp
    gen = torch.Generator(device="cpu")
    gen.manual_seed(int(null_seed))
    g_rand = torch.randn((d, k_eff), generator=gen, dtype=torch.float32).to(device)
    g_rand = g_rand - torch.matmul(ut, torch.matmul(ut.t(), g_rand))
    v_rand, _ = torch.linalg.qr(g_rand, mode="reduced")
    v_rand = v_rand - torch.matmul(ut, torch.matmul(ut.t(), v_rand))
    v_rand, _ = torch.linalg.qr(v_rand, mode="reduced")
    rand_orth_leak = float(torch.matmul(ut.t(), v_rand).abs().max().item())

    tr_16 = float(evals_g[: min(16, k_eff)].double().sum().item()) / max(tr_perp, 1e-12)
    tr_64 = float(evals_g[: min(64, k_eff)].double().sum().item()) / max(tr_perp, 1e-12)

    return {
        "v_rem": v_rem.detach().cpu(),
        "v_rand": v_rand.detach().cpu(),
        "k_eff": k_eff,
        "r_perp": r_perp,
        "tr_raw": round(tr_raw, 6),
        "tr_perp": round(tr_perp, 6),
        "perp_trace_frac": round(perp_trace_frac, 6),
        "rem_tr_frac_16": round(min(1.0, tr_16), 6),
        "rem_tr_frac_64": round(min(1.0, tr_64), 6),
        "v_rem_orth_leak": float(orth_leak),
        "v_rem_gram_err": float(gram_err),
        "v_rand_orth_leak": float(rand_orth_leak),
    }


# ---------------------------------------------------------------------------
# Stage D1 Covariance Shift Parity Helper
# ---------------------------------------------------------------------------


def generalized_max_eigenvalue(
    h_ref: torch.Tensor,
    h_tgt: torch.Tensor,
    a_rel: float = 0.15,
    n_iter: int = 25,
) -> float:
    """Compute lambda_max((H_ref + a*I)^{-1/2} H_tgt (H_ref + a*I)^{-1/2}) via Cholesky + power iter."""
    cols = h_ref.shape[0]
    device = h_ref.device
    a_mat = 0.5 * (h_ref.float() + h_ref.float().t())
    b_mat = 0.5 * (h_tgt.float() + h_tgt.float().t())
    mean_diag = float(torch.diag(a_mat).mean().item())
    if not math.isfinite(mean_diag) or mean_diag <= 1e-12:
        return float("nan")
    ridge = a_rel * mean_diag
    idx = torch.arange(cols, device=device)
    a_mat[idx, idx] += ridge
    l_mat = torch.linalg.cholesky(a_mat)
    l_t = l_mat.t()

    z = torch.ones((cols, 1), dtype=torch.float32, device=device)
    z = z / z.norm().clamp_min(1e-12)
    lam = 0.0
    for _ in range(n_iter):
        v = torch.linalg.solve_triangular(l_t, z, upper=True)
        bv = torch.matmul(b_mat, v)
        w = torch.linalg.solve_triangular(l_mat, bv, upper=False)
        lam = float(torch.sum(z * w).item())
        wn = w.norm().clamp_min(1e-12)
        z = w / wn
    return lam


def compute_hessian_pair_metrics(
    h_a: torch.Tensor,
    h_b: torch.Tensor,
    a_rel: float = 0.15,
) -> dict[str, float]:
    """Compute trace-normalized Frobenius shift, cosine similarity, and generalized condition ratio."""
    a = 0.5 * (h_a.float() + h_a.float().t())
    b = 0.5 * (h_b.float() + h_b.float().t())
    cols = a.shape[0]
    tr_a = float(torch.diag(a).sum().item())
    tr_b = float(torch.diag(b).sum().item())
    norm_a = float(torch.linalg.norm(a, ord="fro").item())
    norm_b = float(torch.linalg.norm(b, ord="fro").item())
    cos_sim = float(torch.sum(a * b).item()) / max(norm_a * norm_b, 1e-12)
    a_norm = a / max(tr_a / cols, 1e-12)
    b_norm = b / max(tr_b / cols, 1e-12)
    rel_frob_norm = float(torch.linalg.norm(b_norm - a_norm, ord="fro").item()) / max(
        float(torch.linalg.norm(a_norm, ord="fro").item()), 1e-12
    )
    gen_lmax_norm = generalized_max_eigenvalue(a_norm, b_norm, a_rel=a_rel, n_iter=25)
    return {
        "cosine_sim": round(cos_sim, 6),
        "rel_frob_trace_norm": round(rel_frob_norm, 6),
        "gen_cond_lmax_norm": round(gen_lmax_norm, 6),
    }


# ---------------------------------------------------------------------------
# Prompt Scoring, Data Loading, & Bit-Exact Weight Management
# ---------------------------------------------------------------------------


def score_exact_answer(raw_text: str, expected: str, kind: str) -> tuple[bool, str]:
    txt = raw_text.strip()
    if "</think>" in txt:
        txt = txt.split("</think>")[-1].strip()
    txt_clean = txt.strip(" \t\r\n`\"'*.,:;!?()[]{}")
    first_line = txt_clean.splitlines()[0].strip() if txt_clean else ""

    if kind == "number":
        nums = re.findall(r"-?\d+", first_line)
        if not nums:
            nums = re.findall(r"-?\d+", txt_clean)
        pred = nums[-1] if nums else ""
        return (pred == expected), pred
    if kind == "decimal":
        nums = re.findall(r"-?\d+(?:\.\d+)?", first_line)
        if not nums:
            nums = re.findall(r"-?\d+(?:\.\d+)?", txt_clean)
        pred = nums[0] if nums else ""
        return (pred == expected), pred
    if kind == "binary":
        bins = re.findall(r"[01]{4,}", first_line)
        if not bins:
            bins = re.findall(r"[01]{4,}", txt_clean)
        pred = bins[0] if bins else ""
        return (pred == expected), pred
    words = re.findall(r"[A-Za-z]+", first_line)
    if not words:
        words = re.findall(r"[A-Za-z]+", txt_clean)
    pred = words[0].lower() if words else ""
    if pred == expected.lower():
        return True, pred
    if expected.lower() == "ohm" and pred in ("ohm", "ohms"):
        return True, pred
    return False, pred


def load_wt2_chunks(
    tokenizer: Any,
    parquet_relpath: str,
    n_chunks: int = 32,
    seq_len: int = 512,
    cache_dir: str = "/tmp/wt2_cache",
) -> tuple[torch.Tensor, str]:
    """Download WikiText-2 parquet from HF Hub and build deterministic non-overlapping chunks."""
    import pyarrow.parquet as pq
    from huggingface_hub import hf_hub_download

    local_pq = hf_hub_download(
        repo_id=DATASET_ID,
        filename=parquet_relpath,
        repo_type="dataset",
        local_dir=cache_dir,
    )
    table = pq.read_table(local_pq, columns=["text"])
    texts = [t.strip() for t in table["text"].to_pylist() if isinstance(t, str) and t.strip()]
    joined = "\n\n".join(texts)
    needed = n_chunks * seq_len
    prefix_chars = max(500_000, needed * 12)
    sample_text = joined[:prefix_chars] if len(joined) > prefix_chars else joined
    token_ids = tokenizer.encode(sample_text, add_special_tokens=False)
    if len(token_ids) < needed and len(sample_text) < len(joined):
        token_ids = tokenizer.encode(joined, add_special_tokens=False)
    require(len(token_ids) >= needed, f"Not enough tokens in {parquet_relpath}: {len(token_ids)} < {needed}")
    arr = np.asarray(token_ids[:needed], dtype=np.int64).reshape(n_chunks, seq_len)
    split_sha = hashlib.sha256(arr.tobytes()).hexdigest()
    return torch.from_numpy(arr), split_sha


def get_submodule_by_path(layer: nn.Module, rel_path: str) -> nn.Linear:
    cur: Any = layer
    for part in rel_path.split("."):
        cur = getattr(cur, part)
    require(isinstance(cur, nn.Linear), f"Expected nn.Linear at {rel_path}, got {type(cur)}")
    return cur


def sha256_decoder_linears(model: nn.Module) -> str:
    """Exact bit-level SHA-256 across all 154 physical decoder linear weights."""
    h = hashlib.sha256()
    for l_idx, layer in enumerate(model.model.layers):
        for rel in ALL_LAYER_LINEARS:
            w = get_submodule_by_path(layer, rel).weight.detach().to("cpu").contiguous()
            h.update(f"L{l_idx}:{rel}:{tuple(w.shape)}:{w.dtype}".encode("utf-8"))
            h.update(memoryview(w.view(torch.uint8).numpy()))
    return h.hexdigest()


class DecoderWeightsSnapshot:
    """Bit-exact decoder linear snapshot in CPU RAM (with per-layer disk fallback if RAM is low)."""

    def __init__(
        self,
        model: nn.Module | None,
        disk_fallback_dir: Path,
        min_ram_gib: float = 11.0,
        precomputed_state: dict[str, torch.Tensor] | None = None,
    ) -> None:
        self._disk_dir: Path | None = None
        self._ram_state: dict[str, torch.Tensor] | None = None
        self._layer_cache_idx: int = -1
        self._layer_cache_dict: dict[str, torch.Tensor] | None = None

        if precomputed_state is not None:
            self._ram_state = precomputed_state
            self.sha256 = ""
            self.storage_mode = "cpu_ram_wrapped"
            return

        require(model is not None, "DecoderWeightsSnapshot requires model or precomputed_state")
        state: dict[str, torch.Tensor] = {}
        for l_idx, layer in enumerate(model.model.layers):  # type: ignore[union-attr]
            for rel in ALL_LAYER_LINEARS:
                key = f"layers.{l_idx}.{rel}"
                state[key] = get_submodule_by_path(layer, rel).weight.detach().to("cpu").contiguous().clone()

        self.sha256 = sha256_decoder_linears(model)  # type: ignore[arg-type]
        mem_avail = get_host_mem_available_gib()
        if mem_avail >= min_ram_gib:
            self._ram_state = state
            self.storage_mode = "cpu_ram"
        else:
            disk_fallback_dir.mkdir(parents=True, exist_ok=True)
            num_phys = len(model.model.layers)  # type: ignore[union-attr]
            for l_idx in range(num_phys):
                l_dict = {f"layers.{l_idx}.{rel}": state.pop(f"layers.{l_idx}.{rel}") for rel in ALL_LAYER_LINEARS}
                torch.save(l_dict, disk_fallback_dir / f"layer_{l_idx:02d}.pt")
            del state
            self._disk_dir = disk_fallback_dir
            self.storage_mode = "local_disk_per_layer"

    def _get_layer_dict(self, l_idx: int) -> dict[str, torch.Tensor]:
        require(self._disk_dir is not None, "Weights snapshot disk dir missing")
        if self._layer_cache_idx != l_idx or self._layer_cache_dict is None:
            self._layer_cache_dict = torch.load(
                self._disk_dir / f"layer_{l_idx:02d}.pt", map_location="cpu", weights_only=True
            )
            self._layer_cache_idx = l_idx
        return self._layer_cache_dict

    def get_tensor(self, key: str, device: torch.device, dtype: torch.dtype) -> torch.Tensor:
        if self._ram_state is not None:
            return self._ram_state[key].to(device=device, dtype=dtype)
        l_idx = int(key.split(".", 2)[1])
        l_dict = self._get_layer_dict(l_idx)
        return l_dict[key].to(device=device, dtype=dtype)

    def restore_all(self, model: nn.Module, verify_sha: bool = True) -> str:
        with torch.no_grad():
            for l_idx, layer in enumerate(model.model.layers):
                l_dict = None if self._ram_state is not None else self._get_layer_dict(l_idx)
                for rel in ALL_LAYER_LINEARS:
                    key = f"layers.{l_idx}.{rel}"
                    lin = get_submodule_by_path(layer, rel)
                    src = self._ram_state[key] if self._ram_state is not None else l_dict[key]  # type: ignore[index]
                    lin.weight.data.copy_(src.to(device=lin.weight.device, dtype=lin.weight.dtype))
        if verify_sha:
            got_sha = sha256_decoder_linears(model)
            require(got_sha == self.sha256, f"Weight restoration SHA mismatch: {got_sha} != {self.sha256}")
            return got_sha
        return self.sha256

    def cleanup(self) -> None:
        self._ram_state = None
        self._layer_cache_dict = None
        self._layer_cache_idx = -1
        if self._disk_dir is not None and self._disk_dir.exists():
            shutil.rmtree(self._disk_dir, ignore_errors=True)


def compute_effective_bpw(
    model: nn.Module,
    attn_bits: float,
    mlp_bits: float,
    group_size: int = 128,
) -> dict[str, float]:
    """Compute exact parameter-weighted effective bpw for decoder linears and full unique model."""
    scale_overhead = 16.0 / float(group_size)
    attn_eff = 16.0 if attn_bits >= 16.0 else (attn_bits + scale_overhead)
    mlp_eff = 16.0 if mlp_bits >= 16.0 else (mlp_bits + scale_overhead)
    attn_params = 0
    mlp_params = 0
    for layer in model.model.layers:
        for rel in ATTN_LINEARS:
            attn_params += int(get_submodule_by_path(layer, rel).weight.numel())
        for rel in MLP_LINEARS:
            mlp_params += int(get_submodule_by_path(layer, rel).weight.numel())
    total_unique = sum(int(p.numel()) for p in model.parameters())
    other_params = total_unique - attn_params - mlp_params
    dec_bpw = (attn_params * attn_eff + mlp_params * mlp_eff) / max(attn_params + mlp_params, 1)
    all_bpw = (attn_params * attn_eff + mlp_params * mlp_eff + other_params * 16.0) / max(total_unique, 1)
    return {
        "decoder_linear_bpw": round(dec_bpw, 4),
        "all_unique_params_bpw": round(all_bpw, 4),
    }


def measure_decoder_weight_stats(
    model: nn.Module,
    group_size: int = 128,
    ref_total_frob: float | None = None,
    ref_mean_group_max: float | None = None,
) -> dict[str, Any]:
    """Measure weight l_inf outlier range, per-group-128 max, and Frobenius norm across all 154 linears."""
    global_max = 0.0
    mat_maxes: list[float] = []
    grp_max_sum = 0.0
    grp_cnt = 0
    frob_sq_total = 0.0
    with torch.no_grad():
        for layer in model.model.layers:
            for rel in ALL_LAYER_LINEARS:
                wf = get_submodule_by_path(layer, rel).weight.detach().float()
                mmax = float(wf.abs().max().item())
                if mmax > global_max:
                    global_max = mmax
                mat_maxes.append(mmax)
                frob_sq_total += float(torch.sum(wf * wf).double().item())
                rows, cols = wf.shape
                gmax = wf.reshape(rows, cols // group_size, group_size).abs().amax(dim=-1)
                grp_max_sum += float(gmax.double().sum().item())
                grp_cnt += int(gmax.numel())
    total_frob = math.sqrt(max(frob_sq_total, 0.0))
    mean_grp_max = grp_max_sum / max(grp_cnt, 1)
    out: dict[str, Any] = {
        "global_max_abs": round(global_max, 6),
        "mean_matrix_max_abs": round(float(np.mean(mat_maxes)), 6),
        "mean_group128_max_abs": round(mean_grp_max, 6),
        "total_frob_norm": round(total_frob, 6),
    }
    if ref_total_frob is not None and ref_total_frob > 1e-12:
        out["frob_ratio_vs_bf16"] = round(total_frob / ref_total_frob, 6)
    if ref_mean_group_max is not None and ref_mean_group_max > 1e-12:
        out["group128_max_ratio_vs_bf16"] = round(mean_grp_max / ref_mean_group_max, 6)
    return out


# ---------------------------------------------------------------------------
# Evaluation Helpers (WT2 Exact PPL/KLD/Top1, 16 Prompts, Stage D3, Dream/Adv)
# ---------------------------------------------------------------------------


def eval_wt2_with_exact_kld(
    model: nn.Module,
    eval_chunks: torch.Tensor,
    nvml_mon: NVMLPowerMonitor,
    device: torch.device,
    ref_h_loop2: list[torch.Tensor] | None = None,
    capture_ref_h: bool = False,
    capture_d3_count: int = 0,
    ref_d3_states: dict[str, list[torch.Tensor]] | None = None,
) -> tuple[dict[str, Any], list[torch.Tensor] | None, dict[str, Any] | None]:
    """Exact full-vocab PPL, KLD vs BF16, top-1 match, plus Stage D3 44-virtual-layer error capture."""
    n_chunks, seq_len = eval_chunks.shape
    total_nll = 0.0
    total_kld = 0.0
    total_top1 = 0
    total_pred_tokens = 0
    captured_h2: list[torch.Tensor] | None = [] if capture_ref_h else None

    d3_accum_ref: dict[str, list[torch.Tensor]] | None = None
    d3_err_sq: np.ndarray | None = None
    d3_ref_sq: np.ndarray | None = None
    d3_dot: np.ndarray | None = None
    d3_q_sq: np.ndarray | None = None
    d3_loop_diff_sq = 0.0
    d3_loop1_sq = 0.0

    num_phys = len(model.model.layers)
    n_d3_slots = 2 * num_phys + 2

    if capture_d3_count > 0 and ref_d3_states is None:
        d3_accum_ref = {f"slot_{s}": [] for s in range(n_d3_slots)}
    elif capture_d3_count > 0 and ref_d3_states is not None:
        d3_err_sq = np.zeros(n_d3_slots, dtype=np.float64)
        d3_ref_sq = np.zeros(n_d3_slots, dtype=np.float64)
        d3_dot = np.zeros(n_d3_slots, dtype=np.float64)
        d3_q_sq = np.zeros(n_d3_slots, dtype=np.float64)

    with torch.no_grad():
        for idx in range(n_chunks):
            inp = eval_chunks[idx : idx + 1].to(device)
            need_d3 = capture_d3_count > 0 and idx < capture_d3_count
            norm_outputs: list[torch.Tensor] = []
            layer_outputs_per_call: dict[int, list[torch.Tensor]] = {}
            handles = []

            def make_norm_hook():
                def _hook(_mod, _inp, out):
                    t = out[0] if isinstance(out, tuple) else out
                    norm_outputs.append(t.detach())
                return _hook

            handles.append(model.model.norm.register_forward_hook(make_norm_hook()))

            if need_d3:
                for l_idx, layer in enumerate(model.model.layers):
                    layer_outputs_per_call[l_idx] = []

                    def make_l_hook(li: int):
                        def _lhook(_mod, _inp, out):
                            t = out[0] if isinstance(out, tuple) else out
                            layer_outputs_per_call[li].append(t.detach().to("cpu", dtype=torch.bfloat16))
                        return _lhook

                    handles.append(layer.register_forward_hook(make_l_hook(l_idx)))

            try:
                _ = model.model(input_ids=inp, use_cache=False)
            finally:
                for hnd in handles:
                    hnd.remove()

            require(len(norm_outputs) == 2, f"Expected 2 norm outputs (num_loops=2), got {len(norm_outputs)}")
            h_loop1 = norm_outputs[0]
            h_loop2 = norm_outputs[1]

            if capture_ref_h and captured_h2 is not None:
                captured_h2.append(h_loop2.to("cpu", dtype=torch.bfloat16))

            logits_q = model.lm_head(h_loop2).float()
            shift_logits_q = logits_q[:, :-1, :]
            targets = inp[:, 1:]
            logp_q = F.log_softmax(shift_logits_q, dim=-1)
            nll_tok = -logp_q.gather(-1, targets.unsqueeze(-1)).squeeze(-1)
            total_nll += float(nll_tok.sum().double().item())
            n_tok = int(targets.numel())
            total_pred_tokens += n_tok
            nvml_mon.add_tokens(seq_len)

            if ref_h_loop2 is not None:
                h_ref_gpu = ref_h_loop2[idx].to(device=device, dtype=h_loop2.dtype)
                logits_ref = model.lm_head(h_ref_gpu).float()
                logp_ref = F.log_softmax(logits_ref[:, :-1, :], dim=-1)
                p_ref = torch.exp(logp_ref)
                kl_tok = torch.sum(p_ref * (logp_ref - logp_q), dim=-1).clamp_min(0.0)
                total_kld += float(kl_tok.sum().double().item())
                top1_match = shift_logits_q.argmax(dim=-1) == logits_ref[:, :-1, :].argmax(dim=-1)
                total_top1 += int(top1_match.sum().item())
                del h_ref_gpu, logits_ref, logp_ref, p_ref, kl_tok

            if need_d3:
                h1_cpu = h_loop1.to("cpu", dtype=torch.bfloat16)
                h2_cpu = h_loop2.to("cpu", dtype=torch.bfloat16)
                d_loop = h2_cpu.double() - h1_cpu.double()
                d3_loop_diff_sq += float(torch.sum(d_loop * d_loop).item())
                d3_loop1_sq += float(torch.sum(h1_cpu.double() * h1_cpu.double()).item())

                cur_slots: list[torch.Tensor] = [torch.empty(0)] * n_d3_slots
                for l_idx in range(num_phys):
                    calls = layer_outputs_per_call[l_idx]
                    require(len(calls) == 2, f"Layer {l_idx} expected 2 loop calls, got {len(calls)}")
                    cur_slots[l_idx] = calls[0]
                    cur_slots[num_phys + l_idx] = calls[1]
                cur_slots[2 * num_phys] = h1_cpu
                cur_slots[2 * num_phys + 1] = h2_cpu

                if d3_accum_ref is not None:
                    for s in range(n_d3_slots):
                        d3_accum_ref[f"slot_{s}"].append(cur_slots[s])
                elif (
                    ref_d3_states is not None
                    and d3_err_sq is not None
                    and d3_ref_sq is not None
                    and d3_dot is not None
                    and d3_q_sq is not None
                ):
                    for s in range(n_d3_slots):
                        ref_t = ref_d3_states[f"slot_{s}"][idx].double()
                        q_t = cur_slots[s].double()
                        diff = q_t - ref_t
                        d3_err_sq[s] += float(torch.sum(diff * diff).item())
                        d3_ref_sq[s] += float(torch.sum(ref_t * ref_t).item())
                        d3_q_sq[s] += float(torch.sum(q_t * q_t).item())
                        d3_dot[s] += float(torch.sum(q_t * ref_t).item())

            del logits_q, shift_logits_q, logp_q, norm_outputs, layer_outputs_per_call

    mean_nll = total_nll / max(total_pred_tokens, 1)
    metrics: dict[str, Any] = {
        "n_chunks": int(n_chunks),
        "seq_len": int(seq_len),
        "n_pred_tokens": int(total_pred_tokens),
        "wt2_nll": round(mean_nll, 6),
        "wt2_ppl": round(float(math.exp(min(mean_nll, 50.0))), 6),
    }
    if ref_h_loop2 is not None:
        metrics["wt2_kld_vs_bf16"] = round(total_kld / max(total_pred_tokens, 1), 6)
        metrics["top1_match_vs_bf16"] = round(total_top1 / max(total_pred_tokens, 1), 6)
    else:
        metrics["wt2_kld_vs_bf16"] = 0.0
        metrics["top1_match_vs_bf16"] = 1.0

    d3_payload: dict[str, Any] | None = None
    if d3_accum_ref is not None:
        d3_payload = {
            "ref_states": d3_accum_ref,
            "bf16_holonomy_loop_delta_ratio": round(
                math.sqrt(d3_loop_diff_sq / max(d3_loop1_sq, 1e-12)), 6
            ),
        }
    elif (
        d3_err_sq is not None
        and d3_ref_sq is not None
        and d3_dot is not None
        and d3_q_sq is not None
    ):
        rel_l2 = np.sqrt(d3_err_sq / np.maximum(d3_ref_sq, 1e-12))
        cos_sim = d3_dot / np.maximum(np.sqrt(d3_q_sq * d3_ref_sq), 1e-12)
        l1_errs = [round(float(x), 6) for x in rel_l2[:num_phys]]
        l2_errs = [round(float(x), 6) for x in rel_l2[num_phys : 2 * num_phys]]
        per_phys_amp = [
            round(float(rel_l2[num_phys + i] / max(rel_l2[i], 1e-12)), 6)
            for i in range(num_phys)
        ]
        norm_l1_err = float(rel_l2[2 * num_phys])
        norm_l2_err = float(rel_l2[2 * num_phys + 1])
        l1_final = float(rel_l2[num_phys - 1])
        l2_final = float(rel_l2[2 * num_phys - 1])
        d3_payload = {
            "n_chunks": int(capture_d3_count),
            "loop1_layer_rel_l2": l1_errs,
            "loop2_layer_rel_l2": l2_errs,
            "per_physical_layer_amplification_l2_over_l1": per_phys_amp,
            "loop1_mean_rel_l2": round(float(np.mean(rel_l2[:num_phys])), 6),
            "loop2_mean_rel_l2": round(float(np.mean(rel_l2[num_phys : 2 * num_phys])), 6),
            "mean_amplification_l2_over_l1": round(
                float(np.mean(rel_l2[num_phys : 2 * num_phys]) / max(float(np.mean(rel_l2[:num_phys])), 1e-12)),
                6,
            ),
            "loop1_final_layer_rel_l2": round(l1_final, 6),
            "loop2_final_layer_rel_l2": round(l2_final, 6),
            "final_layer_amplification_l2_over_l1": round(l2_final / max(l1_final, 1e-12), 6),
            "post_norm_loop1_rel_l2": round(norm_l1_err, 6),
            "post_norm_loop2_rel_l2": round(norm_l2_err, 6),
            "post_norm_amplification_l2_over_l1": round(norm_l2_err / max(norm_l1_err, 1e-12), 6),
            "post_norm_loop1_cosine": round(float(cos_sim[2 * num_phys]), 6),
            "post_norm_loop2_cosine": round(float(cos_sim[2 * num_phys + 1]), 6),
            "holonomy_loop_delta_ratio": round(
                math.sqrt(d3_loop_diff_sq / max(d3_loop1_sq, 1e-12)), 6
            ),
        }

    return metrics, captured_h2, d3_payload


def eval_exact_check_prompts(
    model: nn.Module,
    tokenizer: Any,
    nvml_mon: NVMLPowerMonitor,
    device: torch.device,
    use_cache: bool = True,
    max_new_tokens: int = 32,
) -> dict[str, Any]:
    """Run 16 deterministic held-out exact-check prompts with greedy decoding."""
    results: list[dict[str, Any]] = []
    n_correct = 0
    cat_counts: dict[str, list[int]] = {}

    with torch.no_grad():
        for item in EXACT_CHECK_PROMPTS:
            messages = [{"role": "user", "content": item["prompt"]}]
            try:
                prompt_text = tokenizer.apply_chat_template(
                    messages,
                    tokenize=False,
                    add_generation_prompt=True,
                    enable_thinking=False,
                )
            except TypeError:
                prompt_text = (
                    "<|im_start|>user\n"
                    + item["prompt"]
                    + "<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n"
                )
            enc = tokenizer(prompt_text, return_tensors="pt", add_special_tokens=False)
            input_ids = enc["input_ids"].to(device)
            attn_mask = enc["attention_mask"].to(device)
            prompt_len = int(input_ids.shape[1])

            out_ids = model.generate(
                input_ids=input_ids,
                attention_mask=attn_mask,
                max_new_tokens=max_new_tokens,
                do_sample=False,
                temperature=None,
                top_p=None,
                top_k=None,
                use_cache=use_cache,
                pad_token_id=tokenizer.pad_token_id if tokenizer.pad_token_id is not None else 0,
                eos_token_id=tokenizer.eos_token_id,
            )
            gen_ids = out_ids[0, prompt_len:]
            nvml_mon.add_tokens(int(out_ids.shape[1]))
            raw_out = tokenizer.decode(gen_ids, skip_special_tokens=True)
            ok, extracted = score_exact_answer(raw_out, item["expected"], item["kind"])
            if ok:
                n_correct += 1
            cat = item["category"]
            if cat not in cat_counts:
                cat_counts[cat] = [0, 0]
            cat_counts[cat][0] += int(ok)
            cat_counts[cat][1] += 1
            results.append(
                {
                    "id": item["id"],
                    "category": cat,
                    "expected": item["expected"],
                    "extracted": extracted,
                    "correct": bool(ok),
                }
            )

    return {
        "n_prompts": len(EXACT_CHECK_PROMPTS),
        "n_correct": n_correct,
        "accuracy": round(n_correct / len(EXACT_CHECK_PROMPTS), 6),
        "by_category": {
            k: {"correct": v[0], "total": v[1]} for k, v in sorted(cat_counts.items())
        },
        "items": results,
    }


def forward_with_optional_embed_override(
    model: nn.Module,
    input_ids: torch.Tensor,
    override_embeds: torch.Tensor | None = None,
    add_delta_embeds: torch.Tensor | None = None,
) -> None:
    """Run model.model(input_ids, use_cache=False) with safe embed_tokens hook override/perturbation."""
    handle = None
    if override_embeds is not None or add_delta_embeds is not None:
        def _emb_hook(_mod, _inp, out):
            if override_embeds is not None:
                return override_embeds.to(device=out.device, dtype=out.dtype)
            return out + add_delta_embeds.to(device=out.device, dtype=out.dtype)  # type: ignore[union-attr]

        handle = model.model.embed_tokens.register_forward_hook(_emb_hook)
    try:
        _ = model.model(input_ids=input_ids, use_cache=False)
    finally:
        if handle is not None:
            handle.remove()


def build_dream_datasets(
    model: nn.Module,
    calib_chunks: torch.Tensor,
    eval_chunks: torch.Tensor,
    device: torch.device,
    seed: int,
    n_cal_per_mode: int = 8,
    n_eval_per_mode: int = 4,
    dream_seq_len: int = 256,
    adv_n_chunks: int = 4,
    adv_eps_rel: float = 0.05,
) -> dict[str, Any]:
    """Construct disjoint synthetic off-manifold dream calibration/eval sets and adversarial perturbations."""
    vocab_size = int(model.config.vocab_size)
    hidden_size = int(model.config.hidden_size)
    with torch.no_grad():
        sample_emb = model.model.embed_tokens(calib_chunks[:2].to(device)).float()
        emb_rms = float(sample_emb.pow(2).mean().sqrt().item())
        del sample_emb

    def _make_set(s_tok: int, s_emb: int, n_per: int) -> list[dict[str, Any]]:
        g_tok = torch.Generator(device="cpu")
        g_tok.manual_seed(s_tok)
        g_emb = torch.Generator(device="cpu")
        g_emb.manual_seed(s_emb)
        items: list[dict[str, Any]] = []
        for _ in range(n_per):
            ids = torch.randint(0, vocab_size, (1, dream_seq_len), generator=g_tok, dtype=torch.long)
            items.append({"mode": "random_tokens", "input_ids": ids, "embeds": None})
        dummy_ids = torch.zeros((1, dream_seq_len), dtype=torch.long)
        for _ in range(n_per):
            emb = (torch.randn((1, dream_seq_len, hidden_size), generator=g_emb, dtype=torch.float32) * emb_rms).to(
                torch.bfloat16
            )
            items.append({"mode": "gaussian_embeds", "input_ids": dummy_ids, "embeds": emb})
        return items

    dream_cal = _make_set(seed + 3001, seed + 3002, n_cal_per_mode)
    dream_eval = _make_set(seed + 7001, seed + 7002, n_eval_per_mode)

    g_adv = torch.Generator(device="cpu")
    g_adv.manual_seed(seed + 9001)
    adv_items: list[dict[str, Any]] = []
    for i in range(adv_n_chunks):
        inp = eval_chunks[i : i + 1, :dream_seq_len].contiguous()
        delta = (
            torch.randn((1, dream_seq_len, hidden_size), generator=g_adv, dtype=torch.float32)
            * (adv_eps_rel * emb_rms)
        ).to(torch.bfloat16)
        adv_items.append({"input_ids": inp, "delta_emb": delta})

    return {
        "emb_rms": round(emb_rms, 6),
        "dream_seq_len": dream_seq_len,
        "dream_cal": dream_cal,
        "dream_eval": dream_eval,
        "adv_items": adv_items,
        "adv_eps_rel": adv_eps_rel,
    }


def eval_dream_and_adv_sensitivity(
    model: nn.Module,
    dream_bundle: dict[str, Any],
    nvml_mon: NVMLPowerMonitor,
    device: torch.device,
) -> dict[str, Any]:
    """Measure out-of-sample dream Loop-2 divergence & real-input adversarial perturbation amplification."""
    last_layer = model.model.layers[-1]
    norm_mod = model.model.norm
    seq_len = int(dream_bundle["dream_seq_len"])

    def _run_capture_l21_norm(
        input_ids: torch.Tensor,
        override_embeds: torch.Tensor | None = None,
        add_delta_embeds: torch.Tensor | None = None,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        l21_outs: list[torch.Tensor] = []
        norm_outs: list[torch.Tensor] = []
        h1 = last_layer.register_forward_hook(
            lambda _m, _i, o: l21_outs.append((o[0] if isinstance(o, tuple) else o).detach().float())
        )
        h2 = norm_mod.register_forward_hook(
            lambda _m, _i, o: norm_outs.append((o[0] if isinstance(o, tuple) else o).detach().float())
        )
        try:
            forward_with_optional_embed_override(
                model, input_ids.to(device), override_embeds=override_embeds, add_delta_embeds=add_delta_embeds
            )
        finally:
            h1.remove()
            h2.remove()
        require(len(l21_outs) == 2 and len(norm_outs) == 2, "Expected 2 loop calls in dream eval")
        nvml_mon.add_tokens(seq_len)
        return l21_outs[0], l21_outs[1], norm_outs[0], norm_outs[1]

    # 1. Out-of-sample dream amplification
    acc: dict[str, dict[str, float]] = {
        "all": {"l1_sq": 0.0, "l2_sq": 0.0, "ld_sq": 0.0, "n1_sq": 0.0, "nd_sq": 0.0},
        "random_tokens": {"l1_sq": 0.0, "l2_sq": 0.0, "ld_sq": 0.0, "n1_sq": 0.0, "nd_sq": 0.0},
        "gaussian_embeds": {"l1_sq": 0.0, "l2_sq": 0.0, "ld_sq": 0.0, "n1_sq": 0.0, "nd_sq": 0.0},
    }
    with torch.no_grad():
        for item in dream_bundle["dream_eval"]:
            l1, l2, n1, n2 = _run_capture_l21_norm(item["input_ids"], override_embeds=item["embeds"])
            l1_sq = float((l1 * l1).sum().double().item())
            l2_sq = float((l2 * l2).sum().double().item())
            ld_sq = float(((l2 - l1) * (l2 - l1)).sum().double().item())
            n1_sq = float((n1 * n1).sum().double().item())
            nd_sq = float(((n2 - n1) * (n2 - n1)).sum().double().item())
            for bucket in ("all", item["mode"]):
                acc[bucket]["l1_sq"] += l1_sq
                acc[bucket]["l2_sq"] += l2_sq
                acc[bucket]["ld_sq"] += ld_sq
                acc[bucket]["n1_sq"] += n1_sq
                acc[bucket]["nd_sq"] += nd_sq

        # 2. Adversarial Gaussian embedding perturbation sensitivity on held-out WT2 chunks
        adv_l1_sq = 0.0
        adv_l2_sq = 0.0
        adv_n1_sq = 0.0
        adv_n2_sq = 0.0
        adv_inp_sq = 0.0
        for item in dream_bundle["adv_items"]:
            cl1, cl2, cn1, cn2 = _run_capture_l21_norm(item["input_ids"])
            pl1, pl2, pn1, pn2 = _run_capture_l21_norm(item["input_ids"], add_delta_embeds=item["delta_emb"])
            adv_l1_sq += float(((pl1 - cl1) * (pl1 - cl1)).sum().double().item())
            adv_l2_sq += float(((pl2 - cl2) * (pl2 - cl2)).sum().double().item())
            adv_n1_sq += float(((pn1 - cn1) * (pn1 - cn1)).sum().double().item())
            adv_n2_sq += float(((pn2 - cn2) * (pn2 - cn2)).sum().double().item())
            d_f = item["delta_emb"].float()
            adv_inp_sq += float((d_f * d_f).sum().double().item())

    def _summarize(b: dict[str, float]) -> dict[str, float]:
        return {
            "pre_norm_l2_over_l1_ratio": round(math.sqrt(b["l2_sq"] / max(b["l1_sq"], 1e-12)), 6),
            "pre_norm_delta_ratio": round(math.sqrt(b["ld_sq"] / max(b["l1_sq"], 1e-12)), 6),
            "post_norm_holonomy_ratio": round(math.sqrt(b["nd_sq"] / max(b["n1_sq"], 1e-12)), 6),
        }

    all_sum = _summarize(acc["all"])
    return {
        "dream_amplification_norm": all_sum["pre_norm_l2_over_l1_ratio"],
        "dream_pre_norm_delta_ratio": all_sum["pre_norm_delta_ratio"],
        "dream_post_norm_holonomy_ratio": all_sum["post_norm_holonomy_ratio"],
        "dream_by_mode": {
            "random_tokens": _summarize(acc["random_tokens"]),
            "gaussian_embeds": _summarize(acc["gaussian_embeds"]),
        },
        "adv_pert_l2_over_l1_prenorm": round(math.sqrt(adv_l2_sq / max(adv_l1_sq, 1e-12)), 6),
        "adv_pert_l2_over_l1_postnorm": round(math.sqrt(adv_n2_sq / max(adv_n1_sq, 1e-12)), 6),
        "adv_pert_gain_l2_over_input": round(math.sqrt(adv_l2_sq / max(adv_inp_sq, 1e-12)), 6),
    }


# ---------------------------------------------------------------------------
# Stage S0: Dual-Loop Hessians, 88-Site Eigendecomposition & REM Extraction
# ---------------------------------------------------------------------------


def compute_dual_loop_hessians_and_eigh(
    model: nn.Module,
    calib_chunks: torch.Tensor,
    nvml_mon: NVMLPowerMonitor,
    device: torch.device,
    hessian_dir: Path,
    eigh_dir: Path,
    a_rel: float = 0.15,
    layers_per_chunk: int = 3,
) -> dict[str, Any]:
    """Compute exact H^(1), H^(2) -> H_joint = 0.5*(H1+H2), verify L0 parity, and eigendecompose all 88 sites."""
    t0 = time.monotonic()
    log("=== STAGE S0b: Dual-Loop Hessians H^(1), H^(2) -> H_joint + 88-Site Eigendecomposition ===")
    hessian_dir.mkdir(parents=True, exist_ok=True)
    eigh_dir.mkdir(parents=True, exist_ok=True)
    num_phys = len(model.model.layers)
    n_seqs, seq_len = calib_chunks.shape
    tok_total = float(n_seqs * seq_len)

    free_gib_start = get_disk_free_gib(hessian_dir)
    u_save_dtype = torch.float32 if free_gib_start >= 45.0 else torch.float16
    log(f"Disk free={free_gib_start:.2f} GiB -> storing U_98 in {u_save_dtype}")

    l0_qkv_parity: dict[str, Any] = {}
    spec_records: list[dict[str, Any]] = []

    for start_l in range(0, num_phys, layers_per_chunk):
        chunk_layers = list(range(start_l, min(start_l + layers_per_chunk, num_phys)))
        accum: dict[tuple[int, str], dict[str, torch.Tensor]] = {}
        call_seen: dict[tuple[int, str], int] = {}
        handles = []

        for l_idx in chunk_layers:
            layer = model.model.layers[l_idx]
            for site in SITES_ORDER:
                lin = get_submodule_by_path(layer, SITE_HOOK_LINEAR[site])
                d_in = int(lin.in_features)
                accum[(l_idx, site)] = {
                    "h1": torch.zeros((d_in, d_in), dtype=torch.float32, device=device),
                    "h2": torch.zeros((d_in, d_in), dtype=torch.float32, device=device),
                }
                call_seen[(l_idx, site)] = 0

                def make_pre_hook(li: int, st: str):
                    def _pre(_mod, inputs):
                        x = inputs[0].detach()
                        x2d = x.reshape(-1, x.shape[-1]).float()
                        p_idx = call_seen[(li, st)]
                        call_seen[(li, st)] = p_idx + 1
                        key = "h1" if p_idx == 0 else "h2"
                        accum[(li, st)][key].addmm_(x2d.t(), x2d)
                    return _pre

                handles.append(lin.register_forward_pre_hook(make_pre_hook(l_idx, site)))

        try:
            with torch.no_grad():
                for s_idx in range(n_seqs):
                    for k in call_seen:
                        call_seen[k] = 0
                    inp = calib_chunks[s_idx : s_idx + 1].to(device)
                    _ = model.model(input_ids=inp, use_cache=False)
                    nvml_mon.add_tokens(seq_len)
                    for k, cnt in call_seen.items():
                        require(cnt == 2, f"Expected 2 loop calls for {k}, got {cnt}")
        finally:
            for hnd in handles:
                hnd.remove()

        for l_idx in chunk_layers:
            h_save: dict[str, torch.Tensor] = {}
            e_save: dict[str, Any] = {}
            for site in SITES_ORDER:
                bufs = accum.pop((l_idx, site))
                h1 = bufs.pop("h1").div_(tok_total)
                h2 = bufs.pop("h2").div_(tok_total)
                del bufs

                if l_idx == 0 and site == "qkv":
                    m_full = compute_hessian_pair_metrics(h1, h2, a_rel=a_rel)
                    cos_diff = abs(m_full["cosine_sim"] - REF_D1_L0_QKV_COSINE)
                    gc_rel = abs(m_full["gen_cond_lmax_norm"] - REF_D1_L0_QKV_GEN_COND) / max(
                        REF_D1_L0_QKV_GEN_COND, 1e-12
                    )
                    l0_qkv_parity = {
                        "observed": m_full,
                        "expected_cosine_sim": REF_D1_L0_QKV_COSINE,
                        "expected_gen_cond_lmax_norm": REF_D1_L0_QKV_GEN_COND,
                        "cosine_abs_diff": round(cos_diff, 8),
                        "gen_cond_rel_diff": round(gc_rel, 8),
                        "pass": bool(cos_diff < 1e-3 and gc_rel < 1e-3),
                    }
                    require(l0_qkv_parity["pass"], f"Stage D1 L0 qkv parity mismatch: {l0_qkv_parity}")
                    log(
                        f"L0 qkv parity VERIFIED: cos={m_full['cosine_sim']:.6f} "
                        f"(ref {REF_D1_L0_QKV_COSINE:.6f}), gen_cond={m_full['gen_cond_lmax_norm']:.3f}"
                    )

                h_joint = 0.5 * (h1 + h2)
                del h1, h2
                h_save[site] = h_joint.detach().to("cpu", dtype=torch.float32)

                sp = compute_hessian_eigh_splits(h_joint, taus=(0.90, 0.95, 0.98))
                e_save[site] = {
                    "d": sp["d"],
                    "ranks": sp["ranks"],
                    "actual_trace_captured": sp["actual_trace_captured"],
                    "u_max": sp["u_max"].detach().to("cpu", dtype=u_save_dtype),
                }
                spec_records.append(
                    {
                        "layer": l_idx,
                        "site": site,
                        "d": sp["d"],
                        "r90": sp["ranks"]["r90"],
                        "r95": sp["ranks"]["r95"],
                        "r98": sp["ranks"]["r98"],
                        "r90_frac": round(sp["ranks"]["r90"] / sp["d"], 5),
                        "r95_frac": round(sp["ranks"]["r95"] / sp["d"], 5),
                        "r98_frac": round(sp["ranks"]["r98"] / sp["d"], 5),
                    }
                )
                del h_joint, sp
                torch.cuda.empty_cache()

            torch.save(h_save, hessian_dir / f"layer_{l_idx:02d}.pt")
            torch.save(e_save, eigh_dir / f"layer_{l_idx:02d}.pt")
            del h_save, e_save

        del accum
        gc.collect()
        torch.cuda.empty_cache()
        log(f"Hessian + eigh progress: completed physical layers {chunk_layers[0]}..{chunk_layers[-1]}")

    by_site: dict[str, dict[str, float]] = {}
    for st in SITES_ORDER:
        sub = [r for r in spec_records if r["site"] == st]
        by_site[st] = {
            "d": sub[0]["d"],
            "mean_r90_frac": round(float(np.mean([r["r90_frac"] for r in sub])), 5),
            "mean_r95_frac": round(float(np.mean([r["r95_frac"] for r in sub])), 5),
            "mean_r98_frac": round(float(np.mean([r["r98_frac"] for r in sub])), 5),
            "min_r95_untagged_dim": int(min(r["d"] - r["r95"] for r in sub)),
            "mean_r95_untagged_dim": round(float(np.mean([r["d"] - r["r95"] for r in sub])), 2),
        }

    elapsed = round(time.monotonic() - t0, 2)
    log(
        f"STAGE S0b COMPLETE in {elapsed:.1f}s | mean r95/d: "
        + ", ".join(f"{st}={by_site[st]['mean_r95_frac']:.3f}" for st in SITES_ORDER)
    )
    return {
        "hessian_and_eigh_secs": elapsed,
        "u_save_dtype": str(u_save_dtype),
        "l0_qkv_parity": l0_qkv_parity,
        "spectral_summary_by_site": by_site,
        "overall_mean_r90_frac": round(float(np.mean([r["r90_frac"] for r in spec_records])), 5),
        "overall_mean_r95_frac": round(float(np.mean([r["r95_frac"] for r in spec_records])), 5),
        "overall_mean_r98_frac": round(float(np.mean([r["r98_frac"] for r in spec_records])), 5),
        "min_r95_untagged_dim_all_sites": int(min(r["d"] - r["r95"] for r in spec_records)),
    }


def extract_rem_subspaces_all_layers(
    model: nn.Module,
    dream_bundle: dict[str, Any],
    eigh_dir: Path,
    nvml_mon: NVMLPowerMonitor,
    device: torch.device,
    seed: int,
    max_k: int = 64,
    layers_per_chunk: int = 4,
) -> tuple[dict[tuple[int, str], torch.Tensor], dict[tuple[int, str], torch.Tensor], dict[str, Any]]:
    """Capture Loop-2 dream activations across all 88 sites and compute V_REM & V_rand strictly in P_perp."""
    t0 = time.monotonic()
    log("=== STAGE S0c: Capturing Off-Manifold Dream Loop-2 Covariances & V_REM strictly in P_perp ===")
    num_phys = len(model.model.layers)
    dream_cal = dream_bundle["dream_cal"]
    seq_len = int(dream_bundle["dream_seq_len"])
    n_seq = len(dream_cal)

    v_rem_map: dict[tuple[int, str], torch.Tensor] = {}
    v_rand_map: dict[tuple[int, str], torch.Tensor] = {}
    max_orth_leak = 0.0
    max_rand_orth_leak = 0.0
    max_gram_err = 0.0
    perp_fracs: list[float] = []
    tr16_fracs: list[float] = []
    tr64_fracs: list[float] = []
    k_effs: list[int] = []

    for start_l in range(0, num_phys, layers_per_chunk):
        chunk_layers = list(range(start_l, min(start_l + layers_per_chunk, num_phys)))
        x2_bufs: dict[tuple[int, str], list[torch.Tensor]] = {}
        call_seen: dict[tuple[int, str], int] = {}
        handles = []

        for l_idx in chunk_layers:
            layer = model.model.layers[l_idx]
            for site in SITES_ORDER:
                lin = get_submodule_by_path(layer, SITE_HOOK_LINEAR[site])
                x2_bufs[(l_idx, site)] = []
                call_seen[(l_idx, site)] = 0

                def make_pre_hook(li: int, st: str):
                    def _pre(_mod, inputs):
                        p_idx = call_seen[(li, st)]
                        call_seen[(li, st)] = p_idx + 1
                        if p_idx == 1:
                            x = inputs[0].detach()
                            x2_bufs[(li, st)].append(x.reshape(-1, x.shape[-1]).to(dtype=torch.float32))
                    return _pre

                handles.append(lin.register_forward_pre_hook(make_pre_hook(l_idx, site)))

        try:
            with torch.no_grad():
                for item in dream_cal:
                    for k in call_seen:
                        call_seen[k] = 0
                    forward_with_optional_embed_override(
                        model, item["input_ids"].to(device), override_embeds=item["embeds"]
                    )
                    nvml_mon.add_tokens(seq_len)
                    for k, cnt in call_seen.items():
                        require(cnt == 2, f"Dream capture expected 2 calls for {k}, got {cnt}")
        finally:
            for hnd in handles:
                hnd.remove()

        for l_idx in chunk_layers:
            e_bundle = torch.load(eigh_dir / f"layer_{l_idx:02d}.pt", map_location="cpu", weights_only=True)
            for s_idx, site in enumerate(SITES_ORDER):
                x2_cat = torch.cat(x2_bufs.pop((l_idx, site)), dim=0)
                r95 = int(e_bundle[site]["ranks"]["r95"])
                u_t = e_bundle[site]["u_max"][:, :r95].to(device=device, dtype=torch.float32)
                null_seed = seed * 200003 + l_idx * 101 + s_idx * 17 + 19
                res = compute_rem_subspace_from_activations(
                    x2_cat, u_t, max_k=max_k, null_seed=null_seed
                )
                v_rem_map[(l_idx, site)] = res["v_rem"]
                v_rand_map[(l_idx, site)] = res["v_rand"]
                max_orth_leak = max(max_orth_leak, res["v_rem_orth_leak"])
                max_rand_orth_leak = max(max_rand_orth_leak, res["v_rand_orth_leak"])
                max_gram_err = max(max_gram_err, res["v_rem_gram_err"])
                perp_fracs.append(res["perp_trace_frac"])
                tr16_fracs.append(res["rem_tr_frac_16"])
                tr64_fracs.append(res["rem_tr_frac_64"])
                k_effs.append(res["k_eff"])
                del x2_cat, u_t, res
            del e_bundle
            torch.cuda.empty_cache()

        del x2_bufs
        gc.collect()
        torch.cuda.empty_cache()

    elapsed = round(time.monotonic() - t0, 2)
    stats = {
        "rem_extract_secs": elapsed,
        "n_dream_cal_seqs": n_seq,
        "dream_seq_len": seq_len,
        "n_dream_cal_tokens": n_seq * seq_len,
        "max_k_requested": max_k,
        "min_k_eff": int(min(k_effs)) if k_effs else 0,
        "median_k_eff": float(np.median(k_effs)) if k_effs else 0.0,
        "mean_rem_perp_trace_frac": round(float(np.mean(perp_fracs)), 6),
        "mean_rem_tr_captured_top16": round(float(np.mean(tr16_fracs)), 6),
        "mean_rem_tr_captured_top64": round(float(np.mean(tr64_fracs)), 6),
        "max_v_rem_orth_leak": float(max_orth_leak),
        "max_v_rand_orth_leak": float(max_rand_orth_leak),
        "max_v_rem_gram_err": float(max_gram_err),
        "orthogonality_verified": bool(max_orth_leak < 1e-4 and max_rand_orth_leak < 1e-4),
    }
    require(stats["orthogonality_verified"], f"REM subspace orthogonality violation: {stats}")
    log(
        f"STAGE S0c COMPLETE in {elapsed:.1f}s | mean_perp_trace_frac={stats['mean_rem_perp_trace_frac']:.4f} | "
        f"top64_cap={stats['mean_rem_tr_captured_top64']:.4f} | orth_leak={max_orth_leak:.2e} | min_k_eff={stats['min_k_eff']}"
    )
    return v_rem_map, v_rand_map, stats


# ---------------------------------------------------------------------------
# Whole-Model Transform & Stacked Multi-Arm PC-WSC + DRQ Runners
# ---------------------------------------------------------------------------


def transform_model_nrem_shy(
    model: nn.Module,
    orig_snap: DecoderWeightsSnapshot,
    eigh_dir: Path,
    device: torch.device,
    tau_key: str,
    gamma: float,
    mode: str = "nrem_shy",
    seed: int = 42,
    null_rand_cache_dir: Path | None = None,
) -> float:
    """Apply NREM-SHY, uniform null, or Haar-random null to all 154 decoder linears from orig_snap."""
    t0 = time.monotonic()
    num_phys = len(model.model.layers)
    if mode == "null_rand" and null_rand_cache_dir is not None:
        null_rand_cache_dir.mkdir(parents=True, exist_ok=True)
    with torch.no_grad():
        for l_idx in range(num_phys):
            layer = model.model.layers[l_idx]
            e_bundle = (
                torch.load(eigh_dir / f"layer_{l_idx:02d}.pt", map_location="cpu", weights_only=True)
                if mode in ("nrem_shy", "null_rand")
                else None
            )
            rand_cache_path = (
                null_rand_cache_dir / f"layer_{l_idx:02d}_{tau_key}.pt"
                if (mode == "null_rand" and null_rand_cache_dir is not None)
                else None
            )
            rand_cached: dict[str, Any] | None = None
            rand_to_save: dict[str, Any] = {}
            if rand_cache_path is not None and rand_cache_path.exists():
                rand_cached = torch.load(rand_cache_path, map_location="cpu", weights_only=True)

            for s_idx, site in enumerate(SITES_ORDER):
                u_t = None
                r_t = 0
                if e_bundle is not None:
                    r_t = int(e_bundle[site]["ranks"][tau_key])
                    if mode == "nrem_shy":
                        u_t = e_bundle[site]["u_max"][:, :r_t].to(device=device, dtype=torch.float32)
                rand_seed = seed * 100003 + l_idx * 97 + s_idx * 13 + 7
                q_rand_basis = None
                q_rand_is_tagged = True
                if mode == "null_rand":
                    d_site = int(e_bundle[site]["d"])  # type: ignore[index]
                    r_perp = d_site - r_t
                    if r_perp > 0 and abs(gamma - 1.0) >= 1e-12:
                        if rand_cached is not None and site in rand_cached:
                            q_rand_basis = rand_cached[site]["q"].to(device=device, dtype=torch.float32)
                            q_rand_is_tagged = bool(rand_cached[site]["is_tagged"])
                        else:
                            if r_t <= r_perp:
                                q_rand_basis = build_haar_random_basis(d_site, r_t, rand_seed, device)
                                q_rand_is_tagged = True
                            else:
                                q_rand_basis = build_haar_random_basis(d_site, r_perp, rand_seed, device)
                                q_rand_is_tagged = False
                            if rand_cache_path is not None:
                                rand_to_save[site] = {
                                    "q": q_rand_basis.detach().to("cpu", dtype=torch.float16),
                                    "is_tagged": q_rand_is_tagged,
                                }

                for rel in SITE_TO_LINEARS[site]:
                    key = f"layers.{l_idx}.{rel}"
                    lin = get_submodule_by_path(layer, rel)
                    w0 = orig_snap.get_tensor(key, device=device, dtype=lin.weight.dtype)
                    if mode == "nrem_shy":
                        require(u_t is not None, "Missing U_T")
                        w_new = apply_nrem_shy_matrix(w0, u_t, gamma)  # type: ignore[arg-type]
                    elif mode == "null_uniform":
                        w_new = apply_null_uniform_matrix(w0, gamma)
                    elif mode == "null_rand":
                        if q_rand_basis is None:
                            w_new = w0.clone()
                        else:
                            wf = w0.float()
                            wp = torch.matmul(torch.matmul(wf, q_rand_basis), q_rand_basis.t())
                            if q_rand_is_tagged:
                                w_new = (gamma * wf + (1.0 - gamma) * wp).to(w0.dtype)
                            else:
                                w_new = (wf - (1.0 - gamma) * wp).to(w0.dtype)
                    else:
                        raise RuntimeError(f"Unknown mode {mode}")
                    lin.weight.data.copy_(w_new)
                    del w0, w_new
                del u_t, q_rand_basis
            if rand_cache_path is not None and rand_to_save and not rand_cache_path.exists():
                torch.save(rand_to_save, rand_cache_path)
            del e_bundle, rand_cached, rand_to_save
    return round(time.monotonic() - t0, 3)


def transform_model_rem(
    model: nn.Module,
    base_snap: DecoderWeightsSnapshot,
    v_map: dict[tuple[int, str], torch.Tensor],
    device: torch.device,
    eps: float,
    k: int,
) -> float:
    """Apply REM anti-Hebbian contraction W(I - eps V_k V_k^T) to all 154 decoder linears from base_snap."""
    t0 = time.monotonic()
    num_phys = len(model.model.layers)
    with torch.no_grad():
        for l_idx in range(num_phys):
            layer = model.model.layers[l_idx]
            for site in SITES_ORDER:
                v_mat = v_map[(l_idx, site)]
                k_use = min(int(k), int(v_mat.shape[1]))
                vk = v_mat[:, :k_use].to(device=device, dtype=torch.float32) if k_use > 0 else None
                for rel in SITE_TO_LINEARS[site]:
                    key = f"layers.{l_idx}.{rel}"
                    lin = get_submodule_by_path(layer, rel)
                    w0 = base_snap.get_tensor(key, device=device, dtype=lin.weight.dtype)
                    if vk is None or abs(eps) < 1e-12:
                        lin.weight.data.copy_(w0)
                    else:
                        wf = w0.float()
                        w_new = (wf - float(eps) * torch.matmul(torch.matmul(wf, vk), vk.t())).to(w0.dtype)
                        lin.weight.data.copy_(w_new)
                        del w_new
                    del w0
                del vk
    return round(time.monotonic() - t0, 3)


def transform_model_braid(
    model: nn.Module,
    orig_snap: DecoderWeightsSnapshot,
    eigh_dir: Path,
    v_map: dict[tuple[int, str], torch.Tensor],
    device: torch.device,
    tau_key: str,
    gamma: float,
    eps: float,
    k: int,
) -> tuple[float, float]:
    """Apply composed NREM-SHY x REM sleep cycle and verify exact commutativity on L0 & L11."""
    t0 = time.monotonic()
    num_phys = len(model.model.layers)
    max_comm_err = 0.0
    with torch.no_grad():
        for l_idx in range(num_phys):
            layer = model.model.layers[l_idx]
            e_bundle = torch.load(eigh_dir / f"layer_{l_idx:02d}.pt", map_location="cpu", weights_only=True)
            for site in SITES_ORDER:
                r_t = int(e_bundle[site]["ranks"][tau_key])
                u_t = e_bundle[site]["u_max"][:, :r_t].to(device=device, dtype=torch.float32)
                v_mat = v_map[(l_idx, site)]
                k_use = min(int(k), int(v_mat.shape[1]))
                vk = v_mat[:, :k_use].to(device=device, dtype=torch.float32) if k_use > 0 else None
                for rel in SITE_TO_LINEARS[site]:
                    key = f"layers.{l_idx}.{rel}"
                    lin = get_submodule_by_path(layer, rel)
                    w0 = orig_snap.get_tensor(key, device=device, dtype=lin.weight.dtype)
                    wf = w0.float()
                    w_shy = gamma * wf + (1.0 - gamma) * torch.matmul(torch.matmul(wf, u_t), u_t.t())
                    if vk is not None and abs(eps) >= 1e-12:
                        w_sr = w_shy - float(eps) * torch.matmul(torch.matmul(w_shy, vk), vk.t())
                        if l_idx in (0, 11):
                            w_rem = wf - float(eps) * torch.matmul(torch.matmul(wf, vk), vk.t())
                            w_rs = gamma * w_rem + (1.0 - gamma) * torch.matmul(torch.matmul(w_rem, u_t), u_t.t())
                            err = float((w_sr - w_rs).abs().max().item())
                            if err > max_comm_err:
                                max_comm_err = err
                    else:
                        w_sr = w_shy
                    lin.weight.data.copy_(w_sr.to(w0.dtype))
                    del w0, wf, w_shy, w_sr
                del u_t, vk
            del e_bundle
    return round(time.monotonic() - t0, 3), float(max_comm_err)


def apply_rtn_inplace(model: nn.Module, bits: int, group_size: int = 128) -> float:
    t0 = time.monotonic()
    with torch.no_grad():
        for layer in model.model.layers:
            for rel in ALL_LAYER_LINEARS:
                lin = get_submodule_by_path(layer, rel)
                lin.weight.data.copy_(rtn_symmetric_2d(lin.weight.data, bits=bits, group_size=group_size))
    return round(time.monotonic() - t0, 3)


def run_stacked_pcwsc_and_drq_pair(
    model: nn.Module,
    arm_specs: list[dict[str, Any]],
    orig_snap: DecoderWeightsSnapshot,
    hessian_dir: Path,
    eigh_dir: Path,
    v_rem_map: dict[tuple[int, str], torch.Tensor] | None,
    device: torch.device,
    bits: int,
    pcwsc_spill_dir: Path,
    group_size: int = 128,
    a_rel: float = 0.15,
    drq_alpha: float = 0.30,
    drq_beta: float = 0.10,
    drq_rounds: int = 3,
    drq_max_cal_inc: float = 0.03,
) -> tuple[dict[str, Path], dict[str, dict[str, torch.Tensor]], dict[str, Any]]:
    """Run bit-exact stacked PC-WSC (and DRQ) for 2 arms sharing identical H_joint/chol/L_c.

    Streams pre-DRQ PC-WSC layer weights to local NVMe (`pcwsc_spill_dir`) to keep host RAM
    well under 14 GiB (only DRQ states stay in CPU RAM).
    """
    t0 = time.monotonic()
    num_phys = len(model.model.layers)
    n_arms = len(arm_specs)
    require(n_arms >= 1, "arm_specs must be non-empty")

    shutil.rmtree(pcwsc_spill_dir, ignore_errors=True)
    pcwsc_dirs: dict[str, Path] = {}
    for sp in arm_specs:
        d_arm = pcwsc_spill_dir / sp["name"]
        d_arm.mkdir(parents=True, exist_ok=True)
        pcwsc_dirs[sp["name"]] = d_arm

    drq_cpu: dict[str, dict[str, torch.Tensor]] = {sp["name"]: {} for sp in arm_specs}
    drq_stats_agg: dict[str, dict[str, Any]] = {
        sp["name"]: {
            "n_improved": 0,
            "cal_deltas": [],
            "lam_deltas": [],
            "obj_deltas": [],
            "total_rows_updated": 0,
        }
        for sp in arm_specs
    }

    pc_secs_total = 0.0
    drq_secs_total = 0.0

    def _transform_single_weight(
        w0: torch.Tensor,
        spec: dict[str, Any],
        u_t: torch.Tensor | None,
        vk: torch.Tensor | None,
    ) -> torch.Tensor:
        op = spec["pre_op"]
        if op == "identity":
            return w0
        if op == "nrem_shy":
            require(u_t is not None, "Missing U_T for nrem_shy")
            return apply_nrem_shy_matrix(w0, u_t, float(spec["gamma"]))  # type: ignore[arg-type]
        if op == "rem":
            return apply_rem_contraction_matrix(w0, vk, float(spec["eps"]), int(spec["k"]))
        if op == "braid":
            require(u_t is not None, "Missing U_T for braid")
            w_s = apply_nrem_shy_matrix(w0, u_t, float(spec["gamma"]))  # type: ignore[arg-type]
            return apply_rem_contraction_matrix(w_s, vk, float(spec["eps"]), int(spec["k"]))
        raise RuntimeError(f"Unknown pre_op: {op}")

    need_eigh = any(sp["pre_op"] in ("nrem_shy", "braid") for sp in arm_specs)
    need_rem = any(sp["pre_op"] in ("rem", "braid") for sp in arm_specs)

    for l_idx in range(num_phys):
        h_bundle = torch.load(hessian_dir / f"layer_{l_idx:02d}.pt", map_location="cpu", weights_only=True)
        e_bundle = (
            torch.load(eigh_dir / f"layer_{l_idx:02d}.pt", map_location="cpu", weights_only=True)
            if need_eigh
            else None
        )
        layer_pc_buf: dict[str, dict[str, torch.Tensor]] = {sp["name"]: {} for sp in arm_specs}

        for site in SITES_ORDER:
            h_joint = h_bundle[site].to(device=device, dtype=torch.float32)
            chol, _ = build_pcwsc_chol(h_joint, a_rel=a_rel)
            h_norm, l_c = build_tikhonov_factor(h_joint, beta=drq_beta)
            del h_joint

            u_cache: dict[str, torch.Tensor] = {}
            if e_bundle is not None:
                for sp in arm_specs:
                    if sp["pre_op"] in ("nrem_shy", "braid"):
                        tk = str(sp["tau_key"])
                        if tk not in u_cache:
                            r_t = int(e_bundle[site]["ranks"][tk])
                            u_cache[tk] = e_bundle[site]["u_max"][:, :r_t].to(device=device, dtype=torch.float32)
            v_site = v_rem_map[(l_idx, site)] if (need_rem and v_rem_map is not None) else None

            # Prepare pre-transformed weights for all linears at this site across all arms
            rels = SITE_TO_LINEARS[site]
            arm_mats: list[tuple[str, str, torch.Tensor]] = []
            row_slices: list[tuple[str, str, int, int]] = []
            cursor = 0
            with torch.no_grad():
                for sp in arm_specs:
                    u_t = u_cache.get(str(sp.get("tau_key", "")), None)
                    for rel in rels:
                        key = f"layers.{l_idx}.{rel}"
                        w0 = orig_snap.get_tensor(key, device=device, dtype=torch.bfloat16)
                        wt = _transform_single_weight(w0, sp, u_t, v_site)
                        r_cnt = int(wt.shape[0])
                        arm_mats.append((sp["name"], rel, wt))
                        row_slices.append((sp["name"], rel, cursor, cursor + r_cnt))
                        cursor += r_cnt
                        del w0

                # Stacked single-pass PC-WSC across all linears & arms sharing this site's chol!
                t_pc0 = time.monotonic()
                w_stack = torch.cat([m[2] for m in arm_mats], dim=0)
                if chol is None:
                    q_stack = rtn_symmetric_2d(w_stack, bits=bits, group_size=group_size)
                    qmax = float((1 << (bits - 1)) - 1)
                    wg = w_stack.float().reshape(w_stack.shape[0], -1, group_size)
                    sc_stack = (
                        (wg.abs().amax(dim=-1) / qmax)
                        .clamp_min(1e-8)
                        .to(torch.float16)
                        .float()
                        .clamp_min(1e-7)
                    )
                else:
                    q_stack, sc_stack = pcwsc_symmetric_from_chol(
                        w_stack, chol, bits=bits, group_size=group_size, block_size=group_size
                    )
                pc_secs_total += time.monotonic() - t_pc0
                del w_stack

                # Run DRQ per (arm, linear) — exact independent Rayleigh per matrix!
                t_drq0 = time.monotonic()
                for (arm_name, rel, wt), (_an, _rl, r0, r1) in zip(arm_mats, row_slices):
                    key = f"layers.{l_idx}.{rel}"
                    q_pc = q_stack[r0:r1].contiguous()
                    sc = sc_stack[r0:r1].contiguous()
                    layer_pc_buf[arm_name][key] = q_pc.detach().to("cpu")

                    q_drq, dstats = drq_refine_symmetric(
                        w=wt,
                        q_init=q_pc,
                        scales=sc,
                        h_norm=h_norm,
                        l_c=l_c,
                        bits=bits,
                        group_size=group_size,
                        alpha=drq_alpha,
                        max_rounds=drq_rounds,
                        max_cal_inc=drq_max_cal_inc,
                    )
                    drq_cpu[arm_name][key] = q_drq.detach().to("cpu")
                    agg = drq_stats_agg[arm_name]
                    if dstats["accepted_rounds"] > 0:
                        agg["n_improved"] += 1
                    agg["cal_deltas"].append(dstats["cal_mse_rel_delta"])
                    agg["lam_deltas"].append(dstats["rayleigh_lmax_rel_delta"])
                    agg["obj_deltas"].append(dstats["drq_obj_rel_delta"])
                    agg["total_rows_updated"] += int(dstats["rows_updated"])
                    del q_pc, sc, q_drq
                drq_secs_total += time.monotonic() - t_drq0

            del arm_mats, q_stack, sc_stack, chol, h_norm, l_c, u_cache
            torch.cuda.empty_cache()

        for sp in arm_specs:
            an = sp["name"]
            torch.save(layer_pc_buf[an], pcwsc_dirs[an] / f"layer_{l_idx:02d}.pt")
        del layer_pc_buf, h_bundle, e_bundle
        torch.cuda.empty_cache()

    total_secs = round(time.monotonic() - t0, 2)
    summary_stats: dict[str, Any] = {
        "total_pair_secs": total_secs,
        "pcwsc_stacked_secs": round(pc_secs_total, 2),
        "drq_total_secs": round(drq_secs_total, 2),
        "per_arm_drq_stats": {},
    }
    for sp in arm_specs:
        an = sp["name"]
        agg = drq_stats_agg[an]
        summary_stats["per_arm_drq_stats"][an] = {
            "n_matrices_improved": agg["n_improved"],
            "mean_cal_mse_rel_delta": round(float(np.mean(agg["cal_deltas"])), 6),
            "mean_rayleigh_lmax_rel_delta": round(float(np.mean(agg["lam_deltas"])), 6),
            "mean_drq_obj_rel_delta": round(float(np.mean(agg["obj_deltas"])), 6),
            "total_rows_updated": agg["total_rows_updated"],
        }
    return pcwsc_dirs, drq_cpu, summary_stats


def load_weights_dict_to_model(model: nn.Module, state: dict[str, torch.Tensor] | Path) -> None:
    with torch.no_grad():
        if isinstance(state, Path):
            for l_idx, layer in enumerate(model.model.layers):
                l_dict = torch.load(state / f"layer_{l_idx:02d}.pt", map_location="cpu", weights_only=True)
                for rel in ALL_LAYER_LINEARS:
                    key = f"layers.{l_idx}.{rel}"
                    lin = get_submodule_by_path(layer, rel)
                    lin.weight.data.copy_(l_dict[key].to(device=lin.weight.device, dtype=lin.weight.dtype))
                del l_dict
        else:
            for l_idx, layer in enumerate(model.model.layers):
                for rel in ALL_LAYER_LINEARS:
                    key = f"layers.{l_idx}.{rel}"
                    lin = get_submodule_by_path(layer, rel)
                    lin.weight.data.copy_(state[key].to(device=lin.weight.device, dtype=lin.weight.dtype))


# ---------------------------------------------------------------------------
# CPU Self-Test Mode (Zero Weights Loaded, R4 3x -I Parity Check)
# ---------------------------------------------------------------------------


def run_cpu_selftest() -> None:
    set_all_seeds(42)
    m, d = 64, 256
    u_mat, _ = torch.linalg.qr(torch.randn(d, d))
    eig = torch.arange(1, d + 1, dtype=torch.float32).pow(-1.8)
    eig = eig / eig.mean()
    h_joint = (u_mat * eig.unsqueeze(0)) @ u_mat.t()
    w1 = torch.randn(m, d, dtype=torch.bfloat16) * 0.05
    w2 = torch.randn(m, d, dtype=torch.bfloat16) * 0.05

    # 1. Exact spectral split & NREM-SHY + matched nulls
    sp = compute_hessian_eigh_splits(h_joint, taus=(0.90, 0.95, 0.98))
    r95 = sp["ranks"]["r95"]
    require(1 <= sp["ranks"]["r90"] <= r95 <= sp["ranks"]["r98"] <= d, "Monotonic trace ranks failed")
    u_t = sp["u_max"][:, :r95]
    w_shy_05 = apply_nrem_shy_matrix(w1, u_t, 0.50)
    w_shy_10 = apply_nrem_shy_matrix(w1, u_t, 1.0)
    require((w_shy_10.float() - w1.float()).abs().max().item() < 1e-4, "NREM-SHY gamma=1 identity failed")
    require(torch.linalg.norm(w_shy_05.float()).item() < torch.linalg.norm(w1.float()).item(), "NREM-SHY norm failed")

    w_unif = apply_null_uniform_matrix(w1, 0.50)
    w_rand = apply_null_rand_matrix(w1, r95, 0.50, seed_int=123)
    require(w_unif.shape == w1.shape and w_rand.shape == w1.shape, "Null shapes failed")

    # 2. Exact REM subspace extraction vs direct P_perp H_REM P_perp eigh
    x2 = torch.randn(192, d)
    res_rem = compute_rem_subspace_from_activations(x2, u_t, max_k=32, null_seed=777)
    require(res_rem["k_eff"] > 0, "REM k_eff must be > 0")
    require(res_rem["v_rem_orth_leak"] < 1e-5, f"REM orth leak {res_rem['v_rem_orth_leak']}")
    require(res_rem["v_rand_orth_leak"] < 1e-5, f"REM null orth leak {res_rem['v_rand_orth_leak']}")
    require(res_rem["v_rem_gram_err"] < 1e-5, f"REM gram err {res_rem['v_rem_gram_err']}")

    # Direct eigh cross-check on H_tilde_REM = P_perp H_REM P_perp
    x2_c = x2 - x2.mean(dim=0, keepdim=True)
    h_rem = (x2_c.t() @ x2_c) / float(x2.shape[0])
    p_perp = torch.eye(d) - u_t @ u_t.t()
    h_tilde = p_perp @ h_rem @ p_perp
    h_tilde = 0.5 * (h_tilde + h_tilde.t())
    lam_direct = torch.flip(torch.linalg.eigvalsh(h_tilde), dims=[0]).clamp_min(0.0)
    v_rem = res_rem["v_rem"]
    rayleigh_vals = torch.diagonal(v_rem.t() @ h_tilde @ v_rem)
    lam_err = float((rayleigh_vals - lam_direct[: res_rem["k_eff"]]).abs().max().item())
    require(lam_err < 1e-4, f"REM dual Gram vs direct eigh eigenvalue mismatch: {lam_err}")

    # 3. Exact NREM-SHY x REM commutativity check
    w_sr = apply_rem_contraction_matrix(apply_nrem_shy_matrix(w1, u_t, 0.50), v_rem, eps=0.35, k=16)
    w_rs = apply_nrem_shy_matrix(apply_rem_contraction_matrix(w1, v_rem, eps=0.35, k=16), u_t, 0.50)
    comm_err = float((w_sr.float() - w_rs.float()).abs().max().item())
    require(comm_err < 5e-4, f"NREM-SHY x REM commutativity err too high: {comm_err}")

    # 4. Stacked PC-WSC bit-exact parity + batched sparse DRQ monotonic descent
    chol, damp = build_pcwsc_chol(h_joint, a_rel=0.15)
    require(chol is not None and damp > 0.0, "PC-WSC chol failed")
    q1, sc1 = pcwsc_symmetric_from_chol(w1, chol, bits=3, group_size=128, block_size=128)
    q2, sc2 = pcwsc_symmetric_from_chol(w2, chol, bits=3, group_size=128, block_size=128)
    q_st, sc_st = pcwsc_symmetric_from_chol(torch.cat([w1, w2], dim=0), chol, bits=3, group_size=128, block_size=128)
    stack_err = max(
        float((q_st[:m].float() - q1.float()).abs().max().item()),
        float((q_st[m:].float() - q2.float()).abs().max().item()),
        float((sc_st[:m] - sc1).abs().max().item()),
        float((sc_st[m:] - sc2).abs().max().item()),
    )
    require(stack_err == 0.0, f"Stacked PC-WSC parity error: {stack_err}")

    h_n, l_c = build_tikhonov_factor(h_joint, beta=0.10)
    q_drq, drq_st = drq_refine_symmetric(w1, q1, sc1, h_n, l_c, bits=3, group_size=128, alpha=0.30, max_rounds=3)
    require(q_drq.shape == w1.shape and drq_st["drq_obj_final"] <= drq_st["drq_obj_init"] + 1e-9, "DRQ failed")

    # 5. Scorer + neutral receipt guard check
    for item in EXACT_CHECK_PROMPTS:
        ok, _ = score_exact_answer(item["expected"], item["expected"], item["kind"])
        require(ok, f"Scorer self-check failed on {item['id']}")

    with tempfile.TemporaryDirectory() as td:
        clean_path = Path(td) / "clean.json"
        sha = write_sealed_json(clean_path, {"benchmark": "sleep_pilot_selftest", "ok": True})
        loaded = json.loads(clean_path.read_text(encoding="utf-8"))
        require(loaded["receipt_sha256"] == sha, "Self-hash mismatch")

        for bad_val in ("/mnt/foo", "[REDACTED_SECRET:unix_home_path]", "LPI-59", "lpi59_test", "EXP-1", "SOP-13", "S129"):
            caught = False
            try:
                write_sealed_json(Path(td) / "bad.json", {"bad": bad_val})
            except RuntimeError:
                caught = True
            require(caught, f"Neutral receipt guard failed to block {bad_val!r}")

    print(
        json.dumps(
            {
                "cpu_selftest": "PASS",
                "r90_r95_r98": [sp["ranks"]["r90"], r95, sp["ranks"]["r98"]],
                "rem_dual_gram_lam_max_err": round(lam_err, 8),
                "rem_orth_leak": round(res_rem["v_rem_orth_leak"], 8),
                "braid_comm_err": round(comm_err, 8),
                "stacked_pcwsc_max_err": stack_err,
                "drq_obj_rel_delta": drq_st["drq_obj_rel_delta"],
                "neutral_receipt_guard": "PASS",
            },
            indent=2,
            sort_keys=True,
        )
    )


# ---------------------------------------------------------------------------
# Main Live-GPU Sleep Pilot Orchestration
# ---------------------------------------------------------------------------


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Nanbeige4.3-3B NREM-SHY Protected-Subspace Downscaling & REM Anti-Hebbian Sleep Pilot"
    )
    parser.add_argument("--out-dir", type=str, default="/tmp/sleep_pilot_receipts")
    parser.add_argument("--work-dir", type=str, default="/tmp/sleep_pilot_work")
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--calib-chunks", type=int, default=32)
    parser.add_argument("--eval-chunks", type=int, default=32)
    parser.add_argument("--d3-chunks", type=int, default=8)
    parser.add_argument("--seq-len", type=int, default=512)
    parser.add_argument("--dream-seq-len", type=int, default=256)
    parser.add_argument("--group-size", type=int, default=128)
    parser.add_argument("--a-rel", type=float, default=0.15)
    parser.add_argument("--drq-alpha", type=float, default=0.30)
    parser.add_argument("--drq-beta", type=float, default=0.10)
    parser.add_argument("--drq-rounds", type=int, default=3)
    parser.add_argument("--drq-max-cal-inc", type=float, default=0.03)
    parser.add_argument("--primary-tau-key", type=str, default="r95")
    parser.add_argument("--primary-gamma", type=float, default=0.50)
    parser.add_argument("--primary-rem-k", type=int, default=64)
    parser.add_argument("--primary-rem-eps", type=float, default=0.35)
    parser.add_argument("--prereg-sha256", type=str, default="")
    parser.add_argument("--max-wall-mins", type=float, default=34.0)
    parser.add_argument("--cpu-selftest", action="store_true")
    args = parser.parse_args()

    if args.cpu_selftest:
        run_cpu_selftest()
        return

    set_all_seeds(args.seed)
    require(torch.cuda.is_available(), "CUDA GPU is required for live-GPU sleep pilot")
    device = torch.device("cuda:0")
    torch.cuda.set_device(device)
    _ = torch.empty(1, device=device)
    torch.cuda.reset_peak_memory_stats(device)

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    work_dir = Path(args.work_dir)
    work_dir.mkdir(parents=True, exist_ok=True)
    hessian_dir = work_dir / "hessians"
    eigh_dir = work_dir / "eigh"
    null_rand_cache_dir = work_dir / "null_rand_cache"
    pcwsc_spill_dir = work_dir / "tmp_pcwsc_spill"
    orig_disk_fallback = work_dir / "orig_decoder_weights"

    script_sha = sha256_file(Path(__file__).resolve())
    nvml_mon = NVMLPowerMonitor(device_index=0, sample_hz=10.0)
    nvml_mon.start()

    import transformers

    meta_common = {
        "benchmark": "nanbeige43_3b_nrem_shy_rem_sleep_quant_pilot",
        "model_id": MODEL_ID,
        "model_license": "apache-2.0",
        "seed": int(args.seed),
        "script_sha256": script_sha,
        "prereg_sha256": str(args.prereg_sha256),
        "torch_version": str(torch.__version__),
        "transformers_version": str(transformers.__version__),
        "cuda_version": str(torch.version.cuda),
        "group_size": int(args.group_size),
        "pcwsc_a_rel": float(args.a_rel),
        "drq_alpha": float(args.drq_alpha),
        "drq_beta": float(args.drq_beta),
        "drq_rounds": int(args.drq_rounds),
        "drq_max_cal_inc": float(args.drq_max_cal_inc),
        "primary_tau_key": str(args.primary_tau_key),
        "primary_gamma": float(args.primary_gamma),
        "primary_rem_k": int(args.primary_rem_k),
        "primary_rem_eps": float(args.primary_rem_eps),
    }

    # =========================================================================
    # STAGE S0: Model Load, Exact BF16 Parity, Dual-Loop Hessians, Eigh, V_REM
    # =========================================================================
    log(f"=== STAGE S0: Loading {MODEL_ID} (transformers={transformers.__version__}, torch={torch.__version__}) ===")
    t_load0 = time.monotonic()
    from transformers import AutoModelForCausalLM, AutoTokenizer

    tokenizer = AutoTokenizer.from_pretrained(MODEL_ID, use_fast=False, trust_remote_code=True)
    model = AutoModelForCausalLM.from_pretrained(
        MODEL_ID,
        torch_dtype=torch.bfloat16,
        attn_implementation="sdpa",
        trust_remote_code=True,
    )
    model.to(device)
    model.eval()
    load_secs = round(time.monotonic() - t_load0, 2)
    log(
        f"Loaded {MODEL_ID} in {load_secs:.2f}s | VRAM={torch.cuda.memory_allocated(device)/(1024**3):.2f} GiB | "
        f"HostMemAvail={get_host_mem_available_gib():.2f} GiB | DiskFree={get_disk_free_gib(work_dir):.2f} GiB"
    )

    orig_snap = DecoderWeightsSnapshot(model, orig_disk_fallback)
    weights_sha256_before = orig_snap.sha256
    require(
        weights_sha256_before == REF_ORIG_WEIGHTS_SHA,
        f"Initial weights SHA mismatch: {weights_sha256_before} != {REF_ORIG_WEIGHTS_SHA}",
    )

    calib_chunks, calib_sha = load_wt2_chunks(
        tokenizer, WT2_TRAIN_PARQUET, n_chunks=args.calib_chunks, seq_len=args.seq_len, cache_dir=str(work_dir / "wt2")
    )
    eval_chunks, eval_sha = load_wt2_chunks(
        tokenizer, WT2_VAL_PARQUET, n_chunks=args.eval_chunks, seq_len=args.seq_len, cache_dir=str(work_dir / "wt2")
    )
    require(calib_sha != eval_sha, "Calibration and evaluation splits must be disjoint")
    require(calib_sha == REF_CALIB_TOKENS_SHA, f"Calib split SHA mismatch: {calib_sha}")
    require(eval_sha == REF_EVAL_TOKENS_SHA, f"Eval split SHA mismatch: {eval_sha}")

    cfg = model.config
    num_phys = len(model.model.layers)
    num_loops = int(getattr(cfg, "num_loops", 1))
    require(num_phys == 22 and num_loops == 2, f"Expected 22x2 looped model, got {num_phys}x{num_loops}")

    use_cache_gen = True
    try:
        with torch.no_grad():
            test_inp = tokenizer("Hello", return_tensors="pt").to(device)
            _ = model.generate(
                **test_inp,
                max_new_tokens=4,
                do_sample=False,
                temperature=None,
                top_p=None,
                top_k=None,
                use_cache=True,
            )
    except Exception as exc:
        log(f"Generate fallback to use_cache=False ({type(exc).__name__}: {exc})")
        use_cache_gen = False

    bf16_wstats = measure_decoder_weight_stats(model, group_size=args.group_size)
    bf16_frob_ref = bf16_wstats["total_frob_norm"]
    bf16_gmax_ref = bf16_wstats["mean_group128_max_abs"]

    wt2_bf16, ref_h_loop2, d3_ref_bundle = eval_wt2_with_exact_kld(
        model=model,
        eval_chunks=eval_chunks,
        nvml_mon=nvml_mon,
        device=device,
        ref_h_loop2=None,
        capture_ref_h=True,
        capture_d3_count=args.d3_chunks,
        ref_d3_states=None,
    )
    require(ref_h_loop2 is not None and d3_ref_bundle is not None, "Failed to capture BF16 ref states")
    ref_d3_states = d3_ref_bundle["ref_states"]
    prompts_bf16 = eval_exact_check_prompts(
        model=model, tokenizer=tokenizer, nvml_mon=nvml_mon, device=device, use_cache=use_cache_gen
    )

    bf16_ppl_diff = abs(wt2_bf16["wt2_ppl"] - REF_BF16_WT2_PPL)
    bf16_hol_diff = abs(d3_ref_bundle["bf16_holonomy_loop_delta_ratio"] - REF_BF16_HOLONOMY_RATIO)
    bf16_parity_ok = bool(
        bf16_ppl_diff < 0.02
        and prompts_bf16["n_correct"] == REF_BF16_PROMPTS_CORRECT
        and bf16_hol_diff < 0.005
    )
    require(
        bf16_parity_ok,
        f"Stage S0 BF16 parity FAILED: ppl={wt2_bf16['wt2_ppl']} prompts={prompts_bf16['n_correct']} "
        f"hol={d3_ref_bundle['bf16_holonomy_loop_delta_ratio']}",
    )

    dream_bundle = build_dream_datasets(
        model=model,
        calib_chunks=calib_chunks,
        eval_chunks=eval_chunks,
        device=device,
        seed=args.seed,
        n_cal_per_mode=8,
        n_eval_per_mode=4,
        dream_seq_len=args.dream_seq_len,
        adv_n_chunks=4,
        adv_eps_rel=0.05,
    )
    dream_bf16 = eval_dream_and_adv_sensitivity(model, dream_bundle, nvml_mon, device)
    log(
        f"STAGE S0a BF16 PARITY PASS: PPL={wt2_bf16['wt2_ppl']:.4f} | Prompts={prompts_bf16['n_correct']}/16 | "
        f"Holonomy={d3_ref_bundle['bf16_holonomy_loop_delta_ratio']:.6f} | "
        f"DreamAmp={dream_bf16['dream_amplification_norm']:.4f} | AdvAmp={dream_bf16['adv_pert_l2_over_l1_prenorm']:.4f}"
    )

    s0_hess_info = compute_dual_loop_hessians_and_eigh(
        model=model,
        calib_chunks=calib_chunks,
        nvml_mon=nvml_mon,
        device=device,
        hessian_dir=hessian_dir,
        eigh_dir=eigh_dir,
        a_rel=args.a_rel,
        layers_per_chunk=3,
    )

    v_rem_map, v_rand_map, rem_extract_stats = extract_rem_subspaces_all_layers(
        model=model,
        dream_bundle=dream_bundle,
        eigh_dir=eigh_dir,
        nvml_mon=nvml_mon,
        device=device,
        seed=args.seed,
        max_k=64,
        layers_per_chunk=4,
    )

    bpw_bf16 = compute_effective_bpw(model, 16.0, 16.0, args.group_size)
    bpw_4b = compute_effective_bpw(model, 4.0, 4.0, args.group_size)
    bpw_3b = compute_effective_bpw(model, 3.0, 3.0, args.group_size)

    s0_payload = {
        **meta_common,
        "stage": "S0_baseline_and_spectrum",
        "ts_utc": utc_now_iso(),
        "elapsed_secs": elapsed_secs(),
        "load_secs": load_secs,
        "weights_sha256_before": weights_sha256_before,
        "calib_tokens_sha256": calib_sha,
        "eval_tokens_sha256": eval_sha,
        "bf16_parity_pass": bf16_parity_ok,
        "effective_bpw_table": {"bf16": bpw_bf16, "int4_g128": bpw_4b, "int3_g128": bpw_3b},
        "bf16_baseline": {
            "wt2_val": wt2_bf16,
            "prompts_16": prompts_bf16,
            "bf16_holonomy_loop_delta_ratio": d3_ref_bundle["bf16_holonomy_loop_delta_ratio"],
            "weight_stats": bf16_wstats,
            "dream_and_adv": dream_bf16,
        },
        "hessian_and_spectrum": s0_hess_info,
        "rem_subspace_extraction": rem_extract_stats,
        "nvml_telemetry": nvml_mon.snapshot(),
    }
    sha_s0 = write_sealed_json(out_dir / "stage_s0_baseline_and_spectrum.json", s0_payload)
    log(f"FLUSHED stage_s0_baseline_and_spectrum.json (sha={sha_s0[:12]})")

    # =========================================================================
    # STAGE S1a: Molecular NREM-SHY BF16 Pre-Quantization Sanity + Matched Nulls
    # =========================================================================
    log("=== STAGE S1a: NREM-SHY BF16 Pre-Quantization Sanity & Matched Null Controls ===")
    s1a_arms: dict[str, Any] = {}

    s1a_grid: list[tuple[str, str, str, float, bool]] = [
        ("nrem_shy_t95_g0.75_bf16", "nrem_shy", "r95", 0.75, False),
        ("nrem_shy_t95_g0.50_bf16", "nrem_shy", "r95", 0.50, True),
        ("nrem_shy_t95_g0.25_bf16", "nrem_shy", "r95", 0.25, False),
        ("nrem_shy_t95_g0.00_bf16", "nrem_shy", "r95", 0.00, True),
        ("nrem_shy_t90_g0.50_bf16", "nrem_shy", "r90", 0.50, False),
        ("nrem_shy_t90_g0.00_bf16", "nrem_shy", "r90", 0.00, False),
        ("nrem_shy_t98_g0.50_bf16", "nrem_shy", "r98", 0.50, False),
        ("nrem_shy_t98_g0.00_bf16", "nrem_shy", "r98", 0.00, False),
        ("null_uniform_g0.75_bf16", "null_uniform", "r95", 0.75, False),
        ("null_uniform_g0.50_bf16", "null_uniform", "r95", 0.50, True),
        ("null_uniform_g0.25_bf16", "null_uniform", "r95", 0.25, False),
        ("null_uniform_g0.00_bf16", "null_uniform", "r95", 0.00, False),
        ("null_rand_t95_g0.75_bf16", "null_rand", "r95", 0.75, False),
        ("null_rand_t95_g0.50_bf16", "null_rand", "r95", 0.50, True),
        ("null_rand_t95_g0.25_bf16", "null_rand", "r95", 0.25, False),
        ("null_rand_t95_g0.00_bf16", "null_rand", "r95", 0.00, False),
    ]

    for name, mode, tkey, gamma, run_prompts in s1a_grid:
        t_tr = transform_model_nrem_shy(
            model,
            orig_snap,
            eigh_dir,
            device,
            tau_key=tkey,
            gamma=gamma,
            mode=mode,
            seed=args.seed,
            null_rand_cache_dir=null_rand_cache_dir,
        )
        wstats = measure_decoder_weight_stats(
            model, group_size=args.group_size, ref_total_frob=bf16_frob_ref, ref_mean_group_max=bf16_gmax_ref
        )
        wt2_m, _, _ = eval_wt2_with_exact_kld(
            model=model, eval_chunks=eval_chunks, nvml_mon=nvml_mon, device=device, ref_h_loop2=ref_h_loop2
        )
        pr_m = (
            eval_exact_check_prompts(model, tokenizer, nvml_mon, device, use_cache=use_cache_gen)
            if run_prompts
            else None
        )
        s1a_arms[name] = {
            "mode": mode,
            "tau_key": tkey,
            "gamma": gamma,
            "transform_secs": t_tr,
            "weight_stats": wstats,
            "wt2_val": wt2_m,
            "prompts_16": pr_m,
        }
        p_str = f"Prompts={pr_m['n_correct']}/16" if pr_m is not None else "Prompts=skip"
        log(
            f"S1a {name:26s}: PPL={wt2_m['wt2_ppl']:8.4f} | KLD={wt2_m['wt2_kld_vs_bf16']:.5f} | "
            f"max|W|={wstats['global_max_abs']:.4f} grpMax={wstats['group128_max_ratio_vs_bf16']:.4f}x "
            f"Frob={wstats['frob_ratio_vs_bf16']:.4f}x | {p_str}"
        )

    # =========================================================================
    # STAGE S1b: Post-Quantization RTN Showdown at BOTH 4-bit AND 3-bit
    # =========================================================================
    log("=== STAGE S1b: Post-Quantization RTN Showdown (4-bit & 3-bit) ===")
    s1b_rtn_4b: dict[str, Any] = {}
    s1b_rtn_3b: dict[str, Any] = {}

    s1b_specs: list[tuple[str, str, str, float, bool]] = [
        ("rtn_baseline", "identity", "r95", 1.0, True),
        ("nrem_shy_t95_g0.75_rtn", "nrem_shy", "r95", 0.75, False),
        ("nrem_shy_t95_g0.50_rtn", "nrem_shy", "r95", 0.50, True),
        ("nrem_shy_t95_g0.25_rtn", "nrem_shy", "r95", 0.25, False),
        ("nrem_shy_t95_g0.00_rtn", "nrem_shy", "r95", 0.00, False),
        ("nrem_shy_t90_g0.50_rtn", "nrem_shy", "r90", 0.50, False),
        ("nrem_shy_t98_g0.50_rtn", "nrem_shy", "r98", 0.50, False),
        ("null_uniform_g0.50_rtn", "null_uniform", "r95", 0.50, False),
        ("null_rand_t95_g0.50_rtn", "null_rand", "r95", 0.50, False),
    ]

    s1b_dream_arms = {
        "rtn_baseline_3b",
        "nrem_shy_t95_g0.50_rtn_3b",
        "nrem_shy_t95_g0.00_rtn_3b",
        "null_uniform_g0.50_rtn_3b",
        "null_rand_t95_g0.50_rtn_3b",
    }

    for bits, store in ((4, s1b_rtn_4b), (3, s1b_rtn_3b)):
        for base_name, mode, tkey, gamma, run_prompts in s1b_specs:
            arm_name = f"{base_name}_{bits}b"
            if mode == "identity":
                orig_snap.restore_all(model, verify_sha=False)
                t_tr = 0.0
            else:
                t_tr = transform_model_nrem_shy(
                    model,
                    orig_snap,
                    eigh_dir,
                    device,
                    tau_key=tkey,
                    gamma=gamma,
                    mode=mode,
                    seed=args.seed,
                    null_rand_cache_dir=null_rand_cache_dir,
                )
            t_q = apply_rtn_inplace(model, bits=bits, group_size=args.group_size)
            wt2_m, _, d3_m = eval_wt2_with_exact_kld(
                model=model,
                eval_chunks=eval_chunks,
                nvml_mon=nvml_mon,
                device=device,
                ref_h_loop2=ref_h_loop2,
                capture_d3_count=args.d3_chunks if bits == 3 else 0,
                ref_d3_states=ref_d3_states if bits == 3 else None,
            )
            dream_m = (
                eval_dream_and_adv_sensitivity(model, dream_bundle, nvml_mon, device)
                if arm_name in s1b_dream_arms
                else None
            )
            pr_m = (
                eval_exact_check_prompts(model, tokenizer, nvml_mon, device, use_cache=use_cache_gen)
                if run_prompts
                else None
            )
            store[arm_name] = {
                "bits": bits,
                "effective_bpw": bpw_4b if bits == 4 else bpw_3b,
                "mode": mode,
                "tau_key": tkey,
                "gamma": gamma,
                "transform_secs": t_tr,
                "quant_secs": t_q,
                "wt2_val": wt2_m,
                "prompts_16": pr_m,
                "d3": d3_m,
                "dream_and_adv": dream_m,
            }
            d3_str = f"D3Amp={d3_m['mean_amplification_l2_over_l1']:.3f}x" if d3_m else ""
            dr_str = f"Dream={dream_m['dream_amplification_norm']:.3f}" if dream_m else ""
            p_str = f"P={pr_m['n_correct']}/16" if pr_m else ""
            log(
                f"S1b {arm_name:28s}: PPL={wt2_m['wt2_ppl']:8.4f} | KLD={wt2_m['wt2_kld_vs_bf16']:.5f} | "
                f"Top1={wt2_m['top1_match_vs_bf16']:.4f} {p_str} {d3_str} {dr_str}"
            )

        # Also evaluate 16 prompts on the best NREM-SHY gamma if it differs from 0.50
        t95_keys = [f"nrem_shy_t95_g{g:.2f}_rtn_{bits}b" for g in (0.75, 0.50, 0.25, 0.00)]
        best_k = min(t95_keys, key=lambda k: store[k]["wt2_val"]["wt2_kld_vs_bf16"])
        if store[best_k]["prompts_16"] is None:
            best_g = float(store[best_k]["gamma"])
            transform_model_nrem_shy(
                model, orig_snap, eigh_dir, device, tau_key="r95", gamma=best_g, mode="nrem_shy", seed=args.seed
            )
            apply_rtn_inplace(model, bits=bits, group_size=args.group_size)
            store[best_k]["prompts_16"] = eval_exact_check_prompts(
                model, tokenizer, nvml_mon, device, use_cache=use_cache_gen
            )
            log(f"S1b best-gamma prompts {best_k}: {store[best_k]['prompts_16']['n_correct']}/16")

    shutil.rmtree(null_rand_cache_dir, ignore_errors=True)
    s1_pre_payload = {
        **meta_common,
        "stage": "S1ab_nrem_shy_sanity_and_rtn",
        "ts_utc": utc_now_iso(),
        "elapsed_secs": elapsed_secs(),
        "s1a_bf16_sanity": s1a_arms,
        "s1b_rtn_4b": s1b_rtn_4b,
        "s1b_rtn_3b": s1b_rtn_3b,
        "nvml_telemetry": nvml_mon.snapshot(),
    }
    sha_s1ab = write_sealed_json(out_dir / "stage_s1_nrem_shy_sanity_and_rtn.json", s1_pre_payload)
    log(f"FLUSHED stage_s1_nrem_shy_sanity_and_rtn.json (sha={sha_s1ab[:12]})")

    # =========================================================================
    # STAGE S1c: Post-Quantization PC-WSC + DRQ Showdown (4-bit AND 3-bit)
    # =========================================================================
    log("=== STAGE S1c: Stacked PC-WSC + DRQ Showdown (4-bit & 3-bit, Baseline vs NREM-SHY) ===")
    s1c_arms: dict[str, Any] = {}
    q4_base_3b_state: dict[str, torch.Tensor] | None = None

    pair_s1c_specs = [
        {"name": "baseline", "pre_op": "identity"},
        {
            "name": "nrem_shy_primary",
            "pre_op": "nrem_shy",
            "tau_key": args.primary_tau_key,
            "gamma": args.primary_gamma,
        },
    ]

    for bits in (4, 3):
        pc_dirs, drq_states, pair_stats = run_stacked_pcwsc_and_drq_pair(
            model=model,
            arm_specs=pair_s1c_specs,
            orig_snap=orig_snap,
            hessian_dir=hessian_dir,
            eigh_dir=eigh_dir,
            v_rem_map=None,
            device=device,
            bits=bits,
            pcwsc_spill_dir=pcwsc_spill_dir / f"s1c_{bits}b",
            group_size=args.group_size,
            a_rel=args.a_rel,
            drq_alpha=args.drq_alpha,
            drq_beta=args.drq_beta,
            drq_rounds=args.drq_rounds,
            drq_max_cal_inc=args.drq_max_cal_inc,
        )
        log(
            f"S1c {bits}-bit stacked quant finished in {pair_stats['total_pair_secs']}s "
            f"(PC-WSC={pair_stats['pcwsc_stacked_secs']}s, DRQ={pair_stats['drq_total_secs']}s) | "
            f"HostMemAvail={get_host_mem_available_gib():.2f} GiB"
        )

        for sp in pair_s1c_specs:
            sp_name = sp["name"]
            # Pre-DRQ PC-WSC eval (streamed from disk, deleted immediately after load)
            pc_arm_name = f"{sp_name}_pcwsc_{bits}b"
            load_weights_dict_to_model(model, pc_dirs[sp_name])
            shutil.rmtree(pc_dirs[sp_name], ignore_errors=True)
            wt2_pc, _, _ = eval_wt2_with_exact_kld(
                model=model, eval_chunks=eval_chunks, nvml_mon=nvml_mon, device=device, ref_h_loop2=ref_h_loop2
            )
            s1c_arms[pc_arm_name] = {
                "bits": bits,
                "effective_bpw": bpw_4b if bits == 4 else bpw_3b,
                "method": "pcwsc_joint",
                "pre_op": sp["pre_op"],
                "wt2_val": wt2_pc,
            }
            log(f"S1c {pc_arm_name:32s}: PPL={wt2_pc['wt2_ppl']:.4f} | KLD={wt2_pc['wt2_kld_vs_bf16']:.5f}")

            # Full PC-WSC + DRQ eval (WT2 + 16 prompts + Stage D3 & dream at 3-bit)
            drq_arm_name = f"{sp_name}_pcwsc_drq_{bits}b"
            load_weights_dict_to_model(model, drq_states[sp_name])
            wt2_drq, _, d3_drq = eval_wt2_with_exact_kld(
                model=model,
                eval_chunks=eval_chunks,
                nvml_mon=nvml_mon,
                device=device,
                ref_h_loop2=ref_h_loop2,
                capture_d3_count=args.d3_chunks if bits == 3 else 0,
                ref_d3_states=ref_d3_states if bits == 3 else None,
            )
            dream_drq = (
                eval_dream_and_adv_sensitivity(model, dream_bundle, nvml_mon, device)
                if bits == 3
                else None
            )
            pr_drq = eval_exact_check_prompts(
                model, tokenizer, nvml_mon, device, use_cache=use_cache_gen
            )
            s1c_arms[drq_arm_name] = {
                "bits": bits,
                "effective_bpw": bpw_4b if bits == 4 else bpw_3b,
                "method": "pcwsc_joint_drq",
                "pre_op": sp["pre_op"],
                "tau_key": sp.get("tau_key"),
                "gamma": sp.get("gamma"),
                "drq_stats": pair_stats["per_arm_drq_stats"][sp_name],
                "wt2_val": wt2_drq,
                "prompts_16": pr_drq,
                "d3": d3_drq,
                "dream_and_adv": dream_drq,
            }
            d3_str = f"D3Amp={d3_drq['mean_amplification_l2_over_l1']:.3f}x" if d3_drq else ""
            dr_str = f"Dream={dream_drq['dream_amplification_norm']:.3f}" if dream_drq else ""
            log(
                f"S1c {drq_arm_name:32s}: PPL={wt2_drq['wt2_ppl']:.4f} | KLD={wt2_drq['wt2_kld_vs_bf16']:.5f} | "
                f"Top1={wt2_drq['top1_match_vs_bf16']:.4f} | Prompts={pr_drq['n_correct']}/16 {d3_str} {dr_str}"
            )

        if bits == 3:
            # Keep baseline 3-bit PC-WSC+DRQ state briefly for Stage S2 post-quant diagnostic
            q4_base_3b_state = drq_states.pop("baseline")
        shutil.rmtree(pcwsc_spill_dir / f"s1c_{bits}b", ignore_errors=True)
        del pc_dirs, drq_states
        gc.collect()
        torch.cuda.empty_cache()

    # Evaluate Stage S1 honest gates
    kld_s1a_prim = s1a_arms["nrem_shy_t95_g0.50_bf16"]["wt2_val"]["wt2_kld_vs_bf16"]
    kld_s1a_unif = s1a_arms["null_uniform_g0.50_bf16"]["wt2_val"]["wt2_kld_vs_bf16"]
    kld_s1a_rand = s1a_arms["null_rand_t95_g0.50_bf16"]["wt2_val"]["wt2_kld_vs_bf16"]
    w_s1a_prim = s1a_arms["nrem_shy_t95_g0.50_bf16"]["weight_stats"]

    best_nrem_rtn_4b_kld = min(
        s1b_rtn_4b[f"nrem_shy_t95_g{g:.2f}_rtn_4b"]["wt2_val"]["wt2_kld_vs_bf16"]
        for g in (0.75, 0.50, 0.25, 0.00)
    )
    best_nrem_rtn_3b_kld = min(
        s1b_rtn_3b[f"nrem_shy_t95_g{g:.2f}_rtn_3b"]["wt2_val"]["wt2_kld_vs_bf16"]
        for g in (0.75, 0.50, 0.25, 0.00)
    )
    s1_gates = {
        "gate_S1a_bf16_kld_le_0p05": bool(kld_s1a_prim <= 0.05),
        "gate_S1a_bf16_reduces_group_max_and_frob": bool(
            w_s1a_prim["mean_group128_max_abs"] < bf16_gmax_ref
            and w_s1a_prim["total_frob_norm"] < bf16_frob_ref
        ),
        "gate_S1a_bf16_beats_both_nulls": bool(kld_s1a_prim < kld_s1a_unif and kld_s1a_prim < kld_s1a_rand),
        "gate_S1a_nulls_degrade_gt_0p25": bool(kld_s1a_unif > 0.25 and kld_s1a_rand > 0.25),
        "gate_S1b_nrem_shy_primary_beats_rtn_4b": bool(
            s1b_rtn_4b["nrem_shy_t95_g0.50_rtn_4b"]["wt2_val"]["wt2_kld_vs_bf16"]
            < s1b_rtn_4b["rtn_baseline_4b"]["wt2_val"]["wt2_kld_vs_bf16"]
        ),
        "gate_S1b_nrem_shy_any_gamma_beats_rtn_4b": bool(
            best_nrem_rtn_4b_kld < s1b_rtn_4b["rtn_baseline_4b"]["wt2_val"]["wt2_kld_vs_bf16"]
        ),
        "gate_S1b_nrem_shy_primary_beats_rtn_3b": bool(
            s1b_rtn_3b["nrem_shy_t95_g0.50_rtn_3b"]["wt2_val"]["wt2_kld_vs_bf16"]
            < s1b_rtn_3b["rtn_baseline_3b"]["wt2_val"]["wt2_kld_vs_bf16"]
        ),
        "gate_S1b_nrem_shy_any_gamma_beats_rtn_3b": bool(
            best_nrem_rtn_3b_kld < s1b_rtn_3b["rtn_baseline_3b"]["wt2_val"]["wt2_kld_vs_bf16"]
        ),
        "gate_S1c_nrem_shy_beats_pcwsc_drq_4b": bool(
            s1c_arms["nrem_shy_primary_pcwsc_drq_4b"]["wt2_val"]["wt2_kld_vs_bf16"]
            < s1c_arms["baseline_pcwsc_drq_4b"]["wt2_val"]["wt2_kld_vs_bf16"]
        ),
        "gate_S1c_nrem_shy_beats_pcwsc_drq_3b": bool(
            s1c_arms["nrem_shy_primary_pcwsc_drq_3b"]["wt2_val"]["wt2_kld_vs_bf16"]
            < s1c_arms["baseline_pcwsc_drq_3b"]["wt2_val"]["wt2_kld_vs_bf16"]
        ),
        "parity_check_pcwsc_drq_4b_kld_diff": round(
            abs(s1c_arms["baseline_pcwsc_drq_4b"]["wt2_val"]["wt2_kld_vs_bf16"] - REF_PCWSC_DRQ_4B_KLD), 6
        ),
        "parity_check_pcwsc_drq_3b_kld_diff": round(
            abs(s1c_arms["baseline_pcwsc_drq_3b"]["wt2_val"]["wt2_kld_vs_bf16"] - REF_PCWSC_DRQ_3B_KLD), 6
        ),
    }

    s1_showdown_payload = {
        **meta_common,
        "stage": "S1_nrem_shy_showdown",
        "ts_utc": utc_now_iso(),
        "elapsed_secs": elapsed_secs(),
        "s1c_pcwsc_drq_showdown": s1c_arms,
        "s1_gates": s1_gates,
        "nvml_telemetry": nvml_mon.snapshot(),
    }
    sha_s1c = write_sealed_json(out_dir / "stage_s1_nrem_shy_showdown.json", s1_showdown_payload)
    log(f"FLUSHED stage_s1_nrem_shy_showdown.json (sha={sha_s1c[:12]}) | S1 gates={json.dumps(s1_gates, sort_keys=True)}")

    # =========================================================================
    # STAGE S2: REM Anti-Hebbian Spurious-Loop Unlearning (Beneficial + Overdose)
    # =========================================================================
    log("=== STAGE S2: REM Anti-Hebbian Spurious-Loop-Attractor Unlearning & Matched Nulls ===")
    s2_rtn_3b: dict[str, Any] = {}
    s2_q4_postquant_diag: dict[str, Any] = {}

    # 2A. Strict 3.125-bpw sweep: W -> REM(k, eps) -> RTN_3b + matched S2_null_rand
    rem_eps_grid = (0.05, 0.15, 0.35, 0.70, 1.00)
    null_eps_grid = (0.15, 0.35, 1.00)

    for k_val in (16, 64):
        for eps_val in rem_eps_grid:
            arm_name = f"rem_k{k_val}_e{eps_val:.2f}_rtn_3b"
            t_tr = transform_model_rem(model, orig_snap, v_rem_map, device, eps=eps_val, k=k_val)
            t_q = apply_rtn_inplace(model, bits=3, group_size=args.group_size)
            wt2_m, _, d3_m = eval_wt2_with_exact_kld(
                model=model,
                eval_chunks=eval_chunks,
                nvml_mon=nvml_mon,
                device=device,
                ref_h_loop2=ref_h_loop2,
                capture_d3_count=args.d3_chunks,
                ref_d3_states=ref_d3_states,
            )
            dream_m = eval_dream_and_adv_sensitivity(model, dream_bundle, nvml_mon, device)
            run_pr = bool(k_val == 64 and eps_val in (0.35, 1.00))
            pr_m = (
                eval_exact_check_prompts(model, tokenizer, nvml_mon, device, use_cache=use_cache_gen)
                if run_pr
                else None
            )
            s2_rtn_3b[arm_name] = {
                "strict_3bit_bpw": True,
                "effective_bpw": bpw_3b,
                "basis": "v_rem",
                "k": k_val,
                "eps": eps_val,
                "regime": "beneficial_candidate" if eps_val <= 0.35 else "overdose_candidate",
                "transform_secs": t_tr,
                "quant_secs": t_q,
                "wt2_val": wt2_m,
                "prompts_16": pr_m,
                "d3": d3_m,
                "dream_and_adv": dream_m,
            }
            log(
                f"S2 RTN3 {arm_name:24s}: PPL={wt2_m['wt2_ppl']:8.3f} | KLD={wt2_m['wt2_kld_vs_bf16']:.5f} | "
                f"D3Amp={d3_m['mean_amplification_l2_over_l1']:.4f}x | Dream={dream_m['dream_amplification_norm']:.4f} "
                f"Adv={dream_m['adv_pert_l2_over_l1_prenorm']:.4f}"
            )

        for eps_val in null_eps_grid:
            arm_name = f"null_rand_k{k_val}_e{eps_val:.2f}_rtn_3b"
            t_tr = transform_model_rem(model, orig_snap, v_rand_map, device, eps=eps_val, k=k_val)
            t_q = apply_rtn_inplace(model, bits=3, group_size=args.group_size)
            wt2_m, _, d3_m = eval_wt2_with_exact_kld(
                model=model,
                eval_chunks=eval_chunks,
                nvml_mon=nvml_mon,
                device=device,
                ref_h_loop2=ref_h_loop2,
                capture_d3_count=args.d3_chunks,
                ref_d3_states=ref_d3_states,
            )
            dream_m = eval_dream_and_adv_sensitivity(model, dream_bundle, nvml_mon, device)
            s2_rtn_3b[arm_name] = {
                "strict_3bit_bpw": True,
                "effective_bpw": bpw_3b,
                "basis": "v_rand_null",
                "k": k_val,
                "eps": eps_val,
                "transform_secs": t_tr,
                "quant_secs": t_q,
                "wt2_val": wt2_m,
                "prompts_16": None,
                "d3": d3_m,
                "dream_and_adv": dream_m,
            }
            log(
                f"S2 NULL {arm_name:24s}: PPL={wt2_m['wt2_ppl']:8.3f} | KLD={wt2_m['wt2_kld_vs_bf16']:.5f} | "
                f"D3Amp={d3_m['mean_amplification_l2_over_l1']:.4f}x | Dream={dream_m['dream_amplification_norm']:.4f}"
            )

    # 2B. Post-quant Q4_pcwsc_drq_3b -> REM dose-response diagnostic (explicitly marked non-3bit-grid)
    require(q4_base_3b_state is not None, "Missing Q4 baseline 3-bit state for S2 diagnostic")
    q4_snap = DecoderWeightsSnapshot(None, work_dir / "q4_unused", precomputed_state=q4_base_3b_state)
    del q4_base_3b_state

    if elapsed_secs() / 60.0 < (args.max_wall_mins - 7.5):
        for k_val in (64, 16):
            eps_seq = rem_eps_grid if k_val == 64 else (0.35, 1.00)
            for eps_val in eps_seq:
                arm_name = f"q4_postquant_rem_k{k_val}_e{eps_val:.2f}"
                t_tr = transform_model_rem(model, q4_snap, v_rem_map, device, eps=eps_val, k=k_val)
                wt2_m, _, d3_m = eval_wt2_with_exact_kld(
                    model=model,
                    eval_chunks=eval_chunks,
                    nvml_mon=nvml_mon,
                    device=device,
                    ref_h_loop2=ref_h_loop2,
                    capture_d3_count=args.d3_chunks,
                    ref_d3_states=ref_d3_states,
                )
                dream_m = eval_dream_and_adv_sensitivity(model, dream_bundle, nvml_mon, device)
                s2_q4_postquant_diag[arm_name] = {
                    "strict_3bit_bpw": False,
                    "arm_type": "post_quant_continuous_diagnostic_on_q4_3b",
                    "basis": "v_rem",
                    "k": k_val,
                    "eps": eps_val,
                    "transform_secs": t_tr,
                    "wt2_val": wt2_m,
                    "d3": d3_m,
                    "dream_and_adv": dream_m,
                }
                log(
                    f"S2 Q4PQ {arm_name:28s}: PPL={wt2_m['wt2_ppl']:7.4f} | KLD={wt2_m['wt2_kld_vs_bf16']:.5f} | "
                    f"D3Amp={d3_m['mean_amplification_l2_over_l1']:.4f}x | Dream={dream_m['dream_amplification_norm']:.4f}"
                )
            if k_val == 64:
                for eps_val in null_eps_grid:
                    arm_name = f"q4_postquant_null_rand_k64_e{eps_val:.2f}"
                    t_tr = transform_model_rem(model, q4_snap, v_rand_map, device, eps=eps_val, k=64)
                    wt2_m, _, d3_m = eval_wt2_with_exact_kld(
                        model=model,
                        eval_chunks=eval_chunks,
                        nvml_mon=nvml_mon,
                        device=device,
                        ref_h_loop2=ref_h_loop2,
                        capture_d3_count=args.d3_chunks,
                        ref_d3_states=ref_d3_states,
                    )
                    dream_m = eval_dream_and_adv_sensitivity(model, dream_bundle, nvml_mon, device)
                    s2_q4_postquant_diag[arm_name] = {
                        "strict_3bit_bpw": False,
                        "arm_type": "post_quant_continuous_diagnostic_on_q4_3b",
                        "basis": "v_rand_null",
                        "k": 64,
                        "eps": eps_val,
                        "transform_secs": t_tr,
                        "wt2_val": wt2_m,
                        "d3": d3_m,
                        "dream_and_adv": dream_m,
                    }
                    log(
                        f"S2 Q4NL {arm_name:28s}: PPL={wt2_m['wt2_ppl']:7.4f} | KLD={wt2_m['wt2_kld_vs_bf16']:.5f} | "
                        f"D3Amp={d3_m['mean_amplification_l2_over_l1']:.4f}x | Dream={dream_m['dream_amplification_norm']:.4f}"
                    )
    else:
        log("Skipping secondary Q4 post-quant diagnostic to protect primary S2c/S3 wall-time budget")
        s2_q4_postquant_diag["skipped_for_wall_budget"] = True

    q4_snap.cleanup()
    del q4_snap
    gc.collect()

    # 2C + 3C. Stacked strict 3.125-bpw PC-WSC + DRQ pair for [REM standalone, NREM-SHY x REM Braid]
    log("=== STAGE S2c + S3c: Stacked Strict 3-bit PC-WSC+DRQ for Standalone REM & NREM-SHY x REM Braid ===")
    pair_s23_specs = [
        {
            "name": "rem_primary",
            "pre_op": "rem",
            "k": args.primary_rem_k,
            "eps": args.primary_rem_eps,
        },
        {
            "name": "braid_nrem_rem_primary",
            "pre_op": "braid",
            "tau_key": args.primary_tau_key,
            "gamma": args.primary_gamma,
            "k": args.primary_rem_k,
            "eps": args.primary_rem_eps,
        },
    ]
    pc_s23_dirs, drq_s23, s23_pair_stats = run_stacked_pcwsc_and_drq_pair(
        model=model,
        arm_specs=pair_s23_specs,
        orig_snap=orig_snap,
        hessian_dir=hessian_dir,
        eigh_dir=eigh_dir,
        v_rem_map=v_rem_map,
        device=device,
        bits=3,
        pcwsc_spill_dir=pcwsc_spill_dir / "s23_3b",
        group_size=args.group_size,
        a_rel=args.a_rel,
        drq_alpha=args.drq_alpha,
        drq_beta=args.drq_beta,
        drq_rounds=args.drq_rounds,
        drq_max_cal_inc=args.drq_max_cal_inc,
    )
    log(
        f"S2/S3 3-bit stacked quant finished in {s23_pair_stats['total_pair_secs']}s "
        f"(PC-WSC={s23_pair_stats['pcwsc_stacked_secs']}s, DRQ={s23_pair_stats['drq_total_secs']}s) | "
        f"HostMemAvail={get_host_mem_available_gib():.2f} GiB"
    )

    # Evaluate Stage S2 standalone REM on strict 3-bit PC-WSC+DRQ
    load_weights_dict_to_model(model, pc_s23_dirs["rem_primary"])
    shutil.rmtree(pc_s23_dirs["rem_primary"], ignore_errors=True)
    wt2_rem_pc, _, _ = eval_wt2_with_exact_kld(
        model=model, eval_chunks=eval_chunks, nvml_mon=nvml_mon, device=device, ref_h_loop2=ref_h_loop2
    )
    load_weights_dict_to_model(model, drq_s23["rem_primary"])
    wt2_rem_drq, _, d3_rem_drq = eval_wt2_with_exact_kld(
        model=model,
        eval_chunks=eval_chunks,
        nvml_mon=nvml_mon,
        device=device,
        ref_h_loop2=ref_h_loop2,
        capture_d3_count=args.d3_chunks,
        ref_d3_states=ref_d3_states,
    )
    dream_rem_drq = eval_dream_and_adv_sensitivity(model, dream_bundle, nvml_mon, device)
    pr_rem_drq = eval_exact_check_prompts(model, tokenizer, nvml_mon, device, use_cache=use_cache_gen)

    s2_rem_pcwsc_drq_3b = {
        "strict_3bit_bpw": True,
        "effective_bpw": bpw_3b,
        "k": args.primary_rem_k,
        "eps": args.primary_rem_eps,
        "pre_drq_pcwsc_wt2": wt2_rem_pc,
        "drq_stats": s23_pair_stats["per_arm_drq_stats"]["rem_primary"],
        "wt2_val": wt2_rem_drq,
        "prompts_16": pr_rem_drq,
        "d3": d3_rem_drq,
        "dream_and_adv": dream_rem_drq,
    }
    log(
        f"S2 rem_primary_pcwsc_drq_3b: PPL={wt2_rem_drq['wt2_ppl']:.4f} | KLD={wt2_rem_drq['wt2_kld_vs_bf16']:.5f} | "
        f"Prompts={pr_rem_drq['n_correct']}/16 | D3Amp={d3_rem_drq['mean_amplification_l2_over_l1']:.4f}x | "
        f"Dream={dream_rem_drq['dream_amplification_norm']:.4f}"
    )

    # Evaluate Stage S2 honest gates
    base_rtn3_kld = s1b_rtn_3b["rtn_baseline_3b"]["wt2_val"]["wt2_kld_vs_bf16"]
    base_rtn3_d3 = s1b_rtn_3b["rtn_baseline_3b"]["d3"]["mean_amplification_l2_over_l1"]
    base_rtn3_dream = s1b_rtn_3b["rtn_baseline_3b"]["dream_and_adv"]["dream_amplification_norm"]
    rem_p_rtn3 = s2_rtn_3b[f"rem_k{args.primary_rem_k}_e{args.primary_rem_eps:.2f}_rtn_3b"]
    null_p_rtn3 = s2_rtn_3b[f"null_rand_k{args.primary_rem_k}_e{args.primary_rem_eps:.2f}_rtn_3b"]
    rem_ov_rtn3 = s2_rtn_3b[f"rem_k{args.primary_rem_k}_e1.00_rtn_3b"]

    base_drq3_kld = s1c_arms["baseline_pcwsc_drq_3b"]["wt2_val"]["wt2_kld_vs_bf16"]
    base_drq3_d3 = s1c_arms["baseline_pcwsc_drq_3b"]["d3"]["mean_amplification_l2_over_l1"]
    base_drq3_dream = s1c_arms["baseline_pcwsc_drq_3b"]["dream_and_adv"]["dream_amplification_norm"]

    s2_gates = {
        "gate_S2a_orthogonality_verified": rem_extract_stats["orthogonality_verified"],
        "gate_S2b_rem_rtn3_reduces_dream_vs_null": bool(
            rem_p_rtn3["dream_and_adv"]["dream_amplification_norm"]
            < null_p_rtn3["dream_and_adv"]["dream_amplification_norm"]
            and rem_p_rtn3["dream_and_adv"]["dream_amplification_norm"] < base_rtn3_dream
        ),
        "gate_S2b_rem_rtn3_reduces_d3_amp_vs_null": bool(
            rem_p_rtn3["d3"]["mean_amplification_l2_over_l1"]
            < null_p_rtn3["d3"]["mean_amplification_l2_over_l1"]
            and rem_p_rtn3["d3"]["mean_amplification_l2_over_l1"] < base_rtn3_d3
        ),
        "gate_S2b_rem_rtn3_reduces_kld_vs_baseline": bool(
            rem_p_rtn3["wt2_val"]["wt2_kld_vs_bf16"] < base_rtn3_kld
        ),
        "gate_S2c_rem_pcwsc_drq_3b_reduces_kld": bool(wt2_rem_drq["wt2_kld_vs_bf16"] < base_drq3_kld),
        "gate_S2c_rem_pcwsc_drq_3b_reduces_d3_amp": bool(
            d3_rem_drq["mean_amplification_l2_over_l1"] < base_drq3_d3
        ),
        "gate_S2c_rem_pcwsc_drq_3b_reduces_dream_amp": bool(
            dream_rem_drq["dream_amplification_norm"] < base_drq3_dream
        ),
        "gate_S2d_overdose_kld_shift_observable": bool(
            abs(
                rem_ov_rtn3["wt2_val"]["wt2_kld_vs_bf16"]
                - s2_rtn_3b[f"rem_k{args.primary_rem_k}_e0.05_rtn_3b"]["wt2_val"]["wt2_kld_vs_bf16"]
            )
            > 0.005
        ),
    }

    s2_payload = {
        **meta_common,
        "stage": "S2_rem_unlearning",
        "ts_utc": utc_now_iso(),
        "elapsed_secs": elapsed_secs(),
        "rem_subspace_extraction": rem_extract_stats,
        "s2_rtn_3b_sweep": s2_rtn_3b,
        "s2_q4_postquant_diagnostic": s2_q4_postquant_diag,
        "s2_rem_pcwsc_drq_3b": s2_rem_pcwsc_drq_3b,
        "s2_gates": s2_gates,
        "nvml_telemetry": nvml_mon.snapshot(),
    }
    sha_s2 = write_sealed_json(out_dir / "stage_s2_rem_unlearning.json", s2_payload)
    log(f"FLUSHED stage_s2_rem_unlearning.json (sha={sha_s2[:12]}) | S2 gates={json.dumps(s2_gates, sort_keys=True)}")

    # =========================================================================
    # STAGE S3: Full Sleep Cycle Braid (NREM-SHY x REM) + Zero Weight Drift
    # =========================================================================
    log("=== STAGE S3: Full Sleep Cycle Braid (NREM-SHY x REM) & Constructive/Destructive Check ===")
    s3_arms: dict[str, Any] = {}

    # 3A. Braid on strict 3-bit PC-WSC+DRQ (already computed in stacked pass)
    load_weights_dict_to_model(model, pc_s23_dirs["braid_nrem_rem_primary"])
    shutil.rmtree(pcwsc_spill_dir, ignore_errors=True)
    wt2_braid_pc, _, _ = eval_wt2_with_exact_kld(
        model=model, eval_chunks=eval_chunks, nvml_mon=nvml_mon, device=device, ref_h_loop2=ref_h_loop2
    )
    load_weights_dict_to_model(model, drq_s23["braid_nrem_rem_primary"])
    wt2_braid_drq, _, d3_braid_drq = eval_wt2_with_exact_kld(
        model=model,
        eval_chunks=eval_chunks,
        nvml_mon=nvml_mon,
        device=device,
        ref_h_loop2=ref_h_loop2,
        capture_d3_count=args.d3_chunks,
        ref_d3_states=ref_d3_states,
    )
    dream_braid_drq = eval_dream_and_adv_sensitivity(model, dream_bundle, nvml_mon, device)
    pr_braid_drq = eval_exact_check_prompts(model, tokenizer, nvml_mon, device, use_cache=use_cache_gen)
    s3_arms["braid_nrem_rem_pcwsc_drq_3b"] = {
        "strict_3bit_bpw": True,
        "effective_bpw": bpw_3b,
        "tau_key": args.primary_tau_key,
        "gamma": args.primary_gamma,
        "k": args.primary_rem_k,
        "eps": args.primary_rem_eps,
        "pre_drq_pcwsc_wt2": wt2_braid_pc,
        "drq_stats": s23_pair_stats["per_arm_drq_stats"]["braid_nrem_rem_primary"],
        "wt2_val": wt2_braid_drq,
        "prompts_16": pr_braid_drq,
        "d3": d3_braid_drq,
        "dream_and_adv": dream_braid_drq,
    }
    del pc_s23_dirs, drq_s23
    gc.collect()
    log(
        f"S3 braid_pcwsc_drq_3b      : PPL={wt2_braid_drq['wt2_ppl']:.4f} | KLD={wt2_braid_drq['wt2_kld_vs_bf16']:.5f} | "
        f"Prompts={pr_braid_drq['n_correct']}/16 | D3Amp={d3_braid_drq['mean_amplification_l2_over_l1']:.4f}x | "
        f"Dream={dream_braid_drq['dream_amplification_norm']:.4f}"
    )

    # 3B. Braid on BF16 + exact commutativity check
    t_b_bf16, braid_comm_err = transform_model_braid(
        model,
        orig_snap,
        eigh_dir,
        v_rem_map,
        device,
        tau_key=args.primary_tau_key,
        gamma=args.primary_gamma,
        eps=args.primary_rem_eps,
        k=args.primary_rem_k,
    )
    wt2_b_bf16, _, d3_b_bf16 = eval_wt2_with_exact_kld(
        model=model,
        eval_chunks=eval_chunks,
        nvml_mon=nvml_mon,
        device=device,
        ref_h_loop2=ref_h_loop2,
        capture_d3_count=args.d3_chunks,
        ref_d3_states=ref_d3_states,
    )
    dream_b_bf16 = eval_dream_and_adv_sensitivity(model, dream_bundle, nvml_mon, device)
    pr_b_bf16 = eval_exact_check_prompts(model, tokenizer, nvml_mon, device, use_cache=use_cache_gen)
    s3_arms["braid_nrem_rem_bf16"] = {
        "strict_3bit_bpw": False,
        "effective_bpw": bpw_bf16,
        "transform_secs": t_b_bf16,
        "commutator_max_abs_err": braid_comm_err,
        "wt2_val": wt2_b_bf16,
        "prompts_16": pr_b_bf16,
        "d3": d3_b_bf16,
        "dream_and_adv": dream_b_bf16,
    }
    log(
        f"S3 braid_bf16              : PPL={wt2_b_bf16['wt2_ppl']:.4f} | KLD={wt2_b_bf16['wt2_kld_vs_bf16']:.5f} | "
        f"Prompts={pr_b_bf16['n_correct']}/16 | comm_err={braid_comm_err:.2e}"
    )

    # 3C. Braid on strict 3-bit RTN + matched null braid (NREM-SHY x V_rand -> RTN_3b)
    for b_name, v_src in (("braid_nrem_rem_rtn_3b", v_rem_map), ("braid_nrem_nullrand_rtn_3b", v_rand_map)):
        t_tr, _ = transform_model_braid(
            model,
            orig_snap,
            eigh_dir,
            v_src,
            device,
            tau_key=args.primary_tau_key,
            gamma=args.primary_gamma,
            eps=args.primary_rem_eps,
            k=args.primary_rem_k,
        )
        t_q = apply_rtn_inplace(model, bits=3, group_size=args.group_size)
        wt2_m, _, d3_m = eval_wt2_with_exact_kld(
            model=model,
            eval_chunks=eval_chunks,
            nvml_mon=nvml_mon,
            device=device,
            ref_h_loop2=ref_h_loop2,
            capture_d3_count=args.d3_chunks,
            ref_d3_states=ref_d3_states,
        )
        dream_m = eval_dream_and_adv_sensitivity(model, dream_bundle, nvml_mon, device)
        pr_m = eval_exact_check_prompts(model, tokenizer, nvml_mon, device, use_cache=use_cache_gen)
        s3_arms[b_name] = {
            "strict_3bit_bpw": True,
            "effective_bpw": bpw_3b,
            "transform_secs": t_tr,
            "quant_secs": t_q,
            "wt2_val": wt2_m,
            "prompts_16": pr_m,
            "d3": d3_m,
            "dream_and_adv": dream_m,
        }
        log(
            f"S3 {b_name:24s}: PPL={wt2_m['wt2_ppl']:8.3f} | KLD={wt2_m['wt2_kld_vs_bf16']:.5f} | "
            f"Prompts={pr_m['n_correct']}/16 | D3Amp={d3_m['mean_amplification_l2_over_l1']:.4f}x | "
            f"Dream={dream_m['dream_amplification_norm']:.4f}"
        )

    # Restore exact BF16 weights & verify zero weight drift
    log("=== STAGE S3 Final: Restoring Original BF16 Weights & Verifying Zero Weight Drift ===")
    weights_sha256_after = orig_snap.restore_all(model, verify_sha=True)
    zero_weight_drift = bool(weights_sha256_after == weights_sha256_before)
    require(zero_weight_drift, f"Final weight drift detected: {weights_sha256_after} != {weights_sha256_before}")
    log(f"ZERO_WEIGHT_DRIFT VERIFIED: weights_sha256_after == weights_sha256_before == {weights_sha256_after[:16]}")

    nvml_final = nvml_mon.stop()

    # Constructive vs Destructive Braid comparison tables
    nrem_drq3 = s1c_arms["nrem_shy_primary_pcwsc_drq_3b"]
    braid_drq3 = s3_arms["braid_nrem_rem_pcwsc_drq_3b"]
    nrem_rtn3 = s1b_rtn_3b["nrem_shy_t95_g0.50_rtn_3b"]
    braid_rtn3 = s3_arms["braid_nrem_rem_rtn_3b"]

    def _braid_verdict(k_b: float, k_a: float, k_r: float) -> str:
        if k_b < min(k_a, k_r):
            return "CONSTRUCTIVE_GAIN"
        if k_b > max(k_a, k_r):
            return "DESTRUCTIVE_INTERFERENCE"
        return "INTERMEDIATE_TRADEOFF"

    s3_gates = {
        "gate_S3_commutativity_verified": bool(braid_comm_err < 1e-3),
        "gate_S3_braid_pcwsc_drq_3b_kld_verdict": _braid_verdict(
            braid_drq3["wt2_val"]["wt2_kld_vs_bf16"],
            nrem_drq3["wt2_val"]["wt2_kld_vs_bf16"],
            s2_rem_pcwsc_drq_3b["wt2_val"]["wt2_kld_vs_bf16"],
        ),
        "gate_S3_braid_pcwsc_drq_3b_d3_amp_verdict": _braid_verdict(
            braid_drq3["d3"]["mean_amplification_l2_over_l1"],
            nrem_drq3["d3"]["mean_amplification_l2_over_l1"],
            s2_rem_pcwsc_drq_3b["d3"]["mean_amplification_l2_over_l1"],
        ),
        "gate_S3_braid_pcwsc_drq_3b_dream_verdict": _braid_verdict(
            braid_drq3["dream_and_adv"]["dream_amplification_norm"],
            nrem_drq3["dream_and_adv"]["dream_amplification_norm"],
            s2_rem_pcwsc_drq_3b["dream_and_adv"]["dream_amplification_norm"],
        ),
        "gate_S3_braid_rtn_3b_kld_verdict": _braid_verdict(
            braid_rtn3["wt2_val"]["wt2_kld_vs_bf16"],
            nrem_rtn3["wt2_val"]["wt2_kld_vs_bf16"],
            rem_p_rtn3["wt2_val"]["wt2_kld_vs_bf16"],
        ),
        "gate_S3_braid_rtn_3b_beats_null_braid_kld": bool(
            braid_rtn3["wt2_val"]["wt2_kld_vs_bf16"]
            < s3_arms["braid_nrem_nullrand_rtn_3b"]["wt2_val"]["wt2_kld_vs_bf16"]
        ),
        "gate_zero_weight_drift": zero_weight_drift,
    }

    s3_payload = {
        **meta_common,
        "stage": "S3_sleep_braid",
        "ts_utc": utc_now_iso(),
        "elapsed_secs": elapsed_secs(),
        "weights_sha256_before": weights_sha256_before,
        "weights_sha256_after": weights_sha256_after,
        "zero_weight_drift_verified": zero_weight_drift,
        "s3_arms": s3_arms,
        "s3_gates": s3_gates,
        "nvml_telemetry": nvml_final,
    }
    sha_s3 = write_sealed_json(out_dir / "stage_s3_sleep_braid.json", s3_payload)
    log(f"FLUSHED stage_s3_sleep_braid.json (sha={sha_s3[:12]})")

    # Compact executive summary receipt
    summary = {
        **meta_common,
        "stage": "sleep_pilot_summary",
        "ts_utc": utc_now_iso(),
        "total_wall_secs": elapsed_secs(),
        "load_secs": load_secs,
        "weights_sha256_before": weights_sha256_before,
        "weights_sha256_after": weights_sha256_after,
        "zero_weight_drift_verified": zero_weight_drift,
        "receipt_hashes": {
            "stage_s0_baseline_and_spectrum": sha_s0,
            "stage_s1_nrem_shy_sanity_and_rtn": sha_s1ab,
            "stage_s1_nrem_shy_showdown": sha_s1c,
            "stage_s2_rem_unlearning": sha_s2,
            "stage_s3_sleep_braid": sha_s3,
        },
        "s0_highlights": {
            "bf16_wt2_ppl": wt2_bf16["wt2_ppl"],
            "bf16_prompts_16": prompts_bf16["n_correct"],
            "bf16_holonomy": d3_ref_bundle["bf16_holonomy_loop_delta_ratio"],
            "bf16_dream_amp": dream_bf16["dream_amplification_norm"],
            "bf16_adv_amp": dream_bf16["adv_pert_l2_over_l1_prenorm"],
            "mean_r95_frac_all_sites": s0_hess_info["overall_mean_r95_frac"],
            "mean_rem_perp_trace_frac": rem_extract_stats["mean_rem_perp_trace_frac"],
        },
        "s1_comparison_table": {
            "bf16_baseline": {"ppl": wt2_bf16["wt2_ppl"], "kld": 0.0, "prompts": prompts_bf16["n_correct"]},
            "bf16_nrem_shy_t95_g0.50": {
                "ppl": s1a_arms["nrem_shy_t95_g0.50_bf16"]["wt2_val"]["wt2_ppl"],
                "kld": kld_s1a_prim,
                "prompts": s1a_arms["nrem_shy_t95_g0.50_bf16"]["prompts_16"]["n_correct"],
                "frob_ratio": w_s1a_prim["frob_ratio_vs_bf16"],
                "group128_max_ratio": w_s1a_prim["group128_max_ratio_vs_bf16"],
            },
            "bf16_null_uniform_g0.50": {
                "ppl": s1a_arms["null_uniform_g0.50_bf16"]["wt2_val"]["wt2_ppl"],
                "kld": kld_s1a_unif,
                "prompts": s1a_arms["null_uniform_g0.50_bf16"]["prompts_16"]["n_correct"],
            },
            "bf16_null_rand_t95_g0.50": {
                "ppl": s1a_arms["null_rand_t95_g0.50_bf16"]["wt2_val"]["wt2_ppl"],
                "kld": kld_s1a_rand,
                "prompts": s1a_arms["null_rand_t95_g0.50_bf16"]["prompts_16"]["n_correct"],
            },
            "rtn_4b": {
                "ppl": s1b_rtn_4b["rtn_baseline_4b"]["wt2_val"]["wt2_ppl"],
                "kld": s1b_rtn_4b["rtn_baseline_4b"]["wt2_val"]["wt2_kld_vs_bf16"],
                "prompts": s1b_rtn_4b["rtn_baseline_4b"]["prompts_16"]["n_correct"],
            },
            "nrem_shy_t95_g0.50_rtn_4b": {
                "ppl": s1b_rtn_4b["nrem_shy_t95_g0.50_rtn_4b"]["wt2_val"]["wt2_ppl"],
                "kld": s1b_rtn_4b["nrem_shy_t95_g0.50_rtn_4b"]["wt2_val"]["wt2_kld_vs_bf16"],
                "prompts": s1b_rtn_4b["nrem_shy_t95_g0.50_rtn_4b"]["prompts_16"]["n_correct"],
            },
            "pcwsc_drq_4b": {
                "ppl": s1c_arms["baseline_pcwsc_drq_4b"]["wt2_val"]["wt2_ppl"],
                "kld": s1c_arms["baseline_pcwsc_drq_4b"]["wt2_val"]["wt2_kld_vs_bf16"],
                "prompts": s1c_arms["baseline_pcwsc_drq_4b"]["prompts_16"]["n_correct"],
            },
            "nrem_shy_t95_g0.50_pcwsc_drq_4b": {
                "ppl": s1c_arms["nrem_shy_primary_pcwsc_drq_4b"]["wt2_val"]["wt2_ppl"],
                "kld": s1c_arms["nrem_shy_primary_pcwsc_drq_4b"]["wt2_val"]["wt2_kld_vs_bf16"],
                "prompts": s1c_arms["nrem_shy_primary_pcwsc_drq_4b"]["prompts_16"]["n_correct"],
            },
            "rtn_3b": {
                "ppl": s1b_rtn_3b["rtn_baseline_3b"]["wt2_val"]["wt2_ppl"],
                "kld": base_rtn3_kld,
                "prompts": s1b_rtn_3b["rtn_baseline_3b"]["prompts_16"]["n_correct"],
                "d3_amp": base_rtn3_d3,
                "dream_amp": base_rtn3_dream,
            },
            "nrem_shy_t95_g0.50_rtn_3b": {
                "ppl": nrem_rtn3["wt2_val"]["wt2_ppl"],
                "kld": nrem_rtn3["wt2_val"]["wt2_kld_vs_bf16"],
                "prompts": nrem_rtn3["prompts_16"]["n_correct"],
                "d3_amp": nrem_rtn3["d3"]["mean_amplification_l2_over_l1"],
                "dream_amp": nrem_rtn3["dream_and_adv"]["dream_amplification_norm"],
            },
            "pcwsc_drq_3b": {
                "ppl": s1c_arms["baseline_pcwsc_drq_3b"]["wt2_val"]["wt2_ppl"],
                "kld": base_drq3_kld,
                "prompts": s1c_arms["baseline_pcwsc_drq_3b"]["prompts_16"]["n_correct"],
                "d3_amp": base_drq3_d3,
                "dream_amp": base_drq3_dream,
            },
            "nrem_shy_t95_g0.50_pcwsc_drq_3b": {
                "ppl": nrem_drq3["wt2_val"]["wt2_ppl"],
                "kld": nrem_drq3["wt2_val"]["wt2_kld_vs_bf16"],
                "prompts": nrem_drq3["prompts_16"]["n_correct"],
                "d3_amp": nrem_drq3["d3"]["mean_amplification_l2_over_l1"],
                "dream_amp": nrem_drq3["dream_and_adv"]["dream_amplification_norm"],
            },
        },
        "s2_s3_3b_showdown": {
            "rem_primary_rtn_3b": {
                "ppl": rem_p_rtn3["wt2_val"]["wt2_ppl"],
                "kld": rem_p_rtn3["wt2_val"]["wt2_kld_vs_bf16"],
                "prompts": rem_p_rtn3["prompts_16"]["n_correct"] if rem_p_rtn3["prompts_16"] else None,
                "d3_amp": rem_p_rtn3["d3"]["mean_amplification_l2_over_l1"],
                "dream_amp": rem_p_rtn3["dream_and_adv"]["dream_amplification_norm"],
            },
            "braid_nrem_rem_rtn_3b": {
                "ppl": braid_rtn3["wt2_val"]["wt2_ppl"],
                "kld": braid_rtn3["wt2_val"]["wt2_kld_vs_bf16"],
                "prompts": braid_rtn3["prompts_16"]["n_correct"],
                "d3_amp": braid_rtn3["d3"]["mean_amplification_l2_over_l1"],
                "dream_amp": braid_rtn3["dream_and_adv"]["dream_amplification_norm"],
            },
            "rem_primary_pcwsc_drq_3b": {
                "ppl": wt2_rem_drq["wt2_ppl"],
                "kld": wt2_rem_drq["wt2_kld_vs_bf16"],
                "prompts": pr_rem_drq["n_correct"],
                "d3_amp": d3_rem_drq["mean_amplification_l2_over_l1"],
                "dream_amp": dream_rem_drq["dream_amplification_norm"],
            },
            "braid_nrem_rem_pcwsc_drq_3b": {
                "ppl": wt2_braid_drq["wt2_ppl"],
                "kld": wt2_braid_drq["wt2_kld_vs_bf16"],
                "prompts": pr_braid_drq["n_correct"],
                "d3_amp": d3_braid_drq["mean_amplification_l2_over_l1"],
                "dream_amp": dream_braid_drq["dream_amplification_norm"],
            },
        },
        "all_gates": {
            "S0_bf16_parity_pass": bf16_parity_ok,
            "S1": s1_gates,
            "S2": s2_gates,
            "S3": s3_gates,
        },
        "nvml_telemetry": nvml_final,
    }
    sha_sum = write_sealed_json(out_dir / "sleep_pilot_summary.json", summary)

    orig_snap.cleanup()
    shutil.rmtree(hessian_dir, ignore_errors=True)
    shutil.rmtree(eigh_dir, ignore_errors=True)

    log(f"=== SLEEP PILOT BENCHMARK COMPLETE (summary sha={sha_sum[:12]}) in {elapsed_secs():.1f}s ===")
    log(f"Summary Gates: {json.dumps(summary['all_gates'], sort_keys=True)}")


if __name__ == "__main__":
    main()
