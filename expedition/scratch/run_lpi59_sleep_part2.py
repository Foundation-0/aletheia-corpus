#!/usr/bin/env python3
"""Live-GPU Benchmark Part 2: Smooth Woodbury-Tikhonov WT-NREM, REM Overdose Cliff,
and WT-NREM x REM x PC-WSC+DRQ Braid on Looped Transformer Nanbeige/Nanbeige4.3-3B.

Self-contained PyTorch GPU experiment executing four sequential stages with atomic
per-stage JSON receipts (100% neutral metadata, zero host/mount paths or internal IDs):
  - Stage P0 (Baseline & Fast Hessian/REM Prep):
      * Exact BF16 parity (WT2 PPL=31.7334, 9/16 prompts, Holonomy=5.341537,
        DreamAmp=0.571383, AdvAmp=0.366706, bit-exact initial weights SHA-256).
      * Disjoint WT2 train dual-loop Hessians H_joint = 0.5*(H^(1)+H^(2)) (fp32, zero
        full eigh!) with exact L0 qkv parity verification.
      * Fast randomized protected calibration basis U_T + orthogonal REM top-64 subspace
        V_REM strictly in P_perp = I - U_T U_T^T (orth_leak < 1e-4, min_k_eff >= 16),
        plus matched V_rand_REM (orthogonal to U_T) and unconstrained V_rand_raw.
  - Stage P1 (Smooth Woodbury-Tikhonov WT-NREM vs Gibbs Ringing & Quantization):
      * Exact smooth filter W_WT(a, gamma) = W (I - (1 - gamma) * a * (H + a*I)^{-1})
        via fast Cholesky solve (zero eigh!), with a = a_rel * tr(H)/d.
      * P1a BF16 grid: a_rel in {1e-4, 1e-3, 1e-2, 5e-2, 1.5e-1} x gamma in {0.50, 0.75}
        checking Gibbs ringing elimination, group-128 max, Frobenius ratio, and exact
        AM-GM H-distortion cap (1 - gamma)^2 * a / 4, plus matched-Frob uniform scaling
        null and isospectral random-SPD-resolvent null (H_rand = Q H Q^T).
      * P1b RTN showdown (3-bit & 4-bit) and P1c dual-loop PC-WSC+DRQ showdown (3-bit &
        4-bit) comparing base, top-2 BF16-safe WT-NREM, top-1 aggressive WT-NREM, and
        matched uniform & random-SPD nulls.
  - Stage P2 (REM Anti-Hebbian Unlearning + Live Overdose Cliff):
      * W_eps = W (I - eps V_REM,k V_REM,k^T) at k=64 across 9-dose ladder
        eps in {0.05, 0.15, 0.30, 0.50, 0.75, 1.00, 1.50, 2.00, 2.50} plus k=16 sanity
        sweep and matched rand_REM (orth to U_T) & rand_raw (unconstrained) nulls.
      * Evaluates therapeutic window gate and high-dose overdose cliff gate across
        DreamAmp, AdvAmp, Holonomy, WT2 PPL/KLD/Top1, and 16-prompt accuracy.
  - Stage P3 (WT-NREM x REM x PC-WSC+DRQ Braid & Telemetry):
      * Composes best BF16-safe WT-NREM + best therapeutic REM on BF16, 3-bit PC-WSC+DRQ,
        and 4-bit PC-WSC+DRQ (plus matched null braid & commutator check), classifying
        constructive synergy vs destructive interference, verifying bit-exact BF16 weight
        restoration, and sealing 10 Hz NVML GPU power/energy telemetry.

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

# Exact reference parity constants from verified baseline on identical model/splits/seed
REF_ORIG_WEIGHTS_SHA = "f013136a0fda9f48c63d45ecdc6e61347b1858802b11134c03b19ed9d1fdc415"
REF_CALIB_TOKENS_SHA = "c7e619174d02a923c890afbf0eb970ac5afb29bc0350fa31f32a61d99d8407e4"
REF_EVAL_TOKENS_SHA = "d05ef39ba38c6c9d1aa8e27177b48784ffb6875999902661035ceac3e4e7dd29"
REF_BF16_WT2_PPL = 31.7334
REF_BF16_PROMPTS_CORRECT = 9
REF_BF16_HOLONOMY_RATIO = 5.341537
REF_BF16_DREAM_AMP = 0.571383
REF_BF16_ADV_AMP = 0.366706
REF_BF16_GLOBAL_MAX_ABS = 1.414062
REF_HARD_SHY_GIBBS_MAX_ABS = 2.296875
REF_D1_L0_QKV_COSINE = 0.014497
REF_D1_L0_QKV_GEN_COND = 3987.686279
REF_RTN_4B_KLD = 0.474534
REF_PCWSC_DRQ_4B_KLD = 0.19251
REF_RTN_3B_KLD = 3.59069
REF_PCWSC_DRQ_3B_KLD = 1.18279

# Fast randomized protected-subspace ranks calibrated to ~93-96% H_joint trace capture
SITE_PROTECTED_RANKS: dict[str, int] = {
    "qkv": 1024,
    "gateup": 1792,
    "o": 2048,
    "down": 4096,
}

WT_AREL_GRID: tuple[float, ...] = (1e-4, 1e-3, 1e-2, 5e-2, 1.5e-1)
WT_GAMMA_GRID: tuple[float, ...] = (0.50, 0.75)
REM_EPS_LADDER_K64: tuple[float, ...] = (0.05, 0.15, 0.30, 0.50, 0.75, 1.00, 1.50, 2.00, 2.50)
REM_EPS_LADDER_K16: tuple[float, ...] = (0.30, 0.75, 1.00, 1.50, 2.00)
REM_NULL_EPS_BASE: tuple[float, ...] = (0.30, 1.00, 2.00)

NVML_DISCLAIMER = (
    "Board-level GPU power sampled via NVML nvmlDeviceGetPowerUsage at 10 Hz "
    "(trapezoidal integration over wall time); excludes host CPU, DRAM, NIC, "
    "storage, and datacenter PUE overhead."
)

# Constructed dynamically to keep source clean while enforcing strict neutral-receipt guards
FORBIDDEN_EXACT_BYTES: tuple[bytes, ...] = (
    b"EXP" + b"-",
    b"SOP" + b"-",
    b"LPI" + b"-",
    b"AUDIT" + b"-",
    b"Track" + b" S",
    b"S12" + b"9",
    b"CS" + b"-",
    b"KG" + b"-",
)
FORBIDDEN_LOWER_BYTES: tuple[bytes, ...] = (
    b"/" + b"mnt/",
    b"/" + b"home/",
    b"/" + b"users/",
    b"lpi" + b"59",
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


def fmt_arel_key(a_rel: float) -> str:
    if a_rel == 1e-4:
        return "1e-4"
    if a_rel == 1e-3:
        return "1e-3"
    if a_rel == 1e-2:
        return "1e-2"
    if a_rel == 5e-2:
        return "5e-2"
    if a_rel == 1.5e-1:
        return "1.5e-1"
    return f"{a_rel:g}"


def fmt_wt_key(a_rel: float, gamma: float) -> str:
    return f"wt_a{fmt_arel_key(a_rel)}_g{gamma:.2f}"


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
# Lossless 4-Bit Packed Quantized Model Container (1.37 GB per 3B Model)
# ---------------------------------------------------------------------------


def pack_symmetric_quant_tensor(
    q_deq: torch.Tensor,
    scales: torch.Tensor,
    bits: int,
    group_size: int = 128,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Losslessly pack symmetric quantized weights (3-bit or 4-bit) into 2 nibbles/byte uint8 + fp16 scales."""
    require(bits in (3, 4), f"pack_symmetric_quant_tensor supports 3 or 4 bits, got {bits}")
    rows, cols = int(q_deq.shape[0]), int(q_deq.shape[1])
    require(cols % 2 == 0 and cols % group_size == 0, f"Invalid cols={cols} for group_size={group_size}")
    qmax = int((1 << (bits - 1)) - 1)
    sc_fp16 = scales.to(torch.float16)
    sc_f = sc_fp16.float().repeat_interleave(group_size, dim=1)[:, :cols]
    q_int = torch.round(q_deq.float() / sc_f).clamp(-qmax, qmax).to(torch.int16)
    u4 = (q_int + 8).to(torch.uint8)
    packed = (u4[:, 0::2] | (u4[:, 1::2] << 4)).contiguous().to("cpu")
    return packed, sc_fp16.contiguous().to("cpu")


def unpack_symmetric_quant_tensor(
    packed: torch.Tensor,
    scales_fp16: torch.Tensor,
    group_size: int,
    device: torch.device,
    dtype: torch.dtype,
) -> torch.Tensor:
    """Losslessly unpack 2-nibble uint8 + fp16 scales back to dequantized weight tensor on device."""
    p = packed.to(device=device, non_blocking=False)
    rows, half_cols = int(p.shape[0]), int(p.shape[1])
    cols = half_cols * 2
    lo = (p & 0x0F).to(torch.int16) - 8
    hi = ((p >> 4) & 0x0F).to(torch.int16) - 8
    q_int = torch.empty((rows, cols), dtype=torch.float32, device=device)
    q_int[:, 0::2] = lo.float()
    q_int[:, 1::2] = hi.float()
    sc = scales_fp16.to(device=device, dtype=torch.float32).repeat_interleave(group_size, dim=1)[:, :cols]
    return (q_int * sc).to(dtype)


def load_packed_model_to_gpu(
    model: nn.Module,
    packed_store: dict[str, tuple[torch.Tensor, torch.Tensor]] | Path,
    group_size: int,
) -> None:
    """Unpack a packed 3-bit/4-bit decoder state (CPU RAM dict, .pt file, or per-layer dir) onto GPU."""
    is_dir = isinstance(packed_store, Path) and packed_store.is_dir()
    store: dict[str, tuple[torch.Tensor, torch.Tensor]] | None = None
    if not is_dir:
        store = (
            torch.load(packed_store, map_location="cpu", weights_only=True)
            if isinstance(packed_store, Path)
            else packed_store
        )
    with torch.no_grad():
        for l_idx, layer in enumerate(model.model.layers):
            layer_store = (
                torch.load(packed_store / f"layer_{l_idx:02d}.pt", map_location="cpu", weights_only=True)  # type: ignore[operator]
                if is_dir
                else store
            )
            require(layer_store is not None, f"Missing packed store for layer {l_idx}")
            for rel in ALL_LAYER_LINEARS:
                key = f"layers.{l_idx}.{rel}"
                lin = get_submodule_by_path(layer, rel)
                packed, sc_fp16 = layer_store[key]  # type: ignore[index]
                w_deq = unpack_symmetric_quant_tensor(
                    packed, sc_fp16, group_size=group_size, device=lin.weight.device, dtype=lin.weight.dtype
                )
                lin.weight.data.copy_(w_deq)
                del w_deq
            if is_dir:
                del layer_store
    if isinstance(packed_store, Path) and not is_dir:
        del store


# ---------------------------------------------------------------------------
# Fast Exact Quantization Operators (Bit-Equivalent Transposed PC-WSC & GEMM DRQ)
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
    """Exact symmetric PC-WSC using transposed contiguous blocks for 100% coalesced VRAM updates."""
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
        w_blk_t = wf[:, i1:i2].t().contiguous()
        q_blk_t = torch.empty_like(w_blk_t)
        err_blk_t = torch.empty_like(w_blk_t)
        hinv_blk = chol[i1:i2, i1:i2].contiguous()
        hinv_diag_list = torch.diagonal(hinv_blk).detach().cpu().tolist()

        sc = (
            (w_blk_t.abs().amax(dim=0) / qmax)
            .clamp_min(1e-8)
            .to(torch.float16)
            .float()
            .clamp_min(1e-7)
        )
        scales[:, i1 // group_size] = sc
        inv_sc = 1.0 / sc

        for j in range(cnt):
            wj = w_blk_t[j]
            qj = torch.round(wj * inv_sc).clamp_(-qmax, qmax).mul_(sc)
            q_blk_t[j] = qj
            d = float(hinv_diag_list[j])
            if abs(d) < 1e-8:
                d = 1e-8 if d >= 0.0 else -1e-8
            err = (wj - qj).mul_(1.0 / d)
            err_blk_t[j] = err
            if j + 1 < cnt:
                w_blk_t[j + 1 :].addr_(hinv_blk[j, j + 1 :], err, alpha=-1.0)

        q_out[:, i1:i2] = q_blk_t.t()
        if i2 < cols:
            wf[:, i2:].addmm_(err_blk_t.t(), chol[i1:i2, i2:], beta=1.0, alpha=-1.0)

    return q_out.to(orig_dtype), scales


def build_tikhonov_factor_and_inv(
    hessian: torch.Tensor,
    beta: float = 0.10,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """Return trace-normalized H_norm, Cholesky L_c of C=(1-beta)H_norm+beta*I, and exact L_c^{-1}."""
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
    eye = torch.eye(cols, dtype=torch.float32, device=device)
    l_c_inv = torch.linalg.solve_triangular(l_c, eye, upper=False)
    return h_norm, l_c, l_c_inv


def worst_direction_rayleigh_gemm(
    delta: torch.Tensor,
    l_c_inv: torch.Tensor,
    n_iter: int = 15,
) -> tuple[float, torch.Tensor]:
    """Fast GEMM power iteration for lambda_max(C^{-1/2} Delta^T Delta C^{-1/2}) using exact L_c^{-1}."""
    cols = l_c_inv.shape[0]
    z = torch.ones((cols, 1), dtype=delta.dtype, device=delta.device)
    z = z / z.norm().clamp_min(1e-12)
    l_c_inv_t = l_c_inv.t()
    for _ in range(n_iter):
        u = torch.matmul(l_c_inv_t, z)
        p = torch.matmul(delta, u)
        p = p / p.norm().clamp_min(1e-12)
        rhs = torch.matmul(delta.t(), p)
        z = torch.matmul(l_c_inv, rhs)
        z = z / z.norm().clamp_min(1e-12)
    u = torch.matmul(l_c_inv_t, z).squeeze(1)
    du = torch.matmul(delta, u)
    lam = float(torch.dot(du, du).item())
    return lam, u


def worst_direction_rayleigh_batched_sparse_gemm(
    d_cur: torch.Tensor,
    l_c_inv: torch.Tensor,
    cands: list[tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]],
    n_iter: int = 14,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Fast GEMM batched power iteration for K sparse rank-1/2 perturbations of d_cur."""
    k = len(cands)
    cols = l_c_inv.shape[0]
    z = torch.ones((cols, k), dtype=d_cur.dtype, device=d_cur.device)
    z = z / z.norm(dim=0, keepdim=True).clamp_min(1e-12)
    l_c_inv_t = l_c_inv.t()
    for _ in range(n_iter):
        u = torch.matmul(l_c_inv_t, z)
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
        z = torch.matmul(l_c_inv, rhs)
        z = z / z.norm(dim=0, keepdim=True).clamp_min(1e-12)
    u = torch.matmul(l_c_inv_t, z)
    p = torch.matmul(d_cur, u)
    for idx, (sel, c1, s1, psel, c2, s2) in enumerate(cands):
        p[:, idx].index_add_(0, sel, s1 * u[c1, idx])
        if psel.numel() > 0:
            p[:, idx].index_add_(0, psel, s2 * u[c2, idx])
    lams = torch.sum(p * p, dim=0)
    return lams, u


def drq_refine_symmetric(
    w: torch.Tensor,
    q_init: torch.Tensor,
    scales: torch.Tensor,
    h_norm: torch.Tensor,
    l_c_inv: torch.Tensor,
    bits: int = 4,
    group_size: int = 128,
    alpha: float = 0.30,
    max_rounds: int = 3,
    max_cal_inc: float = 0.03,
    top_k_per_row: int = 8,
    power_iters: int = 14,
) -> tuple[torch.Tensor, dict[str, Any]]:
    """Exact DRQ Algorithm 1 / Appendix C with vectorized pairs & GEMM Rayleigh solves."""
    orig_dtype = w.dtype
    wf = w.detach().float()
    rows, cols = wf.shape
    qmax = float((1 << (bits - 1)) - 1)
    sc_full = scales.repeat_interleave(group_size, dim=1)[:, :cols]
    q_cur = torch.round(q_init.detach().float() / sc_full).clamp(-qmax, qmax) * sc_full
    h_diag = torch.diag(h_norm)

    d0 = q_cur - wf
    dh_cur = torch.matmul(d0, h_norm)
    l0 = float(torch.sum(dh_cur * d0).item())
    lam0, u_cur = worst_direction_rayleigh_gemm(d0, l_c_inv, n_iter=power_iters)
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

        lams, us = worst_direction_rayleigh_batched_sparse_gemm(d_cur, l_c_inv, cands, n_iter=power_iters)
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
    q_snap = torch.round(q_cur / sc_full).clamp(-qmax, qmax) * sc_full
    return q_snap.to(orig_dtype), stats


# ---------------------------------------------------------------------------
# Smooth Woodbury-Tikhonov WT-NREM, Isospectral Random-SPD Null, & Fast REM
# ---------------------------------------------------------------------------


def build_wt_cholesky(hessian: torch.Tensor, a_rel: float) -> tuple[torch.Tensor, float, float, bool]:
    """Build exact Cholesky factor L of H + a*I (fp32 with exact-a fp64 fallback)."""
    h_sym = 0.5 * (hessian.float() + hessian.float().t())
    cols = int(h_sym.shape[0])
    device = h_sym.device
    mean_diag = float(torch.diag(h_sym).mean().double().item())
    require(math.isfinite(mean_diag) and mean_diag > 1e-12, f"Invalid Hessian mean_diag={mean_diag}")
    a_scalar = float(a_rel) * mean_diag
    idx = torch.arange(cols, device=device)
    try:
        h_a = h_sym.clone()
        h_a[idx, idx] += a_scalar
        l_mat = torch.linalg.cholesky(h_a)
        return l_mat, a_scalar, mean_diag, False
    except RuntimeError:
        h_a64 = h_sym.double()
        h_a64[idx, idx] += a_scalar
        l_mat64 = torch.linalg.cholesky(h_a64)
        return l_mat64, a_scalar, mean_diag, True


def compute_wt_resolvent_term(w: torch.Tensor, l_mat: torch.Tensor, a_scalar: float) -> torch.Tensor:
    """Compute exact Z = a * W * (H + a*I)^{-1} in fp32 via Cholesky solve (zero inversion)."""
    if l_mat.dtype == torch.float64:
        wt64 = w.detach().double().t()
        sol64 = torch.cholesky_solve(wt64, l_mat, upper=False)
        return (sol64.t() * float(a_scalar)).float()
    wtf = w.detach().float().t()
    sol = torch.cholesky_solve(wtf, l_mat, upper=False)
    return sol.t().mul_(float(a_scalar))


def apply_wt_from_z(w: torch.Tensor, z_term: torch.Tensor, gamma: float) -> torch.Tensor:
    """Compute W_WT(a, gamma) = W - (1 - gamma) * Z where Z = a * W * (H + a*I)^{-1}."""
    return (w.detach().float() - (1.0 - float(gamma)) * z_term).to(w.dtype)


class OrthogonalMixer:
    """Deterministic seeded dense orthogonal matrix Q in O(d) (2 rounds perm + block Haar O(B))."""

    def __init__(self, d: int, seed_int: int, device: torch.device, block_size: int = 512) -> None:
        bs = int(block_size)
        while bs > 1 and (d % bs != 0):
            bs //= 2
        require(d % bs == 0 and bs >= 16, f"OrthogonalMixer requires d={d} divisible by block_size={bs}")
        self.d = int(d)
        self.bs = bs
        self.n_blk = self.d // self.bs
        self.device = device

        gen = torch.Generator(device="cpu")
        gen.manual_seed(int(seed_int))
        self.perm1 = torch.randperm(self.d, generator=gen, dtype=torch.long).to(device)
        self.perm2 = torch.randperm(self.d, generator=gen, dtype=torch.long).to(device)
        self.inv_perm1 = torch.empty_like(self.perm1)
        self.inv_perm1[self.perm1] = torch.arange(self.d, device=device, dtype=torch.long)
        self.inv_perm2 = torch.empty_like(self.perm2)
        self.inv_perm2[self.perm2] = torch.arange(self.d, device=device, dtype=torch.long)

        self.b1 = self._haar_blocks(gen, device)
        self.b2 = self._haar_blocks(gen, device)
        self.b1_t = self.b1.transpose(1, 2).contiguous()
        self.b2_t = self.b2.transpose(1, 2).contiguous()

    def _haar_blocks(self, gen: torch.Generator, device: torch.device) -> torch.Tensor:
        g = torch.randn((self.n_blk, self.bs, self.bs), generator=gen, dtype=torch.float32).to(device)
        q, r = torch.linalg.qr(g, mode="reduced")
        diag = torch.diagonal(r, dim1=-2, dim2=-1)
        signs = torch.where(diag >= 0.0, torch.ones_like(diag), -torch.ones_like(diag))
        return (q * signs.unsqueeze(-2)).contiguous()

    def _apply_blocks(self, x: torch.Tensor, blocks: torch.Tensor) -> torch.Tensor:
        m = int(x.shape[0])
        xb = x.reshape(m, self.n_blk, self.bs).transpose(0, 1).contiguous()
        yb = torch.bmm(xb, blocks)
        return yb.transpose(0, 1).reshape(m, self.d)

    def apply_right(self, x: torch.Tensor) -> torch.Tensor:
        """Compute X @ Q."""
        y = x[:, self.perm1]
        y = self._apply_blocks(y, self.b1)
        y = y[:, self.perm2]
        return self._apply_blocks(y, self.b2)

    def apply_right_t(self, y: torch.Tensor) -> torch.Tensor:
        """Compute Y @ Q^T (exact inverse of apply_right)."""
        x = self._apply_blocks(y, self.b2_t)
        x = x[:, self.inv_perm2]
        x = self._apply_blocks(x, self.b1_t)
        return x[:, self.inv_perm1]


def compute_null_rand_spd_resolvent_term(
    w: torch.Tensor,
    l_mat: torch.Tensor,
    a_scalar: float,
    mixer: OrthogonalMixer,
) -> torch.Tensor:
    """Exact isospectral Z_rand = a * W * (Q H Q^T + a*I)^{-1} = a * ((W Q)(H + a*I)^{-1}) Q^T."""
    wq = mixer.apply_right(w.detach().float())
    z_q = compute_wt_resolvent_term(wq, l_mat, a_scalar)
    return mixer.apply_right_t(z_q)


def compute_fast_protected_subspace(
    hessian: torch.Tensor,
    rank: int,
    seed_int: int,
    n_iter: int = 2,
    oversample: int = 32,
) -> tuple[torch.Tensor, float]:
    """Fast randomized subspace iteration (zero eigh!) for top-r orthonormal calibration basis U_T."""
    h_sym = 0.5 * (hessian.float() + hessian.float().t())
    d = int(h_sym.shape[0])
    device = h_sym.device
    r_use = min(int(rank), d - 64)
    require(r_use > 0, f"Invalid protected rank {r_use} for d={d}")
    l_dim = min(d, r_use + int(oversample))

    gen = torch.Generator(device="cpu")
    gen.manual_seed(int(seed_int))
    omega = torch.randn((d, l_dim), generator=gen, dtype=torch.float32).to(device)
    q, _ = torch.linalg.qr(torch.matmul(h_sym, omega), mode="reduced")
    for _ in range(n_iter):
        y = torch.matmul(h_sym, q)
        q, _ = torch.linalg.qr(y, mode="reduced")

    # Small l_dim x l_dim symmetric projection to isolate exact top-r_use directions
    if l_dim > r_use:
        hq = torch.matmul(h_sym, q)
        b_mat = torch.matmul(q.t(), hq)
        b_mat = 0.5 * (b_mat + b_mat.t())
        _evals_asc, evecs_asc = torch.linalg.eigh(b_mat)
        top_v = torch.flip(evecs_asc, dims=[1])[:, :r_use]
        u_t = torch.matmul(q, top_v)
        u_t, _ = torch.linalg.qr(u_t, mode="reduced")
        del hq, b_mat, evecs_asc, top_v
    else:
        u_t = q

    tr_total = float(torch.diag(h_sym).double().sum().item())
    hu = torch.matmul(h_sym, u_t)
    tr_cap = float(torch.sum(u_t * hu).double().item())
    del hu, q, omega
    return u_t, min(1.0, max(0.0, tr_cap / max(tr_total, 1e-12)))


def compute_fast_rem_subspace_from_activations(
    x2_dream: torch.Tensor,
    u_tagged: torch.Tensor,
    hessian: torch.Tensor,
    max_k: int = 64,
    null_seed: int = 12345,
    n_iter: int = 4,
    oversample: int = 32,
) -> dict[str, Any]:
    """Fast randomized top-k REM subspace V_REM in P_perp + matched V_rand_REM & V_rand_raw."""
    n_tok, d = int(x2_dream.shape[0]), int(x2_dream.shape[1])
    device = x2_dream.device
    ut = u_tagged.to(device=device, dtype=torch.float32)
    r_tagged = int(ut.shape[1])
    r_perp = d - r_tagged
    require(r_perp >= 16, f"Insufficient orthogonal dimension r_perp={r_perp}")

    x2_c = x2_dream.float() - x2_dream.float().mean(dim=0, keepdim=True)
    tr_raw = float((x2_c * x2_c).sum().double().item() / max(n_tok, 1))

    # Two-pass projection strictly orthogonal to U_T
    x2_perp = x2_c - torch.matmul(torch.matmul(x2_c, ut), ut.t())
    x2_perp = x2_perp - torch.matmul(torch.matmul(x2_perp, ut), ut.t())
    tr_perp = float((x2_perp * x2_perp).sum().double().item() / max(n_tok, 1))
    perp_trace_frac = tr_perp / max(tr_raw, 1e-12)

    p_dim = min(r_perp, n_tok, int(max_k) + int(oversample))
    gen = torch.Generator(device="cpu")
    gen.manual_seed(int(null_seed))
    g_init = torch.randn((d, p_dim), generator=gen, dtype=torch.float32).to(device)
    g_init = g_init - torch.matmul(ut, torch.matmul(ut.t(), g_init))
    q, _ = torch.linalg.qr(g_init, mode="reduced")

    for _ in range(n_iter):
        y = torch.matmul(x2_perp, q)
        z = torch.matmul(x2_perp.t(), y)
        z = z - torch.matmul(ut, torch.matmul(ut.t(), z))
        q, _ = torch.linalg.qr(z, mode="reduced")

    b_mat = torch.matmul(x2_perp, q)
    s_small = torch.matmul(b_mat.t(), b_mat) / float(n_tok)
    s_small = 0.5 * (s_small + s_small.t())
    evals_asc, evecs_asc = torch.linalg.eigh(s_small)
    evals = torch.flip(evals_asc, dims=[0]).clamp_min(0.0)
    evecs = torch.flip(evecs_asc, dims=[1])

    lam_thresh = max(1e-10, float(evals[0].item()) * 1e-7) if evals.numel() > 0 else 1e-10
    n_pos = int((evals > lam_thresh).sum().item())
    k_eff = min(int(max_k), r_perp, n_pos)
    require(k_eff >= 16, f"REM k_eff={k_eff} < 16")

    v_raw = torch.matmul(q, evecs[:, :k_eff])
    v_raw = v_raw - torch.matmul(ut, torch.matmul(ut.t(), v_raw))
    v_rem, _ = torch.linalg.qr(v_raw, mode="reduced")
    v_rem = v_rem - torch.matmul(ut, torch.matmul(ut.t(), v_rem))
    v_rem, _ = torch.linalg.qr(v_rem, mode="reduced")

    orth_leak = float(torch.matmul(ut.t(), v_rem).abs().max().item())
    eye_k = torch.eye(k_eff, dtype=torch.float32, device=device)
    gram_err = float((torch.matmul(v_rem.t(), v_rem) - eye_k).abs().max().item())

    # Matched Haar-random k_eff-frame strictly inside P_perp (rand_REM)
    g_rand_p = torch.randn((d, k_eff), generator=gen, dtype=torch.float32).to(device)
    g_rand_p = g_rand_p - torch.matmul(ut, torch.matmul(ut.t(), g_rand_p))
    v_rand_rem, _ = torch.linalg.qr(g_rand_p, mode="reduced")
    v_rand_rem = v_rand_rem - torch.matmul(ut, torch.matmul(ut.t(), v_rand_rem))
    v_rand_rem, _ = torch.linalg.qr(v_rand_rem, mode="reduced")
    rand_orth_leak = float(torch.matmul(ut.t(), v_rand_rem).abs().max().item())

    # Unconstrained Haar-random k_eff-frame in R^d (rand_raw)
    g_rand_raw = torch.randn((d, k_eff), generator=gen, dtype=torch.float32).to(device)
    v_rand_raw, _ = torch.linalg.qr(g_rand_raw, mode="reduced")

    # Calibration Hessian Rayleigh energy leakage tr(V^T H V) / tr(H)
    h_sym = 0.5 * (hessian.float() + hessian.float().t())
    tr_h = max(float(torch.diag(h_sym).double().sum().item()), 1e-12)
    cal_leak_rem = float(torch.sum(v_rem * torch.matmul(h_sym, v_rem)).double().item()) / tr_h
    cal_leak_rand_rem = float(torch.sum(v_rand_rem * torch.matmul(h_sym, v_rand_rem)).double().item()) / tr_h
    cal_leak_rand_raw = float(torch.sum(v_rand_raw * torch.matmul(h_sym, v_rand_raw)).double().item()) / tr_h

    tr_16 = float(evals[: min(16, k_eff)].double().sum().item()) / max(tr_perp, 1e-12)
    tr_64 = float(evals[: min(64, k_eff)].double().sum().item()) / max(tr_perp, 1e-12)

    return {
        "v_rem": v_rem.detach().cpu(),
        "v_rand_rem": v_rand_rem.detach().cpu(),
        "v_rand_raw": v_rand_raw.detach().cpu(),
        "k_eff": k_eff,
        "r_perp": r_perp,
        "tr_raw": round(tr_raw, 6),
        "tr_perp": round(tr_perp, 6),
        "perp_trace_frac": round(perp_trace_frac, 6),
        "rem_tr_frac_16": round(min(1.0, tr_16), 6),
        "rem_tr_frac_64": round(min(1.0, tr_64), 6),
        "v_rem_orth_leak": float(orth_leak),
        "v_rem_gram_err": float(gram_err),
        "v_rand_rem_orth_leak": float(rand_orth_leak),
        "cal_energy_leak_rem": float(cal_leak_rem),
        "cal_energy_leak_rand_rem": float(cal_leak_rand_rem),
        "cal_energy_leak_rand_raw": float(cal_leak_rand_raw),
    }


def apply_rem_contraction_matrix(
    w: torch.Tensor,
    v_mat: torch.Tensor | None,
    eps: float,
    k: int,
) -> torch.Tensor:
    """Apply W_REM(eps) = W (I - eps V_k V_k^T) preserving dtype."""
    if v_mat is None or k <= 0 or abs(eps) < 1e-12:
        return w.clone()
    k_use = min(int(k), int(v_mat.shape[1]))
    if k_use <= 0:
        return w.clone()
    wf = w.detach().float()
    vk = v_mat[:, :k_use].to(device=wf.device, dtype=torch.float32)
    w_proj = torch.matmul(torch.matmul(wf, vk), vk.t())
    return (wf - float(eps) * w_proj).to(w.dtype)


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
        z = w / w.norm().clamp_min(1e-12)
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
        min_ram_gib: float = 10.0,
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
    batch_size: int = 1,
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

    eff_bs = 1 if capture_ref_h else max(1, int(batch_size))

    with torch.no_grad():
        idx = 0
        while idx < n_chunks:
            need_d3 = capture_d3_count > 0 and idx < capture_d3_count
            cur_bs = 1 if need_d3 else min(eff_bs, n_chunks - idx)
            inp = eval_chunks[idx : idx + cur_bs].to(device)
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
            nvml_mon.add_tokens(cur_bs * seq_len)

            # Compute full-vocab logits & exact KLD per chunk to keep peak VRAM small even at cur_bs=4
            for b_i in range(cur_bs):
                c_idx = idx + b_i
                h2_one = h_loop2[b_i : b_i + 1]
                inp_one = inp[b_i : b_i + 1]
                if capture_ref_h and captured_h2 is not None:
                    captured_h2.append(h2_one.to("cpu", dtype=torch.bfloat16))

                logits_q = model.lm_head(h2_one).float()
                shift_logits_q = logits_q[:, :-1, :]
                targets = inp_one[:, 1:]
                logp_q = F.log_softmax(shift_logits_q, dim=-1)
                nll_tok = -logp_q.gather(-1, targets.unsqueeze(-1)).squeeze(-1)
                total_nll += float(nll_tok.sum().double().item())
                total_pred_tokens += int(targets.numel())

                if ref_h_loop2 is not None:
                    h_ref_gpu = ref_h_loop2[c_idx].to(device=device, dtype=h2_one.dtype)
                    logits_ref = model.lm_head(h_ref_gpu).float()
                    logp_ref = F.log_softmax(logits_ref[:, :-1, :], dim=-1)
                    p_ref = torch.exp(logp_ref)
                    kl_tok = torch.sum(p_ref * (logp_ref - logp_q), dim=-1).clamp_min(0.0)
                    total_kld += float(kl_tok.sum().double().item())
                    top1_match = shift_logits_q.argmax(dim=-1) == logits_ref[:, :-1, :].argmax(dim=-1)
                    total_top1 += int(top1_match.sum().item())
                    del h_ref_gpu, logits_ref, logp_ref, p_ref, kl_tok

                del logits_q, shift_logits_q, logp_q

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

            del norm_outputs, layer_outputs_per_call, h_loop1, h_loop2
            idx += cur_bs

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
    batch_size: int = 1,
) -> dict[str, Any]:
    """Run 16 deterministic held-out exact-check prompts with greedy decoding (supports left-padded batching)."""
    results: list[dict[str, Any]] = []
    n_correct = 0
    cat_counts: dict[str, list[int]] = {}

    eos_raw = tokenizer.eos_token_id
    if isinstance(eos_raw, (list, tuple, set)):
        eos_ids = {int(x) for x in eos_raw if x is not None}
        default_pad = int(next(iter(eos_ids), 0))
    elif eos_raw is not None:
        eos_ids = {int(eos_raw)}
        default_pad = int(eos_raw)
    else:
        eos_ids = set()
        default_pad = 0
    pad_id = int(tokenizer.pad_token_id) if tokenizer.pad_token_id is not None else default_pad

    prompt_texts: list[str] = []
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
        prompt_texts.append(prompt_text)

    bs = max(1, int(batch_size))
    orig_pad_side = getattr(tokenizer, "padding_side", "right")
    orig_pad_id = getattr(tokenizer, "pad_token_id", None)
    try:
        if bs > 1:
            tokenizer.padding_side = "left"
            if tokenizer.pad_token_id is None:
                tokenizer.pad_token_id = pad_id

        with torch.no_grad():
            for start_i in range(0, len(EXACT_CHECK_PROMPTS), bs):
                batch_items = EXACT_CHECK_PROMPTS[start_i : start_i + bs]
                batch_texts = prompt_texts[start_i : start_i + bs]
                if len(batch_items) == 1:
                    enc = tokenizer(batch_texts[0], return_tensors="pt", add_special_tokens=False)
                else:
                    enc = tokenizer(
                        batch_texts,
                        return_tensors="pt",
                        padding=True,
                        add_special_tokens=False,
                    )
                input_ids = enc["input_ids"].to(device)
                attn_mask = enc["attention_mask"].to(device)
                prompt_padded_len = int(input_ids.shape[1])

                out_ids = model.generate(
                    input_ids=input_ids,
                    attention_mask=attn_mask,
                    max_new_tokens=max_new_tokens,
                    do_sample=False,
                    temperature=None,
                    top_p=None,
                    top_k=None,
                    use_cache=use_cache,
                    pad_token_id=pad_id,
                    eos_token_id=eos_raw,
                )

                for row_i, item in enumerate(batch_items):
                    gen_row = out_ids[row_i, prompt_padded_len:].detach().cpu().tolist()
                    # Truncate cleanly at first EOS token (if any) so batch padding never leaks
                    cut_len = len(gen_row)
                    if eos_ids:
                        for t_pos, tok_v in enumerate(gen_row):
                            if int(tok_v) in eos_ids:
                                cut_len = t_pos
                                break
                    gen_trimmed = gen_row[:cut_len]
                    nonpad_prompt = int(attn_mask[row_i].sum().item())
                    nvml_mon.add_tokens(nonpad_prompt + cut_len)
                    raw_out = tokenizer.decode(gen_trimmed, skip_special_tokens=True)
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
    finally:
        tokenizer.padding_side = orig_pad_side
        if orig_pad_id is None and getattr(tokenizer, "pad_token_id", None) == pad_id:
            tokenizer.pad_token_id = orig_pad_id

    return {
        "n_prompts": len(EXACT_CHECK_PROMPTS),
        "n_correct": n_correct,
        "accuracy": round(n_correct / len(EXACT_CHECK_PROMPTS), 6),
        "batch_size_used": bs,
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
# Stage P0: Fast Joint Dual-Loop Hessians (Zero eigh) + Fast REM Extraction
# ---------------------------------------------------------------------------


def compute_fast_hessians_and_rem_all_layers(
    model: nn.Module,
    calib_chunks: torch.Tensor,
    dream_bundle: dict[str, Any],
    nvml_mon: NVMLPowerMonitor,
    device: torch.device,
    hessian_dir: Path,
    seed: int,
    a_rel_parity: float = 0.15,
    max_k: int = 64,
    layers_per_chunk: int = 4,
    calib_batch_size: int = 4,
) -> tuple[
    dict[tuple[int, str], torch.Tensor],
    dict[tuple[int, str], torch.Tensor],
    dict[tuple[int, str], torch.Tensor],
    dict[str, Any],
]:
    """Compute dual-loop H_joint (zero full eigh) and fast orthogonal V_REM/V_rand_REM/V_rand_raw."""
    t0 = time.monotonic()
    log("=== STAGE P0b: Fast Dual-Loop Hessians (Zero eigh) + Orthogonal V_REM Extraction ===")
    hessian_dir.mkdir(parents=True, exist_ok=True)
    num_phys = len(model.model.layers)
    n_seqs, seq_len = calib_chunks.shape
    tok_total = float(n_seqs * seq_len)
    dream_cal = dream_bundle["dream_cal"]
    dream_seq_len = int(dream_bundle["dream_seq_len"])

    v_rem_map: dict[tuple[int, str], torch.Tensor] = {}
    v_rand_rem_map: dict[tuple[int, str], torch.Tensor] = {}
    v_rand_raw_map: dict[tuple[int, str], torch.Tensor] = {}

    l0_qkv_parity: dict[str, Any] = {}
    ut_caps_by_site: dict[str, list[float]] = {st: [] for st in SITES_ORDER}
    max_orth_leak = 0.0
    max_rand_orth_leak = 0.0
    max_gram_err = 0.0
    perp_fracs: list[float] = []
    tr16_fracs: list[float] = []
    tr64_fracs: list[float] = []
    k_effs: list[int] = []
    cal_leak_rem_vals: list[float] = []
    cal_leak_rand_rem_vals: list[float] = []
    cal_leak_rand_raw_vals: list[float] = []

    cur_calib_bs = max(1, int(calib_batch_size))

    def _accum_hessians_for_chunk(chunk_layers: list[int], bs: int) -> dict[tuple[int, str], dict[str, torch.Tensor]]:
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
                for s_idx in range(0, n_seqs, bs):
                    for k in call_seen:
                        call_seen[k] = 0
                    inp = calib_chunks[s_idx : min(s_idx + bs, n_seqs)].to(device)
                    _ = model.model(input_ids=inp, use_cache=False)
                    nvml_mon.add_tokens(int(inp.shape[0]) * seq_len)
                    for k, cnt in call_seen.items():
                        require(cnt == 2, f"Expected 2 loop calls for {k}, got {cnt}")
        finally:
            for hnd in handles:
                hnd.remove()
        return accum

    for start_l in range(0, num_phys, layers_per_chunk):
        chunk_layers = list(range(start_l, min(start_l + layers_per_chunk, num_phys)))
        accum = _accum_hessians_for_chunk(chunk_layers, cur_calib_bs)

        # Fail-closed L0 qkv parity check on Chunk 0 (auto-retry bs=1 if batched SDPA drifts)
        if 0 in chunk_layers:
            h1_0 = accum[(0, "qkv")]["h1"] / tok_total
            h2_0 = accum[(0, "qkv")]["h2"] / tok_total
            m_full = compute_hessian_pair_metrics(h1_0, h2_0, a_rel=a_rel_parity)
            cos_diff = abs(m_full["cosine_sim"] - REF_D1_L0_QKV_COSINE)
            gc_rel = abs(m_full["gen_cond_lmax_norm"] - REF_D1_L0_QKV_GEN_COND) / max(
                REF_D1_L0_QKV_GEN_COND, 1e-12
            )
            del h1_0, h2_0
            if (cos_diff >= 1e-3 or gc_rel >= 1e-3) and cur_calib_bs > 1:
                log(
                    f"Calib bs={cur_calib_bs} L0 qkv drift (cos_diff={cos_diff:.5f}, gc_rel={gc_rel:.5f}); "
                    "retrying Chunk 0 at bs=1 for exact parity"
                )
                del accum
                torch.cuda.empty_cache()
                cur_calib_bs = 1
                accum = _accum_hessians_for_chunk(chunk_layers, 1)
                h1_0 = accum[(0, "qkv")]["h1"] / tok_total
                h2_0 = accum[(0, "qkv")]["h2"] / tok_total
                m_full = compute_hessian_pair_metrics(h1_0, h2_0, a_rel=a_rel_parity)
                cos_diff = abs(m_full["cosine_sim"] - REF_D1_L0_QKV_COSINE)
                gc_rel = abs(m_full["gen_cond_lmax_norm"] - REF_D1_L0_QKV_GEN_COND) / max(
                    REF_D1_L0_QKV_GEN_COND, 1e-12
                )
                del h1_0, h2_0

            l0_qkv_parity = {
                "calib_batch_size_used": cur_calib_bs,
                "observed": m_full,
                "expected_cosine_sim": REF_D1_L0_QKV_COSINE,
                "expected_gen_cond_lmax_norm": REF_D1_L0_QKV_GEN_COND,
                "cosine_abs_diff": round(cos_diff, 8),
                "gen_cond_rel_diff": round(gc_rel, 8),
                "pass": bool(cos_diff < 1e-3 and gc_rel < 1e-3),
            }
            require(l0_qkv_parity["pass"], f"Stage P0 L0 qkv parity mismatch: {l0_qkv_parity}")
            log(
                f"L0 qkv parity VERIFIED (calib_bs={cur_calib_bs}): cos={m_full['cosine_sim']:.6f} "
                f"(ref {REF_D1_L0_QKV_COSINE:.6f}), gen_cond={m_full['gen_cond_lmax_norm']:.3f}"
            )

        # Merge h1, h2 -> h_joint immediately and free h1/h2 to halve VRAM before dream capture
        h_joint_gpu: dict[tuple[int, str], torch.Tensor] = {}
        for l_idx in chunk_layers:
            h_save: dict[str, torch.Tensor] = {}
            for site in SITES_ORDER:
                bufs = accum.pop((l_idx, site))
                hj = (0.5 / tok_total) * (bufs.pop("h1") + bufs.pop("h2"))
                del bufs
                h_joint_gpu[(l_idx, site)] = hj
                h_save[site] = hj.detach().to("cpu", dtype=torch.float32)
            torch.save(h_save, hessian_dir / f"layer_{l_idx:02d}.pt")
            del h_save
        del accum
        torch.cuda.empty_cache()

        # Capture Loop-2 dream activations for these chunk_layers while H_joint is hot in VRAM
        x2_bufs: dict[tuple[int, str], list[torch.Tensor]] = {}
        call_seen_d: dict[tuple[int, str], int] = {}
        handles_d = []
        for l_idx in chunk_layers:
            layer = model.model.layers[l_idx]
            for site in SITES_ORDER:
                lin = get_submodule_by_path(layer, SITE_HOOK_LINEAR[site])
                x2_bufs[(l_idx, site)] = []
                call_seen_d[(l_idx, site)] = 0

                def make_d_hook(li: int, st: str):
                    def _pre(_mod, inputs):
                        p_idx = call_seen_d[(li, st)]
                        call_seen_d[(li, st)] = p_idx + 1
                        if p_idx == 1:
                            x = inputs[0].detach()
                            x2_bufs[(li, st)].append(x.reshape(-1, x.shape[-1]).to(dtype=torch.float32))
                    return _pre

                handles_d.append(lin.register_forward_pre_hook(make_d_hook(l_idx, site)))

        try:
            with torch.no_grad():
                for item in dream_cal:
                    for k in call_seen_d:
                        call_seen_d[k] = 0
                    forward_with_optional_embed_override(
                        model, item["input_ids"].to(device), override_embeds=item["embeds"]
                    )
                    nvml_mon.add_tokens(dream_seq_len)
                    for k, cnt in call_seen_d.items():
                        require(cnt == 2, f"Dream capture expected 2 calls for {k}, got {cnt}")
        finally:
            for hnd in handles_d:
                hnd.remove()

        # Fast randomized U_T + V_REM + V_rand_REM + V_rand_raw (zero eigh_dir disk I/O!)
        for l_idx in chunk_layers:
            for s_idx, site in enumerate(SITES_ORDER):
                hj = h_joint_gpu.pop((l_idx, site))
                x2_cat = torch.cat(x2_bufs.pop((l_idx, site)), dim=0)
                ut_seed = seed * 100003 + l_idx * 97 + s_idx * 13 + 5
                rem_seed = seed * 200003 + l_idx * 101 + s_idx * 17 + 19
                u_t, tr_cap = compute_fast_protected_subspace(
                    hj, rank=SITE_PROTECTED_RANKS[site], seed_int=ut_seed, n_iter=2, oversample=0
                )
                ut_caps_by_site[site].append(tr_cap)
                res = compute_fast_rem_subspace_from_activations(
                    x2_cat, u_t, hj, max_k=max_k, null_seed=rem_seed, n_iter=6, oversample=48
                )
                v_rem_map[(l_idx, site)] = res["v_rem"]
                v_rand_rem_map[(l_idx, site)] = res["v_rand_rem"]
                v_rand_raw_map[(l_idx, site)] = res["v_rand_raw"]
                max_orth_leak = max(max_orth_leak, res["v_rem_orth_leak"])
                max_rand_orth_leak = max(max_rand_orth_leak, res["v_rand_rem_orth_leak"])
                max_gram_err = max(max_gram_err, res["v_rem_gram_err"])
                perp_fracs.append(res["perp_trace_frac"])
                tr16_fracs.append(res["rem_tr_frac_16"])
                tr64_fracs.append(res["rem_tr_frac_64"])
                k_effs.append(res["k_eff"])
                cal_leak_rem_vals.append(res["cal_energy_leak_rem"])
                cal_leak_rand_rem_vals.append(res["cal_energy_leak_rand_rem"])
                cal_leak_rand_raw_vals.append(res["cal_energy_leak_rand_raw"])
                del hj, x2_cat, u_t, res
        del h_joint_gpu, x2_bufs
        gc.collect()
        torch.cuda.empty_cache()
        log(f"Stage P0b progress: completed physical layers {chunk_layers[0]}..{chunk_layers[-1]}")

    elapsed = round(time.monotonic() - t0, 2)
    min_k = int(min(k_effs)) if k_effs else 0
    orth_ok = bool(max_orth_leak < 1e-4 and max_rand_orth_leak < 1e-4 and max_gram_err < 1e-4 and min_k >= 16)
    summary = {
        "hessian_and_rem_prep_secs": elapsed,
        "full_eigh_used": False,
        "calib_batch_size_used": cur_calib_bs,
        "l0_qkv_parity": l0_qkv_parity,
        "protected_subspace_ranks": dict(SITE_PROTECTED_RANKS),
        "protected_trace_capture_by_site": {
            st: {
                "rank": int(SITE_PROTECTED_RANKS[st]),
                "mean_trace_captured": round(float(np.mean(ut_caps_by_site[st])), 6),
                "min_trace_captured": round(float(np.min(ut_caps_by_site[st])), 6),
            }
            for st in SITES_ORDER
        },
        "rem_subspace_extraction": {
            "n_dream_cal_seqs": len(dream_cal),
            "dream_seq_len": dream_seq_len,
            "n_dream_cal_tokens": len(dream_cal) * dream_seq_len,
            "max_k_requested": max_k,
            "min_k_eff": min_k,
            "median_k_eff": float(np.median(k_effs)) if k_effs else 0.0,
            "mean_rem_perp_trace_frac": round(float(np.mean(perp_fracs)), 6),
            "mean_rem_tr_captured_top16": round(float(np.mean(tr16_fracs)), 6),
            "mean_rem_tr_captured_top64": round(float(np.mean(tr64_fracs)), 6),
            "max_v_rem_orth_leak": float(max_orth_leak),
            "max_v_rand_rem_orth_leak": float(max_rand_orth_leak),
            "max_v_rem_gram_err": float(max_gram_err),
            "mean_cal_energy_leak_v_rem": round(float(np.mean(cal_leak_rem_vals)), 8),
            "mean_cal_energy_leak_v_rand_rem": round(float(np.mean(cal_leak_rand_rem_vals)), 8),
            "mean_cal_energy_leak_v_rand_raw": round(float(np.mean(cal_leak_rand_raw_vals)), 8),
            "orthogonality_verified": orth_ok,
        },
    }
    require(orth_ok, f"Stage P0 REM orthogonality/k_eff check failed: {summary['rem_subspace_extraction']}")
    log(
        f"STAGE P0b COMPLETE in {elapsed:.1f}s | orth_leak={max_orth_leak:.2e} | min_k_eff={min_k} | "
        f"cal_leak(REM/randREM/randRaw)={summary['rem_subspace_extraction']['mean_cal_energy_leak_v_rem']:.5f}/"
        f"{summary['rem_subspace_extraction']['mean_cal_energy_leak_v_rand_rem']:.5f}/"
        f"{summary['rem_subspace_extraction']['mean_cal_energy_leak_v_rand_raw']:.5f}"
    )
    return v_rem_map, v_rand_rem_map, v_rand_raw_map, summary


# ---------------------------------------------------------------------------
# Model Transform Helpers (WT-NREM, Matched Nulls, REM, Braid, Stacked Quant)
# ---------------------------------------------------------------------------


def apply_rtn_inplace(model: nn.Module, bits: int, group_size: int = 128) -> float:
    t0 = time.monotonic()
    with torch.no_grad():
        for layer in model.model.layers:
            for rel in ALL_LAYER_LINEARS:
                lin = get_submodule_by_path(layer, rel)
                lin.weight.data.copy_(rtn_symmetric_2d(lin.weight.data, bits=bits, group_size=group_size))
    return round(time.monotonic() - t0, 3)


def load_bf16_state_to_model(model: nn.Module, state: dict[str, torch.Tensor]) -> None:
    with torch.no_grad():
        for l_idx, layer in enumerate(model.model.layers):
            for rel in ALL_LAYER_LINEARS:
                key = f"layers.{l_idx}.{rel}"
                lin = get_submodule_by_path(layer, rel)
                lin.weight.data.copy_(state[key].to(device=lin.weight.device, dtype=lin.weight.dtype))


def build_wt_pair_for_arel(
    model: nn.Module,
    orig_snap: DecoderWeightsSnapshot,
    hessian_dir: Path,
    device: torch.device,
    a_rel: float,
    gammas: tuple[float, ...] = (0.50, 0.75),
) -> tuple[dict[float, dict[str, torch.Tensor]], dict[float, dict[str, float]], dict[str, Any]]:
    """Compute W_WT(a_rel, gamma) for both gammas in ONE Cholesky pass, verifying exact AM-GM bound."""
    t0 = time.monotonic()
    num_phys = len(model.model.layers)
    states: dict[float, dict[str, torch.Tensor]] = {g: {} for g in gammas}
    frob_ratios: dict[float, dict[str, float]] = {g: {} for g in gammas}

    amgm_ratios: dict[float, list[float]] = {g: [] for g in gammas}
    emp_h_dists: dict[float, list[float]] = {g: [] for g in gammas}
    theo_caps_abs: dict[float, list[float]] = {g: [] for g in gammas}
    n_fp64_fallback = 0

    with torch.no_grad():
        for l_idx in range(num_phys):
            h_bundle = torch.load(hessian_dir / f"layer_{l_idx:02d}.pt", map_location="cpu", weights_only=True)
            for site in SITES_ORDER:
                h_gpu = h_bundle[site].to(device=device, dtype=torch.float32)
                l_mat, a_scalar, _mean_d, used_fp64 = build_wt_cholesky(h_gpu, a_rel=a_rel)
                if used_fp64:
                    n_fp64_fallback += 1
                h_sym = 0.5 * (h_gpu + h_gpu.t())
                for rel in SITE_TO_LINEARS[site]:
                    key = f"layers.{l_idx}.{rel}"
                    w0 = orig_snap.get_tensor(key, device=device, dtype=torch.bfloat16)
                    wf = w0.float()
                    w_frob_sq = max(float(torch.sum(wf * wf).double().item()), 1e-12)
                    z_term = compute_wt_resolvent_term(wf, l_mat, a_scalar)
                    zh_z = max(float(torch.sum(torch.matmul(z_term, h_sym) * z_term).double().item()), 0.0)
                    for g in gammas:
                        one_m_g = 1.0 - float(g)
                        w_new = (wf - one_m_g * z_term).to(torch.bfloat16)
                        new_frob_sq = max(float(torch.sum(w_new.float() * w_new.float()).double().item()), 1e-12)
                        frob_ratios[g][key] = math.sqrt(new_frob_sq / w_frob_sq)
                        states[g][key] = w_new.detach().to("cpu")

                        emp_dist_norm = (one_m_g * one_m_g) * zh_z / w_frob_sq
                        theo_cap = (one_m_g * one_m_g) * a_scalar / 4.0
                        emp_h_dists[g].append(emp_dist_norm)
                        theo_caps_abs[g].append(theo_cap)
                        amgm_ratios[g].append(emp_dist_norm / max(theo_cap, 1e-30))
                        del w_new
                    del w0, wf, z_term
                del h_gpu, l_mat, h_sym
            del h_bundle
            torch.cuda.empty_cache()

    amgm_summary: dict[str, Any] = {
        "a_rel": float(a_rel),
        "n_fp64_cholesky_fallbacks": n_fp64_fallback,
        "transform_secs": round(time.monotonic() - t0, 2),
        "by_gamma": {},
    }
    for g in gammas:
        max_r = float(np.max(amgm_ratios[g]))
        amgm_summary["by_gamma"][f"{g:.2f}"] = {
            "dimensionless_am_gm_cap": round(((1.0 - g) ** 2) * a_rel / 4.0, 10),
            "mean_abs_am_gm_cap": round(float(np.mean(theo_caps_abs[g])), 10),
            "mean_emp_h_dist_per_frob2": round(float(np.mean(emp_h_dists[g])), 10),
            "mean_emp_over_theo_ratio": round(float(np.mean(amgm_ratios[g])), 6),
            "max_emp_over_theo_ratio": round(max_r, 6),
            "am_gm_bound_verified": bool(max_r <= 1.001),
        }
        require(max_r <= 1.001, f"AM-GM distortion cap violated for a_rel={a_rel}, gamma={g}: {max_r}")
    return states, frob_ratios, amgm_summary


def build_matched_null_unif_state(
    model: nn.Module,
    orig_snap: DecoderWeightsSnapshot,
    frob_ratio_map: dict[str, float],
) -> dict[str, torch.Tensor]:
    """Build exact per-matrix Frobenius-matched uniform scaling null W_unif = rho_key * W."""
    state: dict[str, torch.Tensor] = {}
    with torch.no_grad():
        for l_idx, _layer in enumerate(model.model.layers):
            for rel in ALL_LAYER_LINEARS:
                key = f"layers.{l_idx}.{rel}"
                w0 = orig_snap.get_tensor(key, device=torch.device("cpu"), dtype=torch.bfloat16)
                rho = float(frob_ratio_map[key])
                state[key] = (w0.float() * rho).to(torch.bfloat16).contiguous()
    return state


def build_matched_null_rand_spd_state(
    model: nn.Module,
    orig_snap: DecoderWeightsSnapshot,
    hessian_dir: Path,
    device: torch.device,
    a_rel: float,
    gamma: float,
    seed: int,
) -> dict[str, torch.Tensor]:
    """Build exact isospectral random-SPD-resolvent null W(I - (1-gamma)*a*(Q H Q^T + aI)^{-1})."""
    state: dict[str, torch.Tensor] = {}
    num_phys = len(model.model.layers)
    with torch.no_grad():
        for l_idx in range(num_phys):
            h_bundle = torch.load(hessian_dir / f"layer_{l_idx:02d}.pt", map_location="cpu", weights_only=True)
            for s_idx, site in enumerate(SITES_ORDER):
                h_gpu = h_bundle[site].to(device=device, dtype=torch.float32)
                l_mat, a_scalar, _md, _f64 = build_wt_cholesky(h_gpu, a_rel=a_rel)
                mix_seed = seed * 300007 + l_idx * 103 + s_idx * 23 + 11
                mixer = OrthogonalMixer(int(h_gpu.shape[0]), mix_seed, device=device, block_size=512)
                for rel in SITE_TO_LINEARS[site]:
                    key = f"layers.{l_idx}.{rel}"
                    w0 = orig_snap.get_tensor(key, device=device, dtype=torch.bfloat16)
                    z_rand = compute_null_rand_spd_resolvent_term(w0, l_mat, a_scalar, mixer)
                    w_new = apply_wt_from_z(w0, z_rand, gamma)
                    state[key] = w_new.detach().to("cpu")
                    del w0, z_rand, w_new
                del h_gpu, l_mat, mixer
            del h_bundle
            torch.cuda.empty_cache()
    return state


def transform_model_rem_inplace(
    model: nn.Module,
    orig_snap: DecoderWeightsSnapshot,
    v_map: dict[tuple[int, str], torch.Tensor],
    device: torch.device,
    eps: float,
    k: int,
) -> float:
    """Apply W_REM(eps) = W (I - eps V_k V_k^T) directly onto GPU model from orig_snap."""
    t0 = time.monotonic()
    with torch.no_grad():
        for l_idx, layer in enumerate(model.model.layers):
            for site in SITES_ORDER:
                v_mat = v_map[(l_idx, site)]
                k_use = min(int(k), int(v_mat.shape[1]))
                vk = v_mat[:, :k_use].to(device=device, dtype=torch.float32) if k_use > 0 else None
                for rel in SITE_TO_LINEARS[site]:
                    key = f"layers.{l_idx}.{rel}"
                    lin = get_submodule_by_path(layer, rel)
                    w0 = orig_snap.get_tensor(key, device=device, dtype=lin.weight.dtype)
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


def transform_model_wt_rem_braid_inplace(
    model: nn.Module,
    orig_snap: DecoderWeightsSnapshot,
    hessian_dir: Path,
    v_map: dict[tuple[int, str], torch.Tensor],
    device: torch.device,
    a_rel: float,
    gamma: float,
    eps: float,
    k: int,
    check_commutator: bool = True,
) -> tuple[float, float]:
    """Apply W_WT(a, gamma) * (I - eps V_k V_k^T) inplace and measure commutator norm on L0/L11."""
    t0 = time.monotonic()
    max_comm_err = 0.0
    with torch.no_grad():
        for l_idx, layer in enumerate(model.model.layers):
            h_bundle = torch.load(hessian_dir / f"layer_{l_idx:02d}.pt", map_location="cpu", weights_only=True)
            for site in SITES_ORDER:
                h_gpu = h_bundle[site].to(device=device, dtype=torch.float32)
                l_mat, a_scalar, _md, _f64 = build_wt_cholesky(h_gpu, a_rel=a_rel)
                v_mat = v_map[(l_idx, site)]
                k_use = min(int(k), int(v_mat.shape[1]))
                vk = v_mat[:, :k_use].to(device=device, dtype=torch.float32) if k_use > 0 else None
                for rel in SITE_TO_LINEARS[site]:
                    key = f"layers.{l_idx}.{rel}"
                    lin = get_submodule_by_path(layer, rel)
                    w0 = orig_snap.get_tensor(key, device=device, dtype=lin.weight.dtype)
                    z0 = compute_wt_resolvent_term(w0, l_mat, a_scalar)
                    w_wt = w0.float() - (1.0 - float(gamma)) * z0
                    if vk is not None and abs(eps) >= 1e-12:
                        w_wr = w_wt - float(eps) * torch.matmul(torch.matmul(w_wt, vk), vk.t())
                        if check_commutator and l_idx in (0, 11):
                            w_rem = w0.float() - float(eps) * torch.matmul(torch.matmul(w0.float(), vk), vk.t())
                            z_rem = compute_wt_resolvent_term(w_rem, l_mat, a_scalar)
                            w_rw = w_rem - (1.0 - float(gamma)) * z_rem
                            err = float((w_wr - w_rw).abs().max().item())
                            if err > max_comm_err:
                                max_comm_err = err
                            del w_rem, z_rem, w_rw
                    else:
                        w_wr = w_wt
                    lin.weight.data.copy_(w_wr.to(w0.dtype))
                    del w0, z0, w_wt, w_wr
                del h_gpu, l_mat, vk
            del h_bundle
            torch.cuda.empty_cache()
    return round(time.monotonic() - t0, 3), float(max_comm_err)


def run_multi_arm_pcwsc_drq_both_bits(
    model: nn.Module,
    arm_specs: list[dict[str, Any]],
    orig_snap: DecoderWeightsSnapshot,
    hessian_dir: Path,
    device: torch.device,
    seed: int,
    packed_out_dir: Path,
    v_rem_map: dict[tuple[int, str], torch.Tensor] | None = None,
    v_rand_rem_map: dict[tuple[int, str], torch.Tensor] | None = None,
    frob_ratio_maps: dict[str, dict[str, float]] | None = None,
    group_size: int = 128,
    a_rel_pcwsc: float = 0.15,
    drq_alpha: float = 0.30,
    drq_beta: float = 0.10,
    drq_rounds: int = 3,
    drq_max_cal_inc: float = 0.03,
    stack_chunk_arms: int = 3,
) -> tuple[
    dict[str, Path],
    dict[str, Path],
    dict[str, Any],
]:
    """Single layer-loop dual-loop PC-WSC + GEMM-DRQ for all arms across BOTH 3-bit and 4-bit.

    Spills packed 3-bit and 4-bit tensors per-layer directly to local NVMe (~1.37 GB/arm/bitwidth)
    so host CPU RAM stays flat (<0.2 GiB transient) regardless of arm count.
    """
    t0 = time.monotonic()
    num_phys = len(model.model.layers)
    require(len(arm_specs) >= 1, "arm_specs must be non-empty")
    shutil.rmtree(packed_out_dir, ignore_errors=True)
    packed_out_dir.mkdir(parents=True, exist_ok=True)

    packed_3b_dirs: dict[str, Path] = {}
    packed_4b_dirs: dict[str, Path] = {}
    for sp in arm_specs:
        an = sp["name"]
        d3 = packed_out_dir / f"{an}_3b"
        d4 = packed_out_dir / f"{an}_4b"
        d3.mkdir(parents=True, exist_ok=True)
        d4.mkdir(parents=True, exist_ok=True)
        packed_3b_dirs[an] = d3
        packed_4b_dirs[an] = d4

    drq_agg: dict[str, dict[int, dict[str, Any]]] = {
        sp["name"]: {
            b: {"n_improved": 0, "cal_deltas": [], "lam_deltas": [], "obj_deltas": [], "rows_updated": 0}
            for b in (3, 4)
        }
        for sp in arm_specs
    }

    chol_secs = 0.0
    pc_secs = 0.0
    drq_secs = 0.0

    for l_idx in range(num_phys):
        h_bundle = torch.load(hessian_dir / f"layer_{l_idx:02d}.pt", map_location="cpu", weights_only=True)
        layer_packed: dict[tuple[str, int], dict[str, tuple[torch.Tensor, torch.Tensor]]] = {
            (sp["name"], b): {} for sp in arm_specs for b in (3, 4)
        }
        for s_idx, site in enumerate(SITES_ORDER):
            h_joint = h_bundle[site].to(device=device, dtype=torch.float32)
            t_c0 = time.monotonic()
            chol, _ = build_pcwsc_chol(h_joint, a_rel=a_rel_pcwsc)
            h_norm, _l_c, l_c_inv = build_tikhonov_factor_and_inv(h_joint, beta=drq_beta)
            del _l_c

            # Cache WT Cholesky factors per distinct a_rel needed by any arm
            wt_chol_cache: dict[float, tuple[torch.Tensor, float]] = {}
            for sp in arm_specs:
                if sp["pre_op"] in ("wt_nrem", "null_rand_spd", "braid_wt_rem", "braid_wt_nullrand"):
                    ar = float(sp["a_rel"])
                    if ar not in wt_chol_cache:
                        lm, a_sc, _md, _f64 = build_wt_cholesky(h_joint, a_rel=ar)
                        wt_chol_cache[ar] = (lm, a_sc)
            need_mixer = any(sp["pre_op"] == "null_rand_spd" for sp in arm_specs)
            mixer = (
                OrthogonalMixer(
                    int(h_joint.shape[0]),
                    seed * 300007 + l_idx * 103 + s_idx * 23 + 11,
                    device=device,
                    block_size=512,
                )
                if need_mixer
                else None
            )
            chol_secs += time.monotonic() - t_c0
            del h_joint

            rels = SITE_TO_LINEARS[site]
            with torch.no_grad():
                # Prepare transformed BF16 weights for all arms at this site
                site_arm_weights: dict[tuple[str, str], torch.Tensor] = {}
                for rel in rels:
                    key = f"layers.{l_idx}.{rel}"
                    w0 = orig_snap.get_tensor(key, device=device, dtype=torch.bfloat16)
                    z_wt_cache: dict[float, torch.Tensor] = {}
                    for ar, (lm, a_sc) in wt_chol_cache.items():
                        if any(
                            sp["pre_op"] in ("wt_nrem", "braid_wt_rem", "braid_wt_nullrand")
                            and float(sp["a_rel"]) == ar
                            for sp in arm_specs
                        ):
                            z_wt_cache[ar] = compute_wt_resolvent_term(w0, lm, a_sc)

                    for sp in arm_specs:
                        an = sp["name"]
                        op = sp["pre_op"]
                        if op == "identity":
                            wt = w0
                        elif op == "wt_nrem":
                            wt = apply_wt_from_z(w0, z_wt_cache[float(sp["a_rel"])], float(sp["gamma"]))
                        elif op == "null_unif_frob":
                            require(frob_ratio_maps is not None, "Missing frob_ratio_maps for null_unif_frob")
                            rho = float(frob_ratio_maps[sp["frob_map_key"]][key])  # type: ignore[index]
                            wt = (w0.float() * rho).to(torch.bfloat16)
                        elif op == "null_rand_spd":
                            require(mixer is not None, "Missing mixer for null_rand_spd")
                            lm, a_sc = wt_chol_cache[float(sp["a_rel"])]
                            zr = compute_null_rand_spd_resolvent_term(w0, lm, a_sc, mixer)  # type: ignore[arg-type]
                            wt = apply_wt_from_z(w0, zr, float(sp["gamma"]))
                            del zr
                        elif op == "rem":
                            require(v_rem_map is not None, "Missing v_rem_map")
                            wt = apply_rem_contraction_matrix(
                                w0, v_rem_map[(l_idx, site)], float(sp["eps"]), int(sp["k"])
                            )
                        elif op == "braid_wt_rem":
                            require(v_rem_map is not None, "Missing v_rem_map")
                            w_wt = apply_wt_from_z(w0, z_wt_cache[float(sp["a_rel"])], float(sp["gamma"]))
                            wt = apply_rem_contraction_matrix(
                                w_wt, v_rem_map[(l_idx, site)], float(sp["eps"]), int(sp["k"])
                            )
                            del w_wt
                        elif op == "braid_wt_nullrand":
                            require(v_rand_rem_map is not None, "Missing v_rand_rem_map")
                            w_wt = apply_wt_from_z(w0, z_wt_cache[float(sp["a_rel"])], float(sp["gamma"]))
                            wt = apply_rem_contraction_matrix(
                                w_wt, v_rand_rem_map[(l_idx, site)], float(sp["eps"]), int(sp["k"])
                            )
                            del w_wt
                        else:
                            raise RuntimeError(f"Unknown pre_op={op}")
                        site_arm_weights[(an, rel)] = wt
                    del w0, z_wt_cache

                # Quantize BOTH 3-bit and 4-bit in chunks of stack_chunk_arms to cap peak VRAM < 14 GiB
                for bits in (3, 4):
                    for a_start in range(0, len(arm_specs), stack_chunk_arms):
                        sub_specs = arm_specs[a_start : a_start + stack_chunk_arms]
                        arm_mats: list[tuple[str, str, torch.Tensor]] = []
                        row_slices: list[tuple[int, int]] = []
                        cursor = 0
                        for sp in sub_specs:
                            an = sp["name"]
                            for rel in rels:
                                wt = site_arm_weights[(an, rel)]
                                r_cnt = int(wt.shape[0])
                                arm_mats.append((an, rel, wt))
                                row_slices.append((cursor, cursor + r_cnt))
                                cursor += r_cnt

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
                        pc_secs += time.monotonic() - t_pc0
                        del w_stack

                        t_drq0 = time.monotonic()
                        for (an, rel, wt), (r0, r1) in zip(arm_mats, row_slices):
                            key = f"layers.{l_idx}.{rel}"
                            q_pc = q_stack[r0:r1].contiguous()
                            sc = sc_stack[r0:r1].contiguous()
                            q_drq, dstats = drq_refine_symmetric(
                                w=wt,
                                q_init=q_pc,
                                scales=sc,
                                h_norm=h_norm,
                                l_c_inv=l_c_inv,
                                bits=bits,
                                group_size=group_size,
                                alpha=drq_alpha,
                                max_rounds=drq_rounds,
                                max_cal_inc=drq_max_cal_inc,
                            )
                            layer_packed[(an, bits)][key] = pack_symmetric_quant_tensor(
                                q_drq, sc, bits=bits, group_size=group_size
                            )

                            agg = drq_agg[an][bits]
                            if dstats["accepted_rounds"] > 0:
                                agg["n_improved"] += 1
                            agg["cal_deltas"].append(dstats["cal_mse_rel_delta"])
                            agg["lam_deltas"].append(dstats["rayleigh_lmax_rel_delta"])
                            agg["obj_deltas"].append(dstats["drq_obj_rel_delta"])
                            agg["rows_updated"] += int(dstats["rows_updated"])
                            del q_pc, sc, q_drq
                        drq_secs += time.monotonic() - t_drq0
                        del arm_mats, q_stack, sc_stack

                del site_arm_weights
            del chol, h_norm, l_c_inv, wt_chol_cache, mixer
            torch.cuda.empty_cache()

        # Spill this layer's packed 3-bit and 4-bit tensors immediately to NVMe (0 persistent RAM!)
        for sp in arm_specs:
            an = sp["name"]
            torch.save(layer_packed.pop((an, 3)), packed_3b_dirs[an] / f"layer_{l_idx:02d}.pt")
            torch.save(layer_packed.pop((an, 4)), packed_4b_dirs[an] / f"layer_{l_idx:02d}.pt")
        del layer_packed, h_bundle
        if (l_idx + 1) % 6 == 0 or l_idx == num_phys - 1:
            log(
                f"PC-WSC+DRQ (3b+4b, {len(arm_specs)} arms) progress: layer {l_idx + 1}/{num_phys} | "
                f"HostMemAvail={get_host_mem_available_gib():.2f} GiB"
            )

    gc.collect()

    total_secs = round(time.monotonic() - t0, 2)
    summary: dict[str, Any] = {
        "total_quant_secs": total_secs,
        "chol_and_inv_secs": round(chol_secs, 2),
        "pcwsc_transposed_secs": round(pc_secs, 2),
        "drq_gemm_secs": round(drq_secs, 2),
        "per_arm_drq_stats": {},
    }
    for sp in arm_specs:
        an = sp["name"]
        summary["per_arm_drq_stats"][an] = {}
        for b in (3, 4):
            agg = drq_agg[an][b]
            summary["per_arm_drq_stats"][an][f"{b}b"] = {
                "n_matrices_improved": agg["n_improved"],
                "mean_cal_mse_rel_delta": round(float(np.mean(agg["cal_deltas"])), 6),
                "mean_rayleigh_lmax_rel_delta": round(float(np.mean(agg["lam_deltas"])), 6),
                "mean_drq_obj_rel_delta": round(float(np.mean(agg["obj_deltas"])), 6),
                "total_rows_updated": agg["rows_updated"],
            }
    log(
        f"Multi-arm PC-WSC+DRQ ({len(arm_specs)} arms x 3b/4b) COMPLETE in {total_secs:.1f}s "
        f"(chol={chol_secs:.1f}s, pcwsc={pc_secs:.1f}s, drq={drq_secs:.1f}s)"
    )
    return packed_3b_dirs, packed_4b_dirs, summary


# ---------------------------------------------------------------------------
# CPU Self-Test Mode (Zero Weights Loaded, R4 3x -I Parity Check)
# ---------------------------------------------------------------------------


def _pcwsc_reference_untransposed(
    w: torch.Tensor, chol: torch.Tensor, bits: int = 3, group_size: int = 128
) -> tuple[torch.Tensor, torch.Tensor]:
    """Reference non-transposed PC-WSC loop used solely in CPU self-test parity verification."""
    orig_dtype = w.dtype
    wf = w.detach().float().clone()
    rows, cols = wf.shape
    qmax = float((1 << (bits - 1)) - 1)
    q_out = torch.empty_like(wf)
    scales = torch.empty((rows, cols // group_size), dtype=torch.float32, device=w.device)
    for i1 in range(0, cols, group_size):
        i2 = min(i1 + group_size, cols)
        cnt = i2 - i1
        w_blk = wf[:, i1:i2].clone()
        q_blk = torch.empty_like(w_blk)
        err_blk = torch.empty_like(w_blk)
        hinv_blk = chol[i1:i2, i1:i2]
        hinv_diag_list = torch.diagonal(hinv_blk).detach().cpu().tolist()
        sc = (
            (w_blk.abs().amax(dim=-1) / qmax).clamp_min(1e-8).to(torch.float16).float().clamp_min(1e-7)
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


def run_cpu_selftest() -> None:
    set_all_seeds(42)
    m, d = 64, 256
    u_mat, _ = torch.linalg.qr(torch.randn(d, d))
    eig = torch.arange(1, d + 1, dtype=torch.float32).pow(-1.8)
    eig = eig / eig.mean()
    h_joint = (u_mat * eig.unsqueeze(0)) @ u_mat.t()
    w1 = torch.randn(m, d, dtype=torch.bfloat16) * 0.05
    w2 = torch.randn(m, d, dtype=torch.bfloat16) * 0.05

    # 1. Exact WT-NREM Cholesky vs direct matrix inverse (fp32 pre-cast) + AM-GM bound verification
    a_rel_t = 0.05
    gamma_t = 0.50
    l_wt, a_sc, _md, _f64 = build_wt_cholesky(h_joint, a_rel=a_rel_t)
    z_wt = compute_wt_resolvent_term(w1, l_wt, a_sc)
    w_wt_f32 = w1.float() - (1.0 - gamma_t) * z_wt
    w_wt = apply_wt_from_z(w1, z_wt, gamma=gamma_t)
    w_wt_direct_f32 = w1.float() @ (
        torch.eye(d) - (1.0 - gamma_t) * a_sc * torch.linalg.inv(h_joint + a_sc * torch.eye(d))
    )
    wt_direct_err = float((w_wt_f32 - w_wt_direct_f32).abs().max().item())
    require(wt_direct_err < 1e-5, f"WT-NREM Cholesky vs direct inv fp32 err: {wt_direct_err}")
    require(w_wt.dtype == torch.bfloat16, f"Expected bfloat16 output, got {w_wt.dtype}")
    bf16_round_err = float((w_wt.float() - w_wt_f32).abs().max().item())
    require(bf16_round_err < 5e-4, f"WT-NREM bf16 rounding err too large: {bf16_round_err}")

    dw = w_wt_f32 - w1.float()
    emp_h_dist = float(torch.sum((dw @ h_joint) * dw).double().item()) / float(torch.sum(w1.float() ** 2).double().item())
    theo_amgm = ((1.0 - gamma_t) ** 2) * a_sc / 4.0
    amgm_ratio = emp_h_dist / theo_amgm
    require(amgm_ratio <= 1.0001, f"AM-GM cap violated in selftest: {amgm_ratio}")

    # 2. OrthogonalMixer exact orthogonality & isospectral null_rand_spd identity
    mixer = OrthogonalMixer(d, seed_int=777, device=torch.device("cpu"), block_size=64)
    q_exp = mixer.apply_right(torch.eye(d))
    orth_q_err = float((q_exp.t() @ q_exp - torch.eye(d)).abs().max().item())
    require(orth_q_err < 1e-5, f"OrthogonalMixer Q^T Q != I: {orth_q_err}")
    z_rand_fast = compute_null_rand_spd_resolvent_term(w1, l_wt, a_sc, mixer)
    h_rand = q_exp @ h_joint @ q_exp.t()
    z_rand_direct = a_sc * (w1.float() @ torch.linalg.inv(h_rand + a_sc * torch.eye(d)))
    rand_spd_err = float((z_rand_fast - z_rand_direct).abs().max().item())
    require(rand_spd_err < 1e-4, f"Isospectral null_rand_spd identity err: {rand_spd_err}")

    # 3. Fast randomized U_T (oversample=0, zero eigh) + fast V_REM vs direct eigh(P_perp H_REM P_perp)
    u_t, tr_cap = compute_fast_protected_subspace(h_joint, rank=96, seed_int=101, n_iter=2, oversample=0)
    require(tr_cap > 0.90, f"Protected subspace trace capture too low: {tr_cap}")
    u_rem_rot, _ = torch.linalg.qr(torch.randn(d, d))
    rem_s = torch.arange(1, d + 1, dtype=torch.float32).pow(-0.8)
    x2 = (torch.randn(192, d) * rem_s.unsqueeze(0)) @ u_rem_rot.t()
    res_rem = compute_fast_rem_subspace_from_activations(x2, u_t, h_joint, max_k=32, null_seed=555, n_iter=6, oversample=48)
    require(res_rem["k_eff"] == 32, f"Expected k_eff=32, got {res_rem['k_eff']}")
    require(res_rem["v_rem_orth_leak"] < 1e-5, f"REM orth leak {res_rem['v_rem_orth_leak']}")
    require(res_rem["v_rand_rem_orth_leak"] < 1e-5, f"REM null orth leak {res_rem['v_rand_rem_orth_leak']}")
    require(res_rem["v_rem_gram_err"] < 1e-5, f"REM gram err {res_rem['v_rem_gram_err']}")
    require(
        res_rem["cal_energy_leak_rem"] < res_rem["cal_energy_leak_rand_raw"],
        "Expected protected V_REM to leak less calibration energy than unconstrained rand_raw",
    )

    x2_c = x2 - x2.mean(dim=0, keepdim=True)
    h_rem = (x2_c.t() @ x2_c) / float(x2.shape[0])
    p_perp = torch.eye(d) - u_t @ u_t.t()
    h_tilde = 0.5 * ((p_perp @ h_rem @ p_perp) + (p_perp @ h_rem @ p_perp).t())
    lam_direct = torch.flip(torch.linalg.eigvalsh(h_tilde), dims=[0]).clamp_min(0.0)
    v_rem = res_rem["v_rem"]
    rayleigh_vals = torch.diagonal(v_rem.t() @ h_tilde @ v_rem)
    rem_lam_err = float((rayleigh_vals - lam_direct[:32]).abs().max().item())
    require(rem_lam_err < 1e-4, f"Fast REM vs direct eigh Rayleigh mismatch: {rem_lam_err}")

    # 4. Transposed PC-WSC parity + GEMM DRQ parity + Lossless 4-bit packing parity
    chol, damp = build_pcwsc_chol(h_joint, a_rel=0.15)
    require(chol is not None and damp > 0.0, "PC-WSC chol failed")
    q_tr, sc_tr = pcwsc_symmetric_from_chol(w1, chol, bits=3, group_size=128, block_size=128)
    q_ref, sc_ref = _pcwsc_reference_untransposed(w1, chol, bits=3, group_size=128)
    trans_err = max(
        float((q_tr.float() - q_ref.float()).abs().max().item()),
        float((sc_tr - sc_ref).abs().max().item()),
    )
    require(trans_err < 1e-6, f"Transposed PC-WSC parity err: {trans_err}")

    h_n, l_c, l_c_inv = build_tikhonov_factor_and_inv(h_joint, beta=0.10)
    d0 = q_tr.float() - w1.float()
    lam_g, u_g = worst_direction_rayleigh_gemm(d0, l_c_inv, n_iter=15)
    # Direct solve_triangular cross-check
    z_chk = torch.ones((d, 1), dtype=torch.float32)
    z_chk = z_chk / z_chk.norm()
    for _ in range(15):
        u_s = torch.linalg.solve_triangular(l_c.t(), z_chk, upper=True)
        p_s = d0 @ u_s
        p_s = p_s / p_s.norm().clamp_min(1e-12)
        z_chk = torch.linalg.solve_triangular(l_c, d0.t() @ p_s, upper=False)
        z_chk = z_chk / z_chk.norm().clamp_min(1e-12)
    u_s = torch.linalg.solve_triangular(l_c.t(), z_chk, upper=True).squeeze(1)
    lam_s = float(torch.dot(d0 @ u_s, d0 @ u_s).item())
    gemm_drq_err = abs(lam_g - lam_s)
    require(gemm_drq_err < 1e-5, f"GEMM Rayleigh vs solve_triangular err: {gemm_drq_err}")

    q_drq3, drq_st3 = drq_refine_symmetric(w1, q_tr, sc_tr, h_n, l_c_inv, bits=3, group_size=128, alpha=0.30, max_rounds=3)
    require(drq_st3["drq_obj_final"] <= drq_st3["drq_obj_init"] + 1e-9, "DRQ 3b monotonic descent failed")

    # Lossless 4-bit packing test for BOTH 3-bit and 4-bit
    p3, s3 = pack_symmetric_quant_tensor(q_drq3, sc_tr, bits=3, group_size=128)
    u3 = unpack_symmetric_quant_tensor(p3, s3, group_size=128, device=torch.device("cpu"), dtype=torch.bfloat16)
    pack3_err = float((u3.float() - q_drq3.float()).abs().max().item())
    require(pack3_err == 0.0, f"Lossless 3-bit pack err: {pack3_err}")

    q4, sc4 = pcwsc_symmetric_from_chol(w2, chol, bits=4, group_size=128, block_size=128)
    q_drq4, _ = drq_refine_symmetric(w2, q4, sc4, h_n, l_c_inv, bits=4, group_size=128, alpha=0.30, max_rounds=3)
    p4, s4 = pack_symmetric_quant_tensor(q_drq4, sc4, bits=4, group_size=128)
    u4 = unpack_symmetric_quant_tensor(p4, s4, group_size=128, device=torch.device("cpu"), dtype=torch.bfloat16)
    pack4_err = float((u4.float() - q_drq4.float()).abs().max().item())
    require(pack4_err == 0.0, f"Lossless 4-bit pack err: {pack4_err}")

    # 5. Scorer + neutral receipt guard check
    for item in EXACT_CHECK_PROMPTS:
        ok, _ = score_exact_answer(item["expected"], item["expected"], item["kind"])
        require(ok, f"Scorer self-check failed on {item['id']}")

    with tempfile.TemporaryDirectory() as td:
        clean_path = Path(td) / "clean.json"
        sha = write_sealed_json(clean_path, {"benchmark": "sleep_part2_selftest", "ok": True})
        loaded = json.loads(clean_path.read_text(encoding="utf-8"))
        require(loaded["receipt_sha256"] == sha, "Self-hash mismatch")

        bad_samples = (
            "/" + "mnt/foo",
            "/" + "home/user",
            "LPI" + "-59",
            "lpi" + "59_test",
            "EXP" + "-1",
            "SOP" + "-13",
            "S12" + "9",
        )
        for bad_val in bad_samples:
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
                "wt_direct_inv_max_err": round(wt_direct_err, 8),
                "am_gm_emp_over_theo_ratio": round(amgm_ratio, 6),
                "orth_mixer_qtq_err": round(orth_q_err, 8),
                "null_rand_spd_identity_err": round(rand_spd_err, 8),
                "fast_ut_trace_cap": round(tr_cap, 6),
                "fast_rem_lam_max_err": round(rem_lam_err, 8),
                "rem_orth_leak": round(res_rem["v_rem_orth_leak"], 8),
                "transposed_pcwsc_max_err": round(trans_err, 8),
                "gemm_drq_rayleigh_err": round(gemm_drq_err, 8),
                "pack3_lossless_err": pack3_err,
                "pack4_lossless_err": pack4_err,
                "neutral_receipt_guard": "PASS",
            },
            indent=2,
            sort_keys=True,
        )
    )


# ---------------------------------------------------------------------------
# Main Live-GPU Part-2 Orchestration
# ---------------------------------------------------------------------------


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Nanbeige4.3-3B Smooth WT-NREM, REM Overdose Cliff, & Braid Benchmark (Part 2)"
    )
    parser.add_argument("--out-dir", type=str, default="/tmp/sleep_part2_receipts")
    parser.add_argument("--work-dir", type=str, default="/tmp/sleep_part2_work")
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--calib-chunks", type=int, default=32)
    parser.add_argument("--eval-chunks", type=int, default=32)
    parser.add_argument("--d3-chunks", type=int, default=8)
    parser.add_argument("--seq-len", type=int, default=512)
    parser.add_argument("--dream-seq-len", type=int, default=256)
    parser.add_argument("--group-size", type=int, default=128)
    parser.add_argument("--pcwsc-a-rel", type=float, default=0.15)
    parser.add_argument("--drq-alpha", type=float, default=0.30)
    parser.add_argument("--drq-beta", type=float, default=0.10)
    parser.add_argument("--drq-rounds", type=int, default=3)
    parser.add_argument("--drq-max-cal-inc", type=float, default=0.03)
    parser.add_argument("--prereg-sha256", type=str, default="")
    parser.add_argument("--cpu-selftest", action="store_true")
    args = parser.parse_args()

    if args.cpu_selftest:
        run_cpu_selftest()
        return

    set_all_seeds(args.seed)
    require(torch.cuda.is_available(), "CUDA GPU is required for live-GPU benchmark")
    device = torch.device("cuda:0")
    torch.cuda.set_device(device)
    _ = torch.empty(1, device=device)
    torch.cuda.reset_peak_memory_stats(device)

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    work_dir = Path(args.work_dir)
    work_dir.mkdir(parents=True, exist_ok=True)
    hessian_dir = work_dir / "hessians"
    orig_disk_fallback = work_dir / "orig_decoder_weights"
    packed_p1_dir = work_dir / "packed_p1"
    packed_p3_dir = work_dir / "packed_p3"

    script_sha = sha256_file(Path(__file__).resolve())
    nvml_mon = NVMLPowerMonitor(device_index=0, sample_hz=10.0)
    nvml_mon.start()

    import transformers

    meta_common = {
        "benchmark": "nanbeige43_3b_wt_nrem_rem_overdose_braid_part2",
        "model_id": MODEL_ID,
        "model_license": "apache-2.0",
        "seed": int(args.seed),
        "script_sha256": script_sha,
        "prereg_sha256": str(args.prereg_sha256),
        "torch_version": str(torch.__version__),
        "transformers_version": str(transformers.__version__),
        "cuda_version": str(torch.version.cuda),
        "group_size": int(args.group_size),
        "pcwsc_a_rel": float(args.pcwsc_a_rel),
        "drq_alpha": float(args.drq_alpha),
        "drq_beta": float(args.drq_beta),
        "drq_rounds": int(args.drq_rounds),
        "drq_max_cal_inc": float(args.drq_max_cal_inc),
    }

    # =========================================================================
    # STAGE P0: Baseline Parity & Fast Dual-Loop Hessians / REM Subspace Prep
    # =========================================================================
    log(f"=== STAGE P0: Loading {MODEL_ID} (transformers={transformers.__version__}, torch={torch.__version__}) ===")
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
        batch_size=1,
    )
    require(ref_h_loop2 is not None and d3_ref_bundle is not None, "Failed to capture BF16 ref states")
    ref_d3_states = d3_ref_bundle["ref_states"]
    bf16_holonomy = float(d3_ref_bundle["bf16_holonomy_loop_delta_ratio"])

    # Self-verifying batched WT2 parity check (4 chunks bs=4 vs exact bs=1 reference)
    probe_m4, _, _ = eval_wt2_with_exact_kld(
        model=model,
        eval_chunks=eval_chunks[:4],
        nvml_mon=nvml_mon,
        device=device,
        ref_h_loop2=ref_h_loop2[:4],
        capture_ref_h=False,
        capture_d3_count=0,
        batch_size=4,
    )
    eval_bs = 4 if (probe_m4["wt2_kld_vs_bf16"] < 5e-4 and probe_m4["top1_match_vs_bf16"] >= 0.999) else 1
    log(
        f"Batched WT2 parity probe (bs=4 vs bs=1): KLD={probe_m4['wt2_kld_vs_bf16']:.6f}, "
        f"Top1={probe_m4['top1_match_vs_bf16']:.6f} -> using eval_bs={eval_bs}"
    )

    prompts_bf16 = eval_exact_check_prompts(
        model=model, tokenizer=tokenizer, nvml_mon=nvml_mon, device=device, use_cache=use_cache_gen, batch_size=1
    )

    # Self-verifying batched 16-prompt parity probe (bs=16 -> bs=4 -> bs=1 fallback)
    prompt_bs = 1
    prompt_probe_info: dict[str, Any] = {"tested_bs": [], "verified_bs": 1}
    for cand_bs in (16, 4):
        try:
            probe_pr = eval_exact_check_prompts(
                model=model,
                tokenizer=tokenizer,
                nvml_mon=nvml_mon,
                device=device,
                use_cache=use_cache_gen,
                batch_size=cand_bs,
            )
            exact_items = (
                probe_pr["n_correct"] == prompts_bf16["n_correct"]
                and all(
                    a["correct"] == b["correct"] and a["extracted"] == b["extracted"]
                    for a, b in zip(probe_pr["items"], prompts_bf16["items"])
                )
            )
            prompt_probe_info["tested_bs"].append(
                {"bs": cand_bs, "n_correct": probe_pr["n_correct"], "exact_16_of_16_match": exact_items}
            )
            if exact_items:
                prompt_bs = cand_bs
                prompt_probe_info["verified_bs"] = cand_bs
                break
        except Exception as exc:
            prompt_probe_info["tested_bs"].append({"bs": cand_bs, "error": f"{type(exc).__name__}: {exc}"})
    log(f"Batched prompt parity probe -> using prompt_bs={prompt_bs} ({prompt_probe_info['tested_bs']})")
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
    bf16_dream = eval_dream_and_adv_sensitivity(model, dream_bundle, nvml_mon, device)
    bf16_dream_amp = float(bf16_dream["dream_amplification_norm"])
    bf16_adv_amp = float(bf16_dream["adv_pert_l2_over_l1_prenorm"])

    bf16_ppl_diff = abs(wt2_bf16["wt2_ppl"] - REF_BF16_WT2_PPL)
    bf16_hol_diff = abs(bf16_holonomy - REF_BF16_HOLONOMY_RATIO)
    bf16_dream_diff = abs(bf16_dream_amp - REF_BF16_DREAM_AMP)
    bf16_adv_diff = abs(bf16_adv_amp - REF_BF16_ADV_AMP)
    bf16_parity_ok = bool(
        bf16_ppl_diff < 0.02
        and prompts_bf16["n_correct"] == REF_BF16_PROMPTS_CORRECT
        and bf16_hol_diff < 0.005
        and bf16_dream_diff < 0.005
        and bf16_adv_diff < 0.005
    )
    require(
        bf16_parity_ok,
        f"BF16 parity FAILED: ppl={wt2_bf16['wt2_ppl']}, prompts={prompts_bf16['n_correct']}, "
        f"hol={bf16_holonomy}, dream={bf16_dream_amp}, adv={bf16_adv_amp}",
    )
    log(
        f"BF16 PARITY PASS: WT2 PPL={wt2_bf16['wt2_ppl']:.4f} | Prompts={prompts_bf16['n_correct']}/16 | "
        f"Hol={bf16_holonomy:.6f} | DreamAmp={bf16_dream_amp:.6f} | AdvAmp={bf16_adv_amp:.6f} | "
        f"global_max_abs={bf16_wstats['global_max_abs']:.6f}"
    )

    v_rem_map, v_rand_rem_map, v_rand_raw_map, p0b_summary = compute_fast_hessians_and_rem_all_layers(
        model=model,
        calib_chunks=calib_chunks,
        dream_bundle=dream_bundle,
        nvml_mon=nvml_mon,
        device=device,
        hessian_dir=hessian_dir,
        seed=args.seed,
        a_rel_parity=args.pcwsc_a_rel,
        max_k=64,
        layers_per_chunk=4,
        calib_batch_size=eval_bs,
    )

    bpw_table = {
        "bf16": compute_effective_bpw(model, 16.0, 16.0, args.group_size),
        "int4_g128": compute_effective_bpw(model, 4.0, 4.0, args.group_size),
        "int3_g128": compute_effective_bpw(model, 3.0, 3.0, args.group_size),
    }

    p0_payload = {
        **meta_common,
        "stage": "P0_baseline_and_fast_hessian_rem_prep",
        "ts_utc": utc_now_iso(),
        "elapsed_secs": elapsed_secs(),
        "load_secs": load_secs,
        "weights_sha256_before": weights_sha256_before,
        "calib_tokens_sha256": calib_sha,
        "eval_tokens_sha256": eval_sha,
        "weights_snapshot_storage_mode": orig_snap.storage_mode,
        "eval_batch_size_verified": eval_bs,
        "batched_eval_probe_bs4": probe_m4,
        "prompt_batch_size_verified": prompt_bs,
        "prompt_batch_probe": prompt_probe_info,
        "effective_bpw_table": bpw_table,
        "bf16_parity_pass": bf16_parity_ok,
        "bf16_parity_diffs": {
            "wt2_ppl_abs_diff": round(bf16_ppl_diff, 6),
            "holonomy_abs_diff": round(bf16_hol_diff, 6),
            "dream_amp_abs_diff": round(bf16_dream_diff, 6),
            "adv_amp_abs_diff": round(bf16_adv_diff, 6),
        },
        "bf16_baseline": {
            "wt2_val": wt2_bf16,
            "prompts_16": prompts_bf16,
            "weight_stats": bf16_wstats,
            "bf16_holonomy_loop_delta_ratio": bf16_holonomy,
            "dream_and_adv": bf16_dream,
        },
        "fast_hessian_and_rem": p0b_summary,
        "nvml_telemetry": nvml_mon.snapshot(),
    }
    p0_sha = write_sealed_json(out_dir / "stage_p0_baseline.json", p0_payload)
    log(f"FLUSHED stage_p0_baseline.json (sha={p0_sha[:12]}) at +{elapsed_secs():.1f}s")

    # =========================================================================
    # STAGE P1: Smooth Woodbury-Tikhonov WT-NREM vs Gibbs Ringing & Quantization
    # =========================================================================
    log("=== STAGE P1a: Smooth WT-NREM BF16 Grid (5 a_rel x 2 gamma) & Gibbs Ringing Check ===")
    p1a_grid: dict[str, Any] = {}
    p1a_frob_maps: dict[str, dict[str, float]] = {}
    p1a_amgm_by_arel: dict[str, Any] = {}

    for a_rel in WT_AREL_GRID:
        states_pair, frob_pair, amgm_info = build_wt_pair_for_arel(
            model=model,
            orig_snap=orig_snap,
            hessian_dir=hessian_dir,
            device=device,
            a_rel=a_rel,
            gammas=WT_GAMMA_GRID,
        )
        p1a_amgm_by_arel[fmt_arel_key(a_rel)] = amgm_info
        for g in WT_GAMMA_GRID:
            cfg_key = fmt_wt_key(a_rel, g)
            p1a_frob_maps[cfg_key] = frob_pair[g]
            load_bf16_state_to_model(model, states_pair.pop(g))
            wstats = measure_decoder_weight_stats(
                model, group_size=args.group_size, ref_total_frob=bf16_frob_ref, ref_mean_group_max=bf16_gmax_ref
            )
            wt2_m, _, _ = eval_wt2_with_exact_kld(
                model, eval_chunks, nvml_mon, device, ref_h_loop2=ref_h_loop2, batch_size=eval_bs
            )
            pr_m = eval_exact_check_prompts(
                model, tokenizer, nvml_mon, device, use_cache=use_cache_gen, batch_size=prompt_bs
            )
            amgm_g = amgm_info["by_gamma"][f"{g:.2f}"]
            gibbs_ok = bool(wstats["global_max_abs"] <= 1.45)
            p1a_grid[cfg_key] = {
                "a_rel": float(a_rel),
                "gamma": float(g),
                "wt2_val": wt2_m,
                "prompts_16": pr_m,
                "weight_stats": wstats,
                "gibbs_ringing_eliminated": gibbs_ok,
                "gibbs_max_abs_vs_bf16_delta": round(wstats["global_max_abs"] - bf16_wstats["global_max_abs"], 6),
                "am_gm_cap": amgm_g,
            }
            log(
                f"P1a {cfg_key}: PPL={wt2_m['wt2_ppl']:.4f} KLD={wt2_m['wt2_kld_vs_bf16']:.5f} "
                f"Prompts={pr_m['n_correct']}/16 max_abs={wstats['global_max_abs']:.4f} "
                f"(gibbs_ok={gibbs_ok}) g128={wstats['mean_group128_max_abs']:.5f} "
                f"frob_r={wstats['frob_ratio_vs_bf16']:.4f} amgm_max_r={amgm_g['max_emp_over_theo_ratio']:.4f}"
            )
        del states_pair
        gc.collect()

    # Deterministic preregistered selection of wt_safe_1, wt_safe_2, wt_aggr
    all_keys = list(p1a_grid.keys())
    safe_keys = [k for k in all_keys if p1a_grid[k]["wt2_val"]["wt2_kld_vs_bf16"] <= 0.05]
    safe_prompt_keys = [k for k in safe_keys if p1a_grid[k]["prompts_16"]["n_correct"] >= REF_BF16_PROMPTS_CORRECT]

    if safe_prompt_keys:
        wt_safe_1_key = min(
            safe_prompt_keys,
            key=lambda k: (p1a_grid[k]["weight_stats"]["frob_ratio_vs_bf16"], p1a_grid[k]["wt2_val"]["wt2_kld_vs_bf16"]),
        )
    elif safe_keys:
        wt_safe_1_key = min(
            safe_keys,
            key=lambda k: (p1a_grid[k]["weight_stats"]["frob_ratio_vs_bf16"], p1a_grid[k]["wt2_val"]["wt2_kld_vs_bf16"]),
        )
    else:
        wt_safe_1_key = min(all_keys, key=lambda k: p1a_grid[k]["wt2_val"]["wt2_kld_vs_bf16"])

    rem_safe = [k for k in safe_keys if k != wt_safe_1_key]
    rem_safe_diff_a = [k for k in rem_safe if p1a_grid[k]["a_rel"] != p1a_grid[wt_safe_1_key]["a_rel"]]
    if rem_safe_diff_a:
        wt_safe_2_key = min(
            rem_safe_diff_a,
            key=lambda k: (
                p1a_grid[k]["weight_stats"]["frob_ratio_vs_bf16"],
                -p1a_grid[k]["prompts_16"]["n_correct"],
                p1a_grid[k]["wt2_val"]["wt2_kld_vs_bf16"],
            ),
        )
    elif rem_safe:
        wt_safe_2_key = min(
            rem_safe,
            key=lambda k: (
                p1a_grid[k]["weight_stats"]["frob_ratio_vs_bf16"],
                -p1a_grid[k]["prompts_16"]["n_correct"],
                p1a_grid[k]["wt2_val"]["wt2_kld_vs_bf16"],
            ),
        )
    else:
        rem_all = [k for k in all_keys if k != wt_safe_1_key]
        wt_safe_2_key = min(rem_all, key=lambda k: p1a_grid[k]["wt2_val"]["wt2_kld_vs_bf16"])

    chosen_safe_set = {wt_safe_1_key, wt_safe_2_key}
    aggr_pool = [k for k in all_keys if k not in chosen_safe_set]
    aggr_target = fmt_wt_key(1.5e-1, 0.50)
    if aggr_target in aggr_pool and p1a_grid[aggr_target]["wt2_val"]["wt2_kld_vs_bf16"] <= 1.0:
        wt_aggr_key = aggr_target
    else:
        aggr_bounded = [k for k in aggr_pool if p1a_grid[k]["wt2_val"]["wt2_kld_vs_bf16"] <= 1.0]
        use_pool = aggr_bounded if aggr_bounded else aggr_pool
        wt_aggr_key = min(
            use_pool,
            key=lambda k: (p1a_grid[k]["weight_stats"]["frob_ratio_vs_bf16"], p1a_grid[k]["wt2_val"]["wt2_kld_vs_bf16"]),
        )
    require(len({wt_safe_1_key, wt_safe_2_key, wt_aggr_key}) == 3, "Selected WT-NREM configs must be 3 distinct keys")

    selected_wt = {
        "wt_safe_1": {
            "key": wt_safe_1_key,
            "a_rel": p1a_grid[wt_safe_1_key]["a_rel"],
            "gamma": p1a_grid[wt_safe_1_key]["gamma"],
        },
        "wt_safe_2": {
            "key": wt_safe_2_key,
            "a_rel": p1a_grid[wt_safe_2_key]["a_rel"],
            "gamma": p1a_grid[wt_safe_2_key]["gamma"],
        },
        "wt_aggr": {
            "key": wt_aggr_key,
            "a_rel": p1a_grid[wt_aggr_key]["a_rel"],
            "gamma": p1a_grid[wt_aggr_key]["gamma"],
        },
    }
    log(
        f"Selected WT-NREM configs: safe_1={wt_safe_1_key}, safe_2={wt_safe_2_key}, aggr={wt_aggr_key} "
        f"(n_safe_kld_le_0.05={len(safe_keys)}/10)"
    )

    # Evaluate BF16 matched nulls (uniform-Frob & isospectral random-SPD) for wt_safe_1 and wt_aggr
    # Plus capture Dream/Adv & D3 on BF16 wt_safe_1 for complete 2x2 Stage P3 factorial!
    p1a_nulls: dict[str, Any] = {}
    bf16_wt_safe_1_full: dict[str, Any] = {}

    # Cache BF16 states temporarily only one arm at a time during P1a nulls + P1b RTN showdown
    p1b_rtn_3b: dict[str, Any] = {}
    p1b_rtn_4b: dict[str, Any] = {}

    def _eval_rtn_pair_for_current_model(arm_label: str, base_state_cpu: dict[str, torch.Tensor] | None) -> None:
        # 4-bit RTN
        t4 = apply_rtn_inplace(model, bits=4, group_size=args.group_size)
        m4, _, _ = eval_wt2_with_exact_kld(
            model, eval_chunks, nvml_mon, device, ref_h_loop2=ref_h_loop2, batch_size=eval_bs
        )
        p4 = eval_exact_check_prompts(
            model, tokenizer, nvml_mon, device, use_cache=use_cache_gen, batch_size=prompt_bs
        )
        p1b_rtn_4b[arm_label] = {"quant_secs": t4, "wt2_val": m4, "prompts_16": p4}

        # Restore pre-quant state then 3-bit RTN
        if base_state_cpu is None:
            orig_snap.restore_all(model, verify_sha=False)
        else:
            load_bf16_state_to_model(model, base_state_cpu)
        t3 = apply_rtn_inplace(model, bits=3, group_size=args.group_size)
        m3, _, _ = eval_wt2_with_exact_kld(
            model, eval_chunks, nvml_mon, device, ref_h_loop2=ref_h_loop2, batch_size=eval_bs
        )
        p3 = eval_exact_check_prompts(
            model, tokenizer, nvml_mon, device, use_cache=use_cache_gen, batch_size=prompt_bs
        )
        p1b_rtn_3b[arm_label] = {"quant_secs": t3, "wt2_val": m3, "prompts_16": p3}
        log(
            f"P1b RTN [{arm_label}]: 4b PPL={m4['wt2_ppl']:.4f} KLD={m4['wt2_kld_vs_bf16']:.5f} P={p4['n_correct']}/16 | "
            f"3b PPL={m3['wt2_ppl']:.4f} KLD={m3['wt2_kld_vs_bf16']:.5f} P={p3['n_correct']}/16"
        )

    log("=== STAGE P1a-nulls & P1b: BF16 Nulls + 3-bit/4-bit RTN Showdown ===")
    # 1. Base RTN (also verifies Part-1 RTN 4b/3b parity)
    orig_snap.restore_all(model, verify_sha=False)
    _eval_rtn_pair_for_current_model("base", None)

    # 2. WT arms: wt_safe_1 (with extra BF16 D3 + Dream/Adv for P3), wt_safe_2, wt_aggr
    for arm_name in ("wt_safe_1", "wt_safe_2", "wt_aggr"):
        sel = selected_wt[arm_name]
        st_pair, _, _ = build_wt_pair_for_arel(
            model, orig_snap, hessian_dir, device, a_rel=float(sel["a_rel"]), gammas=(float(sel["gamma"]),)
        )
        arm_cpu = st_pair.pop(float(sel["gamma"]))
        load_bf16_state_to_model(model, arm_cpu)
        if arm_name == "wt_safe_1":
            m_d3, _, d3_wt = eval_wt2_with_exact_kld(
                model,
                eval_chunks,
                nvml_mon,
                device,
                ref_h_loop2=ref_h_loop2,
                capture_d3_count=args.d3_chunks,
                ref_d3_states=ref_d3_states,
                batch_size=eval_bs,
            )
            dr_wt = eval_dream_and_adv_sensitivity(model, dream_bundle, nvml_mon, device)
            bf16_wt_safe_1_full = {
                **p1a_grid[sel["key"]],
                "wt2_val_d3_check": m_d3,
                "stage_d3": d3_wt,
                "dream_and_adv": dr_wt,
            }
        _eval_rtn_pair_for_current_model(arm_name, arm_cpu)
        del arm_cpu, st_pair
        gc.collect()

    # 3. Matched BF16 + RTN nulls for wt_safe_1 and wt_aggr
    for tag, target_arm in (("safe1", "wt_safe_1"), ("aggr", "wt_aggr")):
        sel = selected_wt[target_arm]
        # Uniform-Frob null
        u_name = "null_unif_frob" if tag == "safe1" else "null_unif_aggr"
        u_state = build_matched_null_unif_state(model, orig_snap, p1a_frob_maps[sel["key"]])
        load_bf16_state_to_model(model, u_state)
        u_wstats = measure_decoder_weight_stats(
            model, group_size=args.group_size, ref_total_frob=bf16_frob_ref, ref_mean_group_max=bf16_gmax_ref
        )
        u_wt2, _, _ = eval_wt2_with_exact_kld(
            model, eval_chunks, nvml_mon, device, ref_h_loop2=ref_h_loop2, batch_size=eval_bs
        )
        u_pr = eval_exact_check_prompts(
            model, tokenizer, nvml_mon, device, use_cache=use_cache_gen, batch_size=prompt_bs
        )
        p1a_nulls[u_name] = {
            "matched_to": target_arm,
            "matched_key": sel["key"],
            "wt2_val": u_wt2,
            "prompts_16": u_pr,
            "weight_stats": u_wstats,
        }
        log(
            f"P1a {u_name}: PPL={u_wt2['wt2_ppl']:.4f} KLD={u_wt2['wt2_kld_vs_bf16']:.5f} "
            f"Prompts={u_pr['n_correct']}/16 frob_r={u_wstats['frob_ratio_vs_bf16']:.4f}"
        )
        _eval_rtn_pair_for_current_model(u_name, u_state)
        del u_state
        gc.collect()

        # Isospectral random-SPD-resolvent null
        r_name = "null_rand_spd" if tag == "safe1" else "null_rand_spd_aggr"
        r_state = build_matched_null_rand_spd_state(
            model, orig_snap, hessian_dir, device, a_rel=float(sel["a_rel"]), gamma=float(sel["gamma"]), seed=args.seed
        )
        load_bf16_state_to_model(model, r_state)
        r_wstats = measure_decoder_weight_stats(
            model, group_size=args.group_size, ref_total_frob=bf16_frob_ref, ref_mean_group_max=bf16_gmax_ref
        )
        r_wt2, _, _ = eval_wt2_with_exact_kld(
            model, eval_chunks, nvml_mon, device, ref_h_loop2=ref_h_loop2, batch_size=eval_bs
        )
        r_pr = eval_exact_check_prompts(
            model, tokenizer, nvml_mon, device, use_cache=use_cache_gen, batch_size=prompt_bs
        )
        p1a_nulls[r_name] = {
            "matched_to": target_arm,
            "matched_key": sel["key"],
            "a_rel": float(sel["a_rel"]),
            "gamma": float(sel["gamma"]),
            "wt2_val": r_wt2,
            "prompts_16": r_pr,
            "weight_stats": r_wstats,
        }
        log(
            f"P1a {r_name}: PPL={r_wt2['wt2_ppl']:.4f} KLD={r_wt2['wt2_kld_vs_bf16']:.5f} "
            f"Prompts={r_pr['n_correct']}/16 max_abs={r_wstats['global_max_abs']:.4f} "
            f"frob_r={r_wstats['frob_ratio_vs_bf16']:.4f}"
        )
        _eval_rtn_pair_for_current_model(r_name, r_state)
        del r_state
        gc.collect()

    # STAGE P1c: Dual-Loop PC-WSC+DRQ Showdown (3-bit & 4-bit) in ONE layer loop!
    log("=== STAGE P1c: Dual-Loop 3-bit & 4-bit PC-WSC+DRQ Showdown (6 Arms, Single Pass) ===")
    p1c_arm_specs: list[dict[str, Any]] = [
        {"name": "base", "pre_op": "identity"},
        {
            "name": "wt_safe_1",
            "pre_op": "wt_nrem",
            "a_rel": selected_wt["wt_safe_1"]["a_rel"],
            "gamma": selected_wt["wt_safe_1"]["gamma"],
        },
        {
            "name": "wt_safe_2",
            "pre_op": "wt_nrem",
            "a_rel": selected_wt["wt_safe_2"]["a_rel"],
            "gamma": selected_wt["wt_safe_2"]["gamma"],
        },
        {
            "name": "wt_aggr",
            "pre_op": "wt_nrem",
            "a_rel": selected_wt["wt_aggr"]["a_rel"],
            "gamma": selected_wt["wt_aggr"]["gamma"],
        },
        {"name": "null_unif_frob", "pre_op": "null_unif_frob", "frob_map_key": selected_wt["wt_safe_1"]["key"]},
        {
            "name": "null_rand_spd",
            "pre_op": "null_rand_spd",
            "a_rel": selected_wt["wt_safe_1"]["a_rel"],
            "gamma": selected_wt["wt_safe_1"]["gamma"],
        },
    ]

    p1c_3b_dirs, p1c_4b_dirs, p1c_quant_stats = run_multi_arm_pcwsc_drq_both_bits(
        model=model,
        arm_specs=p1c_arm_specs,
        orig_snap=orig_snap,
        hessian_dir=hessian_dir,
        device=device,
        seed=args.seed,
        packed_out_dir=packed_p1_dir,
        frob_ratio_maps=p1a_frob_maps,
        group_size=args.group_size,
        a_rel_pcwsc=args.pcwsc_a_rel,
        drq_alpha=args.drq_alpha,
        drq_beta=args.drq_beta,
        drq_rounds=args.drq_rounds,
        drq_max_cal_inc=args.drq_max_cal_inc,
        stack_chunk_arms=3,
    )

    p1c_3b_results: dict[str, Any] = {}
    p1c_4b_results: dict[str, Any] = {}
    for sp in p1c_arm_specs:
        an = sp["name"]
        need_full = an in ("base", "wt_safe_1")
        # 3-bit eval
        load_packed_model_to_gpu(model, p1c_3b_dirs[an], group_size=args.group_size)
        m3, _, d3_3 = eval_wt2_with_exact_kld(
            model,
            eval_chunks,
            nvml_mon,
            device,
            ref_h_loop2=ref_h_loop2,
            capture_d3_count=args.d3_chunks if need_full else 0,
            ref_d3_states=ref_d3_states if need_full else None,
            batch_size=eval_bs,
        )
        p3 = eval_exact_check_prompts(
            model, tokenizer, nvml_mon, device, use_cache=use_cache_gen, batch_size=prompt_bs
        )
        dr3 = eval_dream_and_adv_sensitivity(model, dream_bundle, nvml_mon, device) if need_full else None
        p1c_3b_results[an] = {
            "wt2_val": m3,
            "prompts_16": p3,
            "stage_d3": d3_3,
            "dream_and_adv": dr3,
            "drq_stats": p1c_quant_stats["per_arm_drq_stats"][an]["3b"],
        }

        # 4-bit eval
        load_packed_model_to_gpu(model, p1c_4b_dirs[an], group_size=args.group_size)
        m4, _, d3_4 = eval_wt2_with_exact_kld(
            model,
            eval_chunks,
            nvml_mon,
            device,
            ref_h_loop2=ref_h_loop2,
            capture_d3_count=args.d3_chunks if need_full else 0,
            ref_d3_states=ref_d3_states if need_full else None,
            batch_size=eval_bs,
        )
        p4 = eval_exact_check_prompts(
            model, tokenizer, nvml_mon, device, use_cache=use_cache_gen, batch_size=prompt_bs
        )
        dr4 = eval_dream_and_adv_sensitivity(model, dream_bundle, nvml_mon, device) if need_full else None
        p1c_4b_results[an] = {
            "wt2_val": m4,
            "prompts_16": p4,
            "stage_d3": d3_4,
            "dream_and_adv": dr4,
            "drq_stats": p1c_quant_stats["per_arm_drq_stats"][an]["4b"],
        }
        log(
            f"P1c PC-WSC+DRQ [{an}]: 3b PPL={m3['wt2_ppl']:.4f} KLD={m3['wt2_kld_vs_bf16']:.5f} P={p3['n_correct']}/16 | "
            f"4b PPL={m4['wt2_ppl']:.4f} KLD={m4['wt2_kld_vs_bf16']:.5f} P={p4['n_correct']}/16"
        )

    shutil.rmtree(packed_p1_dir, ignore_errors=True)
    gc.collect()

    # Stage P1 Gate Evaluation
    gibbs_all_clean = all(v["gibbs_ringing_eliminated"] for v in p1a_grid.values())
    max_wt_global_max = max(v["weight_stats"]["global_max_abs"] for v in p1a_grid.values())
    wt_safe1_kld_bf16 = p1a_grid[wt_safe_1_key]["wt2_val"]["wt2_kld_vs_bf16"]
    best_wt_3b_rtn_kld = min(p1b_rtn_3b[k]["wt2_val"]["wt2_kld_vs_bf16"] for k in ("wt_safe_1", "wt_safe_2", "wt_aggr"))
    best_wt_4b_rtn_kld = min(p1b_rtn_4b[k]["wt2_val"]["wt2_kld_vs_bf16"] for k in ("wt_safe_1", "wt_safe_2", "wt_aggr"))
    best_wt_3b_drq_kld = min(p1c_3b_results[k]["wt2_val"]["wt2_kld_vs_bf16"] for k in ("wt_safe_1", "wt_safe_2", "wt_aggr"))
    best_wt_4b_drq_kld = min(p1c_4b_results[k]["wt2_val"]["wt2_kld_vs_bf16"] for k in ("wt_safe_1", "wt_safe_2", "wt_aggr"))

    p1_gates = {
        "P1a_gibbs_ringing_eliminated_all_10_configs": gibbs_all_clean,
        "P1a_max_global_max_abs_across_grid": round(max_wt_global_max, 6),
        "P1a_bf16_global_max_abs": bf16_wstats["global_max_abs"],
        "P1a_ref_hard_shy_gibbs_max_abs": REF_HARD_SHY_GIBBS_MAX_ABS,
        "P1a_am_gm_bound_verified_all_10_configs": all(v["am_gm_cap"]["am_gm_bound_verified"] for v in p1a_grid.values()),
        "P1a_wt_safe1_beats_null_unif_bf16_kld": bool(
            wt_safe1_kld_bf16 < p1a_nulls["null_unif_frob"]["wt2_val"]["wt2_kld_vs_bf16"]
        ),
        "P1a_wt_safe1_beats_null_rand_spd_bf16_kld": bool(
            wt_safe1_kld_bf16 < p1a_nulls["null_rand_spd"]["wt2_val"]["wt2_kld_vs_bf16"]
        ),
        "P1b_rtn_3b_best_wt_beats_base": bool(best_wt_3b_rtn_kld < p1b_rtn_3b["base"]["wt2_val"]["wt2_kld_vs_bf16"]),
        "P1b_rtn_4b_best_wt_beats_base": bool(best_wt_4b_rtn_kld < p1b_rtn_4b["base"]["wt2_val"]["wt2_kld_vs_bf16"]),
        "P1c_pcwsc_drq_3b_best_wt_beats_base": bool(
            best_wt_3b_drq_kld < p1c_3b_results["base"]["wt2_val"]["wt2_kld_vs_bf16"]
        ),
        "P1c_pcwsc_drq_3b_best_wt_beats_both_nulls": bool(
            best_wt_3b_drq_kld
            < min(
                p1c_3b_results["null_unif_frob"]["wt2_val"]["wt2_kld_vs_bf16"],
                p1c_3b_results["null_rand_spd"]["wt2_val"]["wt2_kld_vs_bf16"],
            )
        ),
        "P1c_pcwsc_drq_4b_best_wt_beats_base": bool(
            best_wt_4b_drq_kld < p1c_4b_results["base"]["wt2_val"]["wt2_kld_vs_bf16"]
        ),
        "P1c_base_parity_3b_kld_diff": round(
            abs(p1c_3b_results["base"]["wt2_val"]["wt2_kld_vs_bf16"] - REF_PCWSC_DRQ_3B_KLD), 6
        ),
        "P1c_base_parity_4b_kld_diff": round(
            abs(p1c_4b_results["base"]["wt2_val"]["wt2_kld_vs_bf16"] - REF_PCWSC_DRQ_4B_KLD), 6
        ),
    }

    p1_payload = {
        **meta_common,
        "stage": "P1_wt_nrem_gibbs_and_quantization",
        "ts_utc": utc_now_iso(),
        "elapsed_secs": elapsed_secs(),
        "selected_wt_configs": selected_wt,
        "p1a_bf16_grid": p1a_grid,
        "p1a_am_gm_summary_by_arel": p1a_amgm_by_arel,
        "p1a_bf16_nulls": p1a_nulls,
        "p1a_bf16_wt_safe_1_full": bf16_wt_safe_1_full,
        "p1b_rtn_3b": p1b_rtn_3b,
        "p1b_rtn_4b": p1b_rtn_4b,
        "p1c_quant_timing_and_drq": p1c_quant_stats,
        "p1c_pcwsc_drq_3b": p1c_3b_results,
        "p1c_pcwsc_drq_4b": p1c_4b_results,
        "p1_gates": p1_gates,
        "nvml_telemetry": nvml_mon.snapshot(),
    }
    p1_sha = write_sealed_json(out_dir / "stage_p1_wt_nrem.json", p1_payload)
    log(f"FLUSHED stage_p1_wt_nrem.json (sha={p1_sha[:12]}) at +{elapsed_secs():.1f}s | gates={p1_gates}")

    # =========================================================================
    # STAGE P2: REM Anti-Hebbian Unlearning + Live Overdose Cliff
    # =========================================================================
    log("=== STAGE P2: REM Anti-Hebbian Unlearning Dose Ladder (k=64, k=16) & Matched Nulls ===")

    def _eval_rem_arm(
        label: str, v_map: dict[tuple[int, str], torch.Tensor], k_val: int, eps_val: float
    ) -> dict[str, Any]:
        t_tr = transform_model_rem_inplace(model, orig_snap, v_map, device, eps=eps_val, k=k_val)
        wstats = measure_decoder_weight_stats(
            model, group_size=args.group_size, ref_total_frob=bf16_frob_ref, ref_mean_group_max=bf16_gmax_ref
        )
        wt2_m, _, d3_m = eval_wt2_with_exact_kld(
            model,
            eval_chunks,
            nvml_mon,
            device,
            ref_h_loop2=ref_h_loop2,
            capture_d3_count=args.d3_chunks,
            ref_d3_states=ref_d3_states,
            batch_size=eval_bs,
        )
        pr_m = eval_exact_check_prompts(
            model, tokenizer, nvml_mon, device, use_cache=use_cache_gen, batch_size=prompt_bs
        )
        dr_m = eval_dream_and_adv_sensitivity(model, dream_bundle, nvml_mon, device)
        d_amp = float(dr_m["dream_amplification_norm"])
        a_amp = float(dr_m["adv_pert_l2_over_l1_prenorm"])
        d_drop = (bf16_dream_amp - d_amp) / max(bf16_dream_amp, 1e-12)
        a_drop = (bf16_adv_amp - a_amp) / max(bf16_adv_amp, 1e-12)
        kld_v = float(wt2_m["wt2_kld_vs_bf16"])
        hol_v = float(d3_m["holonomy_loop_delta_ratio"]) if d3_m is not None else 0.0
        rec = {
            "label": label,
            "k": int(k_val),
            "eps": float(eps_val),
            "transform_secs": t_tr,
            "wt2_val": wt2_m,
            "prompts_16": pr_m,
            "stage_d3": d3_m,
            "dream_and_adv": dr_m,
            "weight_stats": wstats,
            "dream_amp_rel_drop": round(d_drop, 6),
            "adv_amp_rel_drop": round(a_drop, 6),
            "max_offmanifold_rel_drop": round(max(d_drop, a_drop), 6),
            "holonomy_loop_delta_ratio": round(hol_v, 6),
            "dream_drop_per_kld": round(d_drop / max(kld_v, 1e-5), 4),
            "max_drop_per_kld": round(max(d_drop, a_drop) / max(kld_v, 1e-5), 4),
        }
        log(
            f"P2 [{label}] k={k_val} eps={eps_val:.2f}: DreamAmp={d_amp:.4f} ({d_drop*100:+.1f}%) "
            f"AdvAmp={a_amp:.4f} ({a_drop*100:+.1f}%) Hol={hol_v:.4f} "
            f"PPL={wt2_m['wt2_ppl']:.4f} KLD={kld_v:.5f} Top1={wt2_m['top1_match_vs_bf16']:.4f} P={pr_m['n_correct']}/16"
        )
        return rec

    p2_k64: dict[str, Any] = {}
    for eps in REM_EPS_LADDER_K64:
        ek = f"eps_{eps:.2f}"
        p2_k64[ek] = _eval_rem_arm(f"rem_k64_{ek}", v_rem_map, 64, eps)

    p2_k16: dict[str, Any] = {}
    for eps in REM_EPS_LADDER_K16:
        ek = f"eps_{eps:.2f}"
        p2_k16[ek] = _eval_rem_arm(f"rem_k16_{ek}", v_rem_map, 16, eps)

    # Deterministic selection of therapeutic best eps* in (0, 1.0] at k=64
    ther_pool = [
        (eps, p2_k64[f"eps_{eps:.2f}"]) for eps in REM_EPS_LADDER_K64 if 0.0 < eps <= 1.0
    ]
    ther_strict = [
        (eps, rec)
        for eps, rec in ther_pool
        if rec["wt2_val"]["wt2_kld_vs_bf16"] <= 0.05 and rec["prompts_16"]["n_correct"] >= REF_BF16_PROMPTS_CORRECT
    ]
    if ther_strict:
        best_rem_eps, best_rem_rec = max(
            ther_strict,
            key=lambda x: (
                x[1]["max_offmanifold_rel_drop"],
                x[1]["dream_amp_rel_drop"],
                -x[1]["wt2_val"]["wt2_kld_vs_bf16"],
            ),
        )
    else:
        ther_kld_ok = [(eps, rec) for eps, rec in ther_pool if rec["wt2_val"]["wt2_kld_vs_bf16"] <= 0.05]
        if ther_kld_ok:
            best_rem_eps, best_rem_rec = max(
                ther_kld_ok,
                key=lambda x: (x[1]["prompts_16"]["n_correct"], x[1]["max_offmanifold_rel_drop"]),
            )
        else:
            best_rem_eps, best_rem_rec = min(ther_pool, key=lambda x: x[1]["wt2_val"]["wt2_kld_vs_bf16"])

    # Evaluate matched nulls (rand_REM orth to U_T, and unconstrained rand_raw) at base doses + best_rem_eps
    null_eps_list = sorted(set(REM_NULL_EPS_BASE) | {float(best_rem_eps)})
    p2_null_rand_rem: dict[str, Any] = {}
    p2_null_rand_raw: dict[str, Any] = {}
    for eps in null_eps_list:
        ek = f"eps_{eps:.2f}"
        p2_null_rand_rem[ek] = _eval_rem_arm(f"null_rand_rem_k64_{ek}", v_rand_rem_map, 64, eps)
        p2_null_rand_raw[ek] = _eval_rem_arm(f"null_rand_raw_k64_{ek}", v_rand_raw_map, 64, eps)

    # Evaluate preregistered P2a_therapeutic_window & P2b_overdose_cliff gates
    best_ek = f"eps_{best_rem_eps:.2f}"
    n_rem_best = p2_null_rand_rem[best_ek]
    n_raw_best = p2_null_rand_raw[best_ek]

    def _beats_null_tradeoff(rem_r: dict[str, Any], null_r: dict[str, Any]) -> bool:
        r_drop = float(rem_r["max_offmanifold_rel_drop"])
        n_drop = float(null_r["max_offmanifold_rel_drop"])
        r_kld = float(rem_r["wt2_val"]["wt2_kld_vs_bf16"])
        n_kld = float(null_r["wt2_val"]["wt2_kld_vs_bf16"])
        dominates = (r_drop > n_drop) and (r_kld <= n_kld + 0.01)
        better_ratio = (r_drop / max(r_kld, 1e-5)) > (n_drop / max(n_kld, 1e-5)) and (r_drop >= 0.10)
        return bool(dominates or better_ratio)

    rem_beats_rand_rem = _beats_null_tradeoff(best_rem_rec, n_rem_best)
    rem_beats_rand_raw = _beats_null_tradeoff(best_rem_rec, n_raw_best)

    p2a_pass = bool(
        best_rem_rec["max_offmanifold_rel_drop"] >= 0.10
        and best_rem_rec["wt2_val"]["wt2_kld_vs_bf16"] <= 0.05
        and best_rem_rec["prompts_16"]["n_correct"] >= REF_BF16_PROMPTS_CORRECT
        and rem_beats_rand_rem
        and rem_beats_rand_raw
    )

    kld_ther = float(best_rem_rec["wt2_val"]["wt2_kld_vs_bf16"])
    dream_ther = float(best_rem_rec["dream_and_adv"]["dream_amplification_norm"])
    high_doses = [eps for eps in REM_EPS_LADDER_K64 if eps >= 1.50]
    overdose_rows: list[dict[str, Any]] = []
    for eps in high_doses:
        r_hi = p2_k64[f"eps_{eps:.2f}"]
        kld_hi = float(r_hi["wt2_val"]["wt2_kld_vs_bf16"])
        pr_hi = int(r_hi["prompts_16"]["n_correct"])
        dr_hi = float(r_hi["dream_and_adv"]["dream_amplification_norm"])
        kld_spike = bool(kld_hi >= max(3.0 * kld_ther, 0.05))
        prompt_drop = bool(pr_hi <= REF_BF16_PROMPTS_CORRECT - 2)
        dream_suppressed = bool(dr_hi <= dream_ther + 0.02 or dr_hi <= bf16_dream_amp * 0.90)
        cliff_here = bool((kld_spike or prompt_drop) and dream_suppressed)
        overdose_rows.append(
            {
                "eps": float(eps),
                "wt2_kld": kld_hi,
                "kld_ratio_vs_therapeutic": round(kld_hi / max(kld_ther, 1e-4), 3),
                "prompts_correct": pr_hi,
                "dream_amp": dr_hi,
                "kld_spike": kld_spike,
                "prompt_drop": prompt_drop,
                "dream_remains_suppressed": dream_suppressed,
                "overdose_cliff_at_dose": cliff_here,
            }
        )
    p2b_overdose_detected = any(row["overdose_cliff_at_dose"] for row in overdose_rows)

    p2_gates = {
        "best_therapeutic_rem_k": 64,
        "best_therapeutic_rem_eps": float(best_rem_eps),
        "best_therapeutic_dream_rel_drop": best_rem_rec["dream_amp_rel_drop"],
        "best_therapeutic_adv_rel_drop": best_rem_rec["adv_amp_rel_drop"],
        "best_therapeutic_wt2_kld": kld_ther,
        "best_therapeutic_prompts": int(best_rem_rec["prompts_16"]["n_correct"]),
        "rem_beats_null_rand_rem_at_best_eps": rem_beats_rand_rem,
        "rem_beats_null_rand_raw_at_best_eps": rem_beats_rand_raw,
        "P2a_therapeutic_window_pass": p2a_pass,
        "P2b_overdose_cliff_detected": p2b_overdose_detected,
        "P2b_high_dose_audit": overdose_rows,
    }

    p2_payload = {
        **meta_common,
        "stage": "P2_rem_unlearning_and_overdose_cliff",
        "ts_utc": utc_now_iso(),
        "elapsed_secs": elapsed_secs(),
        "bf16_reference": {
            "wt2_ppl": wt2_bf16["wt2_ppl"],
            "prompts_correct": prompts_bf16["n_correct"],
            "holonomy_loop_delta_ratio": bf16_holonomy,
            "dream_amp": bf16_dream_amp,
            "adv_amp": bf16_adv_amp,
        },
        "rem_k64_dose_ladder": p2_k64,
        "rem_k16_sanity_ladder": p2_k16,
        "null_rand_rem_k64": p2_null_rand_rem,
        "null_rand_raw_k64": p2_null_rand_raw,
        "p2_gates": p2_gates,
        "nvml_telemetry": nvml_mon.snapshot(),
    }
    p2_sha = write_sealed_json(out_dir / "stage_p2_rem_overdose.json", p2_payload)
    log(
        f"FLUSHED stage_p2_rem_overdose.json (sha={p2_sha[:12]}) at +{elapsed_secs():.1f}s | "
        f"best_eps={best_rem_eps:.2f} | P2a={p2a_pass} | P2b_overdose={p2b_overdose_detected}"
    )

    # =========================================================================
    # STAGE P3: WT-NREM x REM x PC-WSC+DRQ Braid + Bit-Exact Restore + NVML
    # =========================================================================
    wt_a_best = float(selected_wt["wt_safe_1"]["a_rel"])
    wt_g_best = float(selected_wt["wt_safe_1"]["gamma"])
    rem_k_best = 64
    rem_e_best = float(best_rem_eps)
    log(
        f"=== STAGE P3: WT-NREM(a={wt_a_best:g}, g={wt_g_best:.2f}) x REM(k={rem_k_best}, eps={rem_e_best:.2f}) "
        "Braid on BF16, 3-bit & 4-bit PC-WSC+DRQ ==="
    )

    def _eval_full_bundle(label: str) -> dict[str, Any]:
        wstats = measure_decoder_weight_stats(
            model, group_size=args.group_size, ref_total_frob=bf16_frob_ref, ref_mean_group_max=bf16_gmax_ref
        )
        wt2_m, _, d3_m = eval_wt2_with_exact_kld(
            model,
            eval_chunks,
            nvml_mon,
            device,
            ref_h_loop2=ref_h_loop2,
            capture_d3_count=args.d3_chunks,
            ref_d3_states=ref_d3_states,
            batch_size=eval_bs,
        )
        pr_m = eval_exact_check_prompts(
            model, tokenizer, nvml_mon, device, use_cache=use_cache_gen, batch_size=prompt_bs
        )
        dr_m = eval_dream_and_adv_sensitivity(model, dream_bundle, nvml_mon, device)
        log(
            f"P3 [{label}]: PPL={wt2_m['wt2_ppl']:.4f} KLD={wt2_m['wt2_kld_vs_bf16']:.5f} P={pr_m['n_correct']}/16 | "
            f"DreamAmp={dr_m['dream_amplification_norm']:.4f} AdvAmp={dr_m['adv_pert_l2_over_l1_prenorm']:.4f} "
            f"D3PostAmp={d3_m['post_norm_amplification_l2_over_l1'] if d3_m else 0.0:.4f}"
        )
        return {
            "wt2_val": wt2_m,
            "prompts_16": pr_m,
            "stage_d3": d3_m,
            "dream_and_adv": dr_m,
            "weight_stats": wstats,
        }

    # 1. BF16 Braid & Matched Null Braid
    t_br_bf16, braid_comm_err = transform_model_wt_rem_braid_inplace(
        model,
        orig_snap,
        hessian_dir,
        v_rem_map,
        device,
        a_rel=wt_a_best,
        gamma=wt_g_best,
        eps=rem_e_best,
        k=rem_k_best,
        check_commutator=True,
    )
    bf16_braid_res = _eval_full_bundle("bf16_braid_wt_rem")
    bf16_braid_res["transform_secs"] = t_br_bf16
    bf16_braid_res["max_commutator_abs_diff_l0_l11"] = round(braid_comm_err, 8)

    t_br_null, _ = transform_model_wt_rem_braid_inplace(
        model,
        orig_snap,
        hessian_dir,
        v_rand_rem_map,
        device,
        a_rel=wt_a_best,
        gamma=wt_g_best,
        eps=rem_e_best,
        k=rem_k_best,
        check_commutator=False,
    )
    bf16_braid_null_res = _eval_full_bundle("bf16_braid_wt_nullrand")
    bf16_braid_null_res["transform_secs"] = t_br_null

    # 2. 3-bit & 4-bit PC-WSC+DRQ for rem_only, braid_wt_rem, braid_wt_nullrand (single layer loop!)
    p3_arm_specs: list[dict[str, Any]] = [
        {"name": "rem_only", "pre_op": "rem", "k": rem_k_best, "eps": rem_e_best},
        {
            "name": "braid_wt_rem",
            "pre_op": "braid_wt_rem",
            "a_rel": wt_a_best,
            "gamma": wt_g_best,
            "k": rem_k_best,
            "eps": rem_e_best,
        },
        {
            "name": "braid_wt_nullrand",
            "pre_op": "braid_wt_nullrand",
            "a_rel": wt_a_best,
            "gamma": wt_g_best,
            "k": rem_k_best,
            "eps": rem_e_best,
        },
    ]
    p3_3b_dirs, p3_4b_dirs, p3_quant_stats = run_multi_arm_pcwsc_drq_both_bits(
        model=model,
        arm_specs=p3_arm_specs,
        orig_snap=orig_snap,
        hessian_dir=hessian_dir,
        device=device,
        seed=args.seed,
        packed_out_dir=packed_p3_dir,
        v_rem_map=v_rem_map,
        v_rand_rem_map=v_rand_rem_map,
        group_size=args.group_size,
        a_rel_pcwsc=args.pcwsc_a_rel,
        drq_alpha=args.drq_alpha,
        drq_beta=args.drq_beta,
        drq_rounds=args.drq_rounds,
        drq_max_cal_inc=args.drq_max_cal_inc,
        stack_chunk_arms=3,
    )

    p3_3b_results: dict[str, Any] = {
        "base": p1c_3b_results["base"],
        "wt_only": p1c_3b_results["wt_safe_1"],
    }
    p3_4b_results: dict[str, Any] = {
        "base": p1c_4b_results["base"],
        "wt_only": p1c_4b_results["wt_safe_1"],
    }

    for sp in p3_arm_specs:
        an = sp["name"]
        load_packed_model_to_gpu(model, p3_3b_dirs[an], group_size=args.group_size)
        r3 = _eval_full_bundle(f"pcwsc_drq_3b_{an}")
        r3["drq_stats"] = p3_quant_stats["per_arm_drq_stats"][an]["3b"]
        p3_3b_results[an] = r3

        load_packed_model_to_gpu(model, p3_4b_dirs[an], group_size=args.group_size)
        r4 = _eval_full_bundle(f"pcwsc_drq_4b_{an}")
        r4["drq_stats"] = p3_quant_stats["per_arm_drq_stats"][an]["4b"]
        p3_4b_results[an] = r4

    shutil.rmtree(packed_p3_dir, ignore_errors=True)
    gc.collect()

    def _classify_braid_regime(
        regime_name: str,
        base_r: dict[str, Any],
        wt_r: dict[str, Any],
        rem_r: dict[str, Any],
        braid_r: dict[str, Any],
        null_braid_r: dict[str, Any],
        is_bf16: bool = False,
    ) -> dict[str, Any]:
        b_kld = float(base_r["wt2_val"]["wt2_kld_vs_bf16"])
        w_kld = float(wt_r["wt2_val"]["wt2_kld_vs_bf16"])
        r_kld = float(rem_r["wt2_val"]["wt2_kld_vs_bf16"])
        br_kld = float(braid_r["wt2_val"]["wt2_kld_vs_bf16"])
        nb_kld = float(null_braid_r["wt2_val"]["wt2_kld_vs_bf16"])

        b_dr = float(base_r["dream_and_adv"]["dream_amplification_norm"])
        w_dr = float(wt_r["dream_and_adv"]["dream_amplification_norm"])
        r_dr = float(rem_r["dream_and_adv"]["dream_amplification_norm"])
        br_dr = float(braid_r["dream_and_adv"]["dream_amplification_norm"])
        nb_dr = float(null_braid_r["dream_and_adv"]["dream_amplification_norm"])

        b_adv = float(base_r["dream_and_adv"]["adv_pert_l2_over_l1_prenorm"])
        w_adv = float(wt_r["dream_and_adv"]["adv_pert_l2_over_l1_prenorm"])
        r_adv = float(rem_r["dream_and_adv"]["adv_pert_l2_over_l1_prenorm"])
        br_adv = float(braid_r["dream_and_adv"]["adv_pert_l2_over_l1_prenorm"])

        w_pr = int(wt_r["prompts_16"]["n_correct"])
        r_pr = int(rem_r["prompts_16"]["n_correct"])
        br_pr = int(braid_r["prompts_16"]["n_correct"])

        # 2x2 factorial non-additivity (negative = super-additive reduction for lower-is-better metrics)
        int_kld = br_kld - (w_kld + r_kld - b_kld)
        int_dr = br_dr - (w_dr + r_dr - b_dr)
        int_adv = br_adv - (w_adv + r_adv - b_adv)

        destructive = bool(
            br_kld > max(w_kld, r_kld) + 0.05
            or br_dr > max(w_dr, r_dr) + 0.03
            or br_pr < min(w_pr, r_pr) - 1
        )
        kld_ok = (br_kld <= b_kld + 0.02) if is_bf16 else (br_kld <= b_kld)
        offman_improved = (br_dr < b_dr) or (br_adv < b_adv)
        beats_best_single_any = (
            (br_kld < min(w_kld, r_kld)) or (br_dr < min(w_dr, r_dr)) or (br_adv < min(w_adv, r_adv))
        )
        no_severe_regress = (
            br_kld <= max(w_kld, r_kld) + 0.02
            and br_dr <= max(w_dr, r_dr) + 0.02
            and br_pr >= min(w_pr, r_pr) - 1
        )
        beats_null_braid = (br_dr < nb_dr) or (br_kld < nb_kld)
        constructive = bool(
            (not destructive) and kld_ok and offman_improved and beats_best_single_any and no_severe_regress and beats_null_braid
        )

        if constructive:
            verdict = "CONSTRUCTIVE_SYNERGY"
        elif destructive:
            verdict = "DESTRUCTIVE_INTERFERENCE"
        else:
            verdict = "INTERMEDIATE_OR_ADDITIVE_TRADEOFF"

        return {
            "regime": regime_name,
            "classification": verdict,
            "kld_table": {
                "base": b_kld,
                "wt_only": w_kld,
                "rem_only": r_kld,
                "braid_wt_rem": br_kld,
                "braid_wt_nullrand": nb_kld,
                "interaction_delta": round(int_kld, 6),
            },
            "dream_amp_table": {
                "base": b_dr,
                "wt_only": w_dr,
                "rem_only": r_dr,
                "braid_wt_rem": br_dr,
                "braid_wt_nullrand": nb_dr,
                "interaction_delta": round(int_dr, 6),
            },
            "adv_amp_table": {
                "base": b_adv,
                "wt_only": w_adv,
                "rem_only": r_adv,
                "braid_wt_rem": br_adv,
                "interaction_delta": round(int_adv, 6),
            },
            "prompts_16_table": {
                "base": int(base_r["prompts_16"]["n_correct"]),
                "wt_only": w_pr,
                "rem_only": r_pr,
                "braid_wt_rem": br_pr,
                "braid_wt_nullrand": int(null_braid_r["prompts_16"]["n_correct"]),
            },
        }

    bf16_base_bundle = {
        "wt2_val": wt2_bf16,
        "prompts_16": prompts_bf16,
        "dream_and_adv": bf16_dream,
    }
    braid_verdicts = {
        "bf16": _classify_braid_regime(
            "bf16", bf16_base_bundle, bf16_wt_safe_1_full, best_rem_rec, bf16_braid_res, bf16_braid_null_res, is_bf16=True
        ),
        "pcwsc_drq_3b": _classify_braid_regime(
            "pcwsc_drq_3b",
            p3_3b_results["base"],
            p3_3b_results["wt_only"],
            p3_3b_results["rem_only"],
            p3_3b_results["braid_wt_rem"],
            p3_3b_results["braid_wt_nullrand"],
            is_bf16=False,
        ),
        "pcwsc_drq_4b": _classify_braid_regime(
            "pcwsc_drq_4b",
            p3_4b_results["base"],
            p3_4b_results["wt_only"],
            p3_4b_results["rem_only"],
            p3_4b_results["braid_wt_rem"],
            p3_4b_results["braid_wt_nullrand"],
            is_bf16=False,
        ),
    }

    # Exact BF16 Weight Restoration & Zero-Drift Verification
    weights_sha256_after = orig_snap.restore_all(model, verify_sha=True)
    zero_weight_drift = bool(weights_sha256_after == weights_sha256_before)
    require(zero_weight_drift, "Final BF16 weight restoration SHA mismatch")
    nvml_final = nvml_mon.stop()

    scorecard = {
        "P0_bf16_parity_pass": bf16_parity_ok,
        "P0_l0_qkv_parity_pass": p0b_summary["l0_qkv_parity"]["pass"],
        "P0_rem_orthogonality_pass": p0b_summary["rem_subspace_extraction"]["orthogonality_verified"],
        "P1a_gibbs_ringing_eliminated": p1_gates["P1a_gibbs_ringing_eliminated_all_10_configs"],
        "P1a_am_gm_bound_verified": p1_gates["P1a_am_gm_bound_verified_all_10_configs"],
        "P1b_rtn_3b_wt_beats_base": p1_gates["P1b_rtn_3b_best_wt_beats_base"],
        "P1c_pcwsc_drq_3b_wt_beats_base": p1_gates["P1c_pcwsc_drq_3b_best_wt_beats_base"],
        "P1c_pcwsc_drq_4b_wt_beats_base": p1_gates["P1c_pcwsc_drq_4b_best_wt_beats_base"],
        "P2a_therapeutic_window_pass": p2a_pass,
        "P2b_overdose_cliff_detected": p2b_overdose_detected,
        "P3_braid_bf16_verdict": braid_verdicts["bf16"]["classification"],
        "P3_braid_3b_verdict": braid_verdicts["pcwsc_drq_3b"]["classification"],
        "P3_braid_4b_verdict": braid_verdicts["pcwsc_drq_4b"]["classification"],
        "zero_weight_drift_pass": zero_weight_drift,
    }

    p3_payload = {
        **meta_common,
        "stage": "P3_braid_and_final_nvml",
        "ts_utc": utc_now_iso(),
        "elapsed_secs": elapsed_secs(),
        "braid_config": {
            "wt_key": selected_wt["wt_safe_1"]["key"],
            "wt_a_rel": wt_a_best,
            "wt_gamma": wt_g_best,
            "rem_k": rem_k_best,
            "rem_eps": rem_e_best,
            "max_commutator_abs_diff_l0_l11": round(braid_comm_err, 8),
        },
        "bf16_braid_wt_rem": bf16_braid_res,
        "bf16_braid_wt_nullrand": bf16_braid_null_res,
        "p3_quant_timing_and_drq": p3_quant_stats,
        "pcwsc_drq_3b_factorial": p3_3b_results,
        "pcwsc_drq_4b_factorial": p3_4b_results,
        "braid_synergy_verdicts": braid_verdicts,
        "cross_stage_scorecard": scorecard,
        "weights_sha256_before": weights_sha256_before,
        "weights_sha256_after": weights_sha256_after,
        "zero_weight_drift_pass": zero_weight_drift,
        "nvml_telemetry_final": nvml_final,
    }
    p3_sha = write_sealed_json(out_dir / "stage_p3_braid_and_nvml.json", p3_payload)
    log(
        f"FLUSHED stage_p3_braid_and_nvml.json (sha={p3_sha[:12]}) at +{elapsed_secs():.1f}s | "
        f"ALL STAGES COMPLETE | scorecard={scorecard}"
    )


if __name__ == "__main__":
    main()
